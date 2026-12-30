import Completions.TailSpecialization
import Completions.CompletionDetails
import Completions.Ascii

namespace Completions

open scoped Completions.Ascii

open Matrix TailBounds

private def blockDirection {h t : Nat} (v : Fin t -> Real) (i : Fin h) :
    Core h t -> Real :=
  fun p => if p.1 = i then v p.2 else 0

private theorem blockDirection_dot {h t : Nat} (v z : Fin t -> Real) (i j : Fin h) :
    dotProduct (blockDirection v i) (blockDirection z j) =
      if i = j then dotProduct v z else 0 := by
  classical
  simp only [dotProduct, blockDirection, Fintype.sum_prod_type]
  by_cases hij : i = j
  next =>
    subst j
    have he (k : Fin h) :
        (Finset.univ.sum fun l : Fin t => (if k = i then v l else 0) *
          (if k = i then z l else 0)) =
          if k = i then Finset.univ.sum (fun l : Fin t => v l * z l) else 0 := by
      by_cases hki : k = i <;> simp [hki]
    simp [he]
  next =>
    simp only [hij, ite_false]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    by_cases hki : k = i
    next =>
      have hkj : k <> j := by simpa [hki] using hij
      simp [hkj]
    next =>
      simp [hki]

/-- The normalized columns e_i tensor v_j/sqrt(t) used in Section 4. -/
noncomputable def modeFrame {h t s u : Nat} (B : Blocks h t s u) :
    Matrix (Core h t) (ModeIndex h) Real :=
  fun p k => k.elim
    (fun i => blockDirection (fun j => (B.v j : Real) / Real.sqrt t) i p)
    (fun i => blockDirection (fun j => (B.v' j : Real) / Real.sqrt t) i p)

theorem mode_frame_orthonormal {h t s u : Nat} (B : Blocks h t s u) (ht : 0 < t) :
    (modeFrame B).transpose * modeFrame B = 1 := by
  let v (j : Fin t) := (B.v j : Real) / Real.sqrt t
  let z (j : Fin t) := (B.v' j : Real) / Real.sqrt t
  have hs : Real.sqrt t ^ 2 = (t : Real) := Real.sq_sqrt (by positivity)
  have hs0 : Real.sqrt t <> 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast ht))
  have scaled (a b : Fin t -> Int) :
      dotProduct (fun j => (a j : Real) / Real.sqrt t) (fun j => (b j : Real) / Real.sqrt t) =
        ((dotProduct a b : Int) : Real) / t := by
    simp only [dotProduct, div_mul_div_comm, <- pow_two, hs, Finset.sum_div, Int.cast_sum,
      Int.cast_mul]
  have hv : dotProduct v v = 1 := by
    change dotProduct (fun j => (B.v j : Real) / Real.sqrt t)
      (fun j => (B.v j : Real) / Real.sqrt t) = 1
    rw [scaled, PartialHad.dot_self_sign_fin B.hv]
    exact div_self (by exact_mod_cast ht.ne')
  have hz : dotProduct z z = 1 := by
    change dotProduct (fun j => (B.v' j : Real) / Real.sqrt t)
      (fun j => (B.v' j : Real) / Real.sqrt t) = 1
    rw [scaled, PartialHad.dot_self_sign_fin B.hv']
    exact div_self (by exact_mod_cast ht.ne')
  have hvz : dotProduct v z = 0 := by
    change dotProduct (fun j => (B.v j : Real) / Real.sqrt t)
      (fun j => (B.v' j : Real) / Real.sqrt t) = 0
    rw [scaled, B.ho]
    simp
  have hzv : dotProduct z v = 0 := (dotProduct_comm z v).trans hvz
  ext i j
  cases i <;> cases j
  next i j =>
    change dotProduct (blockDirection v i) (blockDirection v j) = _
    rw [blockDirection_dot]
    simp [Matrix.one_apply, hv]
  next i j =>
    change dotProduct (blockDirection v i) (blockDirection z j) = _
    rw [blockDirection_dot]
    simp [Matrix.one_apply, hvz]
  next i j =>
    change dotProduct (blockDirection z i) (blockDirection v j) = _
    rw [blockDirection_dot]
    simp [Matrix.one_apply, hzv]
  next i j =>
    change dotProduct (blockDirection z i) (blockDirection z j) = _
    rw [blockDirection_dot]
    simp [Matrix.one_apply, hz]

private theorem square_bank_columns {J : Type} [Fintype J] [DecidableEq J]
    (F : Matrix J J Real) {L : Real} (hL : L <> 0)
    (hF : F * F.transpose = L *s (1 : Matrix J J Real)) : F.transpose * F = L *s (1 : Matrix J J Real) := by
  have e : (Inv.inv L *s F) * F.transpose = 1 := by
    rw [Matrix.smul_mul, hF, smul_smul, subscriptZero[inv_mul_cancel] hL, one_smul]
  have e' : F.transpose * (Inv.inv L *s F) = 1 := mul_eq_one_comm.mp e
  rw [Matrix.mul_smul] at e'
  have hh := congrArg (fun X : Matrix J J Real => L *s X) e'
  simpa [smul_smul, subscriptZero[mul_inv_cancel] hL] using hh

/-- The principal column Gram defect of a completion whose first added
cores are an orthogonal basis and whose surplus cores use the same
directions. The rows may be indexed by any equivalent finite type. -/
theorem mixed_core_defect {I J K R : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (X : Matrix (Sum I K) (Sum I K) Real) (rows : K equiv Sum J R)
    (U : Matrix I J Real) (F : Matrix J J Real) (B : Matrix R J Real)
    (w L : Real) (widths : J -> Real)
    (hU : U.transpose * U = 1) (hL : L <> 0)
    (hseed : let S := X.submatrix Sum.inl Sum.inl
      S.transpose * S = w *s (1 : Matrix I I Real) - U * diagonal widths * U.transpose)
    (hfirst : X.submatrix (fun i => Sum.inr (rows.symm (Sum.inl i))) Sum.inl = F * U.transpose)
    (horth : let C := X.submatrix (fun i => Sum.inr (rows.symm (Sum.inl i))) Sum.inl
      C * C.transpose = L *s (1 : Matrix J J Real))
    (hsurplus : X.submatrix (fun i => Sum.inr (rows.symm (Sum.inr i))) Sum.inl = B * U.transpose) :
    (X.transpose * X - w *s (1 : Matrix (Sum I K) (Sum I K) Real)).submatrix Sum.inl Sum.inl =
      U * (B.transpose * B - diagonal (fun i => widths i - L)) * U.transpose := by
  let S := X.submatrix Sum.inl Sum.inl
  let C := X.submatrix (fun i => Sum.inr (rows.symm (Sum.inl i))) Sum.inl
  let M := X.submatrix (fun i => Sum.inr (rows.symm (Sum.inr i))) Sum.inl
  have hFF : F * F.transpose = L *s (1 : Matrix J J Real) := by
    change C * C.transpose = _ at horth
    dsimp [C] at horth
    rwa [hfirst, transpose_mul, transpose_transpose, Matrix.mul_assoc F,
      <- Matrix.mul_assoc U.transpose, hU, one_mul] at horth
  have hC : C.transpose * C = L *s (U * U.transpose) := by
    dsimp [C]
    rw [hfirst, transpose_mul, transpose_transpose, Matrix.mul_assoc U F.transpose,
      <- Matrix.mul_assoc F.transpose, square_bank_columns F hL hFF, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  have hsplit :
      (X.transpose * X - w *s (1 : Matrix (Sum I K) (Sum I K) Real)).submatrix Sum.inl Sum.inl =
        S.transpose * S + C.transpose * C + M.transpose * M - w *s (1 : Matrix I I Real) := by
    ext i j
    have he := Equiv.sum_comp rows.symm (fun k => X (Sum.inr k) (Sum.inl i) * X (Sum.inr k) (Sum.inl j))
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, Fintype.sum_sum_type, Matrix.add_apply,
      S, C, M]
    simp only [Fintype.sum_sum_type] at he
    rw [<- he]
    ring
  rw [hsplit]
  exact surplus_core_identity U B w L widths _ _ _ hseed hC
    (congrArg (fun N : Matrix R I Real => N.transpose * N) hsurplus)

private theorem core_norm_le {I K : Type} [Fintype I] [Fintype K]
    (G : Matrix (Sum I K) (Sum I K) Real) :
    frobeniusSq (G.submatrix Sum.inl Sum.inl) <= frobeniusSq G := by
  simp only [frobeniusSq, submatrix_apply, Fintype.sum_sum_type]
  have h1 := Finset.sum_nonneg (s := (Finset.univ : Finset I)) fun i _ =>
    Finset.sum_nonneg (s := (Finset.univ : Finset K)) fun j _ => sq_nonneg (G (Sum.inl i) (Sum.inr j))
  have h2 := Finset.sum_nonneg (s := (Finset.univ : Finset K)) fun i _ =>
    Finset.sum_nonneg (s := (Finset.univ : Finset I)) fun j _ => sq_nonneg (G (Sum.inr i) (Sum.inl j))
  have h3 := Finset.sum_nonneg (s := (Finset.univ : Finset K)) fun i _ =>
    Finset.sum_nonneg (s := (Finset.univ : Finset K)) fun j _ => sq_nonneg (G (Sum.inr i) (Sum.inr j))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

private theorem frame_norm {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (U : Matrix I J Real) (hU : U.transpose * U = 1) (D : Matrix J J Real) :
    frobeniusSq (U * D * U.transpose) = frobeniusSq D := by
  have ht {iota kappa : Type} [Fintype iota] [Fintype kappa] (A : Matrix iota kappa Real) :
      frobeniusSq A = trace (A.transpose * A) := by
    simp only [frobeniusSq, trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    exact Finset.sum_comm
  rw [ht, ht]
  simp only [transpose_mul, transpose_transpose]
  calc
    _ = trace (U * (D.transpose * ((U.transpose * U) * D)) * U.transpose) := by
      simp only [Matrix.mul_assoc]
    _ = trace ((U.transpose * U) * (D.transpose * D)) := by
      rw [hU, one_mul, trace_mul_comm, <- Matrix.mul_assoc, hU]
    _ = _ := by simp [hU]

/-- The intermediate norm comparison in Section 4, retaining the surplus
Gram defect before bounding its trace terms. -/
theorem surplus_energy_chain {I J K R : Type}
    [Fintype I] [Fintype J] [Fintype K] [Fintype R]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (X : Matrix (Sum I K) (Sum I K) Real) (U : Matrix I J Real) (B : Matrix R J Real)
    (w L m : Real) (d : J -> Real)
    (hU : U.transpose * U = 1) (hB : forall i, normSq (B i) = L) (hd : forall j, d j <= m)
    (hcore : (X.transpose * X - w *s (1 : Matrix (Sum I K) (Sum I K) Real)).submatrix Sum.inl Sum.inl =
      U * (B.transpose * B - diagonal d) * U.transpose) :
    (Fintype.card R : Real) * (L^2 - 2*m*L) <= frobeniusSq (B.transpose * B - diagonal d) /\
      frobeniusSq (B.transpose * B - diagonal d) <= frobeniusSq (X * X.transpose - w *s (1 : Matrix (Sum I K) (Sum I K) Real)) := by
  refine ctor[surplus_defect_lower B L m d hB hd, ?_]
  rw [gram_defect_swap, <- frame_norm U hU, <- hcore]
  exact core_norm_le _

private theorem weighted_block_sum {h t : Nat} (v : Fin t -> Int) (ht : 0 < t)
    (a : Real) (p q : Core h t) :
    (Finset.univ.sum fun i =>
      blockDirection (fun j => (v j : Real) / Real.sqrt t) i p * ((t : Real) * a) *
        blockDirection (fun j => (v j : Real) / Real.sqrt t) i q) =
    if p.1 = q.1 then a * (v p.2 : Real) * (v q.2 : Real) else 0 := by
  have ht0 : (t : Real) <> 0 := by exact_mod_cast ht.ne'
  have hs : Real.sqrt t <> 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast ht))
  have he : ((v p.2 : Real) / Real.sqrt t) * ((t : Real) * a) *
      ((v q.2 : Real) / Real.sqrt t) = a * (v p.2 : Real) * (v q.2 : Real) := by
    calc
      _ = ((v p.2 : Real) * t * a * (v q.2 : Real)) / (Real.sqrt t)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]; field_simp
  by_cases hpq : p.1 = q.1
  next =>
    rw [ite_eq_left hpq]
    simp only [blockDirection, <- hpq]
    simp [he]
  next =>
    rw [ite_eq_right hpq]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : p.1 = i
    next =>
      have hj : q.1 <> i := fun he => hpq (h.trans he.symm)
      simp [blockDirection, hj]
    next =>
      simp [blockDirection, h]

/-- The prescribed core column Gram has the asserted mode coordinates.
The seed identity comes from Kline 2612.07927v1, Section 2. -/
theorem kline_seed_in_modes {w t s u K : Nat} (A : KlineArray w t s u K) (ht : 0 < t) :
    let U := modeFrame A.B
    let widths : ModeIndex A.h -> Real :=
      Sum.elim (fun _ => (t : Real) * s) (fun _ => (t : Real) * u)
    let S : Matrix (Core A.h t) (Core A.h t) Real := A.B.S.map Int.cast
    S.transpose * S = (w : Real) *s (1 : Matrix (Core A.h t) (Core A.h t) Real) - U * diagonal widths * U.transpose := by
  let U := modeFrame A.B
  let widths : ModeIndex A.h -> Real :=
    Sum.elim (fun _ => (t : Real) * s) (fun _ => (t : Real) * u)
  let S : Matrix (Core A.h t) (Core A.h t) Real := A.B.S.map Int.cast
  change S.transpose * S = (w : Real) *s (1 : Matrix (Core A.h t) (Core A.h t) Real) - U * diagonal widths * U.transpose
  ext p q
  have hU : (U * diagonal widths * U.transpose) p q =
        if p.1 = q.1 then
          (s : Real) * (A.B.v p.2 : Real) * (A.B.v q.2 : Real) +
            (u : Real) * (A.B.v' p.2 : Real) * (A.B.v' q.2 : Real) else 0 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fintype.sum_sum_type, U, modeFrame,
      widths, Sum.elim_inl, Sum.elim_inr]
    rw [weighted_block_sum A.B.v ht, weighted_block_sum A.B.v' ht]
    split <;> simp_all
  have hs := congrArg (fun M : Matrix (Core A.h t) (Core A.h t) Int => M p q) A.columnGram
  simp only [Matrix.sub_apply, hU]
  change (Finset.univ.sum fun k => (A.B.S k p : Real) * (A.B.S k q : Real)) = _
  have hK :
      ((1 : Matrix (Fin A.h) (Fin A.h) Int).kronecker
        ((s : Int) *s vecMulVec A.B.v A.B.v + (u : Int) *s vecMulVec A.B.v' A.B.v')) p q =
      (1 : Matrix (Fin A.h) (Fin A.h) Int) p.1 q.1 *
        (((s : Int) *s vecMulVec A.B.v A.B.v + (u : Int) *s vecMulVec A.B.v' A.B.v') p.2 q.2) := rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, hK] at hs
  by_cases hpq : p.1 = q.1 <;> by_cases hpq' : p = q <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.add_apply, Matrix.vecMulVec_apply, hpq, hpq', ite_true, ite_false,
      one_mul, zero_mul, mul_assoc] at hs <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hpq, hpq',
      ite_true, ite_false, mul_assoc] <;>
    exact_mod_cast hs

private theorem surplus_row_norm {I J K R : Type}
    [Fintype I] [Fintype J] [Fintype K]
    (X : Matrix (Sum I K) (Sum I K) Real) (rows : K equiv Sum J R)
    (U : Matrix I J Real) (B : Matrix R J Real)
    [DecidableEq J] (hU : U.transpose * U = 1)
    (hs : forall i j, X i j = 1 \/ X i j = -1)
    (hB : X.submatrix (fun i => Sum.inr (rows.symm (Sum.inr i))) Sum.inl = B * U.transpose)
    (i : R) : normSq (B i) = (Fintype.card I : Real) := by
  let M := X.submatrix (fun i => Sum.inr (rows.symm (Sum.inr i))) Sum.inl
  have hgram : M * M.transpose = B * B.transpose := by
    change X.submatrix _ _ * (X.submatrix _ _).transpose = _
    rw [hB, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc B,
      <- Matrix.mul_assoc U.transpose, hU, Matrix.one_mul]
  have he := congrArg (fun G : Matrix R R Real => G i i) hgram
  change normSq (M i) = normSq (B i) at he
  rw [<- he]
  have hv (j : I) : M i j * M i j = 1 := by
    change X _ _ * X _ _ = 1
    rcases hs (Sum.inr (rows.symm (Sum.inr i))) (Sum.inl j) with h | h <;> rw [h] <;> norm_num
  simp [normSq, dotProduct, hv]

/-- Large surplus gives the order w^3/t^2 lower bound for every assignment
of tails with the stipulated orthogonal first bank and half-constant
surplus cores. Section 4 of the completion paper. -/
theorem kline_mixed_surplus_lower {w t s u K r : Nat}
    (A : KlineArray w t s u K) (ht : 16 <= t) (hw : 0 < w)
    (hs : centerWidth w t <= (s : Real)) (hs' : (s : Real) <= centerWidth w t + widthWindow w t / 4)
    (hu : centerWidth w t + widthWindow w t / 8 <= (u : Real))
    (hu' : (u : Real) <= centerWidth w t + widthWindow w t / 4)
    (X : Matrix (Col A.h t s u) (Col A.h t s u) Real)
    (rows : Sum (Fin s) (Fin u) equiv Sum (ModeIndex A.h) (Fin r))
    (F : Matrix (ModeIndex A.h) (ModeIndex A.h) Real)
    (B : Matrix (Fin r) (ModeIndex A.h) Real)
    (hX : forall i j, X i j = 1 \/ X i j = -1)
    (hseed : X.submatrix Sum.inl Sum.inl = A.B.S.map Int.cast)
    (hfirst : X.submatrix (fun i => Sum.inr (rows.symm (Sum.inl i))) Sum.inl =
      F * (modeFrame A.B).transpose)
    (horth : let C := X.submatrix (fun i => Sum.inr (rows.symm (Sum.inl i))) Sum.inl
      C * C.transpose = ((t : Real) * A.h) *s (1 : Matrix (ModeIndex A.h) (ModeIndex A.h) Real))
    (hextra : X.submatrix (fun i => Sum.inr (rows.symm (Sum.inr i))) Sum.inl =
      B * (modeFrame A.B).transpose) :
    (w : Real)^3 <= 64 * (t : Real)^2 *
      frobeniusSq (X * X.transpose - (w : Real) *s (1 : Matrix (Col A.h t s u) (Col A.h t s u) Real)) := by
  let N := centerWidth w t
  let D := widthWindow w t
  let L := (t : Real) * A.h
  let U := modeFrame A.B
  let widths : ModeIndex A.h -> Real := Sum.elim (fun _ => (t : Real) * s) (fun _ => (t : Real) * u)
  have ht0 : 0 < t := by omega
  have hN : 0 < N := by unfold N centerWidth; positivity
  have hc : (w : Real) = ((t : Real) + 2) * N := by
    unfold N centerWidth
    field_simp
  have hD : D * (t : Real)^2 = w := by unfold D widthWindow; field_simp
  have hwidth : (w : Real) = (t : Real) * A.h + ((s : Real) + u) := by exact_mod_cast A.width
  have hD0 : 0 <= D := by unfold D widthWindow; positivity
  have hhu : N <= (u : Real) := by change N + D / 8 <= (u : Real) at hu; linarith
  have hest := width_estimates (by exact_mod_cast (show 4 <= t by omega))
    hN.le hwidth hc hD hs hhu hs' hu'
  have hL : L <> 0 := by
    have hh : 0 < (A.h : Real) := by linarith only [hN, hest.1]
    unfold L
    positivity
  have hU : U.transpose * U = 1 := mode_frame_orthonormal A.B ht0
  have hr : (r : Real) = (s : Real) + u - 2 * A.h := by
    have he := Fintype.card_congr rows
    simp only [Fintype.card_sum, Fintype.card_fin] at he
    have he' : (s : Real) + u = (A.h : Real) + A.h + r := by exact_mod_cast he
    linarith
  have hseedGram : (X.submatrix Sum.inl Sum.inl).transpose * X.submatrix Sum.inl Sum.inl =
      (w : Real) *s (1 : Matrix (Core A.h t) (Core A.h t) Real) - U * diagonal widths * U.transpose := by
    rw [hseed]
    exact kline_seed_in_modes A ht0
  have hcore := mixed_core_defect X rows U F B (w : Real) L widths hU hL hseedGram hfirst horth hextra
  have hB (i : Fin r) : normSq (B i) = L := by
    simpa only [L, Core, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm] using
      surplus_row_norm X rows U B hU hX hextra i
  have htR : 16 <= (t : Real) := by exact_mod_cast ht
  cases surplus_window_scale htR hN hwidth hc hD hs hu hs' hu'
  rename_i hmax rest
  cases rest
  rename_i rest324 hscale
  have hd (i : ModeIndex A.h) : widths i - L <= (t : Real) * (r : Real) := by
    have hsR : (s : Real) - A.h <= r := by rw [hr]; exact (le_max_left ..).trans hmax
    have huR : (u : Real) - A.h <= r := by rw [hr]; exact (le_max_right ..).trans hmax
    cases i
    next =>
      simp only [widths, Sum.elim_inl, L, <- mul_sub]
      exact mul_le_mul_of_nonneg_left hsR (by positivity)
    next =>
      simp only [widths, Sum.elim_inr, L, <- mul_sub]
      exact mul_le_mul_of_nonneg_left huR (by positivity)
  have hbound := surplus_gram_lower X (w : Real) U B L ((t : Real) * r) _ hU hB hd hcore
  simp only [Fintype.card_fin] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (show 0 <= 64 * (t : Real)^2 by positivity)
  dsimp [L] at hmul
  rw [hr] at hmul
  exact hscale.trans hmul

end Completions
