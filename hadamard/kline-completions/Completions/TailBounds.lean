import PartialHad.Criterion

namespace Completions.TailBounds

open Matrix

local infixl:72 " dot " => dotProduct
local infixr:73 " *v " => Matrix.mulVec
local infixl:73 " v* " => Matrix.vecMul
local infixr:73 " *s " => HSMul.hSMul
local infix:50 " divides " => Dvd.dvd

variable {I J R K : Type*}

/-- Squared Euclidean norm of a vector. -/
def normSq [Fintype I] (x : I -> Real) : Real := x dot x

/-- The minimum norm preimage when the rows of `P` have squared norm `s`. -/
noncomputable def tailLift [Fintype I] (P : Matrix I J Real) (s : Real) (w : I -> Real) : J -> Real :=
  (Inv.inv s) *s (P.transpose *v w)

/-- Projection onto the row space of `P` under the scaled Gram hypothesis. -/
noncomputable def tailProjection [Fintype I] [Fintype J] (P : Matrix I J Real) (s : Real)
    (y : J -> Real) : J -> Real := tailLift P s (P *v y)

variable [Fintype I] [Fintype J]

private theorem tailLift_norm [DecidableEq I] (P : Matrix I J Real) {s : Real}
    (hs : Ne s 0) (hP : P * P.transpose = s *s (1 : Matrix I I Real)) (w : I -> Real) :
    normSq w = s * normSq (tailLift P s w) := by
  have hh : (P.transpose *v w) dot (P.transpose *v w) = s * (w dot w) := by
    calc
      _ = (w v* P) dot (P.transpose *v w) := by
        exact congrArg (fun v => v dot (P.transpose *v w)) (mulVec_transpose P w)
      _ = w dot (P *v (P.transpose *v w)) := (dotProduct_mulVec w P _).symm
      _ = _ := by
        rw [mulVec_mulVec, hP, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [normSq, normSq, tailLift, smul_dotProduct, dotProduct_smul, hh]
  simp only [smul_eq_mul]
  field_simp

/-- The same identity holds for every real tail, hence also when restricted to signs. -/
theorem projected_tail_distance [DecidableEq I] (P : Matrix I J Real) {s : Real}
    (hs : Ne s 0) (hP : P * P.transpose = s *s (1 : Matrix I I Real)) (y : J -> Real) (w : I -> Real) :
    normSq (P *v y - w) = s * normSq (tailProjection P s y - tailLift P s w) := by
  rw [tailLift_norm P hs hP (P *v y - w)]
  simp only [tailProjection, tailLift, mulVec_sub, smul_sub]

/-- The squared norm of the fractional target is the squared norm of its image divided by `s`. -/
theorem tailLift_norm_div [DecidableEq I] (P : Matrix I J Real) {s : Real}
    (hs : Ne s 0) (hP : P * P.transpose = s *s (1 : Matrix I I Real)) (w : I -> Real) :
    normSq (tailLift P s w) = normSq w / s := by
  apply (eq_div_iff hs).2
  rw [mul_comm, <- tailLift_norm P hs hP]

private theorem mulVec_tailLift [DecidableEq I] (P : Matrix I J Real) {s : Real}
    (hs : Ne s 0) (hP : P * P.transpose = s *s (1 : Matrix I I Real)) (w : I -> Real) :
    P *v tailLift P s w = w := by
  rw [tailLift, mulVec_smul, mulVec_mulVec, hP, smul_mulVec, one_mulVec,
    smul_smul, show Inv.inv s * s = 1 by field_simp, one_smul]

private theorem projection_contract [DecidableEq I] (P : Matrix I J Real) {s : Real}
    (hs : Ne s 0) (hP : P * P.transpose = s *s (1 : Matrix I I Real)) (y : J -> Real) :
    normSq (tailProjection P s y) <= normSq y := by
  let z := tailProjection P s y
  have hp : P *v z = P *v y := mulVec_tailLift P hs hP _
  have hdot : z dot (y - z) = 0 := by
    change ((Inv.inv s) *s (P.transpose *v (P *v y))) dot (y - z) = 0
    rw [smul_dotProduct, mulVec_transpose, <- dotProduct_mulVec, mulVec_sub,
      hp, sub_self, dotProduct_zero, smul_zero]
  have horth : normSq y = normSq z + normSq (y - z) := by
    simp only [dotProduct_sub] at hdot
    simp only [normSq, sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm y z]
    linarith
  have hnonneg : 0 <= normSq (y - z) := by
    simp only [normSq, dotProduct, <- pow_two]
    positivity
  change normSq z <= _
  linarith

/-- Any tail close to the lift in Euclidean norm has small projected error. -/
theorem tail_rounding_upper [DecidableEq I] (P : Matrix I J Real) {s : Real}
    (hs : 0 < s) (hP : P * P.transpose = s *s (1 : Matrix I I Real)) (y : J -> Real) (w : I -> Real) :
    normSq (P *v y - w) <= s * normSq (y - tailLift P s w) := by
  have hmap : tailProjection P s (y - tailLift P s w) =
      tailProjection P s y - tailLift P s w := by
    change tailLift P s (P *v (y - tailLift P s w)) = _
    rw [mulVec_sub, mulVec_tailLift P hs.ne' hP]
    simp only [tailProjection, tailLift, mulVec_sub, smul_sub]
  rw [projected_tail_distance P hs.ne' hP, <- hmap]
  exact mul_le_mul_of_nonneg_left (projection_contract P hs.ne' hP _) hs.le

/-- Nearest-sign rounding can fail even at the first admissible positive width. -/
theorem coordinate_rounding_width_four :
    let P : Matrix (Fin 1) (Fin 4) Real := fun _ _ => 1
    let w : Fin 1 -> Real := fun _ => 2
    let y : Fin 4 -> Real := fun j => if j = 0 then -1 else 1
    (forall j, tailLift P 4 w j = 1 / 2) /\
      normSq (P *v (fun _ => 1) - w) = 4 /\ normSq (P *v y - w) = 0 := by
  norm_num [tailLift, Matrix.mulVec, Matrix.transpose_apply, dotProduct, normSq, Fin.sum_univ_succ]
  intro j
  change (1 : Real) / 4 * (1 * 2) = 1 / 2
  norm_num

/-- Two unequal signs cost at least two units of squared error under any centering. -/
theorem centered_sign_energy [DecidableEq I] (x : I -> Real) (c : Real) (p q : I)
    (hp : x p = 1) (hq : x q = -1) : 2 <= normSq (x - fun _ => c) := by
  have hpq : Ne p q := by intro e; rw [e, hq] at hp; norm_num at hp
  calc
    2 <= (x p - c) ^ 2 + (x q - c) ^ 2 := by rw [hp, hq]; nlinarith [sq_nonneg c]
    _ = ({p, q} : Finset I).sum (fun i => (x i - c) ^ 2) := by simp [hpq]
    _ <= Finset.univ.sum (fun i => (x i - c) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := by simp [normSq, dotProduct, pow_two]

/-- Squared Frobenius norm on real matrices. -/
def frobeniusSq (M : Matrix I J Real) : Real := Finset.univ.sum fun i => Finset.univ.sum fun j => M i j ^ 2

private theorem frobeniusSq_trace (M : Matrix I J Real) :
    frobeniusSq M = (M * M.transpose).trace := by
  simp [frobeniusSq, Matrix.trace, Matrix.mul_apply, pow_two]

private theorem frobeniusSq_gram_swap (B : Matrix I J Real) :
    frobeniusSq (B.transpose * B) = frobeniusSq (B * B.transpose) := by
  rw [frobeniusSq_trace, frobeniusSq_trace]
  simp only [transpose_mul, transpose_transpose]
  calc
    _ = trace (B.transpose * (B * B.transpose * B)) := by simp only [Matrix.mul_assoc]
    _ = trace ((B * B.transpose * B) * B.transpose) := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem frobeniusSq_lift [DecidableEq J] (U : Matrix I J Real)
    (hU : U.transpose * U = 1) (M : Matrix J J Real) :
    frobeniusSq (U * M * U.transpose) = frobeniusSq M := by
  rw [frobeniusSq_trace, frobeniusSq_trace]
  simp only [transpose_mul, transpose_transpose]
  calc
    _ = trace (U * (M * (U.transpose * U) * M.transpose * U.transpose)) := by simp only [Matrix.mul_assoc]
    _ = trace (U * (M * M.transpose * U.transpose)) := by rw [hU, mul_one]
    _ = trace ((M * M.transpose * U.transpose) * U) := trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc, hU, mul_one]

private theorem symmetric_defect_sq [DecidableEq I] (G : Matrix I I Real)
    (hG : G.transpose = G) (n : Real) :
    frobeniusSq (G - n *s (1 : Matrix I I Real)) = trace (G * G) - 2 * n * trace G +
      n ^ 2 * Fintype.card I := by
  rw [frobeniusSq_trace]
  simp only [transpose_sub, transpose_smul, transpose_one, hG, sub_mul, mul_sub,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, trace_sub, trace_smul, trace_one]
  ring

/-- The squared defect of a square matrix is the same on rows and columns. -/
theorem gram_defect_swap [DecidableEq I] (X : Matrix I I Real) (n : Real) :
    frobeniusSq (X * X.transpose - n *s (1 : Matrix I I Real)) = frobeniusSq (X.transpose * X - n *s (1 : Matrix I I Real)) := by
  rw [symmetric_defect_sq _ (by simp) n, symmetric_defect_sq _ (by simp) n,
    trace_mul_comm X X.transpose]
  congr 1
  congr 1
  calc
    _ = trace (X * (X.transpose * X * X.transpose)) := by simp only [Matrix.mul_assoc]
    _ = trace ((X.transpose * X * X.transpose) * X) := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The diagonal row terms of the surplus Gram give a lower bound on its defect
    from a bounded diagonal matrix in the core coordinates. -/
theorem surplus_defect_lower [DecidableEq J] (B : Matrix I J Real) (L m : Real)
    (d : J -> Real) (hB : forall i, normSq (B i) = L) (hd : forall j, d j <= m) :
    (Fintype.card I : Real) * (L ^ 2 - 2 * m * L) <=
      frobeniusSq (B.transpose * B - diagonal d) := by
  let G := B.transpose * B
  let D := diagonal d
  have hG : G.transpose = G := by simp [G]
  have hD : D.transpose = D := by simp [D]
  have hrow (i : I) : (B * B.transpose) i i = L := by simpa [normSq, dotProduct, Matrix.mul_apply] using hB i
  have hgram : (Fintype.card I : Real) * L ^ 2 <= frobeniusSq G := by
    change _ <= frobeniusSq (B.transpose * B)
    rw [frobeniusSq_gram_swap, frobeniusSq]
    calc
      _ = Finset.univ.sum (fun i : I => (B * B.transpose) i i ^ 2) := by simp [hrow]
      _ <= _ := by
        exact Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun j _ => sq_nonneg ((B * B.transpose) i j)) (Finset.mem_univ i)
  have htrace : trace G = (Fintype.card I : Real) * L := by
    change trace (B.transpose * B) = _
    rw [trace_mul_comm, Matrix.trace]
    simp [hrow]
  have hdiag (j : J) : 0 <= G j j := by
    change 0 <= (B.transpose * B) j j
    simp only [Matrix.mul_apply, transpose_apply, <- pow_two]
    positivity
  have hweighted : trace (G * D) <= m * ((Fintype.card I : Real) * L) := by
    rw [<- htrace]
    simp only [trace, diag_apply, D, mul_diagonal, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm m]
      exact mul_le_mul_of_nonneg_left (hd j) (hdiag j)
  have hDnonneg : 0 <= trace (D * D) := by
    rw [show trace (D * D) = frobeniusSq D by rw [frobeniusSq_trace, hD]]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change _ <= frobeniusSq (G - D)
  rw [frobeniusSq_trace, transpose_sub, hG, hD]
  simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  rw [trace_mul_comm D G]
  rw [frobeniusSq_trace, hG] at hgram
  linarith

omit [Fintype I] in
/-- Combine the seed, full orthogonal bank and surplus core column Gram matrices. -/
theorem surplus_core_identity [Fintype R] [DecidableEq I] [DecidableEq J]
    (U : Matrix I J Real) (B : Matrix R J Real) (n L : Real) (widths : J -> Real)
    (seed first extra : Matrix I I Real)
    (hseed : seed = n *s (1 : Matrix I I Real) - U * diagonal widths * U.transpose)
    (hfirst : first = L *s (U * U.transpose))
    (hextra : extra = (B * U.transpose).transpose * (B * U.transpose)) :
    seed + first + extra - n *s (1 : Matrix I I Real) = U * (B.transpose * B - diagonal (fun i => widths i - L)) * U.transpose := by
  have hdiag : diagonal (fun i => widths i - L) = diagonal widths - L *s (1 : Matrix J J Real) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [hseed, hfirst, hextra, hdiag]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Turn the surplus lower bound on the core column block into a bound on the
    row Gram defect. `U` embeds the directions constant on the two halves. -/
theorem surplus_gram_lower [Fintype R] [Fintype K] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] (X : Matrix (Sum I K) (Sum I K) Real) (n : Real)
    (U : Matrix I J Real) (B : Matrix R J Real) (L m : Real) (d : J -> Real)
    (hU : U.transpose * U = 1) (hB : forall i, normSq (B i) = L) (hd : forall j, d j <= m)
    (hcore : (X.transpose * X - n *s (1 : Matrix (Sum I K) (Sum I K) Real)).submatrix Sum.inl Sum.inl =
      U * (B.transpose * B - diagonal d) * U.transpose) :
    (Fintype.card R : Real) * (L ^ 2 - 2 * m * L) <= frobeniusSq (X * X.transpose - n *s (1 : Matrix (Sum I K) (Sum I K) Real)) := by
  rw [gram_defect_swap]
  calc
    _ <= frobeniusSq (B.transpose * B - diagonal d) := surplus_defect_lower B L m d hB hd
    _ = frobeniusSq ((X.transpose * X - n *s (1 : Matrix (Sum I K) (Sum I K) Real)).submatrix Sum.inl Sum.inl) := by
      rw [hcore, frobeniusSq_lift U hU]
    _ <= _ := by
      simp only [frobeniusSq, submatrix_apply, Fintype.sum_sum_type]
      have hleft : (Finset.univ.sum fun i : I => Finset.univ.sum fun j : I =>
          (X.transpose * X - n *s (1 : Matrix (Sum I K) (Sum I K) Real)) (Sum.inl i) (Sum.inl j) ^ 2) <=
          Finset.univ.sum fun i : I =>
            (Finset.univ.sum fun j : I => (X.transpose * X - n *s (1 : Matrix (Sum I K) (Sum I K) Real)) (Sum.inl i) (Sum.inl j) ^ 2) +
            (Finset.univ.sum fun j : K => (X.transpose * X - n *s (1 : Matrix (Sum I K) (Sum I K) Real)) (Sum.inl i) (Sum.inr j) ^ 2) := by
        exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact hleft.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
        add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

private theorem sign_tail_even {h s : Nat} {P : Matrix (Fin h) (Fin s) Int}
    (hP : PartialHad.IsSignMat P) (hs : 4 divides s) {y : Fin s -> Int}
    (hy : PartialHad.IsSignVec y) (i : Fin h) : (2 : Int) divides (P *v y) i := by
  have hterm (j : Fin s) : (2 : Int) divides P i j * y j - 1 := by
    rcases hP i j with hPj | hPj <;> rcases hy j with hyj | hyj <;>
      rw [hPj, hyj] <;> norm_num
  have hsum : (2 : Int) divides (P *v y) i - (s : Int) := by
    simpa [mulVec, dotProduct, Finset.sum_sub_distrib] using
      Finset.dvd_sum (s := Finset.univ) (fun j _ => hterm j)
  have hs' : (2 : Int) divides (s : Int) := by exact_mod_cast (show 2 divides s by omega)
  simpa using dvd_add hsum hs'

/-- Each forced nonzero residue modulo four costs at least four in the
    squared norm of the mode residual. -/
theorem tail_congruence_energy {h s : Nat} {P : Matrix (Fin h) (Fin s) Int}
    (hP : PartialHad.IsSignMat P) (hPP : P * P.transpose = (s : Int) *s (1 : Matrix (Fin h) (Fin h) Int)) (hs : 4 divides s)
    {y : Fin s -> Int} (hy : PartialHad.IsSignVec y) (q : Fin h -> Int) (i0 : Fin h) :
    Exists fun c : Int => (forall i, (4 : Int) divides (P *v y) i - 2 * c) /\
      (Finset.univ.sum fun i => if (2 : Int) divides q i + c then (0 : Int) else 4) <=
        Finset.univ.sum fun i => (2 * q i + (P *v y) i) ^ 2 := by
  choose c hc using sign_tail_even hP hs hy i0
  have hmod (i : Fin h) : (4 : Int) divides (P *v y) i - 2 * c := by
    rw [<- hc]
    exact PartialHad.rows_congr_mod4 hP hPP hs hy i i0
  refine Exists.intro c (And.intro hmod (Finset.sum_le_sum ?_))
  intro i _
  by_cases hi : (2 : Int) divides q i + c
  case pos => simpa [hi] using sq_nonneg (2 * q i + (P *v y) i)
  case neg =>
    rw [ite_eq_right hi]
    have hnotzero : Ne (2 * q i + (P *v y) i) 0 := by
      have := hmod i
      omega
    choose b hb using sign_tail_even hP hs hy i
    have hlarge : 2 * q i + (P *v y) i <= -2 \/ 2 <= 2 * q i + (P *v y) i := by omega
    rcases hlarge with hneg | hpos
    case inl =>
      nlinarith [mul_nonneg (show 0 <= -(2 * q i + (P *v y) i) - 2 by omega)
        (show 0 <= -(2 * q i + (P *v y) i) + 2 by omega)]
    case inr =>
      nlinarith [mul_nonneg (show 0 <= 2 * q i + (P *v y) i - 2 by omega)
        (show 0 <= 2 * q i + (P *v y) i + 2 by omega)]

/-- A mode with mixed support spends at least four units of squared residual
    before accounting for the number of sign coordinates in a block. -/
theorem mixed_mode_residual_energy {h s : Nat} {P : Matrix (Fin h) (Fin s) Int}
    (hP : PartialHad.IsSignMat P) (hPP : P * P.transpose = (s : Int) *s (1 : Matrix (Fin h) (Fin h) Int)) (hs : 4 divides s)
    {y : Fin s -> Int} (hy : PartialHad.IsSignVec y) (T : Matrix (Fin h) (Fin h) Int)
    (m : Int) (hT : T * T.transpose = m *s (1 : Matrix (Fin h) (Fin h) Int)) (hm : Odd m) (a : Fin h -> Int)
    (i j : Fin h) (ha : Not ((2 : Int) divides a i - a j)) :
    (4 : Int) <= Finset.univ.sum fun k => (2 * (T *v a) k + (P *v y) k) ^ 2 := by
  choose c hc using tail_congruence_energy hP hPP hs hy (T *v a) i
  have hbad : Exists fun k => Not ((2 : Int) divides (T *v a) k + c) := by
    by_contra! hall
    apply ha (PartialHad.const_mod2_of_T hT hm ?_ i j)
    intro u v
    have hdiff := dvd_sub (hall u) (hall v)
    convert hdiff using 1
    ring
  choose k hk using hbad
  apply le_trans _ hc.2
  calc
    _ = if (2 : Int) divides (T *v a) k + c then (0 : Int) else 4 := by simp [hk]
    _ <= _ := Finset.single_le_sum
      (f := fun j => if (2 : Int) divides (T *v a) j + c then (0 : Int) else 4)
      (fun _ _ => by split <;> decide) (Finset.mem_univ k)

end Completions.TailBounds
