import WholeLines.GraphEdge
import WholeLines.Oracle
import WholeLines.SignLines

/-! The sign test for two simultaneous closed quadruple switches. -/

open Finset Matrix

namespace WholeLines

private theorem sign_mul_self {x : ℚ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with h | h <;> norm_num [h]

private theorem two_mul_sign {x : ℚ} (hx : x = 1 / 2 ∨ x = -1 / 2) :
    2 * x = 1 ∨ 2 * x = -1 := by
  rcases hx with h | h <;> norm_num [h]

private theorem odd_last (s : Fin 4 → ℚ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hp : univ.prod s = -1) : s (Fin.last 3) = -(univ.prod fun j : Fin 3 => s j.castSucc) := by
  let p := univ.prod fun j : Fin 3 => s j.castSucc
  have hp' : p * s (Fin.last 3) = -1 := by simpa only [Fin.prod_univ_castSucc, p] using hp
  have hpp : p * p = 1 := by
    dsimp [p]
    rw [← prod_mul_distrib]
    exact prod_eq_one fun j _ => sign_mul_self (hs j.castSucc)
  calc
    s (Fin.last 3) = p * (p * s (Fin.last 3)) := by rw [← mul_assoc, hpp, one_mul]
    _ = -p := by rw [hp', mul_neg_one]

private def completeCorner (B : Fin 3 → Fin 3 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  let right (i : Fin 3) := -(univ.prod (B i))
  let bottom (j : Fin 3) := -(univ.prod fun i => B i j)
  fun i j => Fin.lastCases (Fin.lastCases (-(univ.prod bottom)) bottom j)
    (fun k => Fin.lastCases (right k) (B k) j) i

private def boolSign (b : Bool) : ℚ := if b then -1 else 1

private def oddCornerTest (A : Matrix (Fin 4) (Fin 4) ℚ) : Prop :=
  let s := univ.sum fun i => univ.sum (A i)
  (s = 4 ∨ s = -4) ↔ ¬ (∀ i k : Fin 4, i ≠ k →
    univ.sum (fun j => A i j * A k j) = 0)

-- Row and column parity fix seven entries, leaving nine signs to check.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem complete_corner_test :
    ∀ a b c d e f g h i : Bool,
      oddCornerTest (completeCorner
        ![![boolSign a, boolSign b, boolSign c],
          ![boolSign d, boolSign e, boolSign f],
          ![boolSign g, boolSign h, boolSign i]]) := by
  unfold oddCornerTest
  decide +kernel

private theorem odd_corner_test (A : Matrix (Fin 4) (Fin 4) ℚ)
    (hs : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hr : ∀ i, univ.prod (A i) = -1)
    (hc : ∀ j, univ.prod (fun i => A i j) = -1) : oddCornerTest A := by
  let B (i j : Fin 3) := A i.castSucc j.castSucc
  have hbottom (j : Fin 3) :
      A (Fin.last 3) j.castSucc = -(univ.prod fun i => B i j) :=
    odd_last (fun i => A i j.castSucc) (fun i => hs i j.castSucc) (hc j.castSucc)
  have he : A = completeCorner B := by
    funext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · refine Fin.lastCases ?_ (fun l => ?_) j
      · simpa only [completeCorner, Fin.lastCases_last, hbottom] using
          odd_last (A (Fin.last 3)) (hs (Fin.last 3)) (hr (Fin.last 3))
      · simpa only [completeCorner, Fin.lastCases_last, Fin.lastCases_castSucc] using hbottom l
    · refine Fin.lastCases ?_ (fun l => ?_) j
      · simpa only [completeCorner, Fin.lastCases_last, Fin.lastCases_castSucc] using
          odd_last (A k.castSucc) (hs k.castSucc) (hr k.castSucc)
      · simp only [completeCorner, Fin.lastCases_castSucc, B]
  let b (i j : Fin 3) : Bool := decide (B i j = -1)
  have hb (i j : Fin 3) : boolSign (b i j) = B i j := by
    rcases hs i.castSucc j.castSucc with h | h <;> norm_num [b, boolSign, B, h]
  have hB : B =
      ![![boolSign (b 0 0), boolSign (b 0 1), boolSign (b 0 2)],
        ![boolSign (b 1 0), boolSign (b 1 1), boolSign (b 1 2)],
        ![boolSign (b 2 0), boolSign (b 2 1), boolSign (b 2 2)]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> exact (hb _ _).symm
  rw [he, hB]
  exact complete_corner_test _ _ _ _ _ _ _ _ _

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Matrix I I ℚ} {Q P : Finset I} {x y : I → ℚ}

private theorem signed_column_product (hh : ButsonTowers.IsHadamard H)
    (hx : ClosedHalfSignLine H Q x) (j : I) {c : ℚ} (hs : c = 1 ∨ c = -1) :
    Q.prod (fun i => (2 * x i) * H i j * c) = -1 := by
  have hp := quartic_eq_column_product hh hx.1 j
  have hsq : (Q.prod fun i => H i j) * (Q.prod fun i => H i j) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i _ => sign_mul_self (hh.2.1 i j)
  rw [prod_mul_distrib, prod_mul_distrib, hx.2.2.2, hp, neg_mul, hsq,
    prod_const, (mem_closedSets.mp hx.1).1]
  rcases hs with h | h <;> norm_num [h]

/-- Opposite parity halves on two closed blocks give a sign precisely for a nonedge. -/
theorem corner_sign_iff_not_graphEdge (hh : ButsonTowers.IsHadamard H)
    (hx : ClosedHalfSignLine H Q x) (hy : ClosedHalfSignLine H.transpose P y) :
    let z := ∑ i, ∑ j, x i * H i j * y j
    (z = 1 ∨ z = -1) ↔ ¬ GraphEdge H Q P := by
  let e : Fin 4 ≃ Q := (Fintype.equivFinOfCardEq
    (by simpa using (mem_closedSets.mp hx.1).1 : Fintype.card Q = 4)).symm
  let f : Fin 4 ≃ P := (Fintype.equivFinOfCardEq
    (by simpa using (mem_closedSets.mp hy.1).1 : Fintype.card P = 4)).symm
  let K : Matrix I I ℚ := fun i j => (2 * x i) * H i j * (2 * y j)
  let A : Matrix (Fin 4) (Fin 4) ℚ := fun i j => K (e i) (f j)
  have sx (i : I) (hi : i ∈ Q) := two_mul_sign (hx.2.2.1 i hi)
  have sy (j : I) (hj : j ∈ P) := two_mul_sign (hy.2.2.1 j hj)
  have hs (i j : Fin 4) : A i j = 1 ∨ A i j = -1 := by
    rcases sx (e i) (e i).property with h | h <;>
      rcases sy (f j) (f j).property with h' | h' <;>
      rcases hh.2.1 (e i) (f j) with h'' | h'' <;> simp [A, K, h, h', h'']
  have hc (j : Fin 4) : univ.prod (fun i => A i j) = -1 := by
    calc
      _ = Q.prod (fun i => K i (f j)) :=
        (Equiv.prod_comp e (fun i : Q => K i (f j))).trans (prod_coe_sort Q (fun i => K i (f j)))
      _ = _ := signed_column_product hh hx (f j) (sy (f j) (f j).property)
  have hr (i : Fin 4) : univ.prod (A i) = -1 := by
    calc
      _ = P.prod (K (e i)) :=
        (Equiv.prod_comp f (fun j : P => K (e i) j)).trans (prod_coe_sort P (K (e i)))
      _ = P.prod (fun j => (2 * y j) * H.transpose j (e i) * (2 * x (e i))) := by
        exact prod_congr rfl fun j _ => by simp only [K, Matrix.transpose_apply]; ring
      _ = _ := signed_column_product (had_transpose hh) hy (e i) (sx (e i) (e i).property)
  have hdot (i k : Fin 4) : univ.sum (fun j => A i j * A k j) =
      ((2 * x (e i)) * (2 * x (e k))) * P.sum (fun j => H (e i) j * H (e k) j) := by
    rw [mul_sum]
    calc
      _ = P.sum (fun j => K (e i) j * K (e k) j) :=
        (Equiv.sum_comp f (fun j : P => K (e i) j * K (e k) j)).trans (sum_coe_sort P (fun j => K (e i) j * K (e k) j))
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        calc
          _ = ((2 * x (e i)) * (2 * x (e k))) * (H (e i) j * H (e k) j) *
              ((2 * y j) * (2 * y j)) := by dsimp [K]; ring
          _ = _ := by rw [sign_mul_self (sy j hj), mul_one]
  have hnz (i : Fin 4) : 2 * x (e i) ≠ 0 := by
    rcases sx (e i) (e i).property with h | h <;> norm_num [h]
  have hedge : (∀ i k : Fin 4, i ≠ k →
      univ.sum (fun j => A i j * A k j) = 0) ↔ GraphEdge H Q P := by
    constructor
    · intro h i hi k hk hik
      let ii := e.symm ⟨i, hi⟩
      let kk := e.symm ⟨k, hk⟩
      have hne : ii ≠ kk := fun h => hik (congrArg Subtype.val (e.symm.injective h))
      have hz := (hdot ii kk).symm.trans (h ii kk hne)
      have hzero := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (hnz ii) (hnz kk))
      simpa [ii, kk] using hzero
    · intro h i k hik
      have he : (e i : I) ≠ (e k : I) := fun h => hik (e.injective (Subtype.ext h))
      rw [hdot, h _ (e i).property _ (e k).property he, mul_zero]
  let F (i j : I) := x i * H i j * y j
  have hsum : (∑ i, ∑ j, A i j) =
      4 * (∑ i, ∑ j, F i j) := by
    calc
      _ = Q.sum (fun i => P.sum (K i)) := by
        have hrow (i : Fin 4) : univ.sum (A i) = P.sum (K (e i)) :=
          (Equiv.sum_comp f (fun j : P => K (e i) j)).trans (sum_coe_sort P (K (e i)))
        simp_rw [hrow]
        exact (Equiv.sum_comp e (fun i : Q => P.sum (K i))).trans
          (sum_coe_sort Q (fun i => P.sum (K i)))
      _ = 4 * Q.sum (fun i => P.sum (F i)) := by
        simp only [mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [K, F]; ring
      _ = _ := by
        have hcol (i : I) : P.sum (F i) = univ.sum (F i) :=
          sum_subset (subset_univ P) fun j _ hj => by simp [hy.2.1 j hj]
        rw [sum_congr rfl (fun i _ => hcol i)]
        rw [sum_subset (subset_univ Q) (fun i _ hi => by simp [F, hx.2.1 i hi])]
  have ht := odd_corner_test A hs hr hc
  unfold oddCornerTest at ht
  rw [hsum, hedge] at ht
  change ((∑ i, ∑ j, F i j) = 1 ∨ (∑ i, ∑ j, F i j) = -1) ↔ _
  refine Iff.trans ?_ ht
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

omit [DecidableEq I] in
private theorem coordinate_combination {x f : I → ℚ} (hx : CoordinateSignLine univ x)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (∑ i, x i * f i) = 1 ∨ (∑ i, x i * f i) = -1 := by
  let a := hx.choose
  have ha := hx.choose_spec
  have hsum : (∑ i, x i * f i) = x a * f a :=
    sum_eq_single a (fun i _ hi => by simp [ha.2.2 i hi]) (fun h => (h (mem_univ a)).elim)
  rw [hsum]
  have hxa : x a = 1 ∨ x a = -1 := ha.2.1
  rcases hxa with h | h <;> rcases hf a with h' | h' <;> simp [h, h']

private theorem line_combination (hh : ButsonTowers.IsHadamard H) (j : I)
    (hx : CoordinateSignLine univ x ∨ ∃ Q, ClosedHalfSignLine H Q x) :
    (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1 := by
  rcases hx with h | h
  · exact coordinate_combination h (fun i => hh.2.1 i j)
  · exact h.choose_spec.combination hh j

/-- The two basis changes preserve signs exactly when their selected blocks have no edge.
The row hypotheses describe the coordinate and closed half rows of the two reflections. -/
theorem simultaneous_signs_iff_no_graphEdge (hh : ButsonTowers.IsHadamard H)
    {S T : Finset (Finset I)} {U V : Matrix I I ℚ}
    (hU : ∀ i, CoordinateSignLine univ (U i) ∨
      ∃ Q ∈ S, ClosedHalfSignLine H Q (U i))
    (hV : ∀ j, CoordinateSignLine univ (V j) ∨
      ∃ P ∈ T, ClosedHalfSignLine H.transpose P (V j))
    (hS : ∀ Q ∈ S, ∃ i, ClosedHalfSignLine H Q (U i))
    (hT : ∀ P ∈ T, ∃ j, ClosedHalfSignLine H.transpose P (V j)) :
    Oracle.Signs (U * H * V.transpose) ↔
      (∀ Q ∈ S, ∀ P ∈ T, ¬ GraphEdge H Q P) := by
  have hentry (i j : I) : (U * H * V.transpose) i j =
      ∑ k, ∑ l, U i k * H k l * V j l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
    exact sum_comm
  have hrow (i k : I) : (∑ l, U i l * H l k) = 1 ∨ (∑ l, U i l * H l k) = -1 := by
    apply line_combination hh
    exact (hU i).imp id fun h => Exists.intro h.choose h.choose_spec.2
  have hcol (j k : I) : (∑ l, H k l * V j l) = 1 ∨ (∑ l, H k l * V j l) = -1 := by
    have hc : CoordinateSignLine univ (V j) ∨
        ∃ P, ClosedHalfSignLine H.transpose P (V j) :=
      (hV j).imp id fun h => Exists.intro h.choose h.choose_spec.2
    simpa only [Matrix.transpose_apply, mul_comm (V j _)] using
      line_combination (had_transpose hh) k hc
  constructor
  · intro h Q hQ P hP
    let i := (hS Q hQ).choose
    let j := (hT P hP).choose
    exact (corner_sign_iff_not_graphEdge hh (hS Q hQ).choose_spec (hT P hP).choose_spec).mp
      (by simpa only [hentry] using h i j)
  · intro h i j
    rw [hentry]
    rcases hU i with hc | hclosed
    · simp_rw [mul_assoc, ← mul_sum]
      exact coordinate_combination hc (hcol j)
    rcases hV j with hc | hclosed'
    · rw [sum_comm]
      simp_rw [← sum_mul, mul_comm _ (V j _)]
      exact coordinate_combination hc (hrow i)
    exact (corner_sign_iff_not_graphEdge hh hclosed.choose_spec.2 hclosed'.choose_spec.2).mpr
      (h _ hclosed.choose_spec.1 _ hclosed'.choose_spec.1)

end WholeLines
