import Pairing.Bound

namespace Young.Repeated
open Matrix

abbrev Row := Prod Bool Bool

def S (i : Row) : Finset Bool := {i.2}

theorem balance : BalancedCounts S := by
  apply Matching.balanced
  refine Matching.ofPairs (Equiv.refl Row) ?_
  intro i
  ext l
  cases l <;> simp [S]

theorem two_matchings : Nat.card (Matching S) = 2 := by
  rw [Matching.count balance false]
  decide

noncomputable def w : Witness 1 S where
  W := 1
  lab := Prod.snd
  gram := by simp
  unit i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  inc i l := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    by_cases h : l = i.2 <;> simp [S, h, eq_comm]

noncomputable def U : Matrix Row Row Real := Matrix.of fun i j =>
  if i.2 = j.2 then (if i.1 && j.1 then -1 else 1) else 0

theorem blocks : w.Blocks U where
  hit i j h := by
    change i.2 = j.2 at h
    rw [U, of_apply, ite_eq_left h]
    split <;> constructor <;> simp
  miss i j h := by
    change Not (i.2 = j.2) at h
    simp [U, h]

theorem sharp (p : Matching S) : Nat.card (w.Solutions p U U) = 2 ^ (2 * 1) := by
  have ok (v : Matching.Orientation p) : (w.fill v U U).IsHadamard := by
    rw [Witness.fill_iff v (b := 2) (by decide) (by simp [Row]) blocks blocks]
    refine And.intro ?_ rfl
    ext i j
    cases i with
    | mk x y =>
      cases j with
      | mk a b =>
        cases x <;> cases y <;> cases a <;> cases b <;>
          simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply] <;>
          norm_num [Matrix.one_apply, U, Row, Fintype.sum_prod_type,
            Fintype.sum_bool]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv ok)]
  exact Matching.orientation_count p false (by simp [Row])

end Young.Repeated
