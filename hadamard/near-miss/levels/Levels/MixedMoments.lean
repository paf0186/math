module

public import Levels.MixedShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First and second moments, and parity, of a minority row's flip scores. -/
@[expose] public section

namespace Levels.Mixed

open NearMiss NearMiss.Cutoff Finset

variable {n : Nat} {X : Mat n} {s : Finset (Fin n)} {i k a b : Fin n}

def scaled (X : Mat n) (i j : Fin n) : Int := score X i j / 4

private theorem sign_sq (hx : IsSign X) (i j : Fin n) : X i j ^ 2 = 1 := by
  rcases hx i j with h | h <;> simp [h]

theorem PairShape.edge_iff (hs : PairShape X ({i,k} : Finset (Fin n)) a b)
    (hik : (Ne i k)) (ha : (Membership.mem ({i,k} : Finset (Fin n)) a)) : edge a b i k := by
  have hb := hs.same.mp ha
  have hne := hs.ne
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [edge]

theorem PairShape.inner (hs : PairShape X ({i,k} : Finset (Fin n)) a b)
    (hik : (Ne i k)) :
    |defect X i k| = if (Membership.mem ({i,k} : Finset (Fin n)) a) then 4 else 0 := by
  rw [hs.within (by simp)]
  by_cases ha : (Membership.mem ({i,k} : Finset (Fin n)) a)
  . simp [ha, hs.edge_iff hik ha]
  . have hn : (Not (edge a b i k)) := by
      intro h
      rcases h with h | h
      . exact ha (by simp [<- h.1])
      . exact ha (by simp [<- h.2])
    simp [ha, hn]

theorem PairShape.cross_pm (hs : PairShape X ({i,k} : Finset (Fin n)) a b)
    {l : Fin n} (hl : (Membership.mem (compl ({i,k} : Finset (Fin n))) l)) :
    (And (Or (defect X i l = 2) (defect X i l = -2)) (Or (defect X k l = 2) (defect X k l = -2))) := by
  have hi := hs.cross (i := i) (j := l) (by simp [mem_compl.mp hl])
  have hk := hs.cross (i := k) (j := l) (by simp [mem_compl.mp hl])
  exact And.intro ((abs_eq (by decide)).mp hi) ((abs_eq (by decide)).mp hk)

theorem PairShape.row_formula (hx : IsSign X) (hik : (Ne i k)) (j : Fin n) :
    score X i j = X i j * (defect X i k * X k j +
      ((compl ({i,k} : Finset (Fin n))).sum (fun l => defect X i l * X l j))) := by
  rw [score, Matrix.mul_apply, <- sum_add_sum_compl ({i,k} : Finset (Fin n)), sum_pair hik]
  simp [defect_self hx]

theorem PairShape.scaled_eq (hx : IsSign X) (hs : PairShape X ({i,k} : Finset (Fin n)) a b)
    (hik : (Ne i k)) (h4 : (Dvd.dvd 4 n)) (j : Fin n) : 4 * scaled X i j = score X i j := by
  have hw : (Dvd.dvd 4 (defect X i k)) := by
    have hh := hs.inner hik
    split at hh <;> rcases abs_choice (defect X i k) with e | e <;> omega
  have hc : ({i,k} : Finset (Fin n)).card = 2 := by simp [hik]
  have hd : (Dvd.dvd 4 ((compl ({i,k} : Finset (Fin n))).sum (fun l => (defect X i l * X l j - 2)))) := by
    apply dvd_sum
    intro l hl
    rcases (hs.cross_pm hl).1 with p | p <;> rcases hx l j with q | q <;> rw [p,q] <;> decide
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_compl_pair hc] at hd
  have hdt : (Dvd.dvd 4 ((compl ({i,k} : Finset (Fin n))).sum (fun l => defect X i l * X l j))) := by
    have h4' : (Dvd.dvd (4 : Int) (n : Int)) := by exact_mod_cast h4
    omega
  have dvd : (Dvd.dvd 4 (score X i j)) := by
    rw [PairShape.row_formula hx hik]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hw _) hdt) _
  unfold scaled
  omega

theorem PairShape.first (hx : IsSign X) (hs : PairShape X ({i,k} : Finset (Fin n)) a b)
    (hik : (Ne i k)) (h4 : (Dvd.dvd 4 n)) :
    (univ.sum (fun j => scaled X i j)) = (n : Int) - 2 +
      if (Membership.mem ({i,k} : Finset (Fin n)) a) then 4 else 0 := by
  have hh : (Iff (Or (i = a) (i = b)) (Membership.mem ({i,k} : Finset (Fin n)) a)) := by
    constructor
    . rintro (rfl | rfl)
      . simp
      . apply hs.same.mpr
        simp
    . intro ha
      rcases hs.edge_iff hik ha with h | h
      . exact Or.inl h.1
      . exact Or.inr h.1
  have h := score_first hx i
  rw [hs.row_energy (by simp)] at h
  simp only [hh] at h
  simp_rw [<- hs.scaled_eq hx hik h4] at h
  rw [<- mul_sum] at h
  by_cases ha : (Membership.mem ({i,k} : Finset (Fin n)) a) <;> (simp [ha] at h; simp [ha]) <;> omega

private theorem second_raw (hx : IsSign X) (i : Fin n) :
    (univ.sum (fun j => score X i j ^ 2)) = (n : Int) * (univ.sum (fun j => defect X i j ^ 2)) +
      (univ.sum (fun p => (univ.sum (fun q => defect X i p * defect X p q * defect X i q)))) := by
  let A := defect X
  let M := A * X
  have g : X * X.transpose = A + (HSMul.hSMul (n : Int) (1 : Mat n)) := (sub_add_cancel _ _).symm
  have eq : M * M.transpose = (A * A) * A.transpose + (HSMul.hSMul (n : Int) (A * A.transpose)) := by
    unfold M
    rw [Matrix.transpose_mul, <- Matrix.mul_assoc, Matrix.mul_assoc A X, g,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul]
  have h := congrFun (congrFun eq i) i
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, sum_mul] at h
  change (univ.sum (fun j => M i j * M i j)) =
    (univ.sum (fun p => (univ.sum (fun q => A i q * A q p * A i p)))) + (n : Int) * (univ.sum (fun j => A i j * A i j)) at h
  rw [sum_comm (f := fun p q => A i q * A q p * A i p)] at h
  simp only [score, mul_pow, sign_sq hx, one_mul]
  simp only [pow_two]
  simpa only [A, M, add_comm] using h

def withinTerm (X : Mat n) (i : Fin n) (s : Finset (Fin n)) : Int :=
  ((compl s).sum (fun p => ((compl s).sum (fun q => defect X i p * defect X p q * defect X i q))))

theorem PairShape.second (hx : IsSign X) (hs : PairShape X ({i,k} : Finset (Fin n)) a b)
    (hik : (Ne i k)) (h4 : (Dvd.dvd 4 n)) :
    16 * (univ.sum (fun j => scaled X i j ^ 2)) =
      (n : Int) * (univ.sum (fun j => defect X i j ^ 2)) +
      2 * defect X i k *
        ((compl ({i,k} : Finset (Fin n))).sum (fun j => defect X i j * defect X k j)) +
      withinTerm X i {i,k} := by
  have h := second_raw hx i
  simp_rw [<- hs.scaled_eq hx hik h4, mul_pow] at h
  norm_num at h
  rw [<- mul_sum] at h
  have houter :
      (univ.sum (fun p => (univ.sum (fun q => defect X i p * defect X p q * defect X i q)))) =
        ((compl ({i,k} : Finset (Fin n))).sum (fun q => defect X i k * defect X k q * defect X i q)) +
        ((compl ({i,k} : Finset (Fin n))).sum (fun p => (univ.sum (fun q => defect X i p * defect X p q * defect X i q)))) := by
    calc
      _ = (({i,k} : Finset (Fin n)).sum (fun p => (univ.sum (fun q => defect X i p * defect X p q * defect X i q)))) +
          ((compl ({i,k} : Finset (Fin n))).sum (fun p => (univ.sum (fun q => defect X i p * defect X p q * defect X i q)))) :=
        (sum_add_sum_compl _ _).symm
      _ = _ := by
        rw [sum_pair hik]
        simp only [defect_self hx, zero_mul, sum_const_zero, zero_add]
        congr 1
        calc
          _ = (({i,k} : Finset (Fin n)).sum (fun q => defect X i k * defect X k q * defect X i q)) +
              ((compl ({i,k} : Finset (Fin n))).sum (fun q => defect X i k * defect X k q * defect X i q)) :=
            (sum_add_sum_compl _ _).symm
          _ = _ := by rw [sum_pair hik]; simp [defect_self hx]
  rw [h, houter]
  have hp (p : Fin n) :
      (univ.sum (fun q => defect X i p * defect X p q * defect X i q)) =
        defect X i k * (defect X i p * defect X k p) +
          ((compl ({i,k} : Finset (Fin n))).sum (fun q => defect X i p * defect X p q * defect X i q)) := by
    rw [<- sum_add_sum_compl ({i,k} : Finset (Fin n)), sum_pair hik]
    simp only [defect_self hx, mul_zero, zero_add]
    rw [defect_comm X p k]
    ring
  have hswap (j : Fin n) : defect X i k * defect X k j * defect X i j =
      defect X i k * (defect X i j * defect X k j) := by ring
  simp_rw [hp, sum_add_distrib, hswap, <- mul_sum, withinTerm]
  ring

theorem PairShape.within_minor (hs : PairShape X ({i,k} : Finset (Fin n)) a b)
    (ha : (Membership.mem ({i,k} : Finset (Fin n)) a)) : withinTerm X i {i,k} = 0 := by
  apply sum_eq_zero
  intro p hp
  apply sum_eq_zero
  intro q hq
  have hn : (Not (edge a b p q)) := by
    intro h
    rcases h with h | h
    . exact mem_compl.mp hp (by rwa [h.1])
    . exact mem_compl.mp hq (by rwa [h.2])
  have hz := hs.within (i := p) (j := q) (by simp [mem_compl.mp hp, mem_compl.mp hq])
  rw [ite_eq_right hn, abs_eq_zero] at hz
  simp [hz]

theorem PairShape.within_lower (hs : PairShape X ({i,k} : Finset (Fin n)) a b) :
    -32 <= withinTerm X i {i,k} := by
  have hterm (p q : Fin n) (hp : (Membership.mem (compl ({i,k} : Finset (Fin n))) p))
      (hq : (Membership.mem (compl ({i,k} : Finset (Fin n))) q)) :
      -(if edge a b p q then 16 else 0) <= defect X i p * defect X p q * defect X i q := by
    have h := hs.within (i := p) (j := q) (by simp [mem_compl.mp hp, mem_compl.mp hq])
    have h0 := abs_le.mp (le_refl |defect X p q|)
    rcases (hs.cross_pm hp).1 with e | e <;> rcases (hs.cross_pm hq).1 with f | f <;>
      rw [e,f] <;> by_cases hh : edge a b p q <;> (simp [hh] at h; simp [hh]) <;> omega
  have h := sum_le_sum (fun p hp => sum_le_sum (fun q hq => hterm p q hp hq))
  simp only [sum_neg_distrib] at h
  have hs' :
      ((compl ({i,k} : Finset (Fin n))).sum (fun p => ((compl ({i,k} : Finset (Fin n))).sum (fun q => if edge a b p q then (16 : Int) else 0)))) <= 32 := by
    calc
      _ <= (univ.sum (fun p => (univ.sum (fun q => if edge a b p q then (16 : Int) else 0)))) := by
        apply (sum_le_sum (fun p _ =>
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => by split <;> decide))).trans
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ =>
          sum_nonneg (fun q _ => by split <;> decide))
      _ = 32 := by
        simp_rw [sum_edge hs.ne]
        have eq (p : Fin n) : (if (Or (p = a) (p = b)) then (16 : Int) else 0) =
            if (Membership.mem ({a,b} : Finset (Fin n)) p) then 16 else 0 := by simp
        simp_rw [eq]
        rw [sum_ite_mem_eq, sum_pair hs.ne]
        decide
  unfold withinTerm
  linarith

theorem PairShape.minor_product (hs : PairShape X ({i,k} : Finset (Fin n)) a b)
    (hik : (Ne i k)) (ha : (Membership.mem ({i,k} : Finset (Fin n)) a))
    {j : Fin n} (hj : (Membership.mem (compl ({i,k} : Finset (Fin n))) j)) :
    -16 <= defect X i k * (defect X i j * defect X k j) := by
  have h := hs.inner hik
  rw [ite_eq_left ha] at h
  rcases (abs_eq (by decide : (0:Int) <= 4)).mp h with e | e <;>
    rcases (hs.cross_pm hj).1 with f | f <;> rcases (hs.cross_pm hj).2 with g | g <;>
    rw [e,f,g] <;> decide

end Levels.Mixed
