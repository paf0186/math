module

public import Levels.Tight

/-! Distributions of the sums on the short part. -/
@[expose] public section
namespace NearMiss.Levels.Tight
open Finset Cutoff
open _root_.Levels _root_.Levels.Hall

variable {n : Nat} {X H : Mat n} {R C : Finset (Fin n)} {i j c : Fin n}

def portion (X H : Mat n) (C : Finset (Fin n)) (i : Fin n) : Int :=
  C.sum fun j => if Ne (X i j) (H i j) then (1:Int) else 0

theorem portion_pos (X H : Mat n) (hi : Membership.mem C c) (he : Ne (X i c) (H i c)) :
    1 <= portion X H C i := by
  have hb := single_le_sum (s := C)
    (f := fun j => if Ne (X i j) (H i j) then (1:Int) else 0)
    (fun j _ => by split <;> decide) hi
  rwa [ite_eq_left he] at hb

theorem portion_some (hp : 0 < portion X H C i) :
    Exists fun c => And (Membership.mem C c) (Ne (X i c) (H i c)) := by
  by_contra he
  have hu (c : Fin n) (hc : Membership.mem C c) : X i c = H i c := by
    by_contra hh
    exact he (Exists.intro c (And.intro hc hh))
  unfold portion at hp
  rw [sum_eq_zero (fun c hc => by simp [hu c hc])] at hp
  omega

theorem portion_sum (X H : Mat n) (R : Finset (Fin n)) :
    univ.sum (portion X.transpose H.transpose R) = R.sum (k X H) := by
  unfold portion
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_boole _ _

theorem portion_split (X H : Mat n) (C : Finset (Fin n)) (i : Fin n) :
    portion X H C i + portion X H (compl C) i = k X H i := by
  unfold portion
  rw [sum_add_sum_compl]
  exact sum_boole _ _

theorem portion_nn (X H : Mat n) (C : Finset (Fin n)) (i : Fin n) :
    0 <= portion X H C i := sum_nonneg fun _ _ => by split <;> decide

theorem sum_change (hx : IsSign X) (hh : IsHadamard H)
    {s : Int} (hs : forall c, Membership.mem C c -> Ne (X i c) (H i c) -> X i c = s) :
    partSum H C i = partSum X C i - 2 * s * portion X H C i := by
  unfold partSum portion
  rw [mul_sum,<- sum_sub_distrib]
  apply sum_congr rfl
  intro c hc
  by_cases he : X i c = H i c
  . simp [he]
  rw [ite_eq_left he,<- hs c hc he]
  rcases hx i c with a|a <;> rcases hh.1 i c with b|b <;> omega

theorem Frame.edit_sum (f : Frame X H R C)
    (hc : Membership.mem C c) (he : Ne (X i c) (H i c)) :
    partSum H C i = 2 - 2 * X i c * portion X H C i :=
  (sum_change f.hall.sign f.target (fun _ hb h => f.uniform hb hc h he)).trans (by rw [f.row])

theorem unchanged (h : forall c, Membership.mem C c -> X i c = H i c) :
    And (portion X H C i = 0) (partSum H C i = partSum X C i) :=
  And.intro (sum_eq_zero fun j hj => by simp [h j hj])
    (sum_congr rfl fun j hj => (h j hj).symm)

theorem clean (hk : k X H i = 0) (c : Fin n) : X i c = H i c := by
  have hz : changed X H i = EmptyCollection.emptyCollection :=
    card_eq_zero.mp (by unfold k at hk; omega)
  have he : Not (Membership.mem (changed X H i) c) := by simp [hz]
  simpa [changed] using he

theorem changes (hk : 0 < k X H i) : Exists fun c => Ne (X i c) (H i c) := by
  have h : (changed X H i).Nonempty := card_pos.mp (by unfold k at hk; omega)
  cases h with | intro c hc => exact Exists.intro c (mem_filter.mp hc).2

theorem small_four (hh : IsSign H) (hc : C.card = 4) (i : Fin n) :
    Or (partSum H C i = 0) (Or (|partSum H C i| = 2) (|partSum H C i| = 4)) := by
  let a (j : Fin n) := if H i j = 1 then (1:Int) else 0
  have eq : partSum H C i = 2 * C.sum a - 4 := by
    have e (j : Fin n) : H i j = 2 * a j - 1 := by
      rcases hh i j with h|h <;> simp [a,h]
    have h := sum_congr (show C = C from rfl) (fun j _ => e j)
    simpa [partSum,sum_sub_distrib,<- mul_sum,hc] using h
  have lo : 0 <= C.sum a := sum_nonneg fun j _ => by split <;> decide
  have hi : C.sum a <= C.sum (fun _ => (1:Int)) :=
    sum_le_sum fun j _ => by split <;> decide
  rw [sum_const,nsmul_eq_mul,hc] at hi
  rw [abs_eq (by decide : (0:Int)<=2),abs_eq (by decide : (0:Int)<=4)]
  omega

theorem parts_dot (hh : IsHadamard H) (C T : Finset (Fin n)) :
    (univ.sum fun i => partSum H C i * partSum H T i) =
      C.sum fun c => T.sum fun b => if c=b then (n:Int) else 0 := by
  have eq (c b : Fin n) : (univ.sum fun i => H i c * H i b) =
      if c=b then (n:Int) else 0 := hh.transpose.rowDot_eq c b
  simp only [partSum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  simp only [eq]

def zeros (H : Mat n) (C : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => partSum H C i = 0

def constants (H : Mat n) (C : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => |partSum H C i| = 4

theorem counts (hh : IsHadamard H) (hc : C.card = 4) :
    (zeros H C).card = 3 * (constants H C).card := by
  have hs := parts_dot hh C C
  have eq (i : Fin n) : partSum H C i * partSum H C i =
      4 + 12 * (if |partSum H C i| = 4 then 1 else 0) -
          4 * (if partSum H C i = 0 then 1 else 0) := by
    have h := small_four hh.1 hc i
    rw [abs_eq (by decide : (0:Int)<=2),abs_eq (by decide : (0:Int)<=4)] at h
    rcases h with h|(h|h)|(h|h) <;> rw [h] <;> decide
  have e : (C.sum fun c => C.sum fun b => if c=b then (n:Int) else 0) =
      4*(n:Int) := by
    have hz (c : Fin n) (hc' : Membership.mem C c) :
        (C.sum fun b => if c=b then (n:Int) else 0) = (n:Int) := by simp [hc']
    rw [sum_congr rfl hz,sum_const,nsmul_eq_mul,hc]; rfl
  simp only [eq,e,sum_sub_distrib,sum_add_distrib,<- mul_sum,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,sum_boole] at hs
  unfold zeros constants
  omega

theorem regular_part (hh : IsHadamard H) (hc : C.card = 4)
    (hz : (zeros H C).card = 0) (i : Fin n) : |partSum H C i| = 2 := by
  have he := counts hh hc
  have hf : (constants H C).card = 0 := by omega
  rcases small_four hh.1 hc i with h|h|h
  . have : Membership.mem (zeros H C) i := by simp [zeros,h]
    simp [card_eq_zero.mp hz] at this
  . exact h
  have : Membership.mem (constants H C) i := by simp [constants,h]
  simp [card_eq_zero.mp hf] at this

end NearMiss.Levels.Tight
