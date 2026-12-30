module
public import OddPart.Column
public import OddPart.Division

/-! Three intervals from two-colour columns, including lengths zero and one. -/
@[expose] public section
namespace OddPart
open Matrix
variable {n a m b j d : Nat} [NeZero n]

def Block.empty (n d : Nat) [NeZero n] (I : Type) [Fintype I] : Block n d 0 I where
  b := fun _ => 0
  circ := by intro i x y; rfl
  norm := by simp
  onBlock := by intro x y h; unfold Inside at h; omega
  offBlock := by intro x y _ i; rfl

def Block.single (hj : 0 < j) (hd : d+1 <= n) : Block n d 1 (Fin j) where
  b := fun i => if i.val = 0 then shift (residue n d) else 0
  circ := by intro i x y; split <;> simp [shift]
  norm := by
    let k : Fin j := Fin.mk 0 hj
    rw [Fintype.sum_eq_single k]
    . simp [k, sh_tr, sh_mul, sh_zero]
    . intro i h
      have e : i.val <> 0 := fun eq => h (Fin.ext eq)
      simp [e]
  onBlock := by
    intro x y h
    have e : y-x = residue n d := by
      unfold Inside at h
      rw [Fin.ext_iff, residue, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    let k : Fin j := Fin.mk 0 hj
    refine Exists.intro k (And.intro ?_ ?_)
    . simp [k, shift, e]
    . intro i h
      have z : i.val <> 0 := fun eq => h (Fin.ext eq)
      simp [z]
  offBlock := by
    intro x y h i
    have e : y-x <> residue n d := by
      intro eq
      unfold Inside at h
      rw [eq, residue, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)] at h
      omega
    by_cases z : i.val = 0 <;> simp [z, shift, e]

def Columns (b a : Nat) : Prop :=
  forall (q : Nat) [NeZero q], 2*q <= a -> Nonempty (Column b q)

theorem Columns.cover (p : Columns b a) (hj : 0 < j) (hm : m <= a) :
    Cover n m (Sum (Rows b) (Fin j)) := by
  intro d hd
  let q := m/2
  have main : Nonempty (Block n d (2*q) (Rows b)) := by
    by_cases z : q = 0
    . rw [z, mul_zero]; exact Nonempty.intro (Block.empty _ _ _)
    have : NeZero q := NeZero.mk z
    cases p q (by unfold q; omega) with | intro c =>
    exact Nonempty.intro (c.block (by unfold q; omega))
  have extra : Nonempty (Block n (d+2*q) (m%2) (Fin j)) := by
    by_cases e : m%2 = 0
    . rw [e]; exact Nonempty.intro (Block.empty _ _ _)
    rw [show m%2 = 1 by omega]
    exact Nonempty.intro (Block.single hj (by unfold q; omega))
  cases main with | intro X =>
  cases extra with | intro Y =>
  have h := Nonempty.intro (X.join Y)
  rw [show 2*q+m%2 = m by unfold q; omega] at h
  exact h

theorem Columns.split (p : Columns b a) (hj : 0 < j) {x y : Nat} (h : x+y <= a) :
    Nonempty (Split a (3*(2*b+j)) x y) := by
  apply split_of_covers (I:=Sum (Rows b) (Fin j)) _ (fun _ hm => p.cover hj hm) h
  simp only [Rows, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem Columns.weigh (p : Columns b a) (hj : 0 < j) {g G u v : Nat}
    (hg : g = 16^(3*(2*b+j))) (hG : G = 64*g)
    (sum : 2*g*G*(2*a+1) = u+v) (hu : 2*g*G^2 <= u) :
    HasPair (g*(2*a+1)*G) ((v-1)/2) :=
  chooseWeight g G hg hG sum hu (fun _ _ h => p.split hj h)

end OddPart
