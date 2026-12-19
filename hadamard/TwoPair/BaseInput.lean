module

public import TwoPair.Base
public import TwoPair.ProductBorder
public import TwoPair.Reuse
import Mathlib.Tactic.LinearCombination

/-!
# A supply of multiplicative inputs

The concatenation construction from base sequences works at both unequal
and equal lengths. A binary Golay pair together with a singleton gives
an odd length whenever the pair has even length. No arithmetic condition
such as primality is imposed on the new length.
-/

@[expose] public section

namespace TwoPair.Base

variable {n r : ℕ} [NeZero (n+r)]
abbrev Site (n r : ℕ) := ZMod (n+r)

def front (r : ℕ) (i : Fin n) : Site n r := i.val
def back (n : ℕ) (i : Fin r) : Site n r := (n:Site n r) + i.val
def centre (n r : ℕ) : Site n r := (n:Site n r)-1
def cut (n r : ℕ) [NeZero (n+r)] (x : Site n r) : ℤ := if x.val < n then 1 else -1

omit [NeZero (n+r)] in
theorem front_val (i : Fin n) : (front r i).val = i.val :=
  (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))

omit [NeZero (n+r)] in
theorem back_val (j : Fin r) : (back n j).val = n+j.val := by
  rw [back, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n+j.val < n+r)]

omit [NeZero (n+r)] in
theorem inject_front : Function.Injective (front (n:=n) r) :=
  fun i j he => Fin.ext (by simpa only [front_val] using congrArg ZMod.val he)

omit [NeZero (n+r)] in
theorem inject_back : Function.Injective (back (r:=r) n) :=
  fun i j he => Fin.ext (Nat.add_left_cancel (by simpa only [back_val] using congrArg ZMod.val he))

omit [NeZero (n+r)] in
theorem disjoint (i : Fin n) (j : Fin r) : front r i ≠ back n j := by
  intro e
  have he := congrArg ZMod.val e
  rw [front_val,back_val] at he
  omega

theorem cover (x : Site n r) : (∃ i, x = front r i) ∨ (∃ j, x = back n j) := by
  by_cases he : x.val < n
  · exact .inl ⟨⟨_,he⟩,(ZMod.natCast_zmod_val x).symm⟩
  have hv := ZMod.val_lt x
  let j : Fin r := ⟨x.val - n,by omega⟩
  refine .inr ⟨j,?_⟩
  have h : n + j.val = x.val := by exact Nat.add_sub_of_le (le_of_not_gt he)
  rw [back,← Nat.cast_add,h,ZMod.natCast_zmod_val]

theorem cut_front (i : Fin n) : cut n r (front r i) = 1 := by simp [cut,front_val]
theorem cut_back (j : Fin r) : cut n r (back n j) = -1 := by simp [cut,back_val]

omit [NeZero (n+r)] in
theorem reverse_front (i : Fin n) : centre n r - front r i = front r i.rev := by
  have h : i.rev.val + 1+i.val = n := by simp [Fin.val_rev]; omega
  have e : (i.rev.val : Site n r) + 1 + i.val = n := by
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun z : ℕ => (z:Site n r)) h
  unfold centre front
  linear_combination -e

omit [NeZero (n+r)] in
theorem reverse_back (j : Fin r) : centre n r - back n j = back n j.rev := by
  have h : n + j.rev.val + 1+j.val = n+r := by simp [Fin.val_rev]; omega
  have e : (n : Site n r) + j.rev.val + 1 + j.val = 0 := by
    rw [← Nat.cast_one (R:=Site n r),← Nat.cast_add,← Nat.cast_add,← Nat.cast_add,h,
      ZMod.natCast_self]
  unfold centre back
  linear_combination -e

theorem cut_invariant (x : Site n r) : cut n r (centre n r - x) = cut n r x := by
  rcases cover x with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · rw [reverse_front,cut_front,cut_front]
  · rw [reverse_back,cut_back,cut_back]

def input (a b : Word n) (c d : Word r) : Fin 4 → Site n r → ℤ :=
  let p := place (front r)
  let q := place (back n)
  ![p a+q c,p a-q c,p b+q d,p b-q d]

variable {a b : Word n} {c d : Word r}

omit [NeZero (n+r)] in
theorem input_at_front (i : Fin n) :
    let f := input a b c d
    f 0 (front r i) = a i ∧ f 1 (front r i) = a i ∧
    f 2 (front r i) = b i ∧ f 3 (front r i) = b i := by
  have h (j : Fin r) := (disjoint i j).symm
  simp [input,place_at inject_front,place_away h]

omit [NeZero (n+r)] in
theorem input_at_back (j : Fin r) :
    let f := input a b c d
    f 0 (back n j) = c j ∧ f 1 (back n j) = -c j ∧
    f 2 (back n j) = d j ∧ f 3 (back n j) = -d j := by
  have h (i : Fin n) := disjoint i j
  simp [input,place_at inject_back,place_away h]

theorem BS.sign (h : BS a b c d) : Signs (input a b c d) := by
  intro l x
  have hl : l=0 ∨ l=1 ∨ l=2 ∨ l=3 := by omega
  rcases cover x with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · obtain ⟨p,q,u,v⟩ := input_at_front (a:=a) (b:=b) (c:=c) (d:=d) i
    rcases hl with rfl|rfl|rfl|rfl
    · rw [p]; exact h.a_sign _
    · rw [q]; exact h.a_sign _
    · rw [u]; exact h.b_sign _
    · rw [v]; exact h.b_sign _
  · obtain ⟨p,q,u,v⟩ := input_at_back (a:=a) (b:=b) (c:=c) (d:=d) j
    rcases hl with rfl|rfl|rfl|rfl
    · rw [p]; exact h.c_sign _
    · rw [q]; exact (h.c_sign _).neg
    · rw [u]; exact h.d_sign _
    · rw [v]; exact (h.d_sign _).neg

theorem BS.products (h : BS a b c d) (x : Site n r) :
    let f := input a b c d
    f 0 x * f 1 x = cut n r x ∧ f 2 x * f 3 x = cut n r x := by
  dsimp only
  rcases cover x with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · obtain ⟨p,q,u,v⟩ := input_at_front (a:=a) (b:=b) (c:=c) (d:=d) i
    rw [cut_front,p,q,u,v,(h.a_sign i).sq,(h.b_sign i).sq]
    trivial
  · obtain ⟨p,q,u,v⟩ := input_at_back (a:=a) (b:=b) (c:=c) (d:=d) j
    rw [cut_back,p,q,u,v,mul_neg,mul_neg,(h.c_sign j).sq,(h.d_sign j).sq]
    trivial

theorem BS.common (h : BS a b c d) : CommonCut (input a b c d) :=
  fun x => (h.products x).1.trans (h.products x).2.symm

theorem BS.zero (h : BS a b c d) (z : Site n r) (hz : z ≠ 0) :
    total (input a b c d) z = 0 := by
  let F (t : ℤ) : ℤ := if t • (1:Site n r) = z then 1 else 0
  have hp (w : Word n) : corr (place (front r) w) (place (front r) w) z = test w F := by
    simpa [F,front,nsmul_eq_mul] using! place_test (0:Site n r) 1 w z
  have hq (w : Word r) : corr (place (back n) w) (place (back n) w) z = test w F := by
    simpa [F,back,nsmul_eq_mul] using! place_test (n:Site n r) 1 w z
  have he := h.cancel F
  rw [show F 0 = 0 by simp [F,Ne.symm hz],mul_zero] at he
  simp only [input,total_four,corr_add_left,corr_add_right,corr_sub_left,corr_sub_right,hp,hq]
  omega

/-- Two arbitrary base lengths give a periodic input with equal products. -/
theorem BS.paired (h : BS a b c d) : Hyp (centre n r) (input a b c d) := by
  refine ⟨h.sign,h.zero,?_⟩
  intro i j hij x
  apply (masks_iff (h.sign _ _) (h.sign _ _) (h.sign _ _) (h.sign _ _)).mpr
  have e : i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) := by omega
  have e₀ := (h.products x).1.trans
    ((cut_invariant x).symm.trans (h.products _).1.symm)
  have e₂ := (h.products x).2.trans
    ((cut_invariant x).symm.trans (h.products _).2.symm)
  rcases e with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [IsSign.sq (h.sign _ _),IsSign.sq (h.sign _ _)]
  · exact e₀
  · simpa only [mul_comm] using e₀
  · exact e₂
  · simpa only [mul_comm] using e₂

end TwoPair.Base

namespace TwoPair

/-- Supply the factor with the stronger product condition at every length
one more than an available binary Golay length. -/
theorem golay_input {n : ℕ} {a b : Base.Word n} (h : Base.Golay a b) :
    ∃ (k : ZMod (n+1)) (v : Fin 4 → ZMod (n+1) → ℤ), Hyp k v ∧ CommonCut v :=
  ⟨_,_,(h.combine Base.one).paired,(h.combine Base.one).common⟩

theorem power_input (l : ℕ) : ∃ (k : ZMod (2^l+1)) (v : Fin 4 → ZMod (2^l+1) → ℤ),
    Hyp k v ∧ CommonCut v := by
  obtain ⟨a,b,h⟩ := Base.powers l
  exact golay_input h

/-- Unconditional odd multiplicative inputs with unequal masks. -/
theorem strict_power_input (l : ℕ) :
    ∃ (k : ZMod (2^(l+1)+1)) (v : Fin 4 → ZMod (2^(l+1)+1) → ℤ),
      Hyp k v ∧ CommonCut v ∧ ¬ ∀ x, mask k (v 0) x = mask k (v 2) x := by
  obtain ⟨k,v,hv,hc⟩ := power_input (l+1)
  refine ⟨k,v,hv,hc,fun hm => ?_⟩
  have ho : Odd (Fintype.card (ZMod (2^(l+1)+1))) := by
    rw [ZMod.card,pow_succ']
    exact ⟨_,rfl⟩
  have h₂ : 0 < 2^(l+1) := pow_pos (by decide) _
  have : Fact (1 < 2^(l+1)+1) := ⟨by omega⟩
  exact hv.obstruction ho hm (fun x y => by
    unfold four
    rw [hc,hc,IsSign.sq (IsSign.mul (hv.sign _ _) (hv.sign _ _)),
      IsSign.sq (IsSign.mul (hv.sign _ _) (hv.sign _ _))])

variable {G : Type} [AddCommGroup G] [Fintype G] {h : G} {u : Fin 4 → G → ℤ}

theorem multiply_power (hu : Hyp h u) (l : ℕ) :
    HasHadamard (4 * (Fintype.card G * (2^l+1))) := by
  obtain ⟨k,v,hv,hc⟩ := power_input l
  simpa only [ZMod.card] using product_order hu hv hc

theorem border_power (hu : DefectPaired h u) (l : ℕ) :
    HasHadamard (4 * (Fintype.card G+1) * (2^l+1)) := by
  obtain ⟨k,v,hv,hc⟩ := power_input l
  simpa only [ZMod.card] using bordered_product hu hv hc

end TwoPair
