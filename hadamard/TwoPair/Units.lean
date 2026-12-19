module

public import TwoPair.Param

/-!
# Units with two or six prescribed sites

The sum of the indicators at ±a, ±b and ±c is invertible on the label algebra
if a,b,c generate the group individually and sum to zero. This does not
require an irreducibility assumption, a field of labels or prime length.
-/

@[expose] public section

namespace TwoPair.Bin

variable {G : Type} [AddCommGroup G]

def Generates (a : G) : Prop := ∀ x, ∃ n : ℕ, n • a = x

variable [DecidableEq G]

def step (a : G) := single 0 + single a
def duo (a : G) := single a + single (-a)
def six (a b c : G) := duo a + duo b + duo c

theorem duo_label (a : G) : Label (duo a) := by
  refine ⟨?_, fun x => ?_⟩
  · simp [duo, single, twice]
  simp [duo, single, neg_eq_iff_eq_neg, add_comm]

theorem six_label (a b c : G) : Label (six a b c) :=
  ((duo_label a).add (duo_label b)).add (duo_label c)

variable [Fintype G]

theorem step_conv (a : G) (f : G → Bit) (x : G) :
    conv (step a) f x = f x + f (x-a) := by
  rw [step, add_conv, Pi.add_apply, single_conv, single_conv, sub_zero]

theorem step_sum (a : G) (f : G → Bit) : ∑ x, conv (step a) f x = 0 := by
  have eq : ∑ x, f (x-a) = ∑ x, f x := (Equiv.subRight a).sum_comp f
  simp only [step_conv, Finset.sum_add_distrib, eq, twice]

theorem step_kernel (ho : Odd (Fintype.card G)) {a : G} (ha : Generates a)
    {f : G → Bit} (hf : ∑ x, f x = 0) (he : conv (step a) f = 0) : f = 0 := by
  have hp (x : G) : f (x+a) = f x := by
    have h := congrFun he (x+a)
    rw [step_conv, add_sub_cancel_right, Pi.zero_apply] at h
    exact eq_of_add_zero h
  have hc (x : G) : f x = f 0 := by
    obtain ⟨n,rfl⟩ := ha x
    induction n with
    | zero => rw [zero_smul]
    | succ n ih => rw [succ_nsmul, hp, ih]
  obtain ⟨k,hk⟩ := ho
  simp only [hc, Finset.sum_const, Finset.card_univ, hk, add_smul, one_smul,
    mul_smul, two_nsmul, twice, zero_add] at hf
  funext x
  exact (hc x).trans hf

theorem single_single (a b : G) : conv (single a) (single b) = single (a+b) := by
  ext x
  rw [single_conv]
  simp [single, eq_sub_iff_add_eq, add_comm a b]

theorem duo_factor (a : G) : duo a = conv (step a) (step (-a)) := by
  simp only [step, duo, add_conv, conv_add, single_single, zero_add, add_zero, add_neg_cancel]
  rw [add_comm (single 0), add_add_add_comm, add_twice, add_zero, add_comm]

theorem six_factor {a b c : G} (h : a+b+c=0) :
    six a b c = conv (step a) (conv (step b) (step c)) := by
  have hab := eq_neg_of_add_eq_zero_left h
  have hbc : b+c = -a := eq_neg_of_add_eq_zero_left (by rw [add_comm, ← add_assoc, h])
  have hac : a+c = -b := eq_neg_of_add_eq_zero_left (by rw [add_right_comm, h])
  simp only [six, duo, step, add_conv, conv_add, single_single, zero_add, add_zero,
    hab, hbc, hac, add_neg_cancel]
  abel_nf
  rw [two_zsmul, add_twice, add_zero]

/-- Invertibility in the algebra of reflection-invariant labels. -/
structure Inverse (v j : G → Bit) : Prop where
  left : Label v
  right : Label j
  unit : conv v j = E

theorem Inverse.unique {v j k : G → Bit} (ho : Odd (Fintype.card G))
    (hj : Inverse v j) (hk : Inverse v k) : j = k := by
  rw [← hj.right.unit ho, ← hk.unit, conv_comm v k, conv_assoc, hj.unit,
    conv_comm k E, hk.right.unit ho]

theorem inverse_of_kernel (ho : Odd (Fintype.card G)) {v : G → Bit} (hv : Label v)
    (h : ∀ f, Label f → conv v f = 0 → f = 0) : ∃ j, Inverse v j := by
  classical
  let F : {f : G → Bit // Label f} → {f : G → Bit // Label f} :=
    fun f => ⟨conv v f.val, hv.convolve f.property ho⟩
  have hi : Function.Injective F := by
    intro f g he
    have he' : conv v f.val = conv v g.val := congrArg Subtype.val he
    have hz := h _ (f.property.add g.property) (by rw [conv_add, he', add_twice])
    apply Subtype.ext
    ext x
    exact eq_of_add_zero (congrFun hz x)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi ⟨E,label_E⟩
  exact ⟨j.val,hv,j.property,congrArg Subtype.val hj⟩

theorem duo_inverse (ho : Odd (Fintype.card G)) {a : G} (ha : Generates a) :
    ∃ j, Inverse (duo a) j := by
  have hn : Generates (-a) := by
    intro x
    obtain ⟨n,h⟩ := ha (-x)
    exact ⟨n, by rw [smul_neg,h,neg_neg]⟩
  apply inverse_of_kernel ho (duo_label a)
  intro f hf he
  rw [duo_factor, conv_assoc] at he
  exact step_kernel ho hn (hf.sum ho) (step_kernel ho ha (step_sum _ _) he)

theorem six_inverse (ho : Odd (Fintype.card G)) {a b c : G}
    (ha : Generates a) (hb : Generates b) (hc : Generates c) (hs : a+b+c=0) :
    ∃ j, Inverse (six a b c) j := by
  apply inverse_of_kernel ho (six_label a b c)
  intro f hf he
  rw [six_factor hs, conv_assoc, conv_assoc] at he
  exact step_kernel ho hc (hf.sum ho) (step_kernel ho hb (step_sum _ _)
    (step_kernel ho ha (step_sum _ _) he))

theorem generates_of_mul {n : ℕ} [NeZero n] {a b : ZMod n} (he : b*a = 1) :
    Generates a := by
  intro x
  exact ⟨(x*b).val, by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, he, mul_one]⟩

/-- Applies to composite moduli as well. When the six sites are distinct
this is precisely the single orbit of ±1 under a cubic multiplier. -/
theorem cubic_inverse {n : ℕ} [NeZero n] (ho : Odd n) {h : ZMod n}
    (he : 1+h+h*h = 0) : ∃ j, Inverse (six 1 h (h*h)) j := by
  have h₃ : h*h*h=1 := by
    calc
      h*h*h = (1+h+h*h)*(h-1)+1 := by ring
      _ = 1 := by rw [he, zero_mul, zero_add]
  have hc : Odd (Fintype.card (ZMod n)) := by rwa [ZMod.card]
  exact six_inverse hc (generates_of_mul (one_mul 1)) (generates_of_mul h₃)
    (generates_of_mul (by rw [mul_comm]; exact h₃)) he

variable {v j d a t : G → Bit}

def solveA (v j d t : G → Bit) := v + conv j (E + conv d t)

theorem Inverse.solve_label (h : Inverse v j) (ho : Odd (Fintype.card G))
    (hd : Label d) (ht : Label t) : Label (solveA v j d t) :=
  h.left.add (h.right.convolve (label_E.add (hd.convolve ht ho)) ho)

theorem Inverse.solve (h : Inverse v j) (ho : Odd (Fintype.card G)) (hd : Label d)
    (ha : Label a) (ht : Label t) :
    det (v+t) t a (a+d) = E ↔ a = solveA v j d t := by
  rw [det_three, lin, solveA]
  constructor
  · intro he
    rw [← he, add_assoc, add_twice, add_zero, ← conv_assoc, conv_comm j v, h.unit,
      (ha.add h.left).unit ho, add_left_comm, add_twice, add_zero]
  · intro he
    rw [he, add_comm v, add_assoc, add_twice, add_zero, ← conv_assoc, h.unit,
      (label_E.add (hd.convolve ht ho)).unit ho, add_assoc, add_twice, add_zero]

/-- Choose either mask discrepancy and the second within-pair product freely.
All choices lead to exactly one pair of masks modulo eight. -/
theorem Inverse.iff (h : Inverse v j) (ho : Odd (Fintype.card G)) {X : Words G}
    (hx : Paired X) (hv : V X = v) :
    ModOK (signs X) 8 ↔ A X = solveA v j (A X+B X) (T X) := by
  rw [mod8_iff hx ho]
  have hs : v + T X = S X := by rw [← hv, V, add_assoc, add_twice, add_zero]
  have hb : A X + (A X+B X) = B X := by rw [← add_assoc, add_twice, zero_add]
  simpa only [hs,hb] using h.solve ho ((label_A X).add (label_B X)) (label_A X) hx.right

/-- Automorphisms preserving a label also preserve its unique inverse. -/
theorem Inverse.invariant (h : Inverse v j) (ho : Odd (Fintype.card G)) (σ : G ≃+ G)
    (hv : ∀ x, v (σ x) = v x) : j ∘ σ = j := by
  refine Inverse.unique ho ⟨h.left, ?_, ?_⟩ h
  · exact ⟨by simp [h.right.zero], by simp [h.right.symm]⟩
  · funext x
    calc
      conv v (j ∘ σ) x = conv v j (σ x) := by
        apply Fintype.sum_equiv σ.toEquiv
        intro y
        simp [hv]
      _ = E x := by rw [h.unit]; simp [E]

end TwoPair.Bin
