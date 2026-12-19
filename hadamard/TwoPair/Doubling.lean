module

public import TwoPair.Orbits

/-!
# Field coordinates for the invariant algebra

Doubling permutes the nonzero signed orbits. One Fourier coordinate per
cycle suffices to test identities, and the coordinates vary independently.
-/

@[expose] public section

noncomputable section
namespace TwoPair.Bin.Spectrum

open scoped Classical
open Cycles

variable {m : ℕ} [NeZero m] (K : Subgroup (ZMod m)ˣ) (ho : Odd m)

theorem odd_card (ho : Odd m) : Odd (Fintype.card (ZMod m)) := by rwa [ZMod.card]

include ho in
theorem cancel_double {x y : ZMod m} (e : x+x=y+y) : x=y := by
  apply sub_eq_zero.mp
  apply no_fixed (odd_card ho)
  apply neg_eq_iff_add_eq_zero.mpr
  rw [show x-y+(x-y) = (x+x)-(y+y) by abel,e,sub_self]

def twicePoint (x : Nonzero m) : Nonzero m :=
  ⟨x.val+x.val, fun h => x.property (cancel_double ho (by rwa [zero_add]))⟩

theorem twice_iff (x y : Nonzero m) :
    site K (twicePoint ho x) = site K (twicePoint ho y) ↔ site K x = site K y := by
  rw [site_iff,site_iff]
  refine exists_congr (fun t => ?_)
  change t.val.val * (x.val+x.val) = y.val+y.val ↔ _
  rw [mul_add]
  exact ⟨cancel_double ho,fun e => by rw [e]⟩

def twiceSite (i : Site K) := site K (twicePoint ho (point K i))

theorem twiceSite_apply (x : Nonzero m) :
    twiceSite K ho (site K x) = site K (twicePoint ho x) :=
  (twice_iff K ho _ _).mpr (point_eq K (site K x))

theorem twice_bijective : Function.Bijective (twiceSite K ho) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,rfl⟩
  intro i j h
  simpa only [point_eq] using (twice_iff K ho (point K i) (point K j)).mp h

def double : Equiv.Perm (Site K) :=
  Equiv.ofBijective _ (twice_bijective K ho)

variable {F : Type} [Field F] [CharP F 2]
  (χ : AddChar (ZMod m) F) (hc : χ.IsPrimitive)

theorem eval_at (f : R K) (x : Nonzero m) :
    ft χ f.val (point K (site K x)).val = ft χ f.val x.val := by
  obtain ⟨t,ht⟩ := (site_iff K).mp (point_eq K (site K x))
  rw [← ht,ft_invariant χ (f.property.2.signed f.property.1 t)]

def chart : Chart (T:=R K) (F:=F) (double K ho) where
  eval f i := ft χ f.val (point K i).val
  inj := by
    intro f g h
    apply Subtype.ext
    apply ft_injective χ ho hc
    funext x
    by_cases hx : x=0
    · rw [hx,ft_zero χ ho f.property.1,ft_zero χ ho g.property.1]
    exact (eval_at K χ f ⟨x,hx⟩).symm.trans
      ((congrFun h (site K ⟨x,hx⟩)).trans (eval_at K χ g ⟨x,hx⟩))
  step f i := by
    change ft χ f.val (point K (site K (twicePoint ho (point K i)))).val = _
    rw [eval_at]
    exact ft_square χ _ _
  size := size_R K

abbrev Index := Idx (double K ho)
def q (i : Index K ho) : ℕ := 2 ^ degree (double K ho) i
def r : ℕ := 2 ^ Fintype.card (Site K)

theorem prod_q : (∏ i, q K ho i) = r K := by
  unfold q r
  rw [Finset.prod_pow_eq_pow_sum,Cycles.partition]

abbrev FieldAt (F : Type) [Field F] [CharP F 2] (i : Index K ho) :=
  component (double K ho) F i

def coordEquiv : R K ≃ ((i : Index K ho) → FieldAt K ho F i) :=
  (chart K ho χ hc).equiv

include hc in
theorem field_size (i : Index K ho) : Fintype.card (FieldAt K ho F i) = q K ho i :=
  (chart K ho χ hc).size_component i

def combination (v d a b : R K) : R K :=
  ⟨lin v.val d.val a.val b.val,
   lin_label v.property.1 d.property.1 a.property.1 b.property.1 (odd_card ho),
   (v.property.2.convolve a.property.2).add (d.property.2.convolve b.property.2)⟩

def unitLabel : R K := ⟨E,label_E,fixed_E K⟩

theorem coord_lin (v d a b : R K) (i : Index K ho) :
    coordEquiv K ho χ hc (combination K ho v d a b) i =
    coordEquiv K ho χ hc v i * coordEquiv K ho χ hc a i +
    coordEquiv K ho χ hc d i * coordEquiv K ho χ hc b i := by
  apply Subtype.ext
  let x := (point K (rep (double K ho) i)).val
  change ft χ (lin v.val d.val a.val b.val) x =
    ft χ v.val x * ft χ a.val x + ft χ d.val x * ft χ b.val x
  rw [lin,ft_add,ft_mul,ft_mul]

theorem coord_unit (i : Index K ho) : coordEquiv K ho χ hc (unitLabel K) i = 1 := by
  apply Subtype.ext
  exact ft_unit χ hc (point K (rep (double K ho) i)).property

theorem lin_iff (v d a b : R K) :
    lin v.val d.val a.val b.val = E ↔
    ∀ i, coordEquiv K ho χ hc v i * coordEquiv K ho χ hc a i +
      coordEquiv K ho χ hc d i * coordEquiv K ho χ hc b i = 1 := by
  change (combination K ho v d a b).val = (unitLabel K).val ↔ _
  rw [← Subtype.ext_iff,← (coordEquiv K ho χ hc).injective.eq_iff,funext_iff]
  simp only [coord_lin,coord_unit]

end TwoPair.Bin.Spectrum
