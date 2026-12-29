module

public import Switch.Alternatives

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
variable {l : ℕ} {R C : Groups n l} {t u v : Fin l} {B D : MatC l}
variable {r c : Fin l → Fin n → ℂ} {z : Fin l → ℂ}


def circle (t : Fin l) (x : ℂ) := fun u => if u = t then x else conj x

theorem two_product (e : ∀ t u, U (B t u)) (d : ∀ t, B t t = 1) (h : B.IsHadamard)
    (small : l ≤ 2) (tu : t ≠ u) : B t u * B u t = -1 := by
  have all : ({t,u} : Finset _) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by simp [tu]; omega)
  have eq := had_gram h t u
  rw [ite_eq_right tu,gram,← all,sum_pair tu,d,d,map_one,one_mul,mul_one] at eq
  have hh := congrArg (fun a => a * B u t) eq
  simp only [add_mul,(e u t).cancel,zero_mul] at hh
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hh)

theorem phase_small (e : ∀ t u, U (B t u)) (d : ∀ t, B t t = 1) (h : B.IsHadamard)
    (small : l ≤ 2) (t : Fin l) : Phase B z ↔ z = circle t (z t) := by
  constructor
  · intro ph
    funext u
    by_cases ut : u = t
    · simp [circle,ut]
    · simpa [circle,ut] using ph.minus ut (two_product e d h small ut)
  · intro eq i j ij
    have either : i = t ∨ j = t := by
      have all : ({i,j} : Finset _) = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by simp [ij]; omega)
      simpa only [mem_insert,mem_singleton,eq_comm] using
        (show t ∈ ({i,j} : Finset _) by rw [all]; simp)
    rw [two_product e d h small ij,congrFun eq i,congrFun eq j]
    rcases either with rfl|rfl
    · simp [circle,Ne.symm ij]
    · simp [circle,ij]

theorem circle_completions (m : Min H Y w) (b : Layout H Y R C)
    (small : l ≤ 2) (t : Fin l) :
    ∃ f : {x : ℂ // U x} → MatC n, Function.Injective f ∧
      (∀ x, Paint H (f x) R C (circle t x.val)) ∧
      ∀ Z, Completes H w R C Z ↔ ∃ x, f x = Z := by
  obtain ⟨r,c,B,u,d⟩ := normalize m b
  have hl := Nat.zero_lt_of_lt t.isLt
  have h := u.compress m.h (b.weight m hl) hl
  choose f hf using fun x : {x : ℂ // U x} => paint_exists H R C (circle t x.val)
  refine ⟨f,?_,hf,fun Z => ?_⟩
  · intro x y eq
    obtain ⟨i,hi⟩ := R.nonempty t
    obtain ⟨p,hp⟩ := C.nonempty t
    have e := (hf x).inside hi hp
    rw [eq,(hf y).inside hi hp] at e
    exact Subtype.ext (by simpa [circle] using mul_right_cancel₀ (u.unit hi hp).ne e.symm)
  rw [phase_description m b hl u d]
  constructor
  · rintro ⟨z,unit,ph,painted⟩
    have eq := (phase_small u.entry d h small t).mp ph
    rw [eq] at painted
    exact ⟨⟨z t,unit t⟩,(hf _).unique painted⟩
  · rintro ⟨x,rfl⟩
    refine ⟨circle t x.val,?_,(phase_small u.entry d h small t).mpr ?_,hf x⟩
    · intro j
      unfold circle
      split
      · exact x.property
      · exact x.property.bar
    · simp [circle]
end

end Switch.Weighing
