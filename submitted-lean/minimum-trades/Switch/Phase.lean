module

public import Switch.Normalize

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
variable {l : ℕ} {R C : Groups n l} {t u v : Fin l} {B D : MatC l}
variable {r c : Fin l → Fin n → ℂ} {z : Fin l → ℂ}


def alter (B : MatC l) (z : Fin l → ℂ) : MatC l :=
  Matrix.of fun t u => if t = u then z t else B t u

def Phase (B : MatC l) (z : Fin l → ℂ) : Prop :=
  ∀ t u, t ≠ u → z t + B t u * B u t * conj (z u) = 1 + B t u * B u t

theorem Paint.blocks (a : Paint H Y R C z) (b : Blocks H R C r c B)
    (d : ∀ t, B t t = 1) (unit : ∀ t, U (z t)) : Blocks Y R C r c (alter B z) := by
  refine ⟨b.row,b.col,fun t u => ?_,?_⟩
  · by_cases tu : t = u
    · simpa [alter,tu] using unit u
    · simpa [alter,tu] using b.entry t u
  intro t u i p hi hp
  by_cases tu : t = u
  · subst u
    rw [a.inside hi hp,b.value hi hp,d]
    simp [alter,mul_comm]
  · have no : ¬ At R C i p := by
      rintro ⟨v,hv,hp'⟩
      exact tu ((R.uniq hi hv).trans (C.uniq hp' hp))
    rw [a.outside no,b.value hi hp]
    simp [alter,tu]

theorem had_gram (b : B.IsHadamard) (t u) :
    gram B t u univ = if t = u then (l : ℂ) else 0 := by
  simpa [gram,Matrix.mul_apply,Matrix.one_apply,mul_ite] using
    congrArg (fun A : MatC l => A t u) b.mul_conjTranspose

theorem phase_iff (e : ∀ t u, U (B t u)) (d : ∀ t, B t t = 1)
    (unit : ∀ t, U (z t)) :
    Phase B z ↔ ∀ t u, gram (alter B z) t u univ = gram B t u univ := by
  have diag (t) : gram (alter B z) t t univ = gram B t t univ := by
    apply sum_congr rfl
    intro v _
    by_cases tv : t = v
    · subst v
      simp [alter,d,show z t * conj (z t) = 1 from unit t]
    · simp [alter,tv]
  have off (t u) (tu : t ≠ u) :
      (gram (alter B z) t u univ = gram B t u univ) ↔
      z t + B t u * B u t * conj (z u) = 1 + B t u * B u t := by
    let f := fun v => alter B z t v * conj (alter B z u v) - B t v * conj (B u v)
    have sub : ∑ v, f v = f t + f u := by
      rw [← sum_pair tu]
      symm
      refine sum_subset (subset_univ _) ?_
      intro v _ hv
      simp only [mem_insert,mem_singleton,not_or] at hv
      simp [f,alter,Ne.symm hv.1,Ne.symm hv.2]
    rw [← sub_eq_zero,gram,gram,← sum_sub_distrib,sub]
    rw [← mul_left_inj' (e u t).ne,zero_mul]
    simp only [f,alter,of_apply,ite_true,ite_eq_right tu,ite_eq_right (Ne.symm tu),d,map_one]
    have eq : (z t * conj (B u t) - 1 * conj (B u t) +
        (B t u * conj (z u) - B t u * 1)) * B u t =
        z t + B t u * B u t * conj (z u) - (1 + B t u * B u t) := by
      calc
        _ = (z t - 1) * (conj (B u t) * B u t) +
            B t u * B u t * (conj (z u) - 1) := by ring
        _ = _ := by rw [(e u t).cancel]; ring
    rw [eq,sub_eq_zero]
  exact ⟨fun a t u => by
    by_cases tu : t = u
    · rw [tu,diag]
    · exact (off t u tu).mpr (a t u tu), fun a t u tu => (off t u tu).mp (a t u)⟩

theorem phase_of_min (m : Min H Y w) (b : Blocks H R C r c B)
    (a : Paint H Y R C z) (d : ∀ t, B t t = 1) (unit : ∀ t, U (z t))
    (hl : 0 < l) (weight : l * R.size * C.size = w) : Phase B z := by
  have u := b.compress m.h weight hl
  have v := (a.blocks b d unit).compress m.g weight hl
  exact (phase_iff b.entry d unit).mpr (fun t u' =>
    (had_gram v t u').trans (had_gram u t u').symm)
end

end Switch.Weighing
