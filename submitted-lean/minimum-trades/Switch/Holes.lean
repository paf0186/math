module

public import Switch.Circle
public import Switch.Mask

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
variable {l : ℕ} {R C : Groups n l} {t u v : Fin l} {B D : MatC l}
variable {r c : Fin l → Fin n → ℂ} {z : Fin l → ℂ}


variable {Z : MatC n} {S : Mask n}

def Fills (H : MatC n) (w : ℕ) (S : Mask n) (Y : MatC n) :=
  W Y w ∧ ∀ i, changes H Y i ⊆ S i

theorem threshold (h : W H w) (g : Fills H w S Y) (ne : H ≠ Y) (size : holes S ≤ w) :
    holes S = w ∧ Min H Y w ∧ ∃ l, 0 < l ∧ ∃ R C : Groups n l, Layout H Y R C ∧
      (∀ i p, p ∈ S i ↔ At R C i p) ∧ ∀ Z, Fills H w S Z ↔ Completes H w R C Z := by
  have le : distance H Y ≤ holes S := holes_mono g.2
  have ge := lower h g.1 ne
  have m : Min H Y w := ⟨h,g.1,le_antisymm (le.trans size) ge⟩
  have full := holes_eq g.2 (le_antisymm le (size.trans ge))
  obtain ⟨l,hl,R,C,b⟩ := m.layout
  have eq (i p) : p ∈ S i ↔ At R C i p := by rw [← full,change,b.at_iff]
  refine ⟨le_antisymm size (ge.trans le),m,l,hl,R,C,b,eq,fun Z => ?_⟩
  constructor
  · exact fun a => ⟨a.1,fun i p hp => Eq.symm (by
      by_contra bad
      exact hp ((eq i p).mp (a.2 i (change.mpr bad))))⟩
  · exact fun a => ⟨a.1,fun i p hp => (eq i p).mpr (by
      by_contra bad
      exact change.mp hp (a.2 i p bad).symm)⟩

theorem real_alternative (m : Min H Y w) (b : Layout H Y R C) (big : 3 ≤ l)
    (real : ∀ i p, conj (H i p) = H i p) (i p) : conj (Y i p) = Y i p := by
  let Z : MatC n := Matrix.of fun j q => conj (Y j q)
  have v : Completes H w R C Z := by
    refine ⟨⟨m.h.pos,fun j q => ?_,fun j k => ?_⟩,fun j q bad => ?_⟩
    · rcases m.g.entry j q with e|e
      · left; simp [Z,e]
      · exact .inr e.bar
    · have e : gram Z j k univ = conj (gram Y j k univ) := by
        simp [Z,gram,map_sum]
      rw [e,m.g.orth]
      by_cases jk : j = k <;> simp [jk]
    · have eq := not_ne_iff.mp (mt b.at_iff.mpr bad)
      simp [Z,← eq,real]
  rcases ((exactly_two m b big).2 Z).mp v with eq|eq
  · apply ((exactly_two m b big).1 ?_).elim
    ext j q
    have e : conj (Y j q) = H j q := congrArg (fun A : MatC n => A j q) eq
    simpa [real,eq_comm] using congrArg (starRingEnd ℂ) e
  · exact congrArg (fun A : MatC n => A i p) eq

theorem common_phase (B : MatC l) :
    (∀ x : ℂ, U x → Phase B (fun _ => x)) ↔ l ≤ 1 := by
  constructor
  · intro all
    by_contra! big
    let i : Fin l := ⟨0,by omega⟩
    let j : Fin l := ⟨1,by omega⟩
    have ne : i ≠ j := by simp [i,j]
    have a := all (-1) (by simp [U]) i j ne
    have e : B i j * B j i = -1 := by
      simp only [map_neg,map_one,mul_neg,mul_one] at a
      have z : (2:ℂ) * (1 + B i j * B j i) = 0 := by
        calc
          _ = 1 + B i j * B j i - (-1 + -(B i j * B j i)) := by ring
          _ = 0 := by rw [a,sub_self]
      exact eq_neg_of_add_eq_zero_left (by
        rw [add_comm]; exact (mul_eq_zero.mp z).resolve_left (by norm_num))
    have hh := (all I (by simp [U]) : Phase B (fun _ => I)).minus ne e
    have bad := congrArg Complex.im hh
    norm_num at bad
  · intro small _ _ i j ne
    apply (ne (Fin.ext ?_)).elim
    omega
end

end Switch.Weighing
