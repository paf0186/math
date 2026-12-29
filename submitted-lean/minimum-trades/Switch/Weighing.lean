module

public import Switch.Replace

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
variable {l : ℕ} {R C : Groups n l} {t u v : Fin l} {B D : MatC l}
variable {r c : Fin l → Fin n → ℂ} {z : Fin l → ℂ}


def Compressed (H Y : MatC n) (w : ℕ) : Prop :=
  ∃ l, 0 < l ∧ ∃ (R C : Groups n l) (r c : Fin l → Fin n → ℂ) (B : MatC l) (z : Fin l → ℂ),
    l * R.size * C.size = w ∧ Blocks H R C r c B ∧ B.IsHadamard ∧
    (∀ t, B t t = 1) ∧ (∀ t, U (z t) ∧ z t ≠ 1) ∧ Phase B z ∧ Paint H Y R C z

theorem weight_iff (h : W H w) : W Y w ∧ distance H Y = w ↔ Compressed H Y w := by
  constructor
  · rintro ⟨g,e⟩
    have m : Min H Y w := ⟨h,g,e⟩
    obtain ⟨l,hl,R,C,b⟩ := m.layout
    obtain ⟨r,c,B,v,d⟩ := normalize m b
    obtain ⟨z,unit,a⟩ := paint m b
    have weight := b.weight m hl
    exact ⟨l,hl,R,C,r,c,B,z,weight,v,v.compress h weight hl,d,unit,
      phase_of_min m v a d (fun t => (unit t).1) hl weight,a⟩
  · rintro ⟨l,_,R,C,r,c,B,z,weight,b,_,d,unit,phase,a⟩
    exact ⟨a.weighing b h weight d (fun t => (unit t).1) phase,
      (a.distance b (fun t => (unit t).2)).trans weight⟩

theorem support (h : W H w) (i) : (univ.filter fun p => H i p ≠ 0).card = w := by
  have eq (p) : H i p * conj (H i p) = if H i p ≠ 0 then 1 else 0 := by
    rcases h.entry i p with e|e
    · simp [e]
    · rw [ite_eq_left e.ne]; exact e
  have sum := h.orth i i
  rw [gram,ite_eq_left rfl] at sum
  simp_rw [eq] at sum
  rw [sum_boole] at sum
  exact_mod_cast sum

theorem attained (h : W H w) (i : Fin n) :
    ∃ Y : MatC n, W Y w ∧ H ≠ Y ∧ distance H Y = w := by
  let s := fun k : Fin n => if k = i then (-1 : ℂ) else 1
  have unit (k) : U (s k) := by unfold s; split <;> simp [U]
  let Y : MatC n := Matrix.of fun k p => s k * H k p
  have g : W Y w := by
    refine ⟨h.pos,fun k p => ?_,fun k j => ?_⟩
    · rcases h.entry k p with e|e
      · left; simp [Y,e]
      · exact .inr ((unit k).mul e)
    · have eq : gram Y k j univ = s k * conj (s j) * gram H k j univ := by
        rw [gram,gram,mul_sum]
        exact sum_congr rfl fun p _ => by simp only [Y,of_apply,map_mul]; ring
      rw [eq,h.orth]
      by_cases kj : k = j
      · rw [kj,show s j * conj (s j) = 1 from unit j,one_mul]
      · simp [kj]
  have count : distance H Y = w := by
    unfold distance
    rw [sum_eq_single i]
    · rw [← support h i]
      congr 1
      ext p
      rw [change,mem_filter,and_iff_right (mem_univ _)]
      simp only [Y,of_apply,s,ite_true,neg_one_mul,ne_eq]
      apply not_congr
      constructor
      · intro e
        have a : (2 : ℂ) * H i p = 0 := by rw [two_mul,← sub_neg_eq_add,e.symm,sub_self]
        exact (mul_eq_zero.mp a).resolve_left (by norm_num)
      · intro e; rw [e,neg_zero]
    · intro k _ ki
      simp [changes,Y,s,ki]
    · simp
  refine ⟨Y,g,?_,count⟩
  intro eq
  rw [← eq] at count
  simp [distance,changes] at count
  exact h.pos.ne count
end

end Switch.Weighing
