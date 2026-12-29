module

public import Switch.Area

@[expose] public section
open Matrix Finset Complex
open scoped ComplexConjugate
namespace Switch.Weighing
variable {n w : ℕ} {H Y : MatC n} {i j k p q : Fin n} {x y z : ℂ}

noncomputable section
open scoped Classical
variable {l : ℕ} {R C : Groups n l} {t u v : Fin l} {B D : MatC l}
variable {r c : Fin l → Fin n → ℂ} {z : Fin l → ℂ}


structure Blocks (H : MatC n) (R C : Groups n l) (r c : Fin l → Fin n → ℂ)
    (B : MatC l) : Prop where
  row : ∀ {t i}, i ∈ R.sets t → U (r t i)
  col : ∀ {u p}, p ∈ C.sets u → U (c u p)
  entry : ∀ t u, U (B t u)
  value : ∀ {t u i p}, i ∈ R.sets t → p ∈ C.sets u → H i p = r t i * c u p * B t u

theorem Blocks.unit (b : Blocks H R C r c B) (hi : i ∈ R.sets t) (hp : p ∈ C.sets u) :
    U (H i p) := by rw [b.value hi hp]; exact ((b.row hi).mul (b.col hp)).mul (b.entry _ _)

theorem Blocks.sum (b : Blocks H R C r c B) (hi : i ∈ R.sets t) (hj : j ∈ R.sets u) :
    gram H i j C.all = C.size * (r t i * conj (r u j)) * gram B t u univ := by
  rw [gram,Groups.all,sum_biUnion C.disj,gram,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [← C.card v,mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro p hp
  rw [b.value hi hp,b.value hj hp,map_mul,map_mul]
  calc
    _ = r t i * conj (r u j) * (B t v * conj (B u v)) * (c v p * conj (c v p)) := by ring
    _ = _ := by rw [show c v p * conj (c v p) = 1 from b.col hp,mul_one]

theorem Blocks.outside (b : Blocks H R C r c B) (h : W H w) (weight : l * R.size * C.size = w)
    (hi : i ∈ R.sets t) (hj : j ∉ R.all) (u : Fin l) : gram H i j (C.sets u) = 0 := by
  refine area_off h (by rw [R.total,C.card,weight]) (Groups.mem hi) hj ?_
  intro k hk
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hk
  refine ⟨r v k * B v u * conj (r t i * B t u),
    ((b.row hv).mul (b.entry _ _)).mul ((b.row hi).mul (b.entry _ _)).bar,fun p hp => ?_⟩
  refine ⟨b.unit hi hp,?_⟩
  rw [b.value hv hp,b.value hi hp]
  calc
    _ = r v k * c u p * B v u * (conj (r t i * B t u) * (r t i * B t u)) := by
      rw [((b.row hi).mul (b.entry t u)).cancel,mul_one]
    _ = _ := by ring

theorem Blocks.compress (b : Blocks H R C r c B) (h : W H w)
    (weight : l * R.size * C.size = w) (hl : 0 < l) : B.IsHadamard := by
  have ort (t u : Fin l) (tu : t ≠ u) : gram B t u univ = 0 := by
    obtain ⟨i,hi⟩ := R.nonempty t
    obtain ⟨j,hj⟩ := R.nonempty u
    have eq : gram H i j C.all = 0 := by
      have area : (R.sets t).card * C.all.card = w := by
        rw [R.card,C.total,← weight]; ring
      refine area_off h area hi (fun e => tu (R.uniq e hj)) ?_
      intro k hk
      refine ⟨r t k * conj (r t i),(b.row hk).mul (b.row hi).bar,fun p hp => ?_⟩
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp hp
      refine ⟨b.unit hi hv,?_⟩
      rw [b.value hi hv,b.value hk hv]
      calc
        _ = r t k * c v p * B t v * (conj (r t i) * r t i) := by
          rw [(b.row hi).cancel,mul_one]
        _ = _ := by ring
    rw [b.sum hi hj] at eq
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero
      (by exact_mod_cast C.pos.ne') ((b.row hi).mul (b.row hj).bar).ne)
  apply Matrix.IsHadamard.of_mul_conjTranspose
  · intro t u
    exact ⟨(b.entry t u).cancel,b.entry t u⟩
  · ext t u
    by_cases tu : t = u
    · subst u
      simp [Matrix.mul_apply,show ∀ v, B t v * conj (B t v) = 1 from fun v => b.entry t v]
    · simpa [Matrix.mul_apply,Matrix.one_apply,gram,tu] using ort t u tu
  · exact IsRegular.of_ne_zero (by simpa using hl.ne')
end

end Switch.Weighing
