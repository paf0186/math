/- Source: claude-review-base, Young/FM/Model2.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.Model1
import WithBV.FM.PwDef

/-! The pattern sums with a general weight `w` in place of `λ`, rewritten as
sums over the region `Bx`. With `w = λ` they are the pattern sums `P` of the
fourth moment; with `w = C_R` they are the model sums. -/

open Finset

namespace Young.FM
open Young.Review Count1

def Lof (l : ℤ) : ℕ := (8*l+2).toNat
def vof (w : ℤ) : ℕ := (4*w+1).toNat

def qof (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) : Fin 4 → ℕ × ℕ :=
  fun i => (vof (y.2.2 i), vof (y.2.2 i + y.2.1))

lemma sum_Ls8 {Y : ℝ} (hY : 0 ≤ Y) (f : ℕ → ℝ) : ∑ L ∈ Ls8 Y, f L = ∑ l ∈ Il Y, f (Lof l) := by
  rw [Il, sum_image]
  · refine sum_congr rfl fun L hL => ?_
    have := ((mem_Ls8 hY L).mp hL).2.2
    congr 1; unfold Lof; omega
  · intro a ha b hb h
    have h1 := ((mem_Ls8 hY a).mp ha).2.2
    have h2 := ((mem_Ls8 hY b).mp hb).2.2
    simp only at h
    omega

lemma sum_Hs {Y : ℝ} (hY : 0 ≤ Y) (G : ℤ → ℝ) (hG : ∀ h, ¬ (4:ℤ) ∣ h → G h = 0) :
    ∑ h ∈ Hs Y, G h = ∑ k ∈ Ks Y, G (4 * k) := by
  rw [← sum_image (s := Ks Y) (g := fun k => 4 * k) (f := G) (fun a _ b _ h => by
    simp only at h; omega)]
  refine (sum_subset ?_ ?_).symm
  · intro h hh
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hh
    exact (mem_Ks_iff hY k).mp hk
  · intro h hh hn
    apply hG
    rintro ⟨k, rfl⟩
    exact hn (mem_image.mpr ⟨k, (mem_Ks_iff hY k).mpr hh, rfl⟩)

lemma mem_Iv' {Y : ℝ} (w : ℤ) : w ∈ Iv Y ↔ vof w ∈ Vs4 Y ∧ 0 ≤ 4*w+1 := by
  simp only [Iv, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have : v % 4 = 1 := by
      simp only [Vs4, mem_filter] at hv; exact hv.2
    refine ⟨?_, by omega⟩
    convert hv using 1
    unfold vof; omega
  · rintro ⟨hv, h0⟩
    refine ⟨vof w, hv, ?_⟩
    unfold vof; omega

lemma Vs4_mod {Y : ℝ} {v : ℕ} (hv : v ∈ Vs4 Y) : v % 4 = 1 := by
  simp only [Vs4, mem_filter] at hv; exact hv.2

lemma ind_eq (h : ℤ) (q : Fin 4 → ℕ × ℕ) :
    ind h q = if ∀ i, ((q i).2 : ℤ) - (q i).1 = h then 1 else 0 := by
  unfold ind
  rw [prod_ite_zero]
  simp

lemma sum_q {Y : ℝ} (k : ℤ) (H : (Fin 4 → ℕ × ℕ) → ℝ) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y), ind (4 * k) q * H q =
      ∑ w ∈ (Fintype.piFinset fun _ : Fin 4 => Iv Y).filter (fun w => ∀ i, w i + k ∈ Iv Y),
        H (fun i => (vof (w i), vof (w i + k))) := by
  simp only [ind_eq, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine sum_nbij' (fun q i => (((q i).1 : ℤ) - 1) / 4) (fun w i => (vof (w i), vof (w i + k)))
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, Fintype.mem_piFinset, mem_product] at hq
    simp only [mem_filter, Fintype.mem_piFinset]
    have m1 := fun i => Vs4_mod (hq.1 i).1
    have m2 := fun i => Vs4_mod (hq.1 i).2
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [mem_Iv']
      have := m1 i
      refine ⟨?_, by omega⟩
      convert (hq.1 i).1 using 1
      unfold vof; omega
    · rw [mem_Iv']
      have := hq.2 i
      have := m1 i; have := m2 i
      refine ⟨?_, by omega⟩
      convert (hq.1 i).2 using 1
      unfold vof; omega
  · intro w hw
    simp only [mem_filter, Fintype.mem_piFinset] at hw
    simp only [mem_filter, Fintype.mem_piFinset, mem_product]
    refine ⟨fun i => ⟨((mem_Iv' _).mp (hw.1 i)).1, ((mem_Iv' _).mp (hw.2 i)).1⟩, fun i => ?_⟩
    have a1 := ((mem_Iv' _).mp (hw.1 i)).2
    have a2 := ((mem_Iv' _).mp (hw.2 i)).2
    simp only [vof]
    omega
  · intro q hq
    simp only [mem_filter, Fintype.mem_piFinset, mem_product] at hq
    funext i
    have := Vs4_mod (hq.1 i).1
    have := Vs4_mod (hq.1 i).2
    have := hq.2 i
    simp only [vof]
    ext <;> simp only <;> omega
  · intro w hw
    simp only [mem_filter, Fintype.mem_piFinset] at hw
    funext i
    have := ((mem_Iv' _).mp (hw.1 i)).2
    simp only [vof]
    omega
  · intro q hq
    simp only [mem_filter, Fintype.mem_piFinset, mem_product] at hq
    congr 1
    funext i
    have := Vs4_mod (hq.1 i).1
    have := Vs4_mod (hq.1 i).2
    have := hq.2 i
    simp only [vof]
    ext <;> simp only <;> omega

/-- The sums over `L, L', h, q` with the matching condition `ind` are sums over
the region `Bx`. -/
theorem reindex {Y : ℝ} (hY : 0 ≤ Y) (F : ℕ → ℕ → ℤ → (Fin 4 → ℕ × ℕ) → ℝ) :
    ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y,
        ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y), ind h q * F L L' h q =
      ∑ y ∈ Bx Y, F (Lof y.1.1) (Lof y.1.2) (4 * y.2.1) (qof y) := by
  rw [sum_Ls8 hY]
  simp_rw [sum_Ls8 hY]
  have hG : ∀ L L' : ℕ, ∀ h, ¬ (4:ℤ) ∣ h →
      ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y), ind h q * F L L' h q = 0 := by
    intro L L' h hn
    refine sum_eq_zero fun q hq => ?_
    rw [ind_eq, if_neg, zero_mul]
    intro hall
    simp only [Fintype.mem_piFinset, mem_product] at hq
    have := Vs4_mod (hq 0).1
    have := Vs4_mod (hq 0).2
    have := hall 0
    exact hn ⟨((((q 0).2 : ℤ) - (q 0).1) / 4), by omega⟩
  simp_rw [sum_Hs hY _ (hG _ _), sum_q]
  rw [Bx, sum_filter, sum_product, sum_product]
  refine sum_congr rfl fun l _ => ?_
  refine sum_congr rfl fun l' _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_filter]
  rfl

end Young.FM
