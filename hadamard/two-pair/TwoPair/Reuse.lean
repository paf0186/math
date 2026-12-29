module

public import TwoPair.Normalize

/-!
# What survives multiplication?

The four output masks have three pairwise ratios. We compute all three,
then rule out a second application with the inherited reflection in
nontrivial odd order. No hypothesis of cyclicity or coprimality is used.
-/

@[expose] public section

namespace TwoPair

theorem IsSign.pow {a : ℤ} (ha : IsSign a) : a ^ 2 = 1 := by rw [pow_two, ha.sq]

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def ratio (h : G) (f : Fin 4 → G → ℤ) (i : Fin 4) (x : G) :=
  mask h (f 0) x * mask h (f i) x

omit [AddCommGroup G] in
theorem four_switch {u : Fin 4 → G → ℤ} (hu : Signs u) (x : G) :
    four u x = 1 ↔ (u 0 x = u 1 x ↔ u 2 x = u 3 x) := by
  unfold four
  rw [IsSign.mul_iff (IsSign.mul (hu _ _) (hu _ _))]
  generalize h₀ : u 0 x = a
  generalize h₁ : u 1 x = b
  generalize h₂ : u 2 x = c
  generalize h₃ : u 3 x = d
  have ha : IsSign a := h₀ ▸ hu 0 x
  have hb : IsSign b := h₁ ▸ hu 1 x
  have hc : IsSign c := h₂ ▸ hu 2 x
  have hd : IsSign d := h₃ ▸ hu 3 x
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

theorem ratio_eq_one {u : Fin 4 → G → ℤ} (hs : Signs u) (h : G) (i : Fin 4) (x : G) :
    ratio h u i x = 1 ↔ mask h (u 0) x = mask h (u i) x :=
  (Signs.mask hs _ _ _).mul_iff

variable [Fintype G] [Fintype H] {h : G} {k : H} {u : Fin 4 → G → ℤ} {v : Fin 4 → H → ℤ}

set_option maxHeartbeats 2400000 in
/-- `ratio` compares each output mask with the first one. -/
theorem compose_ratios (hu : Hyp h u) (hv : Hyp k v) (hc : CommonCut v) (x : G) (y : H) :
    let z := compose h k u v
    let a := ratio h u 2 x
    let b := ratio k v 2 y
    ratio (h,k) z 2 (x,y) = b ∧
    ratio (h,k) z 1 (x,y) = a * (if four u x = 1 then 1 else b) ∧
    ratio (h,k) z 3 (x,y) = a * (if four u x = 1 then b else 1) := by
  have p := (hu.cut_eq 0 1 (by decide) x).symm
  have q := (hu.cut_eq 2 3 (by decide) x).symm
  have r := (hv.cut_eq 0 1 (by decide) y).symm
  have s := (hv.cut_eq 2 3 (by decide) y).symm
  have t := (eq_iff_prod (hv.sign 0 y) (hv.sign 1 y) (hv.sign 2 y) (hv.sign 3 y) (hc y)).symm
  have us (i x) := IsSign.pow (hu.sign i x)
  have vs (i y) := IsSign.pow (hv.sign i y)
  simp [ratio, mask, compose, yang, box, reflected, keep, drop, four_switch hu.sign, p,q,r,s,t]
  by_cases h₁ : u 0 x = u 1 x <;> by_cases h₂ : u 2 x = u 3 x <;>
    by_cases h₃ : v 0 y = v 1 y <;>
    simp [h₁,h₂,h₃] <;>
    ring_nf <;> simp [us,vs]

/-- At the reflection inherited from the two factors, there is no mate for
the first output word, regardless of how the four words are permuted. -/
theorem no_inherited_pair [Nontrivial G] [Nontrivial H]
    (hu : Hyp h u) (hv : Hyp k v) (hc : CommonCut v)
    (ho : Odd (Fintype.card G)) (hp : Odd (Fintype.card H))
    (i : Fin 4) (hi : i ≠ 0) :
    ¬ ∀ p, mask (h,k) (compose h k u v 0) p = mask (h,k) (compose h k u v i) p := by
  intro he
  have hr (x : G) (y : H) : ratio (h,k) (compose h k u v) i (x,y) = 1 :=
    (ratio_eq_one (compose_complementary hu hv hc).sign _ i _).mpr (he _)
  obtain ⟨w, hw⟩ : ∃ w, ratio k v 2 w ≠ 1 := by
    by_contra! noh
    apply hv.obstruction hp (fun x => (ratio_eq_one hv.sign _ _ _).mp (noh x))
    intro x y
    unfold four
    rw [hc, hc, IsSign.sq (IsSign.mul (hv.sign _ _) (hv.sign _ _)),
      IsSign.sq (IsSign.mul (hv.sign _ _) (hv.sign _ _))]
  obtain ⟨z,hz⟩ := centre_exists hp k
  have hz' : ratio k v 2 z = 1 := by
    rw [ratio_eq_one hv.sign]
    simp only [mask, hz, add_sub_cancel_right, IsSign.sq (hv.sign _ _)]
  have hcase : i=1 ∨ i=2 ∨ i=3 := by omega
  rcases hcase with rfl | rfl | rfl
  · have ha (x : G) : ratio h u 2 x = 1 := by
      have e := hr x z
      rw [(compose_ratios hu hv hc x z).2.1, hz', ite_self, mul_one] at e
      exact e
    have hb (x : G) : four u x = 1 := by
      by_contra hne
      have e := hr x w
      rw [(compose_ratios hu hv hc x w).2.1, ha, one_mul, ite_eq_right hne] at e
      exact hw e
    exact hu.obstruction ho (fun x => (ratio_eq_one hu.sign _ _ _).mp (ha x))
      (fun x y => (hb x).trans (hb y).symm)
  · exact hw ((compose_ratios hu hv hc 0 w).1.symm.trans (hr 0 w))
  · have ha (x : G) : ratio h u 2 x = 1 := by
      have e := hr x z
      rw [(compose_ratios hu hv hc x z).2.2, hz', ite_self, mul_one] at e
      exact e
    have hb (x : G) : four u x = -1 := by
      rcases Signs.four hu.sign x with hx | hx
      · have e := hr x w
        rw [(compose_ratios hu hv hc x w).2.2, ha, one_mul, ite_eq_left hx] at e
        exact False.elim (hw e)
      · exact hx
    exact hu.obstruction ho (fun x => (ratio_eq_one hu.sign _ _ _).mp (ha x))
      (fun x y => (hb x).trans (hb y).symm)

end TwoPair
