import WholeLines.Uniform

/-! Avoidance for a family of quadruples with at most one completion per triple. -/
open Finset
noncomputable section
namespace WholeLines.Draw
open Classical

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

structure Packing (F : Finset (Finset I)) : Prop where
  size : ∀ T ∈ F, T.card = 4
  partner : ∀ A ∈ F, ∀ B ∈ F, ∀ T : Finset I, T.card = 3 → T ⊆ A → T ⊆ B → A = B

def hit (F : Finset (Finset I)) (A : Finset K) (x : K → I) := A.image x ∈ F

def free (F : Finset (Finset I)) (R : Finset I) := ∀ Q ∈ F, ¬ Q ⊆ R

variable {F : Finset (Finset I)}

theorem hit_congr (A : Finset K) {x y : K → I} (h : ∀ k ∈ A, x k = y k) :
    hit F A x ↔ hit F A y := by unfold hit; rw [image_congr h]

theorem unique_label (hf : Packing F) {A : Finset K} (ha : A.card = 4)
    {k : K} (hk : k ∈ A) (x : K → I) (a b : I)
    (hx : hit F A (Function.update x k a)) (hy : hit F A (Function.update x k b)) :
    a = b := by
  let T := (A.erase k).image x
  have he (c : I) : A.image (Function.update x k c) = insert c T := by
    conv_lhs => rw [← insert_erase hk, image_insert, Function.update_self]
    congr 1
    exact image_congr fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
  unfold hit at hx hy
  rw [he] at hx hy
  have ht := (card_image_le (s := A.erase k) (f := x)).trans_eq (card_erase_of_mem hk)
  have hh := hf.size _ hx
  rw [card_insert_eq_ite] at hh
  change T.card ≤ _ at ht
  have hc : T.card = 3 := by split at hh <;> omega
  have han : a ∉ T := by intro h; rw [ite_eq_left h] at hh; omega
  have eq := hf.partner _ hx _ hy T hc (subset_insert _ _) (subset_insert _ _)
  exact (mem_insert.mp (eq ▸ mem_insert_self a T : a ∈ insert b T)).resolve_right han

theorem hit_indep [Nonempty I] (A : Finset K) (S : Finset (Finset K)) :
    prob (fun x => hit F A x ∧ avoid (hit F) (S.filter (Disjoint A)) x) =
      prob (hit F A) * prob (avoid (hit F) (S.filter (Disjoint A))) := by
  apply independent A
  · exact fun _ _ h => hit_congr A h
  · intro x y h
    have eq (B : Finset K) (hb : B ∈ (S.filter (Disjoint A))) :
        hit F B x ↔ hit F B y :=
      hit_congr B fun k hk => h k (fun ha => disjoint_left.mp (mem_filter.mp hb).2 ha hk)
    unfold avoid
    exact forall_congr' fun B => forall_congr' fun hb => not_congr (eq B hb)

theorem hit_le [Nonempty I] (hf : Packing F) {A : Finset K} (ha : A.card = 4) :
    prob (hit F A) ≤ (Fintype.card I : ℝ)⁻¹ := by
  obtain ⟨k,hk⟩ := card_pos.mp (ha ▸ (by decide : 0 < 4) : 0 < A.card)
  simpa [prob_true] using fresh k (fun _ => True) (hit F A) (by simp) (unique_label hf ha hk)

theorem two_hits [Nonempty I] (hf : Packing F) {A B : Finset K}
    (ha : A.card = 4) (hb : B.card = 4) (hne : A ≠ B) :
    prob (fun x => hit F A x ∧ hit F B x) ≤ ((Fintype.card I : ℝ)⁻¹)^2 := by
  obtain ⟨k,hk,hka⟩ := not_subset.mp
    (show ¬B ⊆ A from fun h => hne (eq_of_subset_of_card_le h (by omega)).symm)
  rw [sq]
  apply (fresh k (hit F A) (hit F B) ?_ (unique_label hf hb hk)).trans
  · exact mul_le_mul_of_nonneg_right (hit_le hf ha) (by positivity)
  · intro x a
    apply hit_congr
    exact fun i hi => Function.update_of_ne (show i ≠ k from by rintro rfl; contradiction) _ _

theorem neighbors {A : Finset K} (ha : A.card = 4) :
    (((univ : Finset K).powersetCard 4).filter (fun B => ¬Disjoint A B)).card ≤
      4 * (Fintype.card K)^3 := by
  let S := (univ : Finset K).powersetCard 4
  let L (k : K) := S.filter ({k} ⊆ ·)
  have sub : S.filter (fun B => ¬Disjoint A B) ⊆ A.biUnion L := by
    intro B h
    obtain ⟨hB,hn⟩ := mem_filter.mp h
    obtain ⟨k,hk,hk'⟩ := not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hB,singleton_subset_iff.mpr hk'⟩⟩
  refine (card_le_card sub).trans ?_
  have h (k : K) (_ : k ∈ A) : (L k).card ≤ (Fintype.card K)^3 := by
    unfold L S
    rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simp), card_singleton, card_univ]
    exact (Nat.choose_le_pow _ 3).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  simpa [ha] using card_biUnion_le_card_mul A L _ h

theorem avoid_iff {r : ℕ} {x : Fin r → I} (hf : Packing F) (hx : Function.Injective x) :
    avoid (hit F) (univ.powersetCard 4) x ↔ free F (univ.image x) := by
  constructor
  · intro h Q hQ hs
    let A := univ.filter (fun i => x i ∈ Q)
    have he : A.image x = Q := by
      ext i
      constructor
      · intro hi
        obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
        exact (mem_filter.mp hk).2
      · intro hi
        obtain ⟨k,hk,rfl⟩ := mem_image.mp (hs hi)
        exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,hi⟩,rfl⟩
    have hc := card_image_of_injective A hx
    rw [he,hf.size Q hQ] at hc
    exact h A (mem_powersetCard.mpr ⟨subset_univ _,hc.symm⟩) (by unfold hit; rw [he]; exact hQ)
  · intro h A _ he
    exact h _ he (image_mono x (subset_univ A))

def approxMean (n r q : ℕ) : ℝ :=
  (r.choose 4 : ℝ) * (q * (Nat.factorial 4 : ℝ) / (n:ℝ)^4)

def drawError (n r : ℕ) : ℝ :=
  (r:ℝ)^2 * (n:ℝ)⁻¹ + (r.choose 4 : ℝ) * ((4:ℝ)*r^3 + 1) * ((n:ℝ)⁻¹)^2

set_option maxHeartbeats 480000 in
theorem uniform_avoidance [Nonempty I] (hf : Packing F) (r : ℕ) (hr : r ≤ Fintype.card I) :
    |uniform r (free F) - Real.exp (-approxMean (Fintype.card I) r F.card)| ≤
      drawError (Fintype.card I) r := by
  let S := (univ : Finset (Fin r)).powersetCard 4
  let p := (F.card:ℝ) * (Nat.factorial 4 : ℝ) / (Fintype.card I : ℝ)^4
  have he (A : Finset (Fin r)) (h : A ∈ S) : prob (hit F A) = p := by
    have ha := (mem_powersetCard.mp h).2
    unfold hit
    rw [image_restrict A F (fun T ht => (hf.size T ht).trans ha.symm),ha]
  have h1 := conditioning r hr (free F) (avoid (hit F) S) (fun _ hx => avoid_iff hf hx)
  by_cases hs : S.Nonempty
  · obtain ⟨A,hA⟩ := hs
    have hpq := hit_le hf (mem_powersetCard.mp hA).2
    rw [he A hA] at hpq
    have h2 := avoidance_bound (hit F) S Disjoint (show 0 ≤ p by unfold p; positivity)
      hpq he (fun i _ T _ => hit_indep (F := F) i T)
      (fun _ hi _ hj hne _ => two_hits hf (mem_powersetCard.mp hi).2
        (mem_powersetCard.mp hj).2 hne) (4 * (Fintype.card (Fin r))^3)
      (fun i h => by simpa [S] using neighbors (A := i) (mem_powersetCard.mp h).2)
    have h3 := (abs_sub_le (uniform r (free F)) (prob (avoid (hit F) S)) _).trans
      (add_le_add h1 h2)
    simpa [S, p, approxMean, drawError] using h3
  · have hs' := not_nonempty_iff_eq_empty.mp hs
    have hc : r.choose 4 = 0 := by simpa [S] using congrArg Finset.card hs'
    have hea : avoid (hit F) S = (fun _ => True) := by funext x; simp [hs', avoid]
    simpa [hea,prob_true,approxMean,drawError,hc] using h1

end WholeLines.Draw
