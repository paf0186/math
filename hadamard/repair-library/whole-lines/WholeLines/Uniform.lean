import WholeLines.Avoid
import WholeLines.Sampling

/-! Compare independent draws with a uniform subset by conditioning on no collisions. -/
open Finset
noncomputable section
namespace WholeLines.Draw
open Classical

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem image_count (K : Type*) [Fintype K] [DecidableEq K]
    (T : Finset I) (hT : T.card = Fintype.card K) :
    (univ.filter (fun x : K → I => univ.image x = T)).card = (Fintype.card K).factorial := by
  have hc : Fintype.card K = Fintype.card T := by simp [hT]
  rw [← Fintype.card_equiv (Fintype.equivOfCardEq hc), ← card_univ]
  symm
  refine card_bij (fun (e : K ≃ T) _ k => (e k).val) ?_ ?_ ?_
  · intro e _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨k, _, rfl⟩ := mem_image.mp hi
      exact (e k).property
    · intro hi
      obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
      exact mem_image.mpr ⟨k,mem_univ _, congrArg Subtype.val hk⟩
  · intro e _ d _ he
    exact Equiv.ext fun k => Subtype.ext (congrFun he k)
  · intro x hx
    have he := (mem_filter.mp hx).2
    let f : K → T := fun k => ⟨x k, he ▸ mem_image_of_mem x (mem_univ k)⟩
    have hf : Function.Surjective f := by
      intro i
      obtain ⟨k, _, hk⟩ := mem_image.mp (he.symm ▸ i.property : i.val ∈ univ.image x)
      exact ⟨k, Subtype.ext hk⟩
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hf,hc⟩),
      mem_univ _,rfl⟩

theorem image_prob (K : Type*) [Fintype K] [DecidableEq K]
    (F : Finset (Finset I)) (hF : ∀ T ∈ F, T.card = Fintype.card K) :
    prob (fun x : K → I => univ.image x ∈ F) =
      (F.card : ℝ) * (Fintype.card K).factorial / (Fintype.card I : ℝ) ^ Fintype.card K := by
  rw [prob_card]
  have he : (@Finset.filter (K → I) (fun x => univ.image x ∈ F)
      (fun _ => Classical.propDecidable _) univ) =
      (univ.filter fun x : K → I => univ.image x ∈ F) := by ext; simp
  rw [he, ← sum_card_fiberwise_eq_card_filter univ F (fun x : K → I => univ.image x)]
  rw [sum_congr rfl (fun T hT => image_count K T (hF T hT))]
  simp [Fintype.card_fun]

theorem image_restrict [Nonempty I] (S : Finset K) (F : Finset (Finset I))
    (hF : ∀ T ∈ F, T.card = S.card) :
    prob (fun x : K → I => S.image x ∈ F) =
      (F.card : ℝ) * S.card.factorial / (Fintype.card I : ℝ) ^ S.card := by
  let e := Equiv.piEquivPiSubtypeProd (fun k => k ∈ S) (fun _ => I)
  let B := {k // k ∉ S} → I
  let f (x : S → I) := ind (univ.image x ∈ F)
  have he (x : K → I) : S.image x = univ.image (e x).1 := by
    ext i
    simp [e, Equiv.piEquivPiSubtypeProd]
  have hp : prob (fun x : K → I => S.image x ∈ F) =
      prob (fun x : S → I => univ.image x ∈ F) := by
    unfold prob
    simp_rw [he]
    change (∑ x, f (e x).1) / (Fintype.card (K → I) : ℝ) =
      (∑ y, f y) / (Fintype.card (S → I) : ℝ)
    rw [Equiv.sum_comp e (fun y => f y.1), Fintype.card_congr e, Fintype.card_prod,
      Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Nat.cast_mul]
    have hn : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change ((Fintype.card B : ℝ) * ∑ y, f y) / (_ * Fintype.card B) = _
    rw [mul_comm _ (Fintype.card B : ℝ), mul_div_mul_left _ _ hn]
  rw [hp,image_prob _ F (by simpa using hF),Fintype.card_coe]

theorem prob_true (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    prob (fun _ : Ω => True) = 1 := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [prob, ind, hn]

theorem collision (K I : Type*) [Fintype K] [DecidableEq K] [Fintype I]
    [DecidableEq I] [Nonempty I] :
    prob (fun x : K → I => ¬Function.Injective x) ≤
      (Fintype.card K : ℝ)^2 * (Fintype.card I : ℝ)⁻¹ := by
  let E (p : K × K) (x : K → I) := p.1 ≠ p.2 ∧ x p.1 = x p.2
  have he (p : K × K) : prob (E p) ≤ (Fintype.card I : ℝ)⁻¹ := by
    have h := fresh p.1 (fun _ => True) (E p) (by simp) (by
      intro x a b ha hb
      have hn := Ne.symm ha.1
      simp [E, Function.update_of_ne hn] at ha hb
      exact ha.2.trans hb.2.symm)
    simpa [prob_true] using h
  apply (union_le _ univ E ?_).trans
  · simpa [sq] using sum_le_card_nsmul univ (fun p => prob (E p))
      (Fintype.card I : ℝ)⁻¹ (fun p _ => he p)
  · intro x hx
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨a,b,heq,hne⟩ := hx
    exact ⟨(a,b),mem_univ _,hne,heq⟩

def uniform (r : ℕ) (P : Finset I → Prop) : ℝ :=
  (((univ.powersetCard r).filter P).card : ℝ) / (Fintype.card I).choose r

theorem uniform_eq_mean (r : ℕ) (P : Finset I → Prop) :
    uniform r P = (subsetMean r (fun R => if P R then 1 else 0) : ℝ) := by
  simp [uniform, subsetMean, sum_boole]

theorem uniform_bounds (r : ℕ) (P : Finset I → Prop) :
    0 ≤ uniform r P ∧ uniform r P ≤ 1 := by
  unfold uniform
  refine ⟨by positivity, ?_⟩
  have h : ((univ.powersetCard r).filter P).card ≤ (Fintype.card I).choose r := by
    simpa using card_filter_le (univ.powersetCard r) P
  by_cases h0 : (Fintype.card I).choose r = 0
  · simp [h0]
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast h

theorem conditioning [Nonempty I] (r : ℕ) (hr : r ≤ Fintype.card I)
    (P : Finset I → Prop) (A : (Fin r → I) → Prop)
    (ha : ∀ x, Function.Injective x → (A x ↔ P (univ.image x))) :
    |uniform r P - prob A| ≤ (r:ℝ)^2 * (Fintype.card I : ℝ)⁻¹ := by
  let G (x : Fin r → I) := Function.Injective x
  let S := (univ : Finset I).powersetCard r
  have hG (x : Fin r → I) : univ.image x ∈ S ↔ G x := by
    simp only [S, mem_powersetCard, subset_univ, true_and, G]
    simpa [Set.InjOn, Function.Injective] using
      (card_image_iff (s := univ) (f := x))
  have h1 : prob (fun x => A x ∧ G x) = uniform r P * prob G := by
    have he : (fun x => A x ∧ G x) = (fun x => univ.image x ∈ S.filter P) := by
      funext x
      simp only [mem_filter,hG]
      by_cases hg : G x <;> simp [hg, show G x → (A x ↔ P (univ.image x)) from ha x]
    have hg : G = fun x => univ.image x ∈ S := funext fun x => propext (hG x).symm
    rw [he,hg,image_prob _ (S.filter P) (fun T h => by
      simpa using (mem_powersetCard.mp (mem_filter.mp h).1).2),
      image_prob _ S (fun T h => by simpa using (mem_powersetCard.mp h).2)]
    have hs : S.card = (Fintype.card I).choose r := by simp [S]
    unfold uniform
    rw [hs]
    have hn : ((Fintype.card I).choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
    dsimp [S]
    field_simp
  have h2 : 1 = prob G + prob (fun x => ¬G x) := by
    simpa [prob_true] using split (fun _ => True) G
  have hc : prob (fun x => ¬G x) ≤ (r:ℝ)^2 * (Fintype.card I : ℝ)⁻¹ := by
    simpa [G] using collision (Fin r) I
  have hp := mono (P := fun x => A x ∧ ¬ G x) (Q := fun x => ¬ G x) fun _ h => h.2
  have h3 := mul_le_mul_of_nonneg_left (uniform_bounds r P).2 (nonneg (fun x => ¬G x))
  have h4 := mul_nonneg (uniform_bounds r P).1 (nonneg (fun x => ¬G x))
  have h5 := congrArg (fun y => uniform r P * y) h2
  have h6 := nonneg (fun x => A x ∧ ¬G x)
  rw [split A G,h1]
  apply abs_le.mpr
  constructor <;> linarith

end WholeLines.Draw
