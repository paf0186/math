import WholeLines.Quad
import Identification.Walsh
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Finset Matrix Identification
noncomputable section
namespace WholeLines
open Classical

variable {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℚ}

def closedSets (H : Matrix I I ℚ) : Finset (Finset I) :=
  (univ.powersetCard 4).filter fun Q => ∀ j l, ∏ k ∈ Q, H k j = ∏ k ∈ Q, H k l

theorem mem_closedSets {Q : Finset I} : Q ∈ closedSets H ↔
    Q.card = 4 ∧ ∀ j l, ∏ k ∈ Q, H k j = ∏ k ∈ Q, H k l := by
  simp [closedSets]

theorem missing_label {T Q : Finset I} (ht : T.card = 3) (hq : Q.card = 4)
    (hs : T ⊆ Q) : ∃ k ∉ T, Q = insert k T := by
  obtain ⟨k,hk⟩ := card_eq_one.mp (show (Q \ T).card = 1 by
    rw [card_sdiff_of_subset hs,ht,hq])
  have hm := mem_sdiff.mp (hk.symm ▸ mem_singleton_self k : k ∈ Q \ T)
  refine ⟨k,hm.2,?_⟩
  rw [← sdiff_union_of_subset hs,hk,singleton_union]

theorem closed_packing (h : ButsonTowers.IsHadamard H) : Draw.Packing (closedSets H) := by
  refine ⟨fun _ hq => (mem_closedSets.mp hq).1, ?_⟩
  intro A ha B hb T ht hta htb
  obtain ⟨x,hx,rfl⟩ := missing_label ht (mem_closedSets.mp ha).1 hta
  obtain ⟨y,hy,rfl⟩ := missing_label ht (mem_closedSets.mp hb).1 htb
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp ht
  let v (j : I) := H a j * H b j * H c j
  have sv (j : I) : v j = 1 ∨ v j = -1 := by
    rcases h.2.1 a j with h1|h1 <;> rcases h.2.1 b j with h2|h2 <;>
      rcases h.2.1 c j with h3|h3 <;> norm_num [v,h1,h2,h3]
  have aux (k : I) (hk : k ∉ ({a,b,c} : Finset I)) (hQ : insert k {a,b,c} ∈ closedSets H) :
      ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ ∀ j, H k j = s * (H a j * H b j * H c j) := by
    refine ⟨H k a * v a, ?_, ?_⟩
    · rcases h.2.1 k a with e|e <;> rcases sv a with f|f <;> simp [e,f]
    intro j
    have hprod := (mem_closedSets.mp hQ).2 a j
    rw [prod_insert hk,prod_insert hk] at hprod
    have hh (l : I) : ∏ i ∈ ({a,b,c} : Finset I), H i l = v l := by
      simp [hab,hac,hbc,v,mul_assoc]
    rw [hh,hh] at hprod
    change H k j = _ * v j
    rw [hprod,mul_assoc]
    rcases sv j with e|e <;> simp [e]
  obtain ⟨s,hs,he⟩ := aux x hx ha
  obtain ⟨t,ht',hf⟩ := aux y hy hb
  rw [closed_partner_unique h a b c x y s t hs ht' he hf]

theorem triples_count (F : Finset (Finset I)) (hf : Draw.Packing F) :
    F.card * 4 = ∑ T ∈ univ.powersetCard 3, (F.filter (T ⊆ ·)).card := by
  let S := (univ : Finset I).powersetCard 3
  have he (Q : Finset I) (hq : Q ∈ F) : (S.filter (· ⊆ Q)).card = 4 := by
    have hes : S.filter (· ⊆ Q) = Q.powersetCard 3 := by
      ext T
      simp [S,and_comm]
    rw [hes,card_powersetCard,hf.size _ hq]
    decide
  have hs := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := F) (t := S) (fun Q T => T ⊆ Q)
  simp only [bipartiteAbove,bipartiteBelow] at hs
  rw [sum_const_nat he] at hs
  exact hs

theorem partner_count (F : Finset (Finset I)) (hf : Draw.Packing F)
    (T : Finset I) (ht : T.card = 3) : (F.filter (T ⊆ ·)).card ≤ 1 := by
  apply card_le_one.mpr
  intro A hA B hB
  exact hf.partner A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 T ht
    (mem_filter.mp hA).2 (mem_filter.mp hB).2

theorem packing_count (F : Finset (Finset I)) (hf : Draw.Packing F) :
    F.card * 4 ≤ (Fintype.card I).choose 3 := by
  rw [triples_count F hf]
  simpa using sum_le_card_nsmul ((univ : Finset I).powersetCard 3)
    (fun T => (F.filter (T ⊆ ·)).card) 1 fun T hT =>
      partner_count F hf T (mem_powersetCard.mp hT).2

theorem walsh_partner {a b : ℕ} (T : Finset (Labels a b)) (ht : T.card = 3) :
    ∃ Q ∈ closedSets (walsh a b), T ⊆ Q := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp ht
  have dbl (u : Labels a b) : u + u = 0 := by
    have he : ∀ t : ZMod 2, t + t = 0 := by decide
    ext <;> simp [he]
  have hz (u v : Labels a b) (h : u + v = 0) : u = v :=
    add_right_cancel (h.trans (dbl v).symm)
  have hne : x + y + z ∉ ({x,y,z} : Finset (Labels a b)) := by
    simp only [mem_insert,mem_singleton]
    rintro (h|h|h)
    · exact hyz (hz y z (add_left_cancel (a := x) (by rw [← add_assoc,h,add_zero])))
    · exact hxz (hz x z (add_left_cancel (a := y) (by rw [← add_assoc,add_comm y x,h,add_zero])))
    · exact hxy (hz x y (add_right_cancel (b := z) (by rw [h,zero_add])))
  refine ⟨insert (x+y+z) {x,y,z}, mem_closedSets.mpr ⟨?_,?_⟩, subset_insert _ _⟩
  · rw [card_insert_of_notMem hne,ht]
  have hprod (j : Labels a b) : ∏ i ∈ insert (x+y+z) ({x,y,z} : Finset (Labels a b)),
      walsh a b i j = 1 := by
    have ht' : ∏ i ∈ ({x,y,z} : Finset (Labels a b)), walsh a b i j = walsh a b (x+y+z) j := by
      rw [← walsh_triple]
      simp [hxy,hxz,hyz,mul_assoc]
    rw [prod_insert hne,ht',entry_square (walsh_hadamard a b)]
  intro i j
  rw [hprod,hprod]

theorem walsh_closed_count (a b : ℕ) :
    (closedSets (walsh a b)).card * 24 = (2^(a+b)).descFactorial 3 := by
  let F := closedSets (walsh a b)
  have hp := closed_packing (walsh_hadamard a b)
  have hc (T : Finset (Labels a b)) (hT : T ∈ univ.powersetCard 3) :
      (F.filter (T ⊆ ·)).card = 1 := by
    have ht := (mem_powersetCard.mp hT).2
    obtain ⟨Q,hQ,hsub⟩ := walsh_partner T ht
    exact le_antisymm (partner_count F hp T ht)
      (card_pos.mpr ⟨Q,mem_filter.mpr ⟨hQ,hsub⟩⟩)
  have he := triples_count F hp
  rw [sum_const_nat hc,card_powersetCard,card_univ,card_labels,mul_one] at he
  rw [Nat.descFactorial_eq_factorial_mul_choose,← he]
  change F.card * 24 = 6 * (F.card * 4)
  ring

end WholeLines
