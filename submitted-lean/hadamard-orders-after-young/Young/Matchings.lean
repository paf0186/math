import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

namespace Young

open Finset

/-- A list of sets of size `j` in which each point occurs `j` times. -/
structure Regular {ι α : Type*} [Fintype ι] [DecidableEq α]
    (S : ι → Finset α) (j : ℕ) : Prop where
  card : ∀ i, #(S i) = j
  deg : ∀ x, #{i | x ∈ S i} = j

/-- The values of `f` at position `i` are the points of `S i`, once each. -/
def Selects {ι α : Type*} {j : ℕ} (f : Fin j → ι ≃ α) (S : ι → Finset α) : Prop :=
  ∀ i, Function.Injective (fun k => f k i) ∧ ∀ x, x ∈ S i ↔ ∃ k, f k i = x

namespace Selects

variable {ι α : Type*} {j : ℕ} {f : Fin j → ι ≃ α} {S : ι → Finset α}

theorem mem (h : Selects f S) (k : Fin j) (i : ι) : f k i ∈ S i :=
  ((h i).2 _).2 ⟨k, rfl⟩

theorem existsUnique (h : Selects f S) {i : ι} {x : α} (hx : x ∈ S i) :
    ∃! k, f k i = x := by
  obtain ⟨k, hk⟩ := ((h i).2 x).1 hx
  exact ⟨k, hk, fun l hl => (h i).1 (hl.trans hk.symm)⟩

/-- Colors correspond to the points of the set at each position. -/
noncomputable def equiv (h : Selects f S) (i : ι) : Fin j ≃ S i :=
  Equiv.ofBijective (fun k => ⟨f k i, h.mem k i⟩)
    ⟨fun _ _ he => (h i).1 (congrArg Subtype.val he), fun x => by
      obtain ⟨k, hk⟩ := ((h i).2 x).1 x.2
      exact ⟨k, Subtype.ext hk⟩⟩

@[simp] theorem equiv_apply (h : Selects f S) (i : ι) (k : Fin j) :
    (h.equiv i k : α) = f k i := rfl

theorem sum {M : Type*} [AddCommMonoid M] (h : Selects f S) (i : ι) (g : α → M) :
    ∑ k, g (f k i) = ∑ x ∈ S i, g x := by
  rw [← Finset.sum_coe_sort (S i) g]
  exact Fintype.sum_equiv (h.equiv i) _ _ fun _ => rfl

end Selects

namespace Regular

section Matching

variable {ι α : Type*} [Fintype ι] [DecidableEq α] {S : ι → Finset α} {j : ℕ}

theorem card_eq [Fintype α] (h : Regular S j) (hj : 0 < j) :
    Fintype.card ι = Fintype.card α := by
  have hc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset ι)) (t := (univ : Finset α)) (fun i x => x ∈ S i)
  simp only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter, univ_inter, h.card, h.deg,
    sum_const, card_univ, smul_eq_mul] at hc
  exact Nat.eq_of_mul_eq_mul_right hj hc

theorem hall (h : Regular S j) (hj : 0 < j) (s : Finset ι) : #s ≤ #(s.biUnion S) := by
  refine Nat.le_of_mul_le_mul_right (card_mul_le_card_mul (fun i x => x ∈ S i)
    (m := j) (n := j) ?_ ?_) hj
  · intro i hi
    rw [← h.card i]
    apply card_le_card
    intro x hx
    simp only [bipartiteAbove, mem_filter, mem_biUnion]
    exact ⟨⟨i, hi, hx⟩, hx⟩
  · intro x _
    rw [← h.deg x]
    exact card_le_card (filter_subset_filter _ (subset_univ s))

/-- One perfect matching. -/
theorem matching [Fintype α] (h : Regular S j) (hj : 0 < j) :
    ∃ f : ι ≃ α, ∀ i, f i ∈ S i := by
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_exists_injective S).1 (h.hall hj)
  exact ⟨Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, h.card_eq hj⟩), hm⟩

theorem erase (h : Regular S (j+1)) (f : ι ≃ α) (hf : ∀ i, f i ∈ S i) :
    Regular (fun i => (S i).erase (f i)) j := by
  classical
  constructor
  · intro i
    rw [card_erase_of_mem (hf i), h.card, Nat.add_sub_cancel]
  · intro x
    have he : ({i | x ∈ (S i).erase (f i)} : Finset ι) =
        ({i | x ∈ S i} : Finset ι).erase (f.symm x) := by
      ext i
      simp [mem_erase, Equiv.eq_symm_apply, eq_comm]
    rw [he, card_erase_of_mem, h.deg, Nat.add_sub_cancel]
    simpa using hf (f.symm x)

/-- A regular list splits into `j` bijections from positions to points. -/
theorem matchings [Fintype α] (h : Regular S j) : ∃ f : Fin j → ι ≃ α, Selects f S := by
  induction j generalizing S with
  | zero =>
    refine ⟨Fin.elim0, fun i => ⟨fun k => k.elim0, fun x => ?_⟩⟩
    simp [card_eq_zero.1 (h.card i)]
  | succ j ih =>
    obtain ⟨g, hg⟩ := h.matching (Nat.succ_pos j)
    obtain ⟨f, hf⟩ := ih (h.erase g hg)
    refine ⟨Fin.cons g f, fun i => ⟨?_, fun x => ?_⟩⟩
    · have hn (k) : f k i ≠ g i := (mem_erase.1 (hf.mem k i)).1
      intro k l
      refine Fin.cases ?_ (fun k => ?_) k <;> refine Fin.cases ?_ (fun l => ?_) l
      · simp
      · intro he
        exact (hn l (by simpa using he.symm)).elim
      · intro he
        exact (hn k (by simpa using he)).elim
      · intro he
        exact congrArg Fin.succ ((hf i).1 (by simpa using he))
    · have hx := (hf i).2 x
      rw [Fin.exists_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ← hx, mem_erase]
      by_cases he : g i = x
      · subst he
        simp [hg i]
      · simp [he, Ne.symm he]

theorem compl [Fintype α] (h : Regular S j) {m : ℕ} (hι : Fintype.card ι = m)
    (hα : Fintype.card α = m) : Regular (fun i => (S i)ᶜ) (m-j) := by
  classical
  constructor
  · intro i
    rw [card_compl, h.card, hα]
  · intro x
    have he : ({i | x ∈ (S i)ᶜ} : Finset ι) = ({i | x ∈ S i} : Finset ι)ᶜ := by
      ext i
      simp
    rw [he, card_compl, h.deg, hι]

end Matching

section Build

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β] {j : ℕ}

theorem relabel {S : ι → Finset α} (h : Regular S j) (e : κ ≃ ι) (f : α ≃ β) :
    Regular (fun k => (S (e k)).map f.toEmbedding) j := by
  constructor
  · intro k
    rw [card_map, h.card]
  · intro y
    rw [← h.deg (f.symm y)]
    refine card_equiv e fun k => ?_
    simp [mem_map_equiv]

theorem sum {S : ι → Finset α} {T : κ → Finset β} (hS : Regular S j) (hT : Regular T j) :
    Regular (Sum.elim (fun i => (S i).map .inl) (fun k => (T k).map .inr) :
      ι ⊕ κ → Finset (α ⊕ β)) j := by
  constructor
  · rintro (i|k)
    · simp [hS.card]
    · simp [hT.card]
  · rintro (x|y)
    · rw [← hS.deg x]
      simp [card_filter, Fintype.sum_sum_type, -sum_boole]
    · rw [← hT.deg y]
      simp [card_filter, Fintype.sum_sum_type, -sum_boole]

theorem prod {H : Type*} [Fintype H] [DecidableEq H] {S : H → ι → Finset α}
    (h : ∀ g, Regular (S g) j) :
    Regular (fun p : H × ι => (S p.1 p.2).map (.sectR p.1 α)) j := by
  constructor
  · intro p
    rw [card_map, (h p.1).card]
  · rintro ⟨g, x⟩
    rw [← (h g).deg x]
    simp only [card_filter, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single g]
    · simp
    · intro b hb
      simp [hb]

/-- The whole set, listed once for each of its points. -/
theorem full {E : Type*} [Fintype E] [DecidableEq E] {c : ℕ} (h : Fintype.card E = c) :
    Regular (fun _ : E => (univ : Finset E)) c := by
  constructor <;> simp [h]

end Build

end Regular

/-- The cyclic interval of size `c` starting at `i`. -/
def interval (n c : ℕ) (i : Fin n) : Finset (Fin n) := {x | (x-i).val < c}

theorem mem_interval {n c : ℕ} (hc : c ≤ n) (i x : Fin n) :
    x ∈ interval n c i ↔ ∃ k < c, x.val = (i.val+k) % n := by
  have hn : 0 < n := i.pos
  simp only [interval, mem_filter, mem_univ, true_and, Fin.sub_def]
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    rw [Nat.add_mod_mod, show i.val + (n-i.val+x.val) = x.val+n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt x.2]
  · rintro ⟨k, hk, hx⟩
    rw [hx, Nat.add_mod_mod, show n-i.val+(i.val+k) = k+n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (hk.trans_le hc)]
    exact hk

theorem interval_regular {n c : ℕ} (hc : c ≤ n) : Regular (interval n c) c := by
  cases n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ n =>
    have hb : #{y : Fin (n+1) | y.val < c} = c := by
      rw [Fin.card_filter_val_lt, min_eq_right hc]
    constructor
    · intro i
      refine Eq.trans (card_equiv (Equiv.subRight i) fun x => ?_) hb
      simp [interval]
    · intro x
      refine Eq.trans (card_equiv (Equiv.subLeft x) fun i => ?_) hb
      simp [interval]

theorem exists_regular {α : Type*} [Fintype α] [DecidableEq α] {c : ℕ}
    (hc : c ≤ Fintype.card α) : ∃ S : α → Finset α, Regular S c :=
  ⟨_, (interval_regular hc).relabel (Fintype.equivFin α) (Fintype.equivFin α).symm⟩

section Omitted

variable {A E F : Type*} [Fintype E] [Fintype F]

/-- The omitted sets on `A ∪ E ∪ F`: `E` and `F` once for each of their points,
and the given subsets of `A`. -/
def omitted (S : A → Finset A) : A ⊕ (E ⊕ F) → Finset (A ⊕ (E ⊕ F))
  | .inl a => (S a).map .inl
  | .inr (.inl _) => (univ.map .inl).map .inr
  | .inr (.inr _) => (univ.map .inr).map .inr

theorem omitted_regular [Fintype A] [DecidableEq A] [DecidableEq E] [DecidableEq F]
    {S : A → Finset A} {c : ℕ} (h : Regular S c)
    (hE : Fintype.card E = c) (hF : Fintype.card F = c) :
    Regular (omitted (E := E) (F := F) S) c := by
  convert h.sum ((Regular.full hE).sum (Regular.full hF)) using 1
  funext x
  rcases x with a|e|f <;> rfl

/-- Lists of omitted labels on `A ∪ E ∪ F` divided into groups of size `l`.
Position `(g,z)` of group `g` is identified with the label `place (g,z)`. -/
structure Lists (G A E F : Type*) [Fintype A] [DecidableEq A] [Fintype E] [Fintype F]
    (l c : ℕ) where
  place : G × Fin l ≃ A ⊕ (E ⊕ F)
  part : G → Fin l → Finset (Fin l)
  small : A → Finset A
  /-- `E` and `F` lie in one group. -/
  first : G
  first_mem : ∀ x, (place.symm (.inr x)).1 = first
  part_regular : ∀ g, Regular (part g) c
  small_regular : Regular small c
  /-- The omitted set at a position lies in the group of that position. -/
  omitted_place : ∀ g z, omitted small (place (g,z)) =
    (part g z).map ((Function.Embedding.sectR g (Fin l)).trans place.toEmbedding)
  /-- The bijections for the complements in each group. -/
  large : G → Fin (l-c) → Fin l ≃ Fin l
  large_selects : ∀ g, Selects (large g) (fun z => (part g z)ᶜ)
  /-- The bijections for the subsets of `A`. -/
  pick : Fin c → A ≃ A
  pick_selects : Selects pick small

namespace Lists

variable {G : Type*} [Fintype A] [DecidableEq A] {l c : ℕ}

/-- The labels seen by a row are those of the other groups and
the values of the bijections for its own group. -/
theorem seen (L : Lists G A E F l c) (g g' : G) (z x : Fin l) :
    L.place (g',x) ∉ omitted L.small (L.place (g,z)) ↔
      g' ≠ g ∨ ∃ k, L.large g k z = x := by
  rw [← ((L.large_selects g) z).2 x, L.omitted_place]
  simp only [mem_map, Function.Embedding.trans_apply, Function.Embedding.sectR_apply,
    Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mem_compl]
  constructor
  · intro h
    by_cases hg : g' = g
    · exact .inr fun hx => h ⟨x, hx, hg.symm, rfl⟩
    · exact .inl hg
  · rintro (h|h) ⟨y, hy, hg, rfl⟩
    · exact h hg.symm
    · exact h hy

end Lists

/-- The lists exist with `A` of size `a = |G|l - 2c`, for any `l ≥ 3c`. -/
theorem exists_lists {G : Type*} [Fintype G] [Nonempty G] [Fintype A] [DecidableEq A]
    {l c : ℕ} (hE : Fintype.card E = c) (hF : Fintype.card F = c) (hl : 3*c ≤ l)
    (hA : Fintype.card A = Fintype.card G * l - 2*c) :
    Nonempty (Lists G A E F l c) := by
  classical
  let g₀ : G := Classical.arbitrary G
  let H := {g : G // g ≠ g₀}
  let σ : Option H ≃ G := Equiv.optionSubtypeNe g₀
  let m := l-2*c
  have hcm : c ≤ m := by omega
  have hG : Fintype.card G = Fintype.card H + 1 := by
    rw [← Fintype.card_congr σ, Fintype.card_option]
  let u : Fin l ≃ Fin m ⊕ (E ⊕ F) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, hE, hF, m]
    omega)
  let α : Fin m ⊕ (H × Fin l) ≃ A := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, hA, hG, m, add_mul, one_mul]
    omega)
  let p : Option H × Fin l → A ⊕ (E ⊕ F)
    | (none, z) => Sum.map (fun i => α (.inl i)) id (u z)
    | (some h, z) => .inl (α (.inr (h,z)))
  have hp : Function.Bijective p := by
    constructor
    · rintro ⟨_|h, x⟩ ⟨_|k, y⟩ he
      · have hi : Function.Injective (Sum.map (fun i => α (.inl i)) (id : E ⊕ F → E ⊕ F)) :=
          (α.injective.comp Sum.inl_injective).sumMap Function.injective_id
        rw [u.injective (hi he)]
      · cases hu : u x <;> simp [p, hu] at he
      · cases hu : u y <;> simp [p, hu] at he
      · simpa [p] using he
    · rintro (a|x)
      · obtain ⟨i|⟨h,z⟩, rfl⟩ := α.surjective a
        · exact ⟨(none, u.symm (.inl i)), by simp [p]⟩
        · exact ⟨(some h, z), rfl⟩
      · exact ⟨(none, u.symm (.inr x)), by simp [p]⟩
  let e₀ := Equiv.ofBijective p hp
  let e : G × Fin l ≃ A ⊕ (E ⊕ F) := (Equiv.prodCongr σ.symm (Equiv.refl _)).trans e₀
  have hm := interval_regular hcm
  have hi := interval_regular (show c ≤ l by omega)
  let S₀ : Fin m ⊕ (H × Fin l) → Finset (Fin m ⊕ (H × Fin l)) :=
    Sum.elim (fun i => (interval m c i).map .inl)
      (fun q => ((interval l c q.2).map (.sectR q.1 (Fin l))).map .inr)
  have hS₀ : Regular S₀ c := hm.sum (Regular.prod (H := H) fun _ => hi)
  let S : A → Finset A := fun a => (S₀ (α.symm a)).map α.toEmbedding
  have hS : Regular S c := hS₀.relabel α.symm α
  let T : Option H → Fin l → Finset (Fin l)
    | none => fun z => (omitted (interval m c) (u z)).map u.symm.toEmbedding
    | some _ => interval l c
  have hT : ∀ g, Regular (T g) c := by
    rintro (_|h)
    · exact (omitted_regular hm hE hF).relabel u u.symm
    · exact hi
  have ho : ∀ g z, omitted S (p (g,z)) =
      (T g z).map ((Function.Embedding.sectR g (Fin l)).trans e₀.toEmbedding) := by
    intro g z
    ext w
    obtain ⟨⟨k, x⟩, rfl⟩ := e₀.surjective w
    have hr : e₀ (k,x) ∈ (T g z).map
        ((Function.Embedding.sectR g (Fin l)).trans e₀.toEmbedding) ↔ g = k ∧ x ∈ T g z := by
      simp only [mem_map, Function.Embedding.trans_apply, Function.Embedding.sectR_apply,
        Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨y, hy, hg, rfl⟩
        exact ⟨hg, hy⟩
      · rintro ⟨hg, hx⟩
        exact ⟨x, hx, hg, rfl⟩
    rw [hr]
    change p (k,x) ∈ _ ↔ _
    rcases g with _|g
    · obtain ⟨y, rfl⟩ := u.symm.surjective z
      rcases k with _|k
      · obtain ⟨x, rfl⟩ := u.symm.surjective x
        rcases y with i|y|y <;> rcases x with x|x|x <;> simp [omitted, p, T, S, S₀]
      · rcases y with i|y|y <;> simp [omitted, p, S, S₀]
    · rcases k with _|k
      · obtain ⟨x, rfl⟩ := u.symm.surjective x
        rcases x with x|x|x <;> simp [omitted, p, S, S₀]
      · simp [omitted, p, T, S, S₀]
        exact and_comm
  have hf : ∀ g, ∃ f : Fin (l-c) → Fin l ≃ Fin l,
      Selects f (fun z => (T (σ.symm g) z)ᶜ) := fun g =>
    ((hT _).compl (Fintype.card_fin l) (Fintype.card_fin l)).matchings
  choose f hf using hf
  obtain ⟨b, hb⟩ := hS.matchings
  refine ⟨⟨e, fun g => T (σ.symm g), S, σ none, fun x => ?_, fun g => hT _, hS,
    fun g z => ?_, f, hf, b, hb⟩⟩
  · have hx : e.symm (.inr x) = (σ none, u.symm (.inr x)) := by
      rw [Equiv.symm_apply_eq]
      simp [e, e₀, p]
    rw [hx]
  · change omitted S (p (σ.symm g, z)) = _
    rw [ho]
    ext w
    simp [e]

end Omitted

end Young
