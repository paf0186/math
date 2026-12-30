import RowProducts.Arithmetic

/-! Finite work counts. Each tabulation evaluates an entry once and
later stages read the table. The counts concern arithmetic, comparisons
and row membership tests. -/
open Finset
noncomputable section
namespace RowProducts

structure Counted (α : Type*) where
  result : α
  work : ℕ

def table {I α : Type*} [Fintype I] (f : I → Counted α) : Counted (I → α) :=
  ⟨fun i => (f i).result, ∑ i, (f i).work⟩

section Tables
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One product for each row tuple and column, then one total per tuple.
The last stage uses three index comparisons and one subtraction per entry. -/
def numeratorTable (Z : I → I → ℤ) : Counted (I → I → I → I → I → ℤ) :=
  let p := table fun i => table fun a => table fun b => table fun k =>
    table fun l => (⟨term Z i a b k l,3⟩ : Counted ℤ)
  let t := table fun i => table fun a => table fun b => table fun k =>
    (⟨∑ l, p.result i a b k l, ∑ _l : I, 1⟩ : Counted ℤ)
  let u := table fun i => table fun a => table fun b => table fun k => table fun j =>
    (⟨if k = i ∨ k = a ∨ k = b then 0 else t.result i a b k - p.result i a b k j,4⟩ :
      Counted ℤ)
  ⟨u.result,p.work+t.work+u.work⟩

theorem numerator_table (Z : I → I → ℤ) :
    (numeratorTable Z).result = numerator Z ∧
    (numeratorTable Z).work = 8*(Fintype.card I)^5 := by
  refine ⟨rfl,?_⟩
  simp [numeratorTable,table]
  ring

def estimateTable (c : Channel) (Z : I → I → ℤ) :
    Counted (I → I → I → I → I → ℝ) :=
  let u := numeratorTable Z
  let e := table fun i => table fun a => table fun b => table fun k => table fun j =>
    (⟨(u.result i a b k j:ℝ)/((Fintype.card I:ℝ)*c.p^4*c.ρ^4),1⟩ : Counted ℝ)
  ⟨e.result,u.work + e.work⟩

theorem estimate_table (c : Channel) (Z : I → I → ℤ) :
    (estimateTable c Z).result = estimate c (readings Z) ∧
    (estimateTable c Z).work = 9*(Fintype.card I)^5 := by
  constructor
  · funext i a b k j
    change (numerator Z i a b k j : ℝ) / ((Fintype.card I:ℝ)*c.p^4*c.ρ^4) = _
    rw [numerator_sum,estimate]
    split <;> simp [fourProduct,readings,term]
  · simp [estimateTable,table,(numerator_table Z).2]
    ring

end Tables

section Scan
variable {A I : Type*} [DecidableEq A] [Fintype I] [DecidableEq I]

/-- Track the occupied rows. Test all rows, and mark the group on acceptance. -/
def scan (g : A → Finset I) : List A → Counted (Finset A × Finset I)
  | [] => ⟨(∅,∅),0⟩
  | a :: l =>
    let h := scan g l
    if Disjoint (g a) h.result.2 then
      ⟨(insert a h.result.1, g a ∪ h.result.2), h.work + 2*Fintype.card I⟩
    else ⟨h.result, h.work + Fintype.card I⟩

theorem scan_correct (g : A → Finset I) (l : List A) :
    (scan g l).result = (greedyPack g l, (greedyPack g l).biUnion g) ∧
    (scan g l).work ≤ 2*Fintype.card I*l.length := by
  induction l with
  | nil => simp [scan,greedyPack]
  | cons a l ih =>
    rw [scan,greedyPack]
    simp only [ih.1,List.length_cons]
    split
    · simp only [biUnion_insert, true_and]
      simpa [Nat.mul_add] using Nat.add_le_add_right ih.2 (2*Fintype.card I)
    · simp only [true_and]
      nlinarith [ih.2]

end Scan

section Work
variable {I : Type*} [Fintype I] [LinearOrder I]
attribute [local instance] pairOrder

def selectionScan (q : Fractions) (i : I) (s : ℕ) (v : I → I → I → ℤ) :=
  scan (fun e : I × I => insert e.1 (insert e.2 (intRetained q s (v e.1 e.2))))
    (List.ofFn ((candidates i).orderEmbOfFin rfl))

theorem selection_scan (q : Fractions) (i : I) (s : ℕ) (v : I → I → I → ℤ) :
    (selectionScan q i s v).result.1 = intSelected q i s v ∧
    (selectionScan q i s v).work ≤ 2*(Fintype.card I)^3 := by
  have h := scan_correct (fun e : I × I =>
    insert e.1 (insert e.2 (intRetained q s (v e.1 e.2))))
    (List.ofFn ((candidates i).orderEmbOfFin rfl))
  refine ⟨congrArg Prod.fst h.1,h.2.trans ?_⟩
  rw [List.length_ofFn]
  have hc := card_le_univ (candidates i)
  rw [Fintype.card_prod] at hc
  exact (Nat.mul_le_mul_left _ hc).trans_eq (by ring)

/-- A score takes two multiplications outside its sum. An entry in the
sum takes one multiplication and one addition. -/
def scoreWork (q : Fractions) (s : ℕ) (v : I → I → I → ℤ) (G : Finset (I × I)) :=
  ∑ p ∈ G, (2 + 2*(intRetained q s (v p.1 p.2)).card)

omit [LinearOrder I] in
theorem score_work_le (q : Fractions) (s : ℕ) (v : I → I → I → ℤ) (G : Finset (I × I)) :
    scoreWork q s v G ≤ (Fintype.card I)^2 * (2 + 2*Fintype.card I) := by
  have h := card_le_univ G
  rw [Fintype.card_prod,← sq] at h
  calc
    _ ≤ ∑ _p ∈ G, (2 + 2*Fintype.card I) :=
      sum_le_sum fun p _ => by gcongr; exact card_le_univ _
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ h

/-- Count one addition for every score used and one sign test per full block. -/
def voteWork (G : Finset (I × I)) (m : ℕ) := G.card / m * m + G.card / m

omit [LinearOrder I] in
theorem vote_work_le (G : Finset (I × I)) (m : ℕ) :
    voteWork G m ≤ 2*(Fintype.card I)^2 := by
  have h := card_le_univ G
  rw [Fintype.card_prod,← sq] at h
  unfold voteWork
  have ha := Nat.div_mul_le_self G.card m
  have hb := Nat.div_le_self G.card m
  omega

def cellWork (q : Fractions) (s : ℕ) (Z : I → I → ℤ) (i j : I) :=
  let v := raw Z i j
  let G := intSelected q i s v
  (Fintype.card I)^3 + (selectionScan q i s v).work +
    scoreWork q s v G + voteWork G q.width

theorem cell_work_le (q : Fractions) (s : ℕ) (Z : I → I → ℤ) (i j : I) :
    cellWork q s Z i j ≤ 5*(Fintype.card I)^3 + 4*(Fintype.card I)^2 := by
  let v := raw Z i j
  let G := intSelected q i s v
  unfold cellWork
  dsimp only
  linarith only [(selection_scan q i s v).2,score_work_le q s v G,vote_work_le G q.width]

/-- Include all threshold decisions, occupancy scans, score arithmetic
and block additions and sign tests, together with the shared numerators. -/
theorem decoder_work_le (q : Fractions) (s : ℕ) (Z : I → I → ℤ) :
    (numeratorTable Z).work + (∑ i, ∑ j, cellWork q s Z i j) ≤
      13*(Fintype.card I)^5 + 4*(Fintype.card I)^4 := by
  rw [(numerator_table Z).2]
  have h := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset I)) => cell_work_le q s Z i j
  refine (Nat.add_le_add_left h _).trans_eq ?_
  simp
  ring

end Work
end RowProducts
