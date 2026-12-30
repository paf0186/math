import Young.PatternOps
import Young.PatternFinish

namespace Young.Layout

abbrev Half (A C : Type) := A ⊕ (C ⊕ C)
abbrev Base (A C : Type) := (A ⊕ A) ⊕ (C ⊕ C)
abbrev RowsBig (A C D : Type) := Half A C × D × Bool
abbrev RowsLittle (A D : Type) := ((A ⊕ A) × D) × Bool
abbrev AllRows (A C D : Type) := (RowsBig A C D ⊕ RowsBig A C D) ⊕ RowsLittle A D

variable {A C D : Type}

def pair : (Base A C × D × Bool) × Bool ≃ AllRows A C D where
  toFun
    | ((.inl (.inl i),d,b),false) => .inl (.inl (.inl i,d,b))
    | ((.inl (.inr i),d,b),false) => .inl (.inr (.inl i,d,b))
    | ((.inl (x),d,b),true) => .inr ((x.swap,d),b)
    | ((.inr x,d,b),false) => .inl (.inl (.inr x,d,b))
    | ((.inr x,d,b),true) => .inl (.inr (.inr x.swap,d,b))
  invFun
    | .inl (.inl (.inl i,d,b)) => ((.inl (.inl i),d,b),false)
    | .inl (.inr (.inl i,d,b)) => ((.inl (.inr i),d,b),false)
    | .inr ((x,d),b) => ((.inl x.swap,d,b),true)
    | .inl (.inl (.inr x,d,b)) => ((.inr x,d,b),false)
    | .inl (.inr (.inr x,d,b)) => ((.inr x.swap,d,b),true)
  left_inv := by rintro ⟨⟨((i|i)|x),d,b⟩,(_|_)⟩ <;> simp
  right_inv := by
    rintro ( (⟨(i|x),d,b⟩|⟨(i|x),d,b⟩) | ⟨⟨(i|i),d⟩,b⟩ ) <;> simp

def big (S : A → Finset A) (side : Bool) (row : RowsBig A C D) (l : Base A C × F4) : Prop :=
  match row.1, l.1 with
  | .inl i, .inl (.inl j) => side = false ∧ j ∉ S i
  | .inl i, .inl (.inr j) => side = true ∧ j ∉ S i
  | .inl _, .inr _ => True
  | .inr _, .inl (.inl _) => side = false
  | .inr _, .inl (.inr _) => side = true
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inr _), .inr (.inr _) => False
  | .inr _, .inr _ => True

def little (S : A → Finset A) (row : RowsLittle A D) (l : Base A C × F4) : Prop :=
  match row.1.1, l.1 with
  | .inl _, .inl (.inl _) => True
  | .inr _, .inl (.inr _) => True
  | .inl i, .inl (.inr j) => j ∈ S i
  | .inr i, .inl (.inl j) => j ∈ S i
  | _, .inr _ => False

def allSeen (S : A → Finset A) : AllRows A C D → Base A C × F4 → Prop :=
  Sum.elim (Sum.elim (big S false) (big S true)) (little S)

theorem complement (S : A → Finset A) (i : Base A C × D × Bool) (l : Base A C × F4) :
    allSeen S (pair (i,true)) l ↔ ¬ allSeen S (pair (i,false)) l := by
  rcases i with ⟨((i|i)|(i|i)),d,b⟩
  all_goals rcases l with ⟨((j|j)|(j|j)),k⟩ <;> simp [allSeen,pair,big,little,Sum.swap]

variable [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
set_option synthInstance.maxSize 512 in
theorem assemble {S : A → Finset A} {N b : ℕ} (pos : 0 < N)
    (rows : Fintype.card (Base A C × D × Bool) = N*b)
    (labs : Fintype.card (Base A C × F4) = 2*N)
    (large : ∀ side, Pattern N (big (C := C) (D := D) S side))
    (small : Pattern N (little (C := C) (D := D) S)) : R (2*N) b := by
  have h : Pattern N (allSeen (C := C) (D := D) S) :=
    ((large false).directSum (large true)).directSum small
  exact Pattern.finish pos rows labs (h.reindex pair (fun _ _ => Iff.rfl)) (complement S)
end Young.Layout
