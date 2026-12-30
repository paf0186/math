import ListRepair.Listing

/-! Each machine step has a fixed bound on the number of symbols pushed.
This controls even repeated completions in a solver's answer. -/

open Turing TM2 Finset Function
noncomputable section
namespace ListRepair

section Stack
variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def pushes : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + pushes q
  | .peek _ _ q => pushes q
  | .pop _ _ q => pushes q
  | .load _ q => pushes q
  | .branch _ a b => max (pushes a) (pushes b)
  | .goto _ => 0
  | .halt => 0

theorem stack_step [DecidableEq K] (q : TM2.Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) (j : K) :
    ((TM2.stepAux q v S).stk j).length ≤ (S j).length + pushes q := by
  induction q generalizing v S with
  | push k f q ih =>
    rw [TM2.stepAux,pushes]
    refine (ih _ _).trans ?_
    by_cases e : j = k
    · subst j; simp; omega
    · simp [e]
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    rw [TM2.stepAux,pushes]
    refine (ih _ _).trans ?_
    by_cases e : j = k
    · subst j; simp
    · simp [e]
  | load f q ih => exact ih _ _
  | branch f a b ia ib =>
    rw [TM2.stepAux,pushes]
    cases f v
    · exact (ib v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ia v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto => simp [pushes]
  | halt => simp [pushes]

end Stack

def pushBound (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin
  univ.sup fun l => pushes (tm.m l)

theorem stack_growth (tm : FinTM2) (A : tm.Cfg) (j : tm.K) (m : ℕ)
    (B : tm.Cfg) (h : (flip bind tm.step)^[m] (some A) = some B) :
    (B.stk j).length ≤ (A.stk j).length + m * pushBound tm := by
  let _ := tm.ΛFin
  induction m generalizing B with
  | zero =>
    have he : A = B := Option.some.inj h
    subst B
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at h
    cases e : (flip bind tm.step)^[m] (some A) with
    | none => rw [e] at h; contradiction
    | some D =>
      rw [e] at h
      have hd := ih D e
      change tm.step D = some B at h
      change TM2.Cfg tm.Γ tm.Λ tm.σ at D
      obtain ⟨l,v,S⟩ := D
      cases l with
      | none => contradiction
      | some l =>
        have hb : TM2.stepAux (tm.m l) v S = B := Option.some.inj h
        subst B
        have hp : pushes (tm.m l) ≤ pushBound tm :=
          le_sup (f := fun l => pushes (tm.m l)) (mem_univ l)
        rw [Nat.succ_mul,← add_assoc]
        exact (stack_step _ _ _ _).trans (Nat.add_le_add hd hp)

theorem output_length_le (tm : FinTM2) (x : List (tm.Γ tm.k₀))
    (y : List (tm.Γ tm.k₁)) (m : ℕ) (h : TM2OutputsInTime tm x (some y) m) :
    y.length ≤ x.length + m * pushBound tm := by
  have hs := stack_growth tm (initList tm x) tm.k₁ h.steps (haltList tm y) h.evals_in_steps
  have hi (k : tm.K) : ((initList tm x).stk k).length ≤ x.length := by
    by_cases hk : k = tm.k₀
    · subst k; simp [initList]
    · simp [initList,hk]
  have he : ((haltList tm y).stk tm.k₁).length = y.length := by simp [haltList]
  rw [he] at hs
  exact hs.trans (Nat.add_le_add (hi _) (Nat.mul_le_mul_right _ h.steps_le_m))

theorem input_length (P : ErasureProblem) : P.input.length = P.n^2 := by
  simp [ErasureProblem.input,List.length_flatMap, sq]

theorem output_length (P : ErasureProblem) (L : List (Fin P.n → Fin P.n → Bool)) :
    (P.output L).length = L.length * (1 + P.n^2) := by
  induction L with
  | nil => simp [ErasureProblem.output]
  | cons H L ih =>
    change (_ ++ P.output L).length = _
    rw [List.length_append,ih]
    simp [List.length_flatMap,sq]
    ring

theorem solver_length (P : ErasureProblem) (solve : ErasureSolver)
    (M : TM2ComputableAux (Option Bool) (Option Bool)) (m : ℕ)
    (h : Nonempty (TM2OutputsInTime M.tm (P.input.map M.inputAlphabet.symm)
        (some ((P.output (solve P)).map M.outputAlphabet.symm)) m)) :
    (solve P).length * (1 + P.n^2) ≤ P.n^2 + m * pushBound M.tm := by
  obtain ⟨ht⟩ := h
  simpa only [List.length_map,output_length,input_length] using output_length_le _ _ _ m ht

end ListRepair
