/- Source: claude-six-products, Young/Three/Split.lean. -/
import Young.Filler.Atoms
import Young.Filler.Assembly

/-!
# three.tex (5), (6): splitting `AA'` into a head `B` and a tail `W`

The pair `(ω, ω')` is two fillers and `2k` primes.  For `l + m = 2k` the
first `l` primes join the fillers in `B`; the last `m` primes form `W`.
Then `U(θ)` is the average over tails of `f(Wθ)`, `f(x) = E e(xB)`.
-/

open Real Finset

namespace Young.Filler
namespace Setup
variable (σ : Setup)

/-- Primes and fillers as types. -/
abbrev PP := {p // p ∈ σ.P}
abbrev FF := {f // f ∈ σ.F}

/-- Head sample space: two fillers and `l` primes. -/
abbrev Head (l : ℕ) := (σ.FF × σ.FF) × (Fin l → σ.PP)
/-- Tail sample space: `m` primes. -/
abbrev Tail (m : ℕ) := Fin m → σ.PP

def β {l : ℕ} (y : σ.Head l) : ℕ := (y.1.1 : ℕ) * y.1.2 * ∏ i, (y.2 i : ℕ)
def wt {m : ℕ} (z : σ.Tail m) : ℕ := ∏ i, (z i : ℕ)

/-- `Ω` as a type. -/
theorem sum_Ω {M : Type*} [AddCommMonoid M] (g : ℕ × (Fin σ.k → ℕ) → M) :
    ∑ ω ∈ σ.Ω, g ω = ∑ x : σ.FF × (Fin σ.k → σ.PP), g (x.1, fun i => x.2 i) := by
  symm
  refine Finset.sum_bij' (fun x _ => ((x.1 : ℕ), fun i => (x.2 i : ℕ)))
    (fun ω hω => (⟨ω.1, (mem_Ω.1 hω).1⟩, fun i => ⟨ω.2 i, (mem_Ω.1 hω).2 i⟩))
    (fun x _ => mem_Ω.2 ⟨x.1.2, fun i => (x.2 i).2⟩) (fun _ _ => mem_univ _)
    (fun x _ => rfl) (fun ω _ => rfl) (fun x _ => rfl)

theorem card_Ω_eq : σ.Ω.card = Fintype.card σ.FF * Fintype.card σ.PP ^ σ.k := by
  rw [card_Ω]; simp [Fintype.card_coe]

/-- Reindexing `Fin k ⊕ Fin k` as `Fin l ⊕ Fin m`. -/
noncomputable def reidx {l m : ℕ} (h : l + m = σ.k + σ.k) : Fin σ.k ⊕ Fin σ.k ≃ Fin l ⊕ Fin m :=
  finSumFinEquiv.trans ((finCongr h.symm).trans finSumFinEquiv.symm)

theorem U_split {l m : ℕ} (h : l + m = σ.k + σ.k) (θ : ℝ) :
    σ.U θ = (∑ y : σ.Head l, ∑ z : σ.Tail m, e (θ * ((σ.β y * σ.wt z : ℕ) : ℝ))) /
      ((Fintype.card (σ.Head l) * Fintype.card (σ.Tail m) : ℕ) : ℂ) := by
  have hcard : (Fintype.card (σ.Head l) * Fintype.card (σ.Tail m) : ℕ) = σ.Ω.card ^ 2 := by
    rw [card_Ω_eq]
    simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
    rw [show (Fintype.card σ.FF * Fintype.card σ.FF * Fintype.card σ.PP ^ l) *
      Fintype.card σ.PP ^ m = Fintype.card σ.FF ^ 2 * Fintype.card σ.PP ^ (l + m) by ring, h]
    ring
  unfold U
  rw [hcard]
  push_cast
  congr 1
  rw [sum_Ω]
  simp_rw [sum_Ω]
  -- combine to a sum over fillers and `Fin k ⊕ Fin k → PP`
  rw [← Fintype.sum_prod_type']
  let E1 : (σ.FF × (Fin σ.k → σ.PP)) × (σ.FF × (Fin σ.k → σ.PP)) ≃
      (σ.FF × σ.FF) × (Fin σ.k ⊕ Fin σ.k → σ.PP) :=
    { toFun := fun x => ((x.1.1, x.2.1), Sum.elim x.1.2 x.2.2)
      invFun := fun y => ((y.1.1, fun i => y.2 (Sum.inl i)), (y.1.2, fun i => y.2 (Sum.inr i)))
      left_inv := fun x => by simp
      right_inv := fun y => by
        ext <;> simp
        · rename_i i; cases i <;> rfl }
  let E2 : (σ.FF × σ.FF) × (Fin σ.k ⊕ Fin σ.k → σ.PP) ≃ σ.Head l × σ.Tail m :=
    { toFun := fun y => ((y.1, fun i => y.2 ((σ.reidx h).symm (Sum.inl i))),
        fun j => y.2 ((σ.reidx h).symm (Sum.inr j)))
      invFun := fun p => (p.1.1, fun i => Sum.elim p.1.2 p.2 (σ.reidx h i))
      left_inv := fun y => by
        ext <;> simp
        rename_i i
        rcases hi : σ.reidx h i with a | a <;>
          simp only [Sum.elim_inl, Sum.elim_inr] <;> rw [← hi, Equiv.symm_apply_apply]
      right_inv := fun p => by
        ext <;> simp }
  rw [Fintype.sum_equiv (E1.trans E2) _
    (fun p : σ.Head l × σ.Tail m => e (θ * ((σ.β p.1 * σ.wt p.2 : ℕ) : ℝ))) ?_,
    Fintype.sum_prod_type]
  · simp only [Nat.cast_mul]
  rintro ⟨⟨f, q⟩, ⟨f', q'⟩⟩
  congr 2
  simp only [E1, E2, Equiv.trans_apply, Equiv.coe_fn_mk, A, β, wt]
  have hp : ∀ g : Fin σ.k ⊕ Fin σ.k → ℕ,
      (∏ i, g ((σ.reidx h).symm (Sum.inl i))) * ∏ j, g ((σ.reidx h).symm (Sum.inr j)) =
        ∏ i, g i := fun g => by
    rw [← Fintype.prod_sum_type (fun x => g ((σ.reidx h).symm x))]
    exact Fintype.prod_equiv (σ.reidx h).symm _ _ (fun _ => rfl)
  have := hp (fun x => ((Sum.elim q q' x : σ.PP) : ℕ))
  rw [Fintype.prod_sum_type] at this
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  have h2 := congrArg (Nat.cast : ℕ → ℝ) this
  push_cast at h2
  push_cast
  rw [mul_assoc (((f : ℕ) : ℝ) * ((f' : ℕ) : ℝ)), h2]
  ring

end Setup
end Young.Filler
