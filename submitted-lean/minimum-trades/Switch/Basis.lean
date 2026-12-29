module

public import Switch.Code

@[expose] public section
open Matrix Finset
namespace Switch.Binary
variable {n : ℕ} {H Y Z : Mat n} {a i j k p q : Fin n}

def generator (H : Mat n) (a : Fin n) : Slots a → Bin n :=
  Sum.elim col (Sum.elim (fun i => row i.val) (fun e => edge H a e.val.1 e.val.2))

theorem generator_in (H : Mat n) (a) (d : Slots a) : generator H a d ∈ gen H := by
  rcases d with i | i | e
  · exact col_gen H i
  · exact row_gen H i.val
  · exact (gen H).add_mem (swap_gen H (in_pairs.mp e.property).2.2.ne)
      ((gen H).smul_mem _ ((gen H).add_mem (row_gen H _) (row_gen H _)))

theorem coordinates (h : H.IsHadamard) (hn : n % 8 = 4) (a) (d t : Slots a) :
    code H a (generator H a d) t = if t = d then 1 else 0 := by
  rcases d with i | i | e
  · rcases t with j | j | b
    · simp [code,generator,col]
    · simp [code,generator,col]
    · simp [code,generator,form_col]
  · have ia := (mem_erase.mp i.property).1
    rcases t with j | j | b
    · simp [code,generator,row,Ne.symm ia]
    · simp [code,generator,row,Ne.symm ia]
    · simp [code,generator,form_row h hn]
  · obtain ⟨ia,ja,ij⟩ := in_pairs.mp e.property
    rcases t with k | k | b
    · simp [code,generator,edge,swap,row,Ne.symm ia,Ne.symm ja]
    · simp [code,generator,edge_at H _ _ _ _ ij.ne]
    · obtain ⟨_,qa,pq⟩ := in_pairs.mp b.property
      simp [code,generator,form_edge h hn ia ja ij qa pq]

theorem realize (h : H.IsHadamard) (hn : n % 8 = 4) (a : Fin n) (x : Slots a → F) :
    ∃ M ∈ gen H, code H a M = x := by
  refine ⟨∑ d, x d • generator H a d,?_,?_⟩
  · exact Submodule.sum_mem _ fun d _ => (gen H).smul_mem _ (generator_in H a d)
  · funext t
    simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
      coordinates h hn,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]

theorem generated (h : H.IsHadamard) (hn : n % 8 = 4) (a) : good H a = gen H := by
  have inc := (gen_span h).trans (span_good h hn a)
  refine le_antisymm ?_ inc
  intro M m
  obtain ⟨N,v,e⟩ := realize h hn a (code H a M)
  rwa [code_inj h hn a (inc v) m e] at v

theorem span_eq (h : H.IsHadamard) (hn : n % 8 = 4) : span H = gen H := by
  let a : Fin n := ⟨0,by omega⟩
  exact le_antisymm (by rw [← generated h hn a]; exact span_good h hn a) (gen_span h)

theorem criterion (h : H.IsHadamard) (g : Y.IsHadamard) (hn : n % 8 = 4) (a : Fin n) :
    diff H Y ∈ span H ↔ ∀ i j, D (diff H Y) i a ⬝ᵥ D (diff H Y) j a = 0 := by
  rw [span_eq h hn,← generated h hn a]
  exact diff_good h g hn

noncomputable def coordEquiv (h : H.IsHadamard) (hn : n % 8 = 4) (a : Fin n) :
    ↥(span H) ≃ₗ[F] (Slots a → F) :=
  LinearEquiv.ofBijective ((code H a).comp (span H).subtype)
    ⟨fun M N e => Subtype.ext (code_inj h hn a (span_good h hn a M.property)
      (span_good h hn a N.property) e),fun x => by
        obtain ⟨M,m,e⟩ := realize h hn a x
        exact ⟨⟨M,gen_span h m⟩,e⟩⟩

theorem pairs_card (a : Fin n) : 2 * (pairs a).card = (n-1)*(n-1) - (n-1) := by
  let E := ((univ.erase a).offDiag)
  have same : (E.filter fun x => x.1 < x.2).card = (E.filter fun x => ¬x.1 < x.2).card := by
    apply card_bij (fun x _ => x.swap)
    · intro x hx
      simp [E] at hx ⊢
      grind
    · intro x _ y _ eq
      simpa using congrArg Prod.swap eq
    · intro y hy
      refine ⟨y.swap,?_,by simp⟩
      simp [E] at hy ⊢
      grind
  have eq := card_filter_add_card_filter_not (s := E) fun x => x.1 < x.2
  rw [← same,← two_mul] at eq
  have e : E.card = (n-1)*(n-1) - (n-1) := by simp [E]
  exact eq.trans e

theorem dimension (h : H.IsHadamard) (hn : n % 8 = 4) :
    Module.finrank F ↥(span H) = n * (n+1) / 2 := by
  let a : Fin n := ⟨0,by omega⟩
  rw [(coordEquiv h hn a).finrank_eq,Module.finrank_fintype_fun_eq_card]
  simp [Slots]
  have e := pairs_card a
  have pos := a.isLt
  have c : n * (n+1) = 2 * (n + (n-1 + (pairs a).card)) := by
    obtain ⟨m,em⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have le : n-1 ≤ (n-1)*(n-1) := Nat.le_mul_self _
    have e' := Nat.add_sub_of_le le
    generalize (pairs a).card = k at *
    rw [em] at e e' ⊢
    simp only [Nat.add_sub_cancel,Nat.succ_eq_add_one] at *
    nlinarith
  omega

end Switch.Binary
