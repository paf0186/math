import Young.Twin

open Matrix
namespace Young

/-- Entries in {0, 1, -1} with square sum one have a unique nonzero entry. -/
private theorem twin_unique_unit {J : Type} [Fintype J] [DecidableEq J] {f : J → ℝ}
    {p : J → Prop} [DecidablePred p] (hf : ∀ j, f j = 0 ∨ f j ∈ unitary ℝ)
    (h : ∑ j, (if p j then (f j)^2 else 0) = 1) :
    ∃ c, p c ∧ f c ∈ unitary ℝ ∧ ∀ x, p x → x ≠ c → f x = 0 := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have hp : p c := by
    by_contra hn
    exact hc (if_neg hn)
  have hu : f c ∈ unitary ℝ := (hf c).resolve_left fun h0 => hc (by simp [h0])
  refine ⟨c, hp, hu, fun x hx hne => ?_⟩
  have sq : f c * f c = 1 := by simpa using hu.1
  have le := Finset.add_le_sum (s := Finset.univ)
    (f := fun j => if p j then (f j)^2 else 0)
    (fun j _ => by split <;> positivity)
    (Finset.mem_univ x) (Finset.mem_univ c) hne
  rw [h] at le
  simp only [hx, hp, if_true] at le
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by nlinarith) (sq_nonneg _))

private def twinCoeff (r a : Bool) : ℝ := if r && a then -1 else 1

private theorem twin_rows {ι : Type} {N b : ℕ} (P : Pairs ι N b) :
    ∃ A : Rows (ι × Bool) (2*N) b, ∀ x k, A.pos x k = P.pos x.1 k := by
  refine ⟨⟨fun x => P.pos x.1,
    fun x k => twinCoeff x.2 (P.owner x.1 k) * P.sign x.1 k, ?_, ?_⟩, fun _ _ => rfl⟩
  · intro x k
    apply Submonoid.mul_mem _ _ (P.unit x.1 k)
    unfold twinCoeff
    split <;> constructor <;> simp
  · rintro ⟨i,r⟩ ⟨j,s⟩ h
    dsimp only
    by_cases hij : i = j
    · subst j
      have sq (k) : P.sign i k * P.sign i k = 1 := by simpa using (P.unit i k).1
      have eq (k) : twinCoeff r (P.owner i k) * P.sign i k *
          (twinCoeff s (P.owner i k) * P.sign i k) =
          (if P.owner i k = false then (1 : ℝ) else 0) -
          (if P.owner i k = true then (1 : ℝ) else 0) := by
        cases r <;> cases s <;> cases P.owner i k <;> simp_all [twinCoeff]
      simp only [if_true, eq, Finset.sum_sub_distrib, P.weight, sub_self]
    · let f (a c : Bool) (k : Fin (2*N)) :=
        if P.owner i k = a ∧ P.owner j k = c ∧ P.pos i k = P.pos j k
        then P.sign i k * P.sign j k else 0
      have hz (a c) : ∑ k, f a c k = 0 := P.orth i j hij a c
      trans ∑ k, ∑ a : Bool, ∑ c : Bool, twinCoeff r a * twinCoeff s c * f a c k
      · apply Finset.sum_congr rfl
        intro k _
        cases hi : P.owner i k <;> cases hj : P.owner j k <;>
          by_cases he : P.pos i k = P.pos j k <;>
          simp [f, hi, hj, he] <;> ring
      · rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro a _
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, hz]

/-- A twin pattern finishes to rows whose positions agree on paired coordinates. -/
theorem Twin.finish {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]
    [DecidableEq L] {N b : ℕ} {seen : (I × Bool) → L × F4 → Prop} (pos : 0 < N)
    (rows : Fintype.card I = N*b) (labs : Fintype.card (L × F4) = 2*N)
    (pat : Twin N seen) (comp : ∀ i l, seen (i,true) l ↔ ¬ seen (i,false) l) :
    ∃ (A : Rows (Fin (2*N*b)) (2*N) b) (e : Fin (2*N) ≃ Fin N × Bool),
      ∀ i k, A.pos i (e.symm (k,true)) = A.pos i (e.symm (k,false)) := by
  classical
  obtain ⟨W, lab, flip, gram, unit, inc, inv, flab, fsq⟩ := pat
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have row (x y) : ∑ j, W x j * W y j = if x = y then (N : ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (I × Bool) (I × Bool) ℝ => M x y) gram
  have col (j) : ∑ x, (W x j)^2 = (N : ℝ) := by
    simpa [Matrix.mul_apply, pow_two] using
      congrArg (fun M : Matrix (I × Bool) (I × Bool) ℝ => M j j) (columnGram hN gram)
  -- each pair meets each label in one row
  have own (i l) : ∃ r, ∀ a, seen (i,a) l ↔ r = a := by
    by_cases h : seen (i,false) l
    · exact ⟨false, by simp [h, comp]⟩
    · exact ⟨true, by simp [h, comp]⟩
  choose owner howner using own
  have card (l) : Fintype.card {j // lab j = l} = b := by
    have key : ∑ x, ∑ j, (if lab j = l then (W x j)^2 else 0) = (N : ℝ) * b := by
      simp_rw [inc, Fintype.sum_prod_type, howner]
      simp [rows]
    rw [Finset.sum_comm] at key
    have inner (j) : ∑ x, (if lab j = l then (W x j)^2 else 0) =
        if lab j = l then (N : ℝ) else 0 := by
      split <;> simp [col]
    simp_rw [inner] at key
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm] at key
    rw [Fintype.card_subtype]
    exact_mod_cast mul_left_cancel₀ hN key
  have ent (i l) := twin_unique_unit (f := W (i, owner i l)) (p := fun j => lab j = l)
    (unit _) (by rw [inc, if_pos ((howner i l _).2 rfl)])
  choose c hc hu hz using ent
  have entry (i a x) : W (i,a) x =
      if owner i (lab x) = a ∧ c i (lab x) = x then W (i, owner i (lab x)) (c i (lab x))
      else 0 := by
    by_cases ha : owner i (lab x) = a
    · subst ha
      by_cases hx : c i (lab x) = x
      · simp [hx]
      · simp [hx, hz i (lab x) x rfl (Ne.symm hx)]
    · rw [if_neg fun h => ha h.1]
      have h0 := inc (i,a) (lab x)
      rw [if_neg fun h => ha ((howner i _ a).1 h),
        Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split <;> positivity)] at h0
      simpa using h0 x (Finset.mem_univ x)
  have byLabel (f : I × Bool → ℝ) : ∑ x, f x = ∑ l, ∑ x, if lab x = l then f x else 0 := by
    rw [Finset.sum_comm]
    simp
  -- flipping a column keeps its row and exchanges the two labels of a pair
  let tw (l : L × F4) : L × F4 := (l.1, flipBit l.2)
  have twtw (l) : tw (tw l) = l := by simp [tw, flipBit_twice]
  have labtw (j) : lab (flip j) = tw (lab j) := flab j
  have flipEq (j l) : lab (flip j) = tw l ↔ lab j = l := by
    rw [labtw]
    exact ⟨fun h => by rw [← twtw (lab j), h, twtw], fun h => by rw [h]⟩
  have seenTw (x l) : seen x (tw l) ↔ seen x l := by
    have h : ∑ j, (if lab j = tw l then (W x j)^2 else 0) =
        ∑ j, (if lab j = l then (W x j)^2 else 0) := by
      rw [← Equiv.sum_comp (inv.toPerm flip)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.Involutive.coe_toPerm, flipEq, fsq]
    rw [inc, inc] at h
    by_cases h1 : seen x (tw l) <;> by_cases h2 : seen x l <;> simp [h1, h2] at h ⊢
  have ownerTw (i l) : owner i (tw l) = owner i l :=
    (howner i (tw l) _).1 ((seenTw _ _).2 ((howner i l _).2 rfl))
  have cTw (i l) : c i (tw l) = flip (c i l) := by
    by_contra hne
    have h0 := hz i (tw l) (flip (c i l)) ((flipEq _ _).2 (hc i l)) (Ne.symm hne)
    have h1 := fsq (i, owner i l) (c i l)
    rw [ownerTw] at h0
    have h2 : W (i, owner i l) (c i l) * W (i, owner i l) (c i l) = 1 := by
      simpa using (hu i l).1
    rw [h0] at h1
    nlinarith
  -- number each fiber, reading the true labels through their false partners
  let g (l) : {j // lab j = l} ≃ Fin b := Fintype.equivFinOfCardEq (card l)
  let P (j) : Fin b := g (lab j) ⟨j, rfl⟩
  have P_eq (j l) (h : lab j = l) : P j = g l ⟨j, h⟩ := by subst h; rfl
  have Pinj (x y) (h : lab x = lab y) (hp : P x = P y) : x = y := by
    rw [P_eq x _ h, P_eq y _ rfl] at hp
    simpa using hp
  let bit (l : L × F4) : Bool := (bitIndex.symm l.2).2
  have bitTw (l) : bit (tw l) = !bit l := by simp [bit, tw, flipBit]
  let p (j) : Fin b := if bit (lab j) = true then P (flip j) else P j
  have pflip (j) : p (flip j) = p j := by
    simp only [p, labtw, bitTw, inv j]
    cases bit (lab j) <;> simp
  have pinj (x y) (h : lab x = lab y) : p x = p y ↔ x = y := by
    refine ⟨fun hp => ?_, fun hp => by rw [hp]⟩
    simp only [p, h] at hp
    split at hp
    · exact inv.injective (Pinj _ _ (by rw [labtw, labtw, h]) hp)
    · exact Pinj _ _ h hp
  have half : Fintype.card (L × Fin 2) = N := by
    simp only [Fintype.card_prod, Fintype.card_fin] at labs ⊢
    omega
  let e0 : Fin N ≃ L × Fin 2 := (Fintype.equivFinOfCardEq half).symm
  let E : Fin N × Bool ≃ L × F4 :=
    (e0.prodCongr (Equiv.refl Bool)).trans
      ((Equiv.prodAssoc L (Fin 2) Bool).trans ((Equiv.refl L).prodCongr bitIndex))
  have Etw (k) : E (k,true) = tw (E (k,false)) := by simp [E, tw, flipBit]
  let eb : Fin (2*N) ≃ Fin N × Bool :=
    (Fintype.equivFinOfCardEq (by simp [mul_comm])).symm
  let e : Fin (2*N) ≃ L × F4 := eb.trans E
  obtain ⟨S, hS⟩ : ∃ S : Pairs I N b, ∀ i k, S.pos i k = p (c i (e k)) := by
    refine ⟨⟨fun i k => owner i (e k), fun i k => p (c i (e k)),
      fun i k => W (i, owner i (e k)) (c i (e k)), fun i k => hu i (e k), ?_, ?_⟩,
      fun _ _ => rfl⟩
    · intro i a
      rw [Equiv.sum_comp e (fun l => if owner i l = a then (1 : ℝ) else 0)]
      have h := row (i,a) (i,a)
      rw [if_pos rfl, byLabel] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [← pow_two]
      rw [inc]
      simp only [howner]
    · intro i j hij a d
      simp only [fun k => pinj (c i (e k)) (c j (e k)) ((hc i _).trans (hc j _).symm)]
      rw [Equiv.sum_comp e (fun l => if owner i l = a ∧ owner j l = d ∧ c i l = c j l
        then W (i, owner i l) (c i l) * W (j, owner j l) (c j l) else 0)]
      have h := row (i,a) (j,d)
      rw [if_neg (by simp [hij]), byLabel] at h
      refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h
      rw [Finset.sum_eq_single (c i l)]
      · rw [if_pos (hc i l), entry i a, entry j d, hc i l]
        have sym : c j l = c i l ↔ c i l = c j l := eq_comm
        by_cases h1 : owner i l = a <;> by_cases h2 : owner j l = d <;>
          by_cases h3 : c i l = c j l <;> simp [h1, h2, h3, sym]
      · intro x _ hx
        split_ifs with hl
        · subst hl
          rw [entry i a, if_neg fun h => hx h.2.symm, zero_mul]
        · rfl
      · simp
  obtain ⟨A, hA⟩ := twin_rows S
  let r : Fin (2*N*b) ≃ I × Bool :=
    (Fintype.equivFinOfCardEq (by simp [rows]; ring)).symm
  refine ⟨⟨fun i => A.pos (r i), fun i => A.sign (r i), fun i => A.unit (r i),
    fun i j h => A.orth _ _ (r.injective.ne h)⟩, eb, fun i k => ?_⟩
  simp only [hA, hS]
  change p (c _ (E (eb (eb.symm (k,true))))) = p (c _ (E (eb (eb.symm (k,false)))))
  rw [eb.apply_symm_apply, eb.apply_symm_apply, Etw, cTw, pflip]

end Young
