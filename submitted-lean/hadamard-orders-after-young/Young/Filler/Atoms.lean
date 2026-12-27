/- Source: claude-six-products, Young/Six/Atoms.lean. -/
import Young.Filler.Defs

/-!
# Section 1: atom and joint bounds

`atomBound` and `jointBound` prove the two estimates of smaller-full.tex
Section 1 from the facts in `Basic`.  The proof follows the paper, with
the count of prime divisors at least `2^r` of an integer at most `X`
taken as `t/r` rather than `t`, which gives exponent `1/32` in place of
`.045`.
-/

open Real Finset

namespace Young.Filler.Setup
variable (σ : Setup)

section basic
variable {σ}

theorem mem_Ω {ω : ℕ × (Fin σ.k → ℕ)} : ω ∈ σ.Ω ↔ ω.1 ∈ σ.F ∧ ∀ i, ω.2 i ∈ σ.P := by
  simp [Ω, Pi, Fintype.mem_piFinset]

theorem card_Ω : σ.Ω.card = σ.F.card * σ.P.card ^ σ.k := by
  simp [Ω, Pi, Fintype.card_piFinset]

theorem P0_cast : (P0 σ.h σ.m : ℝ) = 2 ^ σ.r' := by simp [P0]

theorem P0_pos : 0 < P0 σ.h σ.m := by simp [P0]

theorem P_pos {p : ℕ} (hp : p ∈ σ.P) : 0 < p := (σ.prime p hp).pos

theorem atoms_b_pos (hb : σ.Basic) : 0 < σ.b := lt_trans P0_pos hb.P0_lt_b

theorem atoms_D0_pos (hb : σ.Basic) : 0 < σ.D0 :=
  lt_of_lt_of_le (by exact_mod_cast atoms_b_pos hb) hb.b_le_D0

theorem F_pos (hb : σ.Basic) {f : ℕ} (hf : f ∈ σ.F) : 0 < f := by
  have := (hb.F_mem f hf).1
  have := atoms_D0_pos hb
  exact_mod_cast (show (0 : ℝ) < f by linarith)

theorem X_eq_D0 (hb : σ.Basic) : X σ.h σ.m = σ.D0 * (σ.b : ℝ) ^ σ.k := by
  have : (0 : ℝ) < (σ.b : ℝ) ^ σ.k := pow_pos (by exact_mod_cast atoms_b_pos hb) _
  rw [D0, div_mul_cancel₀ _ this.ne']

theorem atoms_t_pos (hb : σ.Basic) : 0 < t σ.h σ.m := by linarith [hb.t_gt]

theorem r_pos (hb : σ.Basic) : (0 : ℝ) < σ.r' := by
  have := hb.r_ge; exact_mod_cast (show 0 < σ.r' by omega)

theorem atoms_X_pos (hb : σ.Basic) : 0 < X σ.h σ.m := by
  rw [hb.X_eq]; positivity

theorem card_P_pos (hb : σ.Basic) : 0 < σ.P.card := card_pos.mpr hb.P_nonempty

theorem card_F_pos (hb : σ.Basic) : 0 < σ.F.card := by
  have h1 := hb.F_card
  have h2 := atoms_D0_pos hb
  exact_mod_cast (show (0 : ℝ) < σ.F.card by linarith)

/-- Distinct primes of `P` dividing `z ≤ X` number at most `t/r`. -/
theorem primes_dvd_card (hb : σ.Basic) {z : ℕ} (hz : 0 < z) (hzX : (z : ℝ) ≤ X σ.h σ.m) :
    ((σ.P.filter (· ∣ z)).card : ℝ) * σ.r' ≤ t σ.h σ.m := by
  set S := σ.P.filter (· ∣ z)
  have hdvd : ∏ p ∈ S, p ∣ z := Finset.prod_primes_dvd z
    (fun p hp => (σ.prime p (mem_filter.1 hp).1).prime) (fun p hp => (mem_filter.1 hp).2)
  have hle : ∏ p ∈ S, p ≤ z := Nat.le_of_dvd hz hdvd
  have hlow : (P0 σ.h σ.m) ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => (σ.gt p (mem_filter.1 hp).1).le
  have key : ((2 : ℝ) ^ ((S.card : ℝ) * σ.r')) ≤ 2 ^ t σ.h σ.m := by
    rw [← hb.X_eq]
    calc (2 : ℝ) ^ ((S.card : ℝ) * σ.r') = ((P0 σ.h σ.m : ℕ) : ℝ) ^ S.card := by
          rw [P0_cast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_comm]
      _ ≤ z := by exact_mod_cast hlow.trans hle
      _ ≤ _ := hzX
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 key

theorem primes_dvd_card' (hb : σ.Basic) {z : ℕ} (hz : 0 < z) (hzX : (z : ℝ) ≤ X σ.h σ.m) :
    (σ.P.filter (· ∣ z)).card ≤ ⌊t σ.h σ.m / σ.r'⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ (r_pos hb)]
  exact primes_dvd_card hb hz hzX

end basic

section split
variable {σ}

/-- Indices of the prefix `p_1 ... p_l`. -/
noncomputable def headIdx (l : ℕ) : Finset (Fin σ.k) := univ.filter fun i => i.val < l
noncomputable def tailIdx (l : ℕ) : Finset (Fin σ.k) := univ.filter fun i => ¬ i.val < l
/-- The prime tuple with its first `l` entries replaced by zero. -/
noncomputable def mask (l : ℕ) (q : Fin σ.k → ℕ) : Fin σ.k → ℕ := fun i => if i.val < l then 0 else q i
noncomputable def head (l : ℕ) (q : Fin σ.k → ℕ) : ℕ := ∏ i ∈ headIdx (σ := σ) l, q i
noncomputable def tailP (l : ℕ) (q : Fin σ.k → ℕ) : ℕ := ∏ i ∈ tailIdx (σ := σ) l, q i

theorem card_headIdx {l : ℕ} (hl : l ≤ σ.k) : (headIdx (σ := σ) l).card = l := by
  rw [headIdx, Fin.card_filter_val_lt]; omega

theorem card_tailIdx {l : ℕ} (hl : l ≤ σ.k) : (tailIdx (σ := σ) l).card = σ.k - l := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin σ.k))) (fun i => i.val < l)
  rw [card_univ, Fintype.card_fin] at this
  have h2 := card_headIdx (σ := σ) hl
  rw [headIdx] at h2
  rw [tailIdx]; omega

theorem prod_split (l : ℕ) (q : Fin σ.k → ℕ) : ∏ i, q i = head l q * tailP l q := by
  rw [head, tailP, headIdx, tailIdx, prod_filter_mul_prod_filter_not]

theorem tailP_mask (l : ℕ) (q : Fin σ.k → ℕ) : tailP l (mask l q) = tailP l q := by
  apply prod_congr rfl
  intro i hi
  simp only [tailIdx, mem_filter] at hi
  simp [mask, hi.2]

theorem A_split (l : ℕ) (ω : ℕ × (Fin σ.k → ℕ)) :
    σ.A ω = ω.1 * head l ω.2 * tailP l ω.2 := by
  rw [A, prod_split l, mul_assoc]

theorem prod_ite_const (l c : ℕ) :
    ∏ i : Fin σ.k, (if i.val < l then c else 1) = c ^ (headIdx (σ := σ) l).card := by
  rw [prod_ite, prod_const_one, mul_one, prod_const, headIdx]

theorem A_le_X (hb : σ.Basic) {ω : ℕ × (Fin σ.k → ℕ)} (hω : ω ∈ σ.Ω) :
    (σ.A ω : ℝ) ≤ X σ.h σ.m := by
  obtain ⟨hF, hP⟩ := mem_Ω.1 hω
  rw [X_eq_D0 hb, A]
  push_cast
  apply mul_le_mul (hb.F_mem _ hF).2 _ (by positivity) (atoms_D0_pos hb).le
  have : ∏ i, ω.2 i ≤ σ.b ^ σ.k := by
    simpa using Finset.prod_le_pow_card univ ω.2 σ.b (fun i _ => σ.le _ (hP i))
  exact_mod_cast this

theorem tail_pos {l : ℕ} {q : Fin σ.k → ℕ} (hq : ∀ i, q i ∈ σ.P) : 0 < tailP l q :=
  prod_pos fun i _ => P_pos (hq i)

theorem head_pos {l : ℕ} {q : Fin σ.k → ℕ} (hq : ∀ i, q i ∈ σ.P) : 0 < head l q :=
  prod_pos fun i _ => P_pos (hq i)

/-- Given the masked tuple and the value `z` of the prefix product `F p_1 ... p_l`, there
are at most `(t/r)^l` points of `Ω`. -/
theorem head_count (hb : σ.Basic) {l : ℕ} (hl : l ≤ σ.k) (w : Fin σ.k → ℕ) (z : ℕ) :
    (σ.Ω.filter fun ω => mask l ω.2 = w ∧ ω.1 * head l ω.2 = z).card ≤
      ⌊t σ.h σ.m / σ.r'⌋₊ ^ l := by
  set S := σ.Ω.filter fun ω => mask l ω.2 = w ∧ ω.1 * head l ω.2 = z
  rcases S.eq_empty_or_nonempty with he | ⟨ω0, h0⟩
  · rw [he, card_empty]; exact Nat.zero_le _
  obtain ⟨hω0, -, hz⟩ := mem_filter.1 h0
  obtain ⟨hF0, hP0⟩ := mem_Ω.1 hω0
  have zpos : 0 < z := hz ▸ Nat.mul_pos (F_pos hb hF0) (head_pos hP0)
  have zX : (z : ℝ) ≤ X σ.h σ.m := by
    refine le_trans ?_ (A_le_X hb hω0)
    rw [A_split l, ← hz]
    exact_mod_cast Nat.le_mul_of_pos_right _ (tail_pos hP0)
  set Pz := σ.P.filter (· ∣ z)
  let T : Finset (Fin σ.k → ℕ) :=
    Fintype.piFinset fun i => if i.val < l then Pz else {w i}
  have hcard : T.card = Pz.card ^ l := by
    simp only [T, Fintype.card_piFinset, apply_ite Finset.card, card_singleton]
    rw [prod_ite_const, card_headIdx hl]
  calc S.card ≤ T.card := by
        apply card_le_card_of_injOn Prod.snd
        · intro ω hω
          obtain ⟨hω, hm, hz'⟩ := mem_filter.1 hω
          obtain ⟨-, hP⟩ := mem_Ω.1 hω
          simp only [T, mem_coe, Fintype.mem_piFinset]
          intro i
          split_ifs with hi
          · refine mem_filter.2 ⟨hP i, ?_⟩
            rw [← hz']
            exact Dvd.dvd.mul_left (dvd_prod_of_mem _ (by simp [headIdx, hi])) _
          · rw [← hm]; simp [mask, hi]
        · intro ω hω ω' hω' heq
          obtain ⟨hω, -, hz1⟩ := mem_filter.1 hω
          obtain ⟨hω', -, hz2⟩ := mem_filter.1 hω'
          have hp := head_pos (l := l) (mem_Ω.1 hω).2
          have : ω.1 = ω'.1 := by
            have e : ω.1 * head l ω.2 = ω'.1 * head l ω.2 := by
              rw [hz1, show ω.2 = ω'.2 from heq, hz2]
            exact Nat.eq_of_mul_eq_mul_right hp e
          exact Prod.ext this heq
    _ = Pz.card ^ l := hcard
    _ ≤ _ := Nat.pow_le_pow_left (primes_dvd_card' hb zpos zX) _

/-- Each fibre of the mask has at most `|F| |P|^l` points. -/
theorem fiber_card {l : ℕ} (hl : l ≤ σ.k) (w : Fin σ.k → ℕ) :
    (σ.Ω.filter fun ω => mask l ω.2 = w).card ≤ σ.F.card * σ.P.card ^ l := by
  let T : Finset (Fin σ.k → ℕ) :=
    Fintype.piFinset fun i => if i.val < l then σ.P else {w i}
  have hcard : T.card = σ.P.card ^ l := by
    simp only [T, Fintype.card_piFinset, apply_ite Finset.card, card_singleton]
    rw [prod_ite_const, card_headIdx hl]
  rw [← hcard, ← card_product]
  apply card_le_card
  intro ω hω
  obtain ⟨hω, hm⟩ := mem_filter.1 hω
  obtain ⟨hF, hP⟩ := mem_Ω.1 hω
  refine mem_product.2 ⟨hF, ?_⟩
  simp only [T, Fintype.mem_piFinset]
  intro i
  split_ifs with hi
  · exact hP i
  · rw [← hm]; simp [mask, hi]

end split

section atom
variable {σ}

theorem t_le_rpow (hb : σ.Basic) : t σ.h σ.m ≤ (2 : ℝ) ^ ((σ.r' : ℝ) / 64) := by
  rw [← Real.logb_le_iff_le_rpow (by norm_num) (atoms_t_pos hb)]
  have := hb.r_lo; linarith

/-- `(t/r) b ≤ 2^(r/32) |P|`. -/
theorem rho_le (hb : σ.Basic) :
    t σ.h σ.m / σ.r' * σ.b ≤ (2 : ℝ) ^ ((σ.r' : ℝ) / 32) * σ.P.card := by
  have ht := atoms_t_pos hb
  have hr := r_pos hb
  have hr404 : (404 : ℝ) ≤ σ.r' := by have := hb.r_ge; exact_mod_cast (by omega : 404 ≤ σ.r')
  have hP0 : (0 : ℝ) < P0 σ.h σ.m := by exact_mod_cast P0_pos
  have hcard := σ.card
  have hb2 : (σ.b : ℝ) ≤ 2 * P0 σ.h σ.m := by exact_mod_cast σ.b_le
  -- b ≤ 404 t |P|
  have h1 : (σ.b : ℝ) ≤ 404 * t σ.h σ.m * σ.P.card := by
    rw [div_le_iff₀ (by positivity)] at hcard
    nlinarith
  have h2 : t σ.h σ.m ^ 2 ≤ (2 : ℝ) ^ ((σ.r' : ℝ) / 32) := by
    calc t σ.h σ.m ^ 2 ≤ ((2 : ℝ) ^ ((σ.r' : ℝ) / 64)) ^ 2 :=
          pow_le_pow_left₀ ht.le (t_le_rpow hb) 2
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hPc : (0 : ℝ) ≤ σ.P.card := by positivity
  calc t σ.h σ.m / σ.r' * σ.b ≤ t σ.h σ.m / σ.r' * (404 * t σ.h σ.m * σ.P.card) := by
        gcongr
    _ = (404 / σ.r') * t σ.h σ.m ^ 2 * σ.P.card := by ring
    _ ≤ 1 * t σ.h σ.m ^ 2 * σ.P.card := by
        gcongr
        rw [div_le_one hr]; exact hr404
    _ ≤ _ := by rw [one_mul]; gcongr

theorem floor_le (hb : σ.Basic) : (⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) ≤ t σ.h σ.m / σ.r' :=
  Nat.floor_le (div_nonneg (atoms_t_pos hb).le (r_pos hb).le)

/-- `(t/r)^l b^l ≤ 2^(rl/32) |P|^l`. -/
theorem rho_pow (hb : σ.Basic) (l : ℕ) :
    (⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) ^ l * (σ.b : ℝ) ^ l ≤
      ((2 : ℝ) ^ ((σ.r' : ℝ) / 32)) ^ l * (σ.P.card : ℝ) ^ l := by
  rw [← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc (⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) * σ.b ≤ t σ.h σ.m / σ.r' * σ.b := by
        gcongr; exact floor_le hb
    _ ≤ _ := rho_le hb

theorem rpow_r_pow (l : ℕ) :
    ((2 : ℝ) ^ ((σ.r' : ℝ) / 32)) ^ l = (2 : ℝ) ^ ((σ.r' : ℝ) * l / 32) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf

theorem atom_card (hb : σ.Basic) (a : ℕ) :
    (σ.Ω.filter fun ω => σ.A ω = a).card ≤ ⌊t σ.h σ.m / σ.r'⌋₊ ^ σ.k := by
  have hk : headIdx (σ := σ) σ.k = univ := by
    ext i; simp [headIdx]
  refine le_trans (card_le_card ?_) (head_count hb le_rfl (fun _ => 0) a)
  intro ω hω
  obtain ⟨hω, he⟩ := mem_filter.1 hω
  refine mem_filter.2 ⟨hω, ?_, ?_⟩
  · ext i; simp [mask, i.isLt]
  · rw [← he, A, head, hk]

theorem atomBound (σ : Setup) (hb : σ.Basic) : σ.AtomBound := by
  intro a
  have ht := hb.t_gt
  have hX := hb.X_eq
  have hFc := hb.F_card
  have hD0 := atoms_D0_pos hb
  have hXD := X_eq_D0 hb
  have hbk : (0 : ℝ) < (σ.b : ℝ) ^ σ.k := pow_pos (by exact_mod_cast atoms_b_pos hb) _
  have hPk : (0 : ℝ) < (σ.P.card : ℝ) ^ σ.k := pow_pos (by exact_mod_cast card_P_pos hb) _
  have hF : (0 : ℝ) < σ.F.card := by exact_mod_cast card_F_pos hb
  set c := (σ.Ω.filter fun ω => σ.A ω = a).card
  set C := (⌊t σ.h σ.m / σ.r'⌋₊ : ℝ)
  have hc : (c : ℝ) ≤ C ^ σ.k := by
    have := atom_card hb a
    simp only [c, C]; exact_mod_cast this
  have hρ := rho_pow hb σ.k
  rw [rpow_r_pow] at hρ
  have hrk : (2 : ℝ) ^ ((σ.r' : ℝ) * σ.k / 32) ≤ 2 ^ (t σ.h σ.m / 32) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := hb.kr_le; linarith
  -- `3 * 2^(t/32) ≤ 2^(.05 t)`
  have h3 : 3 * (2 : ℝ) ^ (t σ.h σ.m / 32) ≤ (2 : ℝ) ^ (-0.95 * t σ.h σ.m) * 2 ^ t σ.h σ.m := by
    rw [← Real.rpow_add (by norm_num),
      show -0.95 * t σ.h σ.m + t σ.h σ.m = t σ.h σ.m / 32 + 0.01875 * t σ.h σ.m by ring,
      Real.rpow_add (by norm_num), mul_comm]
    gcongr
    calc (3 : ℝ) ≤ 2 ^ (2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hY : X σ.h σ.m ^ (-0.95 : ℝ) = (2 : ℝ) ^ (-0.95 * t σ.h σ.m) := by
    rw [hX, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [hY, prob, card_Ω, div_le_iff₀ (by push_cast; positivity)]
  push_cast
  -- c * 3 b^k ≤ 3 2^(t/32) |P|^k ≤ 2^(-.95t) X |P|^k ≤ 2^(-.95 t) 3 |F| b^k |P|^k
  have hXF : X σ.h σ.m ≤ 3 * σ.F.card * (σ.b : ℝ) ^ σ.k := by rw [hXD]; nlinarith
  have e1 : (c : ℝ) * (σ.b : ℝ) ^ σ.k ≤ 2 ^ (t σ.h σ.m / 32) * (σ.P.card : ℝ) ^ σ.k := by
    calc (c : ℝ) * (σ.b : ℝ) ^ σ.k ≤ C ^ σ.k * (σ.b : ℝ) ^ σ.k := by gcongr
      _ ≤ _ := hρ.trans (by gcongr)
  have hpos : (0 : ℝ) < 2 ^ (-0.95 * t σ.h σ.m) := by positivity
  have e2 : 3 * ((c : ℝ) * (σ.b : ℝ) ^ σ.k) ≤
      (2 : ℝ) ^ (-0.95 * t σ.h σ.m) * X σ.h σ.m * (σ.P.card : ℝ) ^ σ.k := by
    calc 3 * ((c : ℝ) * (σ.b : ℝ) ^ σ.k) ≤ 3 * (2 ^ (t σ.h σ.m / 32) * (σ.P.card : ℝ) ^ σ.k) := by
          gcongr
      _ = (3 * 2 ^ (t σ.h σ.m / 32)) * (σ.P.card : ℝ) ^ σ.k := by ring
      _ ≤ ((2 : ℝ) ^ (-0.95 * t σ.h σ.m) * 2 ^ t σ.h σ.m) * (σ.P.card : ℝ) ^ σ.k := by gcongr
      _ = _ := by rw [hX]
  have e3 : (2 : ℝ) ^ (-0.95 * t σ.h σ.m) * X σ.h σ.m * (σ.P.card : ℝ) ^ σ.k ≤
      (2 : ℝ) ^ (-0.95 * t σ.h σ.m) * (3 * σ.F.card * (σ.b : ℝ) ^ σ.k) * (σ.P.card : ℝ) ^ σ.k := by
    gcongr
  have := e2.trans e3
  have : 3 * (σ.b : ℝ) ^ σ.k * ((c : ℝ) - 2 ^ (-0.95 * t σ.h σ.m) * (σ.F.card * σ.P.card ^ σ.k))
      ≤ 0 := by nlinarith
  have := nonpos_of_mul_nonpos_right this (by positivity)
  linarith

end atom

section joint_lemmas

/-- Integers in an interval of length `ℓ`, pairwise congruent modulo `m`, number at most
`ℓ/m + 1`. -/
theorem card_le_of_modEq (S : Finset ℕ) {m : ℕ} (hm : 0 < m) (α ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hS : ∀ z ∈ S, α ≤ z ∧ (z : ℝ) ≤ α + ℓ) (hmod : ∀ z ∈ S, ∀ z' ∈ S, z ≡ z' [MOD m]) :
    (S.card : ℝ) ≤ ℓ / m + 1 := by
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero]; positivity
  set z0 := S.min' hne
  have hz0 : z0 ∈ S := S.min'_mem hne
  have hmin : ∀ z ∈ S, z0 ≤ z := fun z hz => S.min'_le z hz
  have hdvd : ∀ z ∈ S, m ∣ z - z0 := fun z hz =>
    (Nat.modEq_iff_dvd' (hmin z hz)).1 (hmod z0 hz0 z hz)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc (S.card : ℝ) ≤ ((range (⌊ℓ / m⌋₊ + 1)).card : ℝ) := by
        norm_cast
        apply card_le_card_of_injOn (fun z => (z - z0) / m)
        · intro z hz
          simp only [coe_range, Set.mem_Iio, Nat.lt_succ_iff]
          apply Nat.le_floor
          have h1 : (((z - z0) / m : ℕ) : ℝ) ≤ ((z - z0 : ℕ) : ℝ) / m := Nat.cast_div_le
          have h2 : ((z - z0 : ℕ) : ℝ) = (z : ℝ) - z0 := by
            rw [Nat.cast_sub (hmin z hz)]
          have h3 := hS z hz
          have h4 := (hS z0 hz0).1
          calc (((z - z0) / m : ℕ) : ℝ) ≤ ((z : ℝ) - z0) / m := h2 ▸ h1
            _ ≤ ℓ / m := by gcongr; linarith
        · intro z hz z' hz' he
          simp only at he
          have e1 := Nat.div_mul_cancel (hdvd z hz)
          have e2 := Nat.div_mul_cancel (hdvd z' hz')
          have := hmin z hz
          have := hmin z' hz'
          rw [he] at e1
          omega
    _ ≤ ℓ / m + 1 := by
        rw [card_range]; push_cast
        gcongr
        exact Nat.floor_le (by positivity)

theorem gcd_prod_dvd {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → ℕ) :
    Nat.gcd d (∏ i ∈ s, f i) ∣ ∏ i ∈ s, Nat.gcd d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (gcd_mul_dvd_mul_gcd d (f a) (∏ i ∈ s, f i)).trans (mul_dvd_mul_left _ ih)

theorem gcd_prod_le {ι : Type*} {d : ℕ} (hd : 0 < d) (s : Finset ι) (f : ι → ℕ) :
    Nat.gcd d (∏ i ∈ s, f i) ≤ ∏ i ∈ s, Nat.gcd d (f i) :=
  Nat.le_of_dvd (prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ hd) (gcd_prod_dvd d s f)

end joint_lemmas

section joint
variable {σ}

/-- The exponent used in place of the minimum: `min(1, x) ≤ x^.94`. -/
noncomputable def α : ℝ := 0.94

theorem min_le_rpow {x : ℝ} (hx : 0 ≤ x) : min 1 x ≤ x ^ α := by
  rcases le_total x 1 with h | h
  · exact (min_le_right _ _).trans (Real.self_le_rpow_of_le_one hx h (by norm_num [α]))
  · exact (min_le_left _ _).trans (Real.one_le_rpow h (by norm_num [α]))

/-- Sum over the primes of `gcd(d,p)^α`. -/
theorem gcd_moment (d : ℕ) :
    ∑ p ∈ σ.P, (Nat.gcd d p : ℝ) ^ α ≤
      σ.P.card + (σ.P.filter (· ∣ d)).card * (σ.b : ℝ) ^ α := by
  rw [← sum_filter_add_sum_filter_not σ.P (· ∣ d)]
  have h1 : ∑ p ∈ σ.P.filter (· ∣ d), (Nat.gcd d p : ℝ) ^ α ≤
      (σ.P.filter (· ∣ d)).card * (σ.b : ℝ) ^ α := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro p hp
    obtain ⟨hp, hpd⟩ := mem_filter.1 hp
    rw [Nat.gcd_eq_right hpd]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast σ.le p hp) (by norm_num [α])
  have h2 : ∑ p ∈ σ.P.filter (fun p => ¬ p ∣ d), (Nat.gcd d p : ℝ) ^ α ≤ σ.P.card := by
    calc _ = ∑ p ∈ σ.P.filter (fun p => ¬ p ∣ d), (1 : ℝ) := by
          apply sum_congr rfl
          intro p hp
          obtain ⟨hp, hpd⟩ := mem_filter.1 hp
          have : Nat.gcd d p = 1 :=
            Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (σ.prime p hp)).2 hpd)
          simp [this]
      _ ≤ σ.P.card := by
          rw [sum_const, nsmul_one]; exact_mod_cast card_filter_le _ _
  linarith

/-- `k (t/r) b^α ≤ |P|/2`. -/
theorem moment_small (hb : σ.Basic) :
    (σ.k : ℝ) * (t σ.h σ.m / σ.r') * (σ.b : ℝ) ^ α ≤ σ.P.card / 2 := by
  have ht := atoms_t_pos hb
  have hr := r_pos hb
  have hr2 : (808 : ℝ) ≤ (σ.r' : ℝ) ^ 2 := by
    have := hb.r_ge
    have : (690 : ℝ) ≤ σ.r' := by exact_mod_cast this
    nlinarith
  have hk : (σ.k : ℝ) ≤ t σ.h σ.m / σ.r' := by rw [le_div_iff₀ hr]; exact hb.kr_le
  have hP0 : (P0 σ.h σ.m : ℝ) = 2 ^ (σ.r' : ℝ) := by rw [P0_cast, Real.rpow_natCast]
  have hb2 : (σ.b : ℝ) ≤ 2 * 2 ^ (σ.r' : ℝ) := by rw [← hP0]; exact_mod_cast σ.b_le
  have hbα : (σ.b : ℝ) ^ α ≤ 2 * 2 ^ (0.94 * (σ.r' : ℝ)) := by
    calc (σ.b : ℝ) ^ α ≤ (2 * 2 ^ (σ.r' : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) hb2
          (by norm_num [α])
      _ = 2 ^ α * 2 ^ (0.94 * (σ.r' : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num),
            mul_comm (σ.r' : ℝ)]; rfl
      _ ≤ _ := by
          gcongr
          calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by norm_num [α])
            _ = 2 := Real.rpow_one 2
  -- t^3 ≤ 2^(.06 r)
  have ht3 : t σ.h σ.m ^ 3 ≤ (2 : ℝ) ^ (0.06 * (σ.r' : ℝ)) := by
    calc t σ.h σ.m ^ 3 ≤ ((2 : ℝ) ^ ((σ.r' : ℝ) / 64)) ^ 3 := pow_le_pow_left₀ ht.le (t_le_rpow hb) 3
      _ = (2 : ℝ) ^ (3 * (σ.r' : ℝ) / 64) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hcard := σ.card
  rw [hP0, div_le_iff₀ (by positivity)] at hcard
  have hsplit : (2 : ℝ) ^ (σ.r' : ℝ) = 2 ^ (0.94 * (σ.r' : ℝ)) * 2 ^ (0.06 * (σ.r' : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hA : (0 : ℝ) < 2 ^ (0.94 * (σ.r' : ℝ)) := by positivity
  set A := (2 : ℝ) ^ (0.94 * (σ.r' : ℝ))
  set B := (2 : ℝ) ^ (0.06 * (σ.r' : ℝ))
  set T := t σ.h σ.m
  set R := (σ.r' : ℝ)
  have hkT : (σ.k : ℝ) * (T / R) ≤ (T / R) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hk (by positivity)
  have hTR : (T / R) ^ 2 * 808 ≤ T ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg T]
  calc (σ.k : ℝ) * (T / R) * (σ.b : ℝ) ^ α ≤ (T / R) ^ 2 * (2 * A) := by
        gcongr
    _ ≤ σ.P.card / 2 := by
        rw [hsplit] at hcard
        -- (T/R)^2 * 2A * 2 * 202 T ≤ A * B ≤ |P| * 202 T
        have : (T / R) ^ 2 * (2 * A) * (2 * (202 * T)) ≤ A * B := by
          have : (T / R) ^ 2 * 808 * T ≤ T ^ 3 := by nlinarith
          nlinarith
        have h202 : (0 : ℝ) < 2 * (202 * T) := by positivity
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        nlinarith

end joint

section joint2
variable {σ}

theorem choose_l (hb : σ.Basic) {R : ℝ} (hR1 : 1 ≤ R) (hRX : R ≤ X σ.h σ.m) :
    ∃ l ≤ σ.k, R ≤ σ.D0 * (σ.b : ℝ) ^ l ∧ (P0 σ.h σ.m : ℝ) ^ l ≤ R := by
  have hex : ∃ l, R ≤ σ.D0 * (σ.b : ℝ) ^ l := ⟨σ.k, X_eq_D0 hb ▸ hRX⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (X_eq_D0 hb ▸ hRX), Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]; exact hR1
  obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlt : ¬ R ≤ σ.D0 * (σ.b : ℝ) ^ l' := Nat.find_min hex (by omega)
  push_neg at hlt
  rw [hl']
  have hP0b : (P0 σ.h σ.m : ℝ) ≤ σ.b := by exact_mod_cast hb.P0_lt_b.le
  calc (P0 σ.h σ.m : ℝ) ^ (l' + 1) ≤ (σ.b : ℝ) ^ (l' + 1) := by gcongr
    _ = (σ.b : ℝ) ^ l' * σ.b := pow_succ _ _
    _ ≤ (σ.b : ℝ) ^ l' * σ.D0 := by gcongr; exact hb.b_le_D0
    _ = σ.D0 * (σ.b : ℝ) ^ l' := mul_comm _ _
    _ ≤ R := hlt.le

theorem head_le (l : ℕ) {q : Fin σ.k → ℕ} (hq : ∀ i, q i ∈ σ.P) (hl : l ≤ σ.k) :
    head l q ≤ σ.b ^ l := by
  have := Finset.prod_le_pow_card (headIdx (σ := σ) l) q σ.b fun i _ => σ.le _ (hq i)
  rwa [card_headIdx hl] at this

/-- Sum over masked tuples of the product of `gcd(d, w_i)^α` over the tail. -/
theorem sum_G (l : ℕ) (hl : l ≤ σ.k) (d : ℕ) :
    ∑ w ∈ Fintype.piFinset (fun i : Fin σ.k => if i.val < l then ({0} : Finset ℕ) else σ.P),
        ∏ i ∈ tailIdx (σ := σ) l, (Nat.gcd d (w i) : ℝ) ^ α =
      (∑ p ∈ σ.P, (Nat.gcd d p : ℝ) ^ α) ^ (σ.k - l) := by
  set f : (i : Fin σ.k) → ℕ → ℝ := fun i x => if i.val < l then 1 else (Nat.gcd d x : ℝ) ^ α
  have e1 : ∀ w : Fin σ.k → ℕ, ∏ i ∈ tailIdx (σ := σ) l, (Nat.gcd d (w i) : ℝ) ^ α =
      ∏ i, f i (w i) := by
    intro w
    rw [tailIdx, prod_filter]
    apply prod_congr rfl; intro i _
    by_cases h : i.val < l <;> simp [f, h]
  rw [sum_congr rfl (fun w _ => e1 w), ← prod_univ_sum]
  have e2 : ∀ i : Fin σ.k, (∑ j ∈ (if i.val < l then ({0} : Finset ℕ) else σ.P), f i j) =
      if ¬ i.val < l then ∑ p ∈ σ.P, (Nat.gcd d p : ℝ) ^ α else 1 := by
    intro i; by_cases h : i.val < l <;> simp [f, h]
  rw [prod_congr rfl (fun i _ => e2 i), ← prod_filter]
  show ∏ i ∈ tailIdx (σ := σ) l, _ = _
  rw [prod_const, card_tailIdx hl]

/-- The value of the prefix `F p_1 ... p_l`. -/
noncomputable def pref (l : ℕ) (ω : ℕ × (Fin σ.k → ℕ)) : ℕ := ω.1 * head l ω.2

theorem A_pref (l : ℕ) {ω : ℕ × (Fin σ.k → ℕ)} {w : Fin σ.k → ℕ} (hm : mask l ω.2 = w) :
    σ.A ω = pref l ω * tailP l w := by
  rw [A_split l, ← tailP_mask l ω.2, hm]; rfl

/-- `X ≤ D0 b^l W / .99` for the tail product `W` of a tuple in `P^k`. -/
theorem tail_large (hb : σ.Basic) {l : ℕ} (hlk : l ≤ σ.k) {q : Fin σ.k → ℕ}
    (hq : ∀ i, q i ∈ σ.P) :
    0.99 * X σ.h σ.m ≤ σ.D0 * (σ.b : ℝ) ^ l * (tailP l q : ℝ) := by
  have hV := (hb.V_mem q (by simp [Pi, Fintype.mem_piFinset, hq])).1
  have hbk : (0 : ℝ) < (σ.b : ℝ) ^ σ.k := pow_pos (by exact_mod_cast atoms_b_pos hb) _
  rw [V, le_div_iff₀ hbk] at hV
  have hsplit : ∏ i, (q i : ℝ) = (head l q : ℝ) * (tailP l q : ℝ) := by
    rw [← Nat.cast_prod, prod_split l]; push_cast; ring
  have hh : (head l q : ℝ) ≤ (σ.b : ℝ) ^ l := by exact_mod_cast head_le l hq hlk
  rw [hsplit] at hV
  have h2 : 0.99 * (σ.b : ℝ) ^ σ.k ≤ (σ.b : ℝ) ^ l * (tailP l q : ℝ) :=
    hV.trans (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [X_eq_D0 hb]
  have hD0 := atoms_D0_pos hb
  nlinarith

/-- The prefix values in one mask fibre of the event lie in one progression modulo
`d/g` inside an interval of length `X/(LW)`, so there are at most `3 D0 b^l g/(dL)`. -/
theorem image_card (hb : σ.Basic) {a d : ℕ} {L y : ℝ} (hd0 : 0 < d) (hL : 1 ≤ L)
    {l : ℕ} (hlk : l ≤ σ.k) (hlR : (d : ℝ) * L ≤ σ.D0 * (σ.b : ℝ) ^ l)
    {w : Fin σ.k → ℕ} {ω0 : ℕ × (Fin σ.k → ℕ)} (hω0 : ω0 ∈ σ.Ω) (hm0 : mask l ω0.2 = w)
    (S : Finset ℕ)
    (hS : ∀ z ∈ S, ∃ ω ∈ σ.Ω, mask l ω.2 = w ∧ pref l ω = z ∧ σ.A ω ≡ a [MOD d] ∧
      y ≤ σ.A ω / X σ.h σ.m ∧ σ.A ω / X σ.h σ.m ≤ y + 1 / L) :
    (S.card : ℝ) ≤ 3 * (σ.D0 * (σ.b : ℝ) ^ l) * Nat.gcd d (tailP l w) / (d * L) := by
  obtain ⟨-, hP0⟩ := mem_Ω.1 hω0
  have hW : tailP l w = tailP l ω0.2 := by rw [← hm0, tailP_mask]
  have hW0 : 0 < tailP l w := hW ▸ tail_pos hP0
  have hWR : (0 : ℝ) < tailP l w := by exact_mod_cast hW0
  have hX := atoms_X_pos hb
  have hg0 : 0 < Nat.gcd d (tailP l w) := Nat.gcd_pos_of_pos_left _ hd0
  have hgR : (0 : ℝ) < Nat.gcd d (tailP l w) := by exact_mod_cast hg0
  have hm : 0 < d / Nat.gcd d (tailP l w) := Nat.div_pos (Nat.gcd_le_left _ hd0) hg0
  have hmR : ((d / Nat.gcd d (tailP l w) : ℕ) : ℝ) = d / Nat.gcd d (tailP l w) :=
    Nat.cast_div (Nat.gcd_dvd_left _ _) hgR.ne'
  have hL0 : (0 : ℝ) < L := by linarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hc := card_le_of_modEq S hm (y * X σ.h σ.m / tailP l w)
    (X σ.h σ.m / (L * tailP l w)) (by positivity) (by
      intro z hz
      obtain ⟨ω, -, hm, rfl, -, h1, h2⟩ := hS z hz
      rw [A_pref l hm] at h1 h2
      push_cast at h1 h2
      rw [le_div_iff₀ hX] at h1
      rw [div_le_iff₀ hX] at h2
      constructor
      · rw [div_le_iff₀ hWR]; linarith
      · have e : y * X σ.h σ.m / tailP l w + X σ.h σ.m / (L * tailP l w) =
            (y + 1 / L) * X σ.h σ.m / tailP l w := by field_simp
        rw [e, le_div_iff₀ hWR]; linarith) (by
      intro z hz z' hz'
      obtain ⟨ω, -, hm, rfl, h1, -⟩ := hS z hz
      obtain ⟨ω', -, hm', rfl, h2, -⟩ := hS z' hz'
      rw [A_pref l hm] at h1
      rw [A_pref l hm'] at h2
      exact Nat.ModEq.cancel_right_div_gcd hd0 (h1.trans h2.symm))
  rw [hmR] at hc
  have hXW := tail_large hb hlk hP0
  rw [← hW] at hXW
  have hXW' : X σ.h σ.m / tailP l w ≤ σ.D0 * (σ.b : ℝ) ^ l / 0.99 := by
    rw [div_le_div_iff₀ hWR (by norm_num)]; linarith
  have e : X σ.h σ.m / (L * tailP l w) / (d / Nat.gcd d (tailP l w)) =
      X σ.h σ.m / tailP l w * (Nat.gcd d (tailP l w) / (d * L)) := by
    field_simp
  rw [e] at hc
  have hQ : (1 : ℝ) ≤ σ.D0 * (σ.b : ℝ) ^ l * Nat.gcd d (tailP l w) / (d * L) := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ Nat.gcd d (tailP l w) := by exact_mod_cast hg0
    nlinarith [atoms_D0_pos hb, pow_pos (show (0 : ℝ) < σ.b by exact_mod_cast atoms_b_pos hb) l]
  have h1 : X σ.h σ.m / tailP l w * (Nat.gcd d (tailP l w) / (d * L)) ≤
      σ.D0 * (σ.b : ℝ) ^ l / 0.99 * (Nat.gcd d (tailP l w) / (d * L)) :=
    mul_le_mul_of_nonneg_right hXW' (by positivity)
  have e2 : σ.D0 * (σ.b : ℝ) ^ l / 0.99 * (Nat.gcd d (tailP l w) / (d * L)) =
      (100 / 99) * (σ.D0 * (σ.b : ℝ) ^ l * Nat.gcd d (tailP l w) / (d * L)) := by ring
  have e3 : 3 * (σ.D0 * (σ.b : ℝ) ^ l) * Nat.gcd d (tailP l w) / (d * L) =
      3 * (σ.D0 * (σ.b : ℝ) ^ l * Nat.gcd d (tailP l w) / (d * L)) := by ring
  rw [e3]
  linarith

set_option maxHeartbeats 1000000 in
/-- The bound on one mask fibre of the event in (1). -/
theorem fiber_bound (hb : σ.Basic) {a d : ℕ} {L y : ℝ} (hd0 : 0 < d) (hL : 1 ≤ L)
    {l : ℕ} (hlk : l ≤ σ.k) (hlR : (d : ℝ) * L ≤ σ.D0 * (σ.b : ℝ) ^ l)
    (hlow : (P0 σ.h σ.m : ℝ) ^ l ≤ d * L) (w : Fin σ.k → ℕ) :
    ((σ.Ω.filter fun ω => (σ.A ω ≡ a [MOD d] ∧ y ≤ σ.A ω / X σ.h σ.m ∧
        σ.A ω / X σ.h σ.m ≤ y + 1 / L) ∧ mask l ω.2 = w).card : ℝ) ≤
      (σ.F.card * (σ.P.card : ℝ) ^ l) * ((9 * ((d : ℝ) * L) ^ (-(31 / 32) : ℝ)) ^ α *
        ∏ i ∈ tailIdx (σ := σ) l, (Nat.gcd d (w i) : ℝ) ^ α) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd0
  have hR1 : (1 : ℝ) ≤ d * L := by nlinarith
  have hR0 : (0 : ℝ) < d * L := by linarith
  have hF : (0 : ℝ) < σ.F.card := by exact_mod_cast card_F_pos hb
  have hPc : (0 : ℝ) < σ.P.card := by exact_mod_cast card_P_pos hb
  have hFib : (0 : ℝ) < σ.F.card * (σ.P.card : ℝ) ^ l := by positivity
  have hκ : (0 : ℝ) ≤ 9 * ((d : ℝ) * L) ^ (-(31 / 32) : ℝ) := by positivity
  have hGnn : (0 : ℝ) ≤ ∏ i ∈ tailIdx (σ := σ) l, (Nat.gcd d (w i) : ℝ) ^ α :=
    prod_nonneg fun i _ => by positivity
  rcases (σ.Ω.filter fun ω => (σ.A ω ≡ a [MOD d] ∧ y ≤ σ.A ω / X σ.h σ.m ∧
        σ.A ω / X σ.h σ.m ≤ y + 1 / L) ∧ mask l ω.2 = w).eq_empty_or_nonempty with he | ⟨ω0, h0⟩
  · rw [he, card_empty, Nat.cast_zero]; positivity
  obtain ⟨hω0, -, hm0⟩ := mem_filter.1 h0
  generalize hEw : (σ.Ω.filter fun ω => (σ.A ω ≡ a [MOD d] ∧ y ≤ σ.A ω / X σ.h σ.m ∧
        σ.A ω / X σ.h σ.m ≤ y + 1 / L) ∧ mask l ω.2 = w) = Ew
  have memEw : ∀ ω ∈ Ew, ω ∈ σ.Ω ∧ (σ.A ω ≡ a [MOD d] ∧ y ≤ σ.A ω / X σ.h σ.m ∧
        σ.A ω / X σ.h σ.m ≤ y + 1 / L) ∧ mask l ω.2 = w := by
    intro ω hω; rw [← hEw] at hω; exact mem_filter.1 hω
  -- (a) at most the whole fibre
  have ha : (Ew.card : ℝ) ≤ σ.F.card * (σ.P.card : ℝ) ^ l := by
    have : Ew.card ≤ (σ.Ω.filter fun ω => mask l ω.2 = w).card :=
      card_le_card fun ω hω => mem_filter.2 ⟨(memEw ω hω).1, (memEw ω hω).2.2⟩
    exact_mod_cast this.trans (fiber_card hlk w)
  -- (b) count by prefix value
  have hb' : Ew.card ≤ ⌊t σ.h σ.m / σ.r'⌋₊ ^ l * (Ew.image (pref l)).card := by
    apply card_le_mul_card_image
    intro z _
    refine le_trans (card_le_card ?_) (head_count hb hlk w z)
    intro ω hω
    obtain ⟨hωE, hz⟩ := mem_filter.1 hω
    exact mem_filter.2 ⟨(memEw ω hωE).1, (memEw ω hωE).2.2, hz⟩
  -- (c) prefix values
  have hc := image_card hb hd0 hL hlk hlR hω0 hm0 (Ew.image (pref l)) (by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hz
    obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := memEw ω hω
    exact ⟨ω, h1, h5, rfl, h2, h3, h4⟩)
  generalize hg : Nat.gcd d (tailP l w) = g at hc
  have hg1 : (1 : ℝ) ≤ g := by
    rw [← hg]; exact_mod_cast Nat.gcd_pos_of_pos_left _ hd0
  -- (d) `C^l * 3 D0 b^l / (dL) ≤ 9 (dL)^(-31/32) |F| |P|^l`
  have hρ := rho_pow hb l
  rw [rpow_r_pow] at hρ
  have h2R : (2 : ℝ) ^ ((σ.r' : ℝ) * l / 32) ≤ ((d : ℝ) * L) ^ (1 / 32 : ℝ) := by
    rw [show (σ.r' : ℝ) * l / 32 = ((σ.r' : ℝ) * l) * (1 / 32) by ring,
      Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [Real.rpow_mul (by norm_num)]
    simp only [Real.rpow_natCast]
    rw [← P0_cast]; exact hlow
  have i3 : ((d : ℝ) * L) ^ (1 / 32 : ℝ) = ((d : ℝ) * L) ^ (-(31 / 32) : ℝ) * (d * L) := by
    rw [← Real.rpow_add_one hR0.ne']; norm_num
  have i1 : (⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) ^ l * (σ.b : ℝ) ^ l ≤
      ((d : ℝ) * L) ^ (-(31 / 32) : ℝ) * (d * L) * (σ.P.card : ℝ) ^ l := by
    rw [← i3]; exact hρ.trans (by gcongr)
  have i2 : σ.D0 ≤ 3 * σ.F.card := by linarith [hb.F_card]
  have hu : (⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) ^ l * (3 * (σ.D0 * (σ.b : ℝ) ^ l) * g / (d * L)) ≤
      (σ.F.card * (σ.P.card : ℝ) ^ l) * (9 * ((d : ℝ) * L) ^ (-(31 / 32) : ℝ) * g) := by
    rw [show (⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) ^ l * (3 * (σ.D0 * (σ.b : ℝ) ^ l) * g / (d * L)) =
        3 * σ.D0 * g * ((⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) ^ l * (σ.b : ℝ) ^ l) / (d * L) by ring,
      div_le_iff₀ hR0]
    have hD0 := atoms_D0_pos hb
    calc 3 * σ.D0 * g * ((⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) ^ l * (σ.b : ℝ) ^ l)
        ≤ 3 * (3 * σ.F.card) * g *
          (((d : ℝ) * L) ^ (-(31 / 32) : ℝ) * (d * L) * (σ.P.card : ℝ) ^ l) := by
          have hg0' : (0 : ℝ) ≤ g := by linarith
          have hCb : (0 : ℝ) ≤ (⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) ^ l * (σ.b : ℝ) ^ l := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hg0') i1 hCb
            (by positivity)
      _ = _ := by ring
  -- (e) combine with `min(1, x) ≤ x^α`
  have hcount : (Ew.card : ℝ) ≤ (σ.F.card * (σ.P.card : ℝ) ^ l) *
      (9 * ((d : ℝ) * L) ^ (-(31 / 32) : ℝ) * g) := by
    calc (Ew.card : ℝ) ≤ (⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) ^ l * (Ew.image (pref l)).card := by
          exact_mod_cast hb'
      _ ≤ (⌊t σ.h σ.m / σ.r'⌋₊ : ℝ) ^ l * (3 * (σ.D0 * (σ.b : ℝ) ^ l) * g / (d * L)) := by
          gcongr
      _ ≤ _ := hu
  have hgG : (g : ℝ) ^ α ≤ ∏ i ∈ tailIdx (σ := σ) l, (Nat.gcd d (w i) : ℝ) ^ α := by
    have : g ≤ ∏ i ∈ tailIdx (σ := σ) l, Nat.gcd d (w i) := hg ▸ gcd_prod_le hd0 _ _
    rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num [α])
    exact_mod_cast this
  have hκg : 0 ≤ 9 * ((d : ℝ) * L) ^ (-(31 / 32) : ℝ) * g := by positivity
  have hmin : (Ew.card : ℝ) ≤ (σ.F.card * (σ.P.card : ℝ) ^ l) *
      min 1 (9 * ((d : ℝ) * L) ^ (-(31 / 32) : ℝ) * g) := by
    rw [mul_min_of_nonneg _ _ hFib.le, mul_one]; exact le_min ha hcount
  refine hmin.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hFib.le
  calc min 1 (9 * ((d : ℝ) * L) ^ (-(31 / 32) : ℝ) * g)
      ≤ (9 * ((d : ℝ) * L) ^ (-(31 / 32) : ℝ) * g) ^ α := min_le_rpow hκg
    _ = (9 * ((d : ℝ) * L) ^ (-(31 / 32) : ℝ)) ^ α * (g : ℝ) ^ α :=
        Real.mul_rpow hκ (by positivity)
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
theorem jointBound (σ : Setup) (hb : σ.Basic) : σ.JointBound := by
  intro a d L y hd hL hR
  have hd0 : 0 < d := hd
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR1 : (1 : ℝ) ≤ d * L := by nlinarith
  have hR0 : (0 : ℝ) < d * L := by linarith
  have hX1 : 1 ≤ X σ.h σ.m := by
    rw [hb.X_eq]; exact Real.one_le_rpow (by norm_num) (atoms_t_pos hb).le
  have hRX : (d : ℝ) * L ≤ X σ.h σ.m := hR.trans (by
    calc X σ.h σ.m ^ (0.9 : ℝ) ≤ X σ.h σ.m ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X σ.h σ.m := Real.rpow_one _)
  obtain ⟨l, hlk, hlR, hlow⟩ := choose_l hb hR1 hRX
  have hF : (0 : ℝ) < σ.F.card := by exact_mod_cast card_F_pos hb
  have hPc : (0 : ℝ) < σ.P.card := by exact_mod_cast card_P_pos hb
  rw [prob]
  have hmaps : ∀ ω ∈ σ.Ω.filter (fun ω => σ.A ω ≡ a [MOD d] ∧ y ≤ σ.A ω / X σ.h σ.m ∧
      σ.A ω / X σ.h σ.m ≤ y + 1 / L),
      mask l ω.2 ∈ Fintype.piFinset
        (fun i : Fin σ.k => if i.val < l then ({0} : Finset ℕ) else σ.P) := by
    intro ω hω
    obtain ⟨-, hP⟩ := mem_Ω.1 (mem_filter.1 hω).1
    simp only [Fintype.mem_piFinset, mask]
    intro i; split_ifs <;> simp [hP i]
  have hsum := card_eq_sum_card_fiberwise (f := fun ω : ℕ × (Fin σ.k → ℕ) => mask l ω.2)
    (fun ω hω => hmaps ω hω)
  simp only [filter_filter] at hsum
  generalize hκdef : 9 * ((d : ℝ) * L) ^ (-(31 / 32) : ℝ) = κ
  have hκ : 0 ≤ κ := by rw [← hκdef]; positivity
  have hper := fun w => fiber_bound hb (a := a) (y := y) hd0 hL hlk hlR hlow w
  rw [hκdef] at hper
  generalize hFdef : (σ.F.card : ℝ) * (σ.P.card : ℝ) ^ l = Fib at hper
  -- sum over fibres
  have hE : ((σ.Ω.filter (fun ω => σ.A ω ≡ a [MOD d] ∧ y ≤ σ.A ω / X σ.h σ.m ∧
      σ.A ω / X σ.h σ.m ≤ y + 1 / L)).card : ℝ) ≤
      Fib * κ ^ α * (∑ p ∈ σ.P, (Nat.gcd d p : ℝ) ^ α) ^ (σ.k - l) := by
    rw [hsum]; push_cast
    rw [← sum_G l hlk d, mul_sum]
    exact sum_le_sum fun w _ => (hper w).trans (le_of_eq (by ring))
  -- the gcd moment
  have hdX : (d : ℝ) ≤ X σ.h σ.m := by
    calc (d : ℝ) ≤ d * L := by nlinarith
      _ ≤ X σ.h σ.m := hRX
  have hcd : ((σ.P.filter (· ∣ d)).card : ℝ) ≤ t σ.h σ.m / σ.r' := by
    rw [le_div_iff₀ (r_pos hb)]; exact primes_dvd_card hb hd0 hdX
  generalize hxdef : t σ.h σ.m / σ.r' * (σ.b : ℝ) ^ α / σ.P.card = x
  have hx0 : 0 ≤ x := by rw [← hxdef]; have := atoms_t_pos hb; have := r_pos hb; positivity
  have hS : ∑ p ∈ σ.P, (Nat.gcd d p : ℝ) ^ α ≤ σ.P.card * (1 + x) := by
    refine (gcd_moment d).trans ?_
    rw [← hxdef, mul_add, mul_one, mul_div_cancel₀ _ hPc.ne']
    gcongr
  have hkx : (σ.k : ℝ) * x ≤ 1 / 2 := by
    have := moment_small hb
    rw [← hxdef, show (σ.k : ℝ) * (t σ.h σ.m / σ.r' * (σ.b : ℝ) ^ α / σ.P.card) =
      (σ.k : ℝ) * (t σ.h σ.m / σ.r') * (σ.b : ℝ) ^ α / σ.P.card by ring, div_le_iff₀ hPc]
    linarith
  have hpow : (1 + x) ^ (σ.k - l) ≤ 2 := by
    calc (1 + x) ^ (σ.k - l) ≤ (1 + x) ^ σ.k :=
          pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
      _ ≤ (Real.exp x) ^ σ.k := by
          gcongr; linarith [Real.add_one_le_exp x]
      _ = Real.exp (σ.k * x) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hkx
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log (by norm_num)
  have hSpow : (∑ p ∈ σ.P, (Nat.gcd d p : ℝ) ^ α) ^ (σ.k - l) ≤
      2 * (σ.P.card : ℝ) ^ (σ.k - l) := by
    calc _ ≤ ((σ.P.card : ℝ) * (1 + x)) ^ (σ.k - l) :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hS _
      _ = (σ.P.card : ℝ) ^ (σ.k - l) * (1 + x) ^ (σ.k - l) := mul_pow _ _ _
      _ ≤ (σ.P.card : ℝ) ^ (σ.k - l) * 2 := by gcongr
      _ = _ := mul_comm _ _
  -- final constant
  have hfin : 2 * κ ^ α ≤ 18 * ((d : ℝ) * L) ^ (-0.89 : ℝ) := by
    rw [← hκdef, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hR0.le]
    have i1 : (9 : ℝ) ^ α ≤ 9 := by
      calc (9 : ℝ) ^ α ≤ 9 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by norm_num [α])
        _ = 9 := Real.rpow_one 9
    have i2 : ((d : ℝ) * L) ^ (-(31 / 32) * α : ℝ) ≤ ((d : ℝ) * L) ^ (-0.89 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num [α])
    have : (0 : ℝ) ≤ ((d : ℝ) * L) ^ (-(31 / 32) * α : ℝ) := by positivity
    nlinarith
  rw [card_Ω, div_le_iff₀ (by push_cast; positivity)]
  push_cast
  have hk : (σ.P.card : ℝ) ^ σ.k = (σ.P.card : ℝ) ^ l * (σ.P.card : ℝ) ^ (σ.k - l) := by
    rw [← pow_add, Nat.add_sub_cancel' hlk]
  have hFib0 : 0 ≤ Fib := by rw [← hFdef]; positivity
  calc _ ≤ Fib * κ ^ α * (2 * (σ.P.card : ℝ) ^ (σ.k - l)) :=
        hE.trans (by gcongr)
    _ = (2 * κ ^ α) * (σ.F.card * (σ.P.card : ℝ) ^ σ.k) := by rw [hk, ← hFdef]; ring
    _ ≤ 18 * ((d : ℝ) * L) ^ (-0.89 : ℝ) * (σ.F.card * (σ.P.card : ℝ) ^ σ.k) := by gcongr

end joint2

end Young.Filler.Setup
