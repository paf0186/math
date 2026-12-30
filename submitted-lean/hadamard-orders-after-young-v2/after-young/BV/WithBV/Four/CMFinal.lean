/- Source: claude-review-four, Young/Review/CMFinal.lean. -/
import WithBV.Four.CMConv
import WithBV.Four.RepMain

/-!
# (eq:class) from (short) and Siegel-Walfisz

`classMass_of_short : ShortFour -> ClassMass`. The mass `σ` is the draft's
`λ(L-1) λ(q) λ(p) b(q/Q) ∫_p^{p+1} φ(Q log(qL/t)) dt`, and
`M0 = (1.01^2 - 1) X^2 log(7.01/7) I / (128 Q)` with `I = ∫ φ(s) e^{s/Q} ds`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- The class mass splits into the main term and the integrated error. -/
theorem class_decomp {X : ℝ} (hY : 10 ≤ Yof X) (hQ : 1000 ≤ X / Yof X) (hX : 500 ≤ X)
    (T : Finset ℕ) (c : (l : T) → ZMod l × ZMod l × ZMod l)
    (N rq : ℕ) (hrq : ∀ n : ℕ, n % N = rq % N ↔ (n % 8 = 3 ∧ ∀ l : T, (n : ZMod l) = (c l).2.1))
    (a : ℕ → ℝ) (ha : ∀ L, a L = if (L ∈ Ls8 (Yof X) ∧ ∀ l : T, (L : ZMod l) = (c l).1)
      then lam (L-1) else 0) :
    classSum X T c = Mk pB X N a 1 * ∑ p ∈ Pset X T (fun l => (c l).2.2), lam p * ((p:ℝ) + 1/2) +
      ∑ p ∈ Pset X T (fun l => (c l).2.2), lam p *
        ∫ s in (p:ℝ)..(p+1), (Sk bB pB X N rq a s - Mk pB X N a s) := by
  rw [lhs_eq hY hQ hX T c, ← rhs_eq hQ (by linarith) T c N rq hrq a ha, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp hp).1
  have p1 : X ≤ (p:ℝ) := Nat.ceil_le.mp h1
  have p2 : (p:ℝ) ≤ 1.01 * X := (Nat.le_floor_iff (by linarith)).mp h2
  have sub : Set.uIcc (p:ℝ) (p+1) ⊆ Set.Icc X (2*X) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have iE : IntervalIntegrable (fun s => Sk bB pB X N rq a s - Mk pB X N a s)
      MeasureTheory.volume (p:ℝ) (p+1) :=
    ((E_cont (by linarith) N rq a).mono sub).intervalIntegrable
  have iM : IntervalIntegrable (fun s => Mk pB X N a s) MeasureTheory.volume (p:ℝ) (p+1) := by
    have hc : Continuous (fun t : ℝ => t * Mk pB X N a 1) := continuous_id.mul continuous_const
    exact (hc.intervalIntegrable _ _).congr (fun s _ => by
      show s * Mk pB X N a 1 = Mk pB X N a s
      unfold Mk; ring)
  have e : ∫ s in (p:ℝ)..(p+1), Sk bB pB X N rq a s =
      (∫ s in (p:ℝ)..(p+1), Mk pB X N a s) +
        ∫ s in (p:ℝ)..(p+1), (Sk bB pB X N rq a s - Mk pB X N a s) := by
    rw [← intervalIntegral.integral_add iM iE]
    congr 1; funext s; ring
  rw [e, int_Mk]
  ring

/-- The main term against `M0/φ(d)^3`. -/
theorem main_close {X Y Q SL SP I φN D eL eP : ℝ} (hQY : Q * Y = X) (hQ : 0 < Q)
    (hD : 1 ≤ D) (hφ : φN = 4 * D) (hI : 0 ≤ I ∧ I ≤ 0.1) (heL : 0 ≤ eL) (heP : eP ≤ 0.9 * X^2)
    (hL : |SL - log (7.01/7) / φN| ≤ eL)
    (hP : |SP - (1.01^2 - 1) * X^2 / (2 * φN)| ≤ eP) :
    |1 / (Q * φN) * SL * I * SP - (1.01^2 - 1) * X^2 * log (7.01/7) * I / (2 * Q * 64) / D^3| ≤
      0.1 / Q * (eL * X^2 + eP) := by
  have φ1 : 4 ≤ φN := by rw [hφ]; linarith
  have φ0 : 0 < φN := by linarith
  have D0 : 0 < D := by linarith
  set ℓ0 := log (7.01/7) / φN
  set P0 := (1.01^2 - 1) * X^2 / (2 * φN)
  have l7 : 0 ≤ log (7.01/7:ℝ) := log_nonneg (by norm_num)
  have l71 : log (7.01/7:ℝ) ≤ 1 := by
    have := log_le_sub_one_of_pos (x := (7.01/7:ℝ)) (by norm_num); linarith
  have ℓ0b : 0 ≤ ℓ0 ∧ ℓ0 ≤ 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one φ0]; linarith
  have P0b : 0 ≤ P0 ∧ P0 ≤ 0.1 * X^2 := by
    refine ⟨by positivity, ?_⟩
    simp only [P0]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg X]
  have SPb : |SP| ≤ X^2 := by
    have := abs_sub_abs_le_abs_sub SP P0
    rw [abs_of_nonneg P0b.1] at this
    linarith
  have target : (1.01^2 - 1) * X^2 * log (7.01/7) * I / (2 * Q * 64) / D^3 =
      1 / (Q * φN) * ℓ0 * I * P0 := by
    simp only [ℓ0, P0]; rw [hφ]; field_simp; ring
  rw [target]
  have e : 1 / (Q * φN) * SL * I * SP - 1 / (Q * φN) * ℓ0 * I * P0 =
      (I / (Q * φN)) * ((SL - ℓ0) * SP + ℓ0 * (SP - P0)) := by ring
  rw [e, abs_mul]
  have k : |I / (Q * φN)| ≤ 0.1 / Q := by
    rw [abs_of_nonneg (by have := hI.1; positivity), div_le_div_iff₀ (by positivity) hQ]
    nlinarith [hI.2, hI.1]
  have m : |(SL - ℓ0) * SP + ℓ0 * (SP - P0)| ≤ eL * X^2 + eP := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ℓ0b.1]
    have := mul_le_mul hL SPb (abs_nonneg _) heL
    have := mul_le_mul ℓ0b.2 hP (abs_nonneg _) zero_le_one
    linarith
  calc |I / (Q * φN)| * |(SL - ℓ0) * SP + ℓ0 * (SP - P0)| ≤ 0.1 / Q * (eL * X^2 + eP) :=
        mul_le_mul k m (abs_nonneg _) (by positivity)

/-- The three error terms against `XY/(log X)^A`. -/
theorem final_ineq {X Y Q u CL CP CS : ℝ} (A : ℕ) (hQY : Q * Y = X) (hQ : 0 < Q) (hY : 0 < Y)
    (hu : 1 ≤ u) (hCL : 0 ≤ CL) (hCP : 0 ≤ CP) (hCS : 0 ≤ CS)
    (hbig : 0.1 * (CL + CP) + 0.04 + CS + 1 ≤ u) :
    0.1 / Q * (CL / u ^ (A+1) * X^2 + CP * X^2 / u ^ (A+1)) +
      (Y / u ^ (A+4) / 2 * (X / 50) * (2 * u) ^ 2 +
        1 / (2 * (Y / u ^ (A+4))) * (2 * X * (CS * Y^2 / u ^ (2*A+6)))) ≤ X * Y / u ^ A := by
  have u0 : 0 < u := by linarith
  set W := X * Y / u ^ A
  have X0 : 0 < X := by rw [← hQY]; positivity
  have W0 : 0 < W := by positivity
  have t1 : 0.1 / Q * (CL / u ^ (A+1) * X^2 + CP * X^2 / u ^ (A+1)) = 0.1 * (CL + CP) * W / u := by
    simp only [W]; rw [← hQY]; field_simp; ring
  have t2 : Y / u ^ (A+4) / 2 * (X / 50) * (2 * u) ^ 2 = 0.04 * W / u ^ 2 := by
    simp only [W]; field_simp; ring
  have t3 : 1 / (2 * (Y / u ^ (A+4))) * (2 * X * (CS * Y^2 / u ^ (2*A+6))) = CS * W / u ^ 2 := by
    simp only [W]; field_simp; ring
  rw [t1, t2, t3]
  have u2 : u ≤ u ^ 2 := by nlinarith
  have a1 : 0.04 * W / u ^ 2 ≤ 0.04 * W / u :=
    div_le_div_of_nonneg_left (by positivity) u0 u2
  have a2 : CS * W / u ^ 2 ≤ CS * W / u :=
    div_le_div_of_nonneg_left (by positivity) u0 u2
  have : 0.1 * (CL + CP) * W / u + 0.04 * W / u + CS * W / u ≤ W := by
    rw [← add_div, ← add_div, div_le_iff₀ u0]
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
/-- (eq:class) from (short) and Siegel-Walfisz. -/
theorem classMass_of_short (sh : ShortFour) : ClassMass := by
  set Ip := ∫ s, (pB : ℝ → ℝ) s
  have Ip0 : 0 < Ip := pB.integral_pos
  have l7 : 0 < log (7.01/7:ℝ) := log_pos (by norm_num)
  refine ⟨(1.01^2 - 1) * log (7.01/7) * Ip / 256, by positivity, fun A B => ?_⟩
  obtain ⟨CP, CP0, evP⟩ := SP_asymp (A+1) (B+4)
  obtain ⟨CL, CL0, evL⟩ := SL_asymp (A+1) (B+4)
  obtain ⟨CS, CS0, evS⟩ := sh 7 7.01 (by norm_num) (by norm_num) (by norm_num) bB bB_props.1
    bB_props.2.1 bB_props.2.2.1 bB_props.2.2.2.1 pB pB_props.1 pB_props.2.1 (2*A+6) (B+4)
    (by omega)
  filter_upwards [evP, evL, evS, ev_facts, tendsto_Yof.eventually (eventually_ge_atTop 1000),
    tendsto_log_atTop.eventually (eventually_ge_atTop (0.1 * (CL + CP) + 0.04 + CS + 2 * CP + 2))]
    with X hP hL hS hf hY1000 hlog
  obtain ⟨u1, Y1, hQ64, -, hYX, hQX, h80, Q1, -⟩ := hf
  set Y := Yof X
  set Q := X / Y
  set u := log X
  have Y0 : 0 < Y := by linarith
  have X0 : 0 < X := by linarith
  have QY : Q * Y = X := by simp only [Q]; field_simp
  have hQ1000 : 1000 ≤ Q := by nlinarith
  have hX1000 : 1000 ≤ X := by nlinarith
  have u2 : 2 ≤ u := by linarith
  set M0 := (1.01^2 - 1) * X^2 * log (7.01/7) * Iphi X / (2 * Q * 64)
  obtain ⟨I0, I1, I2⟩ := Iphi_bounds (X := X) (by linarith)
  refine ⟨sig X, M0, ?_, fun t _ => sig_bounds X t, ?_⟩
  · -- `M0 >> XY`
    have : X ^ 2 / Q = X * Y := by rw [← QY]; field_simp
    calc (1.01^2 - 1) * log (7.01/7) * Ip / 256 * X * Y
        = (1.01^2 - 1) * log (7.01/7) * (Ip / 2) / 128 * (X ^ 2 / Q) := by rw [this]; ring
      _ ≤ (1.01^2 - 1) * log (7.01/7) * Iphi X / 128 * (X ^ 2 / Q) := by gcongr
      _ = M0 := by simp only [M0]; field_simp; ring
  intro T hT hdT c hc
  obtain ⟨rq, hrq, cq⟩ := crt_class T hT 3 (fun l => (c l).2.1)
  obtain ⟨rp, hrp, cp⟩ := crt_class T hT 5 (fun l => (c l).2.2)
  obtain ⟨rm, hrm, cm⟩ := crt_class T hT 1 (fun l => (c l).1 - 1)
  set d := ∏ l ∈ T, l
  set N := 8 * d
  have d0 : 0 < d := Finset.prod_pos fun l hl => (hT l hl).1.pos
  haveI : NeZero N := ⟨by positivity⟩
  have copQ : Nat.Coprime rq N := cq (by norm_num) (fun l => (hc l).2.1)
  have copP : Nat.Coprime rp N := cp (by norm_num) (fun l => (hc l).1)
  have copM : Nat.Coprime rm N := cm (by norm_num) (fun l => (hc l).2.2)
  have Ncond : (N:ℝ) ≤ u ^ (B + 4) := by
    have : (N:ℝ) = 8 * ∏ l ∈ T, (l:ℝ) := by simp only [N, d]; push_cast; ring
    rw [this, pow_add]
    have : (8:ℝ) ≤ u ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) u2 4]
    have p0 : 0 ≤ ∏ l ∈ T, (l:ℝ) := by positivity
    nlinarith
  set aL : ℕ → ℝ := fun L => if (L ∈ Ls8 Y ∧ ∀ l : T, (L : ZMod l) = (c l).1) then lam (L-1) else 0
  have ha : ∀ L, aL L = if (L ∈ Ls8 Y ∧ ∀ l : T, (L : ZMod l) = (c l).1) then lam (L-1) else 0 :=
    fun L => rfl
  -- decomposition
  have dec := class_decomp (by linarith) hQ1000 (by linarith) T c N rq
    (fun n => by simpa using hrq n) aL ha
  have hsum : ∑ t ∈ (omega X).filter (fun t => ∀ l : T, res l t = c l), sig X t = classSum X T c := rfl
  rw [hsum, dec]
  -- the main term
  set SPs := ∑ p ∈ Pset X T (fun l => (c l).2.2), lam p * ((p:ℝ) + 1/2)
  set SLs := ∑ L ∈ range (⌊7.1 * Y⌋₊ + 1), aL L / L
  have hMk : Mk pB X N aL 1 = 1 / (Q * N.totient) * SLs * Iphi X := by
    unfold Mk Iphi; ring
  have eP := hP N Ncond (ZMod.unitOfCoprime rp copP)
  rw [ZMod.coe_unitOfCoprime, ← sumP_conv X T (fun l => (c l).2.2) N rp
    (fun n => by simpa using hrp n)] at eP
  have eL := hL N Ncond (ZMod.unitOfCoprime rm copM)
  rw [ZMod.coe_unitOfCoprime, ← sumL_conv hY1000 T (fun l => (c l).1) N rm
    (fun n => by simpa using hrm n) aL ha] at eL
  have hφ := totient_8d T hT
  set D := ∏ l ∈ T, ((l:ℝ) - 1)
  have hD : 1 ≤ D := one_le_prod_of fun l hl => by
    have : (2:ℝ) ≤ l := by exact_mod_cast (hT l hl).1.two_le
    linarith
  have hDp : ∏ l ∈ T, ((l:ℝ) - 1) ^ 3 = D ^ 3 := prod_pow _ _ _
  rw [hDp, hMk]
  have uA : 0 < u ^ (A+1) := by positivity
  have heP : CP * X^2 / u ^ (A+1) ≤ 0.9 * X^2 := by
    rw [div_le_iff₀ uA]
    have : u ≤ u ^ (A+1) := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ (A+1) := pow_le_pow_right₀ (by linarith) (by omega)
    have hu' : 2 * CP ≤ u ^ (A+1) := le_trans (by linarith) this
    nlinarith [mul_le_mul_of_nonneg_right hu' (sq_nonneg X), sq_nonneg X]
  have mc := main_close (Y := Y) (SL := SLs) (SP := SPs) (I := Iphi X) QY (by linarith) hD hφ
    ⟨I0, I1⟩ (by positivity) heP eL eP
  -- the error term
  set E : ℝ → ℝ := fun s => Sk bB pB X N rq aL s - Mk pB X N aL s
  have Esh := hS N (by omega) Ncond rq copQ aL (fun L => by
      simp only [aL]; split_ifs
      · exact lam_nonneg _
      · exact le_refl 0)
    (fun L => by
      simp only [aL]; split_ifs with h
      · have := (rng8 h.1).2
        have : lam (L-1) ≤ u := lam_le (by linarith) (by
          have : ((L-1:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
          linarith)
        nlinarith
      · positivity)
    (fun L h => by
      simp only [aL] at h; split_ifs at h with hh
      · exact ⟨(rng8 hh.1).1, (rng8 hh.1).2⟩
      · exact absurd rfl h)
  have sw := sq_le_weighted X0 E (E_cont X0 N rq aL)
  have Psub : Pset X T (fun l => (c l).2.2) ⊆ Icc ⌈X⌉₊ ⌊1.01 * X⌋₊ := filter_subset _ _
  have hlam : ∀ p ∈ Pset X T (fun l => (c l).2.2), lam p ≤ 2 * u := by
    intro p hp
    have h2 := (mem_Icc.mp (Psub hp)).2
    have p2 : (p:ℝ) ≤ 1.01 * X := (Nat.le_floor_iff (by linarith)).mp h2
    refine (lam_le (by linarith) p2).trans ?_
    rw [log_mul (by norm_num) X0.ne']
    have : log (1.01:ℝ) ≤ u := log_le_log (by norm_num) (by linarith)
    linarith
  have η0 : 0 < Y / u ^ (A+4) := by positivity
  have ea := err_amgm (by linarith) η0 E (E_cont X0 N rq aL) _ Psub hlam
  have cardP : ((Pset X T (fun l => (c l).2.2)).card : ℝ) ≤ X / 50 := by
    have h1 : (Pset X T (fun l => (c l).2.2)).card ≤ (Icc ⌈X⌉₊ ⌊1.01 * X⌋₊).card :=
      card_le_card Psub
    rw [Nat.card_Icc] at h1
    have a1 : X ≤ ⌈X⌉₊ := Nat.le_ceil X
    have b1 : (⌊1.01 * X⌋₊ : ℝ) ≤ 1.01 * X := Nat.floor_le (by linarith)
    have : ((⌊1.01 * X⌋₊ + 1 - ⌈X⌉₊ : ℕ) : ℝ) ≤ 0.01 * X + 1 := by
      rcases Nat.lt_or_ge (⌊1.01 * X⌋₊ + 1) ⌈X⌉₊ with h | h
      · rw [Nat.sub_eq_zero_of_le h.le]; simp; linarith
      · rw [Nat.cast_sub h]; push_cast; linarith
    have := (Nat.cast_le (α := ℝ)).mpr h1
    linarith
  have errB : |∑ p ∈ Pset X T (fun l => (c l).2.2), lam p * ∫ s in (p:ℝ)..(p+1), E s| ≤
      Y / u ^ (A+4) / 2 * (X / 50) * (2 * u) ^ 2 +
        1 / (2 * (Y / u ^ (A+4))) * (2 * X * (CS * Y^2 / u ^ (2*A+6))) := by
    refine ea.trans (add_le_add ?_ ?_)
    · gcongr
    · gcongr
      exact sw.trans (mul_le_mul_of_nonneg_left Esh (by positivity))
  have fin := final_ineq (Q := Q) (u := u) (CL := CL) (CP := CP) (CS := CS) A QY (by linarith) Y0
    (by linarith) CL0 CP0 CS0.le (by linarith)
  have tri := abs_add_le (1 / (Q * N.totient) * SLs * Iphi X * SPs -
      (1.01^2 - 1) * X^2 * log (7.01/7) * Iphi X / (2 * Q * 64) / D^3)
    (∑ p ∈ Pset X T (fun l => (c l).2.2), lam p * ∫ s in (p:ℝ)..(p+1), E s)
  have e1 : 1 / (Q * N.totient) * SLs * Iphi X * SPs +
      (∑ p ∈ Pset X T (fun l => (c l).2.2), lam p * ∫ s in (p:ℝ)..(p+1), E s) - M0 / D ^ 3 =
      (1 / (Q * N.totient) * SLs * Iphi X * SPs -
        (1.01^2 - 1) * X^2 * log (7.01/7) * Iphi X / (2 * Q * 64) / D^3) +
      ∑ p ∈ Pset X T (fun l => (c l).2.2), lam p * ∫ s in (p:ℝ)..(p+1), E s := by
    simp only [M0]; ring
  rw [e1]
  linarith

end Young.Review
