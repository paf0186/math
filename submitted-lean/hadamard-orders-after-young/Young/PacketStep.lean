import Mathlib.Analysis.SpecialFunctions.Log.Base
import Young.Limits
import Young.BasePacket

open ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
namespace Young.Explicit

def WeakAt (w j : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n < 2^(bits j) →
    ∃ e : ℕ, (e:ℝ) ≤ delta j * (n.log2+1) ∧ PacketAt w (2^e*n)

abbrev Weak (j : ℕ) := WeakAt (W j) j

theorem delta_bounds (j : ℕ) : 0.01 ≤ delta j ∧ delta j < 0.02 := by
  unfold delta
  have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)
  have u := one_div_le_one_div_of_le zero_lt_one h
  have v : 0 < 1/(2:ℝ)^j := by positivity
  constructor <;> linarith

set_option exponentiation.threshold 4000 in
theorem weak_zero : Weak 0 := by
  intro n hn h
  have le : n.log2 + 1 ≤ 3900 := (Nat.log2_lt hn.ne').mpr h
  obtain ⟨e,he,pa⟩ := basePacket le hn ((Nat.log2_lt hn.ne').mp (by omega))
  refine ⟨e,?_,pa⟩
  have hr : (e:ℝ)*300 ≤ n.log2+1 := by exact_mod_cast (show e*300 ≤ n.log2+1 by omega)
  norm_num [delta]
  linarith

theorem weakProduct {w j : ℕ} (weak : WeakAt w j) (L : List ℕ)
    (hne : L ≠ []) (good : ∀ a ∈ L, 0 < a ∧ a < 2^(bits j)) :
    0 < L.prod ∧ ∃ e : ℕ, (e:ℝ)+1 ≤ delta j * (L.prod.log2 + (L.length:ℝ)) + L.length ∧
      PacketAt w (2^e*L.prod) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨ap,al⟩ := good a (by simp)
    obtain ⟨i,hi,pa⟩ := weak a ap al
    by_cases nil : L = []
    · subst L
      simp only [List.prod_cons,List.prod_nil,mul_one,List.length_cons,List.length_nil,
        zero_add,Nat.cast_one]
      exact ⟨ap,i,by linarith,pa⟩
    obtain ⟨lp,k,hk,pl⟩ := ih nil (fun b hb => good b (by simp [hb]))
    rw [List.prod_cons,List.length_cons]
    refine ⟨Nat.mul_pos ap lp,i+k+1,?_,?_⟩
    · have log : a.log2 + L.prod.log2 ≤ (a*L.prod).log2 := by
        apply (Nat.le_log2 (Nat.mul_pos ap lp).ne').mpr
        rw [pow_add]
        exact Nat.mul_le_mul ((Nat.le_log2 ap.ne').mp le_rfl) ((Nat.le_log2 lp.ne').mp le_rfl)
      have r : (a.log2:ℝ) + L.prod.log2 ≤ (a*L.prod).log2 := by exact_mod_cast log
      have dp : 0 ≤ delta j := by linarith [(delta_bounds j).1]
      push_cast
      linarith only [hi,hk,mul_le_mul_of_nonneg_left r dp]
    · convert packetAt_product pa pl using 1
      rw [pow_succ,pow_add]
      ring

theorem packetSum {w E : ℕ} (wp : 1 ≤ w) (L : List ℕ) (ne : L ≠ [])
    (ok : ∀ a ∈ L, PacketAt w (2^E*a)) :
    PacketAt (L.length*(w+1)-1) (2^(E+1)*L.sum) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    have pa := ok a (by simp)
    by_cases nil : L = []
    · subst L
      simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,add_zero,
        zero_add,one_mul,Nat.add_sub_cancel]
      rw [pow_succ',mul_assoc]
      simpa using packetAt_product (packetAt_widen wp packetAt_unit) pa
    have prev := ih nil (fun x hx => ok x (by simp [hx]))
    have pos := List.length_pos_iff.mpr nil
    have cost : 0 < L.length*(w+1) := by positivity
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,
      show 2^(E+1)*(a+L.sum) = 2*(2^E*a)+2^(E+1)*L.sum by ring]
    exact packetAt_widen (by omega) (packetAt_insert pa prev)

/-- The products supplied by Section 2 at the bit limits used in Section 3. -/
def Products (count : ℕ) : Prop :=
  ∀ j n : ℕ, 0 < n → bits j < n.log2+1 → n.log2+1 ≤ bits (j+1) →
    ∃ (k : ℕ) (t r : ℝ) (L : List (List ℕ)),
      (((n.log2+1:ℕ):ℝ)-3)/2 < t ∧ 2*t < ((n.log2+1:ℕ):ℝ) ∧
      64*Real.logb 2 t ≤ r ∧ (k:ℝ)*r ≤ t ∧
      L.length = count ∧ (L.map List.prod).sum = n ∧
      ∀ l ∈ L, l.length = 2*k+2 ∧ l.prod ≤ n ∧ ∀ a ∈ l, 0 < a ∧ a < 2^(bits j)

abbrev SixProducts := Products 6

theorem W_lower (j : ℕ) : 1491 ≤ W j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [W]; omega

theorem weakStepAt {j w v count : ℕ} (wp : 1 ≤ w) (weak : WeakAt w j)
    (input : Products count) (incCost : w ≤ v) (room : count*(w+1)-1 ≤ v)
    (positive : 0 < count)
    (step : ∀ (s k : ℕ) (t r : ℝ), bits j < s → ((s:ℝ)-3)/2 < t → 2*t < s →
      64*Real.logb 2 t ≤ r → (k:ℝ)*r ≤ t →
      delta j * ((s:ℝ)+(2*k+2)) + (2*k+2) ≤ delta (j+1)*s) : WeakAt v (j+1) := by
  intro n hn lim
  by_cases small : n.log2+1 ≤ bits j
  · obtain ⟨e,he,pa⟩ := weak n hn ((Nat.log2_lt hn.ne').mp small)
    have inc : delta j ≤ delta (j+1) := by
      unfold delta
      have h := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^j)
        (pow_le_pow_right₀ (by norm_num) (show j ≤ j+1 by omega))
      linarith
    exact ⟨e,he.trans (mul_le_mul_of_nonneg_right inc (by positivity)),
      packetAt_widen incCost pa⟩
  obtain ⟨k,t,r,L,ht,ht',hr,hk,len,total,ok⟩ :=
    input j n hn (by omega) ((Nat.log2_lt hn.ne').mpr lim)
  have bound := step _ k t r (by exact Nat.lt_of_not_ge small) ht ht' hr hk
  push_cast at bound
  let E := ⌊delta (j+1) * (n.log2+1)⌋₊
  have term (a : ℕ) (ha : a ∈ L.map List.prod) :
      1 ≤ E ∧ PacketAt (w) (2^(E-1)*a) := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    obtain ⟨size,le,good⟩ := ok l hl
    obtain ⟨lp,e,he,pa⟩ := weakProduct weak l (List.length_pos_iff.mp (by omega)) good
    have lg : l.prod.log2 ≤ n.log2 := (Nat.le_log2 hn.ne').mpr
      (((Nat.le_log2 lp.ne').mp le_rfl).trans le)
    have lgr : (l.prod.log2:ℝ) ≤ n.log2 := by exact_mod_cast lg
    rw [size] at he
    push_cast at he
    have dp : 0 ≤ delta j := by linarith [(delta_bounds j).1]
    have eE : e+1 ≤ E := by
      apply Nat.le_floor
      push_cast
      linarith only [he,bound,dp,mul_le_mul_of_nonneg_left lgr dp]
    exact ⟨by omega,raise_excess ⟨packetAt_unit,packetAt_widen,packetAt_product,packetAt_insert⟩
      (by omega) (by omega) pa⟩
  have sz : (L.map List.prod).length = count := by simp [len]
  have ne : L.map List.prod ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
  have ep := (term a ha).1
  have pa := packetSum (by omega : 1 ≤ w) _ ne (fun a h => (term a h).2)
  rw [sz,total,Nat.sub_add_cancel ep] at pa
  have dp : 0 ≤ delta (j+1) := by linarith [(delta_bounds (j+1)).1]
  exact ⟨E,Nat.floor_le (by positivity),packetAt_widen room pa⟩

theorem weakStep {j : ℕ} (weak : Weak j) (input : SixProducts)
    (step : ∀ (s k : ℕ) (t r : ℝ), bits j < s → ((s:ℝ)-3)/2 < t → 2*t < s →
      64*Real.logb 2 t ≤ r → (k:ℝ)*r ≤ t →
      delta j * ((s:ℝ)+(2*k+2)) + (2*k+2) ≤ delta (j+1)*s) : Weak (j+1) := by
  exact weakStepAt (by have := W_lower j; omega) weak input (by rw [W]; omega) (by rw [W]; omega) (by decide) step

end Young.Explicit
