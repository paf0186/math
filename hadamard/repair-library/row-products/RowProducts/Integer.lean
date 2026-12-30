import RowProducts.Recovery
import Mathlib.Algebra.Order.Floor.Div

/-! Integer comparisons for the actual omitted-column decoder. -/
open Finset
noncomputable section
namespace RowProducts

/-- The observation and reliability probabilities are a/b and d/e. -/
structure Fractions where
  a : ℕ
  b : ℕ
  d : ℕ
  e : ℕ
  ha : 0 < a
  hd : 0 < d
  hab : a ≤ b
  hde : d ≤ e

namespace Fractions
variable (q : Fractions)

theorem hb : 0 < q.b := q.ha.trans_le q.hab
theorem he : 0 < q.e := q.hd.trans_le q.hde

def channel : Channel where
  p := q.a / (q.b : ℝ)
  ρ := q.d / (q.e : ℝ)
  p_pos := div_pos (by exact_mod_cast q.ha) (by exact_mod_cast q.hb)
  rho_pos := div_pos (by exact_mod_cast q.hd) (by exact_mod_cast q.he)
  p_le_one := (div_le_one (by exact_mod_cast q.hb)).mpr (by exact_mod_cast q.hab)
  rho_le_one := (div_le_one (by exact_mod_cast q.he)).mpr (by exact_mod_cast q.hde)

def width : ℕ := (80*q.b^3*q.e^6) ⌈/⌉ (q.a^3*q.d^6)

theorem width_eq : q.width = blockSize q.channel := by
  have ha := q.ha
  have hb := q.hb
  have hd := q.hd
  have he := q.he
  have h (m : ℕ) : q.width ≤ m ↔ blockSize q.channel ≤ m := by
    rw [width,ceilDiv_le_iff_le_mul (by positivity),blockSize,Nat.ceil_le]
    change _ ↔ (80:ℝ) / (((q.a:ℝ)/q.b)^3*((q.d:ℝ)/q.e)^6) ≤ m
    rw [div_pow,div_pow,div_mul_div_comm,div_div_eq_mul_div,div_le_iff₀ (by positivity),
      mul_comm (m:ℝ),← mul_assoc]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

def scale (n : ℕ) : ℝ := n * q.channel.p^4 * q.channel.ρ^4

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < q.scale n := by
  have hp := q.channel.p_pos
  have hr := q.channel.rho_pos
  unfold scale
  positivity

def keep (n s : ℕ) (z : ℤ) : Prop :=
  (n:ℤ)*q.a^4*q.d^4 ≤ 8*s*|z| * q.b^4*q.e^4

theorem keep_iff {n s : ℕ} (hn : 0 < n) (hs : 0 < s) (z : ℤ) :
    q.keep n s z ↔ 1/(8*(s:ℝ)) ≤ |(z:ℝ)/q.scale n| := by
  have hb := q.hb
  have he := q.he
  rw [abs_div,abs_of_pos (q.scale_pos hn),div_le_div_iff₀ (by positivity) (q.scale_pos hn),one_mul]
  change _ ↔ (n:ℝ)*((q.a:ℝ)/q.b)^4*((q.d:ℝ)/q.e)^4 ≤ |(z:ℝ)| * (8*s)
  rw [div_pow,div_pow,← mul_div_assoc (n:ℝ),div_mul_div_comm,div_le_iff₀ (by positivity)]
  rw [mul_comm |(z:ℝ)|,← mul_assoc (8*(s:ℝ)*|(z:ℝ)|)]
  unfold keep
  exact_mod_cast Iff.rfl
end Fractions

variable {I : Type*} [Fintype I] [DecidableEq I]

def readings (Z : I → I → ℤ) : Observations I := fun i j => (Z i j : ℝ)

def term (Z : I → I → ℤ) (i a b k l : I) : ℤ := Z i l * Z a l * Z b l * Z k l

def totals (Z : I → I → ℤ) (i a b k : I) : ℤ := ∑ l, term Z i a b k l

def numerator (Z : I → I → ℤ) (i a b k j : I) : ℤ :=
  if k = i ∨ k = a ∨ k = b then 0 else totals Z i a b k - term Z i a b k j

theorem numerator_sum (Z : I → I → ℤ) (i a b k j : I) :
    numerator Z i a b k j = if k = i ∨ k = a ∨ k = b then 0 else
      ∑ l ∈ univ.erase j, term Z i a b k l := by
  unfold numerator totals
  split
  · rfl
  · exact sub_eq_iff_eq_add.mpr (sum_erase_add _ _ (mem_univ j)).symm

theorem reused_estimate (q : Fractions) (Z : I → I → ℤ) (i a b k j : I) :
    estimate q.channel (readings Z) i a b k j =
    (numerator Z i a b k j : ℝ) / q.scale (Fintype.card I) := by
  rw [numerator_sum,estimate]
  split <;> simp [Fractions.scale,fourProduct,readings,term]

open Classical in
def intRetained (q : Fractions) (s : ℕ) (v : I → ℤ) : Finset I :=
  univ.filter fun k => q.keep (Fintype.card I) s (v k)

omit [DecidableEq I] in
theorem int_retained_eq (q : Fractions) {s : ℕ} (hs : 0 < s) (v : I → ℤ) :
    intRetained q s v = retained (fun k => (v k:ℝ)/q.scale (Fintype.card I)) s := by
  ext k
  have hn := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨k⟩)
  simp [intRetained,retained,q.keep_iff hn hs]

section Voting
variable {J : Type*} [Fintype J] [LinearOrder J]

attribute [local instance] pairOrder

def raw (Z : J → J → ℤ) (i j a b k : J) : ℤ := numerator Z i a b k j

def intSelected (q : Fractions) (i : J) (s : ℕ) (v : J → J → J → ℤ) : Finset (J × J) :=
  greedyPack (fun e : J × J => insert e.1 (insert e.2 (intRetained q s (v e.1 e.2))))
    (List.ofFn ((candidates i).orderEmbOfFin rfl))

def normalized (q : Fractions) (v : J → J → J → ℤ) : Estimates J :=
  fun a b k => (v a b k:ℝ)/q.scale (Fintype.card J)

theorem int_selected_eq (q : Fractions) (i : J) {s : ℕ} (hs : 0 < s) (v : J → J → J → ℤ) :
    intSelected q i s v = selectedPairs i s (normalized q v) := by
  unfold intSelected
  simp_rw [int_retained_eq q hs]
  rfl

def intScore (q : Fractions) (s : ℕ) (v : J → J → J → ℤ) (z : J → ℤ) (a b : J) : ℤ :=
  z a * z b * ∑ k ∈ intRetained q s (v a b), v a b k * z k

def intVote (G : Finset (J × J)) (m : ℕ) (f : J → J → ℤ) : ℤ :=
  let u := G.orderEmbOfFin rfl
  let scores (b : Fin (G.card / m)) := ∑ k : Fin m,
    let e := u (blockIndex G.card m b k)
    f e.1 e.2
  if G.card / m < 2 * (univ.filter (fun b => 0 < scores b)).card then 1 else -1

def integerDecode (q : Fractions) (s : ℕ) (Z : J → J → ℤ) (i j : J) : ℤ :=
  let v := raw Z i j
  intVote (intSelected q i s v) q.width (intScore q s v (fun k => Z k j))

theorem scaled_score (q : Fractions) (i : J) {s : ℕ} (hs : 0 < s)
    (v : J → J → J → ℤ) (z : J → ℤ)
    (k : Fin (selectedPairs i s (normalized q v)).card) :
    let e := selectAt i s (normalized q v) k
    selectedScore q.channel i s (normalized q v) (fun a => (z a:ℝ)) k =
      (intScore q s v z e.1 e.2 : ℝ) /
        (q.scale (Fintype.card J) * (q.channel.p*q.channel.ρ)^3) := by
  intro e
  have h (a b : J) : intRetained q s (v a b) = retained (normalized q v a b) s :=
    int_retained_eq q hs _
  have he (a b : J) :
      (∑ l ∈ retained (normalized q v a b) s, truncate (normalized q v a b) s l * (z l:ℝ)) =
      (∑ l ∈ intRetained q s (v a b), v a b l * z l : ℤ) / q.scale (Fintype.card J) := by
    rw [h,Int.cast_sum,Finset.sum_div]
    apply sum_congr rfl
    intro l hl
    rw [truncate,ite_eq_left hl,Int.cast_mul]
    unfold normalized
    ring
  simp only [selectedScore,he,intScore,e,Int.cast_mul]
  ring

theorem integer_decode_eq (q : Fractions) {s : ℕ} (hs : 0 < s)
    (Z : J → J → ℤ) (i j : J) :
    (integerDecode q s Z i j : ℝ) = decode q.channel s (readings Z) i j := by
  let v := raw Z i j
  let z := fun k => Z k j
  let E := normalized q v
  let G := selectedPairs i s E
  let m := blockSize q.channel
  let u := G.orderEmbOfFin rfl
  let f := intScore q s v z
  let y (b : Fin (G.card / m)) := ∑ k : Fin m,
    let e := u (blockIndex G.card m b k)
    f e.1 e.2
  let d := q.scale (Fintype.card J) * (q.channel.p*q.channel.ρ)^3
  have hp := q.channel.p_pos
  have hr := q.channel.rho_pos
  have hn := q.scale_pos (Fintype.card_pos_iff.mpr (show Nonempty J from ⟨i⟩))
  have hd : 0 < d := by unfold d; positivity
  have he (b : Fin (G.card / m)) :
      (∑ k : Fin m, selectedScore q.channel i s E (fun a => (z a:ℝ))
        (blockIndex G.card m b k)) = (y b:ℝ) / d := by
    unfold y
    rw [Int.cast_sum,Finset.sum_div]
    exact sum_congr rfl fun k _ => scaled_score q i hs v z _
  have hx : (fun a b k => estimate q.channel (readings Z) i a b k j) = E := by
    funext a b k
    exact reused_estimate q Z i a b k j
  rw [decode,hx]
  unfold integerDecode
  dsimp only
  rw [int_selected_eq q i hs,q.width_eq]
  change (↑(if G.card / m < 2 * (univ.filter (fun b => 0 < y b)).card then (1:ℤ) else -1):ℝ) =
    blockVote (fun b : Fin (G.card / m) => ∑ k : Fin m,
      selectedScore q.channel i s E (fun a => (z a:ℝ)) (blockIndex G.card m b k))
  simp [blockVote,he,div_pos_iff_of_pos_right hd]

end Voting
end RowProducts
