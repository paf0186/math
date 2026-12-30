import Teravainen.Cubes

open Finset Review.Lemma1 Teravainen
noncomputable section
namespace TeraPrimes

abbrev Weight := Int -> Complex

def corr (P : Finset Int) (f F : Weight) : Complex :=
  P.sum fun n => f n * F n

def bounded (P : Finset Int) (f : Weight) (R : Real) : Prop :=
  forall n, n IN P -> Norm.norm (f n) <= R

def shift (x : Int) (f : Weight) : Weight := fun m => f (x + m)

theorem gZ_shift (k : Nat) (x : Int) (f : Weight) :
    gZ k (shift x f) = gZ k f := by
  let e : Equiv (Cube k) (Cube k) := (Equiv.addLeft x).prodCongr (Equiv.refl _)
  unfold gZ
  rw [<- e.tsum_eq (fun p : Cube k => cubeProd f p.1 p.2)]
  refine tsum_congr fun p => ?_
  simp [e, cubeProd, vtx, shift, add_assoc]


theorem seg_shift {X H : Real} (hH : 0 <= H) (m : Int) :
    m IN seg 0 ((seg X H).card : Real) <-> Int.floor X + m IN seg X H := by
  have h := Int.floor_mono (show X <= X + H by linarith)
  simp only [seg, Int.card_Ioc, zero_add, Int.floor_zero, Int.floor_natCast,
    mem_Ioc]
  omega

theorem norm_shift {X H : Real} (hH : 0 <= H) (k : Nat) (f : Weight) :
    normI k 0 ((seg X H).card : Real) (shift (Int.floor X) f) = normI k X H f := by
  have hind : ind 0 ((seg X H).card : Real) = shift (Int.floor X) (ind X H) := by
    funext m
    simp only [shift, ind, <- mem_seg, seg_shift hH]
  unfold normI
  rw [hind, gZ_shift]
  change (gZ k (shift (Int.floor X) (fun n => f n * ind X H n))).re ^ _ / _ = _
  rw [gZ_shift]

theorem energy_mul (k : Nat) (I : Finset Int) (c : Real) (f : Int -> Real) :
    energy k I (fun n => c * f n) = c ^ (2 ^ k) * energy k I f := by
  unfold energy mix
  rw [Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib, prod_const, card_univ]
  simp [Vertex]

theorem mul_rpow_left {a : Real} (ha : 0 < a) (b t : Real) :
    (a * b) ^ t = a ^ t * b ^ t := by
  cases le_or_gt 0 b with
  | inl hb => exact Real.mul_rpow ha.le hb
  | inr hb =>
    rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg ha hb), Real.rpow_def_of_neg hb,
      Real.rpow_def_of_pos ha, Real.log_mul ha.ne' hb.ne, add_mul, Real.exp_add, mul_assoc]

theorem norm_mul {c : Real} (hc : 0 < c) (k : Nat) (X H : Real) (f : Int -> Real) :
    normI k X H (complexify fun n => c * f n) = c * normI k X H (complexify f) := by
  rw [norm_eq, norm_eq, energy_mul, mul_rpow_left (pow_pos hc _),
    <- Real.rpow_natCast_mul hc.le]
  have h : ((2 ^ k : Nat) : Real) * (1 / (2 : Real) ^ k) = 1 := by
    push_cast
    field_simp
  rw [h, Real.rpow_one, mul_div_assoc]

/-- LSS Section 1, unaveraged cyclic cube sums. The two factors of
the group size cancel in the normalized quotient. -/
def cyclicSum (k p : Nat) [NeZero p] (f : Weight) : Complex :=
  univ.sum fun n : ZMod p => univ.sum fun h : Fin k -> ZMod p =>
    cubeProd (fun z : ZMod p => f (z.val : Int)) n h

def modulus (k N : Nat) := (2 * k + 2) * (N + 1)

instance (k N : Nat) : NeZero (modulus k N) := by
  unfold modulus
  exact NeZero.mk (by positivity)

def cyclicNorm (k N : Nat) (f : Weight) : Real :=
  (cyclicSum k (modulus k N) (fun n => f n * ind 0 N n)).re ^
      (1 / 2 ^ k : Real) /
  (cyclicSum k (modulus k N) (ind 0 N)).re ^ (1 / 2 ^ k : Real)

theorem cyclicSum_eq (k N : Nat) (f : Weight)
    (hf : forall n, Ne (f n) 0 -> n IN seg 0 N) :
    cyclicSum k (modulus k N) f = gZ k f := by
  apply cube_lift (N := N + 1)
  next =>
    intro n hn
    have hx := hf n hn
    simp [seg] at hx
    omega
  all_goals unfold modulus
  all_goals gcongr <;> omega

theorem cyclicNorm_eq (k N : Nat) (f : Weight) :
    cyclicNorm k N f = normI k 0 N f := by
  unfold cyclicNorm normI
  rw [cyclicSum_eq, cyclicSum_eq]
  all_goals
    intro n hn
    by_contra h
    simp only [ind, <- mem_seg, ite_eq_right h, mul_zero, ne_eq, not_true_eq_false] at hn

end TeraPrimes
