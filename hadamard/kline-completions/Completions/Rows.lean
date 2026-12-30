import PartialHad.Criterion

/-! Finite identities for Kline's two appended blocks (2612.07897v1, Section 5).
The notation S, v, v', P, Q, T, U corresponds to S, v0, v1, P0, P1, T0, T1.
All sums are integral, and energy counts ordered pairs. -/
namespace Completions
open Matrix PartialHad
variable {h t s u : Nat}
abbrev Core (h t : Nat) := Prod (Fin h) (Fin t)
abbrev Col (h t s u : Nat) := Sum (Core h t) (Sum (Fin s) (Fin u))

def orth {I J : Type} [Fintype J] (X : Matrix I J Int) : Prop :=
  forall i j, Ne i j -> dotProduct (X i) (X j) = 0

def energy {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (X : Matrix I J Int) : Int :=
  Finset.univ.sum fun i => Finset.univ.sum fun j =>
    if i = j then 0 else dotProduct (X i) (X j) ^ 2

def choice (a b : Fin h -> Int) : Prop :=
  forall i, (a i = 0 /\ (b i = 1 \/ b i = -1)) \/
    (b i = 0 /\ (a i = 1 \/ a i = -1))

def row (v v' : Fin t -> Int) (a b : Fin h -> Int)
    (y : Fin s -> Int) (z : Fin u -> Int) : Col h t s u -> Int :=
  Sum.elim (tens a v + tens b v') (Sum.elim y z)

def sqn {I : Type} [Fintype I] (x : I -> Int) := dotProduct x x

lemma sqn_nonneg {I : Type} [Fintype I] (x : I -> Int) : 0 <= sqn x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem choice_norm {a b : Fin h -> Int} (hab : choice a b) :
    sqn a + sqn b = h := by
  unfold sqn dotProduct
  rw [<- Finset.sum_add_distrib]
  have e : forall i, a i * a i + b i * b i = 1 := by
    intro i
    rcases hab i with (h1 | h1) <;> rcases h1.2 with h2 | h2 <;> norm_num [h1.1,h2]
  simp [e]

theorem row_sign {v v' : Fin t -> Int} (hv : IsSignVec v) (hv' : IsSignVec v')
    {a b : Fin h -> Int} (hab : choice a b) {y : Fin s -> Int} {z : Fin u -> Int}
    (hy : IsSignVec y) (hz : IsSignVec z) : IsSignVec (row v v' a b y z) := by
  rintro (p | j | k)
  case _ =>
    simp only [row, Sum.elim_inl, Pi.add_apply, tens]
    rcases hab p.1 with (ha | ha) <;> rcases ha.2 with hb | hb <;>
      rcases hv p.2 with h1 | h1 <;> rcases hv' p.2 with h2 | h2 <;>
      norm_num [ha.1, hb, h1, h2]
  case _ => exact hy j
  case _ => exact hz k

lemma tens_dot (a b : Fin h -> Int) (v w : Fin t -> Int) :
    dotProduct (tens a v) (tens b w) = dotProduct a b * dotProduct v w := by
  simp only [dotProduct, tens, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma core_dot {v v' : Fin t -> Int} (hv : IsSignVec v) (hv' : IsSignVec v')
    (ho : dotProduct v v' = 0) (a b c d : Fin h -> Int) :
    dotProduct (tens a v + tens b v') (tens c v + tens d v') =
      (t:Int) * (dotProduct a c + dotProduct b d) := by
  have oh : dotProduct v' v = 0 := (dotProduct_comm _ _).trans ho
  simp only [add_dotProduct, dotProduct_add, tens_dot, dot_self_sign_fin hv,
    dot_self_sign_fin hv', ho, oh]
  ring

theorem row_dot {v v' : Fin t -> Int} (hv : IsSignVec v) (hv' : IsSignVec v')
    (ho : dotProduct v v' = 0) (a b c d : Fin h -> Int)
    (y Y : Fin s -> Int) (z Z : Fin u -> Int) :
    dotProduct (row v v' a b y z) (row v v' c d Y Z) =
      (t:Int) * (dotProduct a c + dotProduct b d) + dotProduct y Y + dotProduct z Z := by
  simp only [row, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [<- add_assoc]
  exact congrArg (fun x => x + dotProduct y Y + dotProduct z Z) (core_dot hv hv' ho a b c d)

structure Blocks (h t s u : Nat) where
  S : Matrix (Core h t) (Core h t) Int
  v : Fin t -> Int
  v' : Fin t -> Int
  P : Matrix (Fin h) (Fin s) Int
  Q : Matrix (Fin h) (Fin u) Int
  T : Matrix (Fin h) (Fin h) Int
  U : Matrix (Fin h) (Fin h) Int
  mu : Int
  nu : Int
  hv : IsSignVec v
  hv' : IsSignVec v'
  ho : dotProduct v v' = 0
  pp : P * P.transpose = HSMul.hSMul (s:Int) (1 : Matrix (Fin h) (Fin h) Int)
  qq : Q * Q.transpose = HSMul.hSMul (u:Int) (1 : Matrix (Fin h) (Fin h) Int)
  tt : T * T.transpose = HSMul.hSMul mu (1 : Matrix (Fin h) (Fin h) Int)
  uu : U * U.transpose = HSMul.hSMul nu (1 : Matrix (Fin h) (Fin h) Int)
  pm : 0 < mu
  pn : 0 < nu
  act : forall a, S.mulVec (tens a v) = tens (fun i => 2 * T.mulVec a i) v
  act' : forall b, S.mulVec (tens b v') = tens (fun i => 2 * U.mulVec b i) v'
  sign : IsSignMat (array S v v' P Q)
  ort : orth (array S v v' P Q)

def Blocks.A (B : Blocks h t s u) := array B.S B.v B.v' B.P B.Q

def residual (T : Matrix (Fin h) (Fin h) Int) (P : Matrix (Fin h) (Fin s) Int)
    (a : Fin h -> Int) (y : Fin s -> Int) :=
  (fun i => 2 * T.mulVec a i) + P.mulVec y

variable (B : Blocks h t s u)

theorem old_new (a b : Fin h -> Int) (y : Fin s -> Int) (z : Fin u -> Int) :
    B.A.mulVec (row B.v B.v' a b y z) =
      tens (residual B.T B.P a y) B.v + tens (residual B.U B.Q b z) B.v' := by
  rw [Blocks.A, row, array_mulVec, Matrix.mulVec_add, B.act, B.act']
  funext i
  simp only [tens, Pi.add_apply, residual]
  ring

theorem cross_identity (a b : Fin h -> Int) (y : Fin s -> Int) (z : Fin u -> Int) :
    sqn (B.A.mulVec (row B.v B.v' a b y z)) =
      (t:Int) * (sqn (residual B.T B.P a y) + sqn (residual B.U B.Q b z)) := by
  rw [old_new]
  exact core_dot B.hv B.hv' B.ho _ _ _ _

lemma twice_norm {T : Matrix (Fin h) (Fin h) Int} {m : Int} (hm : 0 < m)
    (ht : T * T.transpose = HSMul.hSMul m (1 : Matrix (Fin h) (Fin h) Int))
    (a : Fin h -> Int) :
    sqn (fun i => 2 * T.mulVec a i) = 4 * m * sqn a := by
  have he : dotProduct (T.mulVec a) (T.mulVec a) = m * sqn a := by
    rw [Matrix.dotProduct_mulVec, <- Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      TtT hm.ne' ht, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
    rfl
  rw [mul_assoc, <- he]
  simp only [sqn, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma residual_bound {T : Matrix (Fin h) (Fin h) Int} {m : Int} (hm : 0 < m)
    (ht : T * T.transpose = HSMul.hSMul m (1 : Matrix (Fin h) (Fin h) Int))
    {P : Matrix (Fin h) (Fin s) Int}
    (hp : P * P.transpose = HSMul.hSMul (s:Int) (1 : Matrix (Fin h) (Fin h) Int))
    (a : Fin h -> Int) {y : Fin s -> Int} (hy : IsSignVec y) :
    sqn (residual T P a y) <= 2 * (4*m*sqn a + (s:Int)^2) := by
  rw [<- twice_norm hm ht]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_right (bessel hp hy) _) (by decide : (0:Int) <= 2))
  simp only [residual, sqn, dotProduct, Pi.add_apply, <- Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (2 * T.mulVec a i - P.mulVec y i)]

theorem cross_bound {a b : Fin h -> Int} {y : Fin s -> Int} {z : Fin u -> Int}
    (hy : IsSignVec y) (hz : IsSignVec z) :
    sqn (B.A.mulVec (row B.v B.v' a b y z)) <=
      2*t*(4*B.mu*sqn a + 4*B.nu*sqn b + (s:Int)^2 + (u:Int)^2) := by
  rw [cross_identity, mul_comm 2 (t:Int), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [residual_bound B.pm B.tt B.pp a hy, residual_bound B.pn B.uu B.qq b hz]

lemma reverse_bound {I : Type} [Fintype I] (x y : I -> Int) :
    5 * sqn x <= 30 * sqn (x+y) + 6 * sqn y := by
  simp only [sqn, dotProduct, Pi.add_apply, Finset.mul_sum, <- Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (5*x i + 6*y i)]

lemma full_mode {T : Matrix (Fin h) (Fin h) Int} {m : Int} (hm : 0 < m)
    (ht : T * T.transpose = HSMul.hSMul m (1 : Matrix (Fin h) (Fin h) Int))
    {P : Matrix (Fin h) (Fin s) Int}
    (hp : P * P.transpose = HSMul.hSMul (s:Int) (1 : Matrix (Fin h) (Fin h) Int))
    (gap : (h:Int)^2 + 12*(s:Int)^2 <= 40*m*h)
    {a : Fin h -> Int} (ha : sqn a = h) {y : Fin s -> Int} (hy : IsSignVec y) :
    (h:Int)^2 <= 60 * sqn (residual T P a y) := by
  have hh := reverse_bound (fun i => 2 * T.mulVec a i) (P.mulVec y)
  rw [twice_norm hm ht, ha] at hh
  unfold residual
  have hb : sqn (P.mulVec y) <= (s:Int)^2 := bessel hp hy
  linarith

theorem separated_lower
    (gs : (h:Int)^2 + 12*(s:Int)^2 <= 40*B.mu*h)
    (gu : (h:Int)^2 + 12*(u:Int)^2 <= 40*B.nu*h)
    {a b : Fin h -> Int} (hab : choice a b) (sep : a = 0 \/ b = 0)
    {y : Fin s -> Int} {z : Fin u -> Int} (hy : IsSignVec y) (hz : IsSignVec z) :
    (t:Int)*h^2 <= 60 * sqn (B.A.mulVec (row B.v B.v' a b y z)) := by
  rw [cross_identity, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := choice_norm hab
  have hn := sqn_nonneg (residual B.T B.P a y)
  have hn' := sqn_nonneg (residual B.U B.Q b z)
  rcases sep with ha | hb
  case _ =>
    rw [ha, show sqn (0 : Fin h -> Int) = 0 by simp [sqn], zero_add] at he
    linarith [full_mode B.pn B.uu B.qq gu he hz]
  case _ =>
    rw [hb, show sqn (0 : Fin h -> Int) = 0 by simp [sqn], add_zero] at he
    linarith [full_mode B.pm B.tt B.pp gs he hy]

end Completions
