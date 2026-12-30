import Completions.Energy

namespace Completions
open Matrix PartialHad

variable {h t s u w r e : Nat}

/-- Finite size and norm conditions, with no prime variables. -/
structure Sizes (B : Blocks h t s u) (w r e : Nat) : Prop where
  width : w = t*h + (s+u)
  deficit : s+u = 2*h+r
  rs : r <= h
  small : r*t^2 <= w
  pad : e^2 <= w
  left : h <= s
  right : h <= u
  lam : 4*B.mu + (t:Int)*s = w
  lam' : 4*B.nu + (t:Int)*u = w

def Gap (B : Blocks h t s u) : Prop :=
  (h:Int)^2 + 12*(s:Int)^2 <= 40*B.mu*h /\ (h:Int)^2 + 12*(u:Int)^2 <= 40*B.nu*h

lemma square_mono {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {x y : R} (hx : 0 <= x) (hxy : x <= y) : x^2 <= y^2 := by
  rw [sq, sq]
  exact mul_le_mul hxy hxy hx (hx.trans hxy)

lemma window_gap {N m x y : Real} (hn : 0 <= N) (hy : 0 <= y) (hl : 61*N <= 64*x)
    (hu : x <= N) (hs : 32*y <= 35*N) (hm : 13*N <= 32*m) :
    x^2 + 12*y^2 <= 40*m*x := by
  have hx : 0 <= x := by linarith
  have hm' : 0 <= m := by linarith
  have a := mul_le_mul hl hm (by positivity) (by positivity)
  have b := square_mono (by positivity) hs
  have c := square_mono hx hu
  nlinarith [sq_nonneg N]

/-- The last comparison for a single row needs no surplus or padding bounds. -/
theorem scaled_cross (B : Blocks h t s u) (width : w = t*h + (s+u))
    (left : h <= s) (right : h <= u)
    (lam : 4*B.mu + (t:Int)*s = w) (lam' : 4*B.nu + (t:Int)*u = w)
    {a b : Fin h -> Int} (hab : choice a b) {y : Fin s -> Int} {z : Fin u -> Int}
    (hy : IsSignVec y) (hz : IsSignVec z) :
    (t:Int)*sqn (B.A.mulVec (row B.v B.v' a b y z)) <=
      (t:Int)*(2*t*(4*B.mu*sqn a + 4*B.nu*sqn b + (s:Int)^2 + (u:Int)^2)) /\
    (t:Int)*(2*t*(4*B.mu*sqn a + 4*B.nu*sqn b + (s:Int)^2 + (u:Int)^2)) <=
      8*(w:Int)^2 := by
  have wid : (w:Int) = t*h + ((s:Int)+u) := by exact_mod_cast width
  have hs : (t:Int)*s <= w := by linarith [lam, B.pm]
  have hu : (t:Int)*u <= w := by linarith [lam', B.pn]
  have ht : (t:Int)*h <= w := by linarith
  have hl : (t:Int)*h <= (t:Int)*s := by gcongr
  have hr : (t:Int)*h <= (t:Int)*u := by gcongr
  have hm : 4*B.mu <= (s:Int)+u := by linarith [lam]
  have hn : 4*B.nu <= (s:Int)+u := by linarith [lam']
  have ab : 4*B.mu*sqn a + 4*B.nu*sqn b <= ((s:Int)+u)*h := by
    rw [<- choice_norm hab, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hm (sqn_nonneg a))
      (mul_le_mul_of_nonneg_right hn (sqn_nonneg b))
  have main : ((t:Int)*s+(t:Int)*u)*((t:Int)*h) <= (2*(w:Int))*w :=
    mul_le_mul (by linarith) ht (by positivity) (by positivity)
  have hb := mul_le_mul_of_nonneg_left (cross_bound B (a := a) (b := b) hy hz)
    (show 0 <= (t:Int) by positivity)
  exact And.intro hb (by
    linarith only [mul_le_mul_of_nonneg_left ab (sq_nonneg (t:Int)), main,
      square_mono (by positivity) hs, square_mono (by positivity) hu])

abbrev Extra (h t s u : Nat) := Matrix (Fin (s+u)) (Col h t s u) Int

theorem total_upper (B : Blocks h t s u) (hw : Sizes B w r e)
    (Z : Extra h t s u)
    (hz : forall i, (t:Int)*sqn (B.A.mulVec (Z i)) <= 8*(w:Int)^2)
    (hnew : energy Z <= 4*(r:Int)*((t:Int)*h)^2 + 2*((s:Int)+u)^2*(e:Int)^2) :
    (t:Int)^2 * energy (stack B.A Z) <= 44*(w:Int)^3 := by
  have wid : (w:Int) = t*h + ((s:Int)+u) := by exact_mod_cast hw.width
  have hd : (t:Int) * ((s:Int)+u) <= 2*(w:Int) := by linarith [hw.lam, hw.lam', B.pm, B.pn]
  have ht : (t:Int)*h <= w := by linarith
  have he : (e:Int)^2 <= w := by exact_mod_cast hw.pad
  have hr : (r:Int)*(t:Int)^2 <= w := by exact_mod_cast hw.small
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hz i)
  simp only [<- Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add] at hsum
  have ha := mul_le_mul_of_nonneg_left hsum (show 0 <= (t:Int) by positivity)
  have hb := mul_le_mul_of_nonneg_right hd (sq_nonneg (w:Int))
  have hc := mul_le_mul hr (square_mono (by positivity) ht) (by positivity) (by positivity)
  have hf := mul_le_mul (square_mono (by positivity) hd) he (by positivity) (by positivity)
  rw [stack_energy (A := B.A) B.ort]
  linarith only [ha, hb, hc, hf, mul_le_mul_of_nonneg_left hnew (sq_nonneg (t:Int))]

theorem total_lower (B : Blocks h t s u) (Z : Extra h t s u)
    (hz : forall i, (t:Int)*h^2 <= 60*sqn (B.A.mulVec (Z i))) :
    ((s:Int)+u)*t*h^2 <= 30*energy (stack B.A Z) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hz i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, <- Finset.mul_sum] at hs
  rw [stack_energy (A := B.A) B.ort]
  linarith [energy_nonneg Z]

end Completions
