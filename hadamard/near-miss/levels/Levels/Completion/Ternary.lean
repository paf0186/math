module

public import Levels.Completion.Gauss
import Mathlib.Tactic.Linarith

/-! An odd quarter-order cannot have a factor with weight divisible by three just once. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Ternary
open Matrix Finset

variable {q : Nat} {M : Sq q} {r : Int}

def red (M : Sq q) : Matrix (Idx q) (Idx q) F := Matrix.of fun i j => (M i j : F)
def lift (x : W (2*q)) : Vec q := fun i => ((x i).val : Int)

theorem cast_vec (M : Sq q) (x : W (2*q)) (i : Idx q) :
    ((M.mulVec (lift x) i : Int) : F) = (red M).mulVec x i := by
  simp [Matrix.mulVec,dotProduct,lift,red,Int.cast_sum]

theorem cast_Q (x : W (2*q)) : ((dotProduct (lift x) (lift x) : Int) : F) = Q x := by
  simp [Q,dotProduct,lift,Int.cast_sum]

theorem isotropic (h : Gram M (3*r)) (hr : Ne r 0) (y : W (2*q)) :
    Q ((red M).transpose.mulVec y) = 0 := by
  have hd := (h.dual (by omega)).dot (by omega) (lift y) (lift y)
  have e := congrArg (fun z : Int => (z:F)) hd
  change Q ((red M.transpose).mulVec y) = 0
  have h1 : (3:F) = 0 := by decide +kernel
  simpa only [Q, dotProduct, Int.cast_sum, Int.cast_mul, cast_vec, Int.cast_ofNat,
    h1,zero_mul] using e

theorem kernel (h : Gram M (3*r)) (hr : Not (Dvd.dvd 3 r))
    (x : W (2*q)) (hx : (red M).mulVec x = 0) : Q x = 0 := by
  have hd (i) : Dvd.dvd (3:Int) (M.mulVec (lift x) i) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    rw [cast_vec,hx]
    rfl
  let v : Vec q := fun i => Classical.choose (hd i)
  have hv : M.mulVec (lift x) = HSMul.hSMul (3:Int) v :=
    funext fun i => Classical.choose_spec (hd i)
  have h0 : Ne r 0 := by intro e; exact hr (e.symm.subst (dvd_zero _))
  have e := h.dot (by omega) (lift x) (lift x)
  rw [hv,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc] at e
  have eh := cancel (show (0:Int)<3 by decide) e
  have ec := congrArg (fun z : Int => (z:F)) eh
  have h1 : (3:F) = 0 := by decide +kernel
  simp only [Int.cast_mul,cast_Q,Int.cast_ofNat,h1,zero_mul] at ec
  have hr' : Ne (r:F) 0 := fun hz => hr ((ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hz)
  have nz : forall u v : F, Ne u 0 -> 0 = u*v -> v = 0 := by decide +kernel
  exact nz _ _ hr' ec

theorem obstruction (hq : q % 2 = 1) (hr : Not (Dvd.dvd 3 r)) :
    Not (Gram M (3*r)) := by
  intro h
  have hr0 : Ne r 0 := by intro e; subst r; exact hr (dvd_zero _)
  have hg := sign_sum (red M) (kernel h hr) (isotropic h hr0)
  rw [gauss] at hg
  have e : 2*(q/2)+1=q := by omega
  have hn : (-3:Int)^q < 0 := by
    rw [<- e,pow_succ,pow_mul]
    have hp := pow_pos (by decide : (0:Int) < (-3)^2) (q/2)
    linarith
  linarith

theorem no_twenty (X : Mat 20) (hx : IsSign X) (hr : Perfect X)
    (hc : Perfect X.transpose) : False := by
  cases normalize hx hr hc (q := 5) rfl (by decide)
  rename_i z
  exact obstruction (q := 5) (M := z.p.V) (r := 2) (by decide) (by decide) z.p.high

theorem no_twenty_eight (X : Mat 28) (hx : IsSign X) (hr : Perfect X)
    (hc : Perfect X.transpose) : False := by
  cases normalize hx hr hc (q := 7) rfl (by decide)
  rename_i z
  exact obstruction (q := 7) (M := z.p.U) (r := 2) (by decide) (by decide) z.p.low

end NearMiss.Levels.Completion.Ternary
