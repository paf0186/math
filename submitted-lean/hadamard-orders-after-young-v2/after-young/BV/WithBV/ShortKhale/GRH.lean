module

public import WithBV.ShortKhale.Regions
import Main

/-! Both regions in Khale, arXiv:2210.06457v1, Theorem 1.1 lie to the
right of the critical line. Their lower bound on height excludes the pole. -/

namespace ShortKhale
open Complex

private theorem nonvanishing {q : Nat} [NeZero q] (hq : 3 <= q)
    (chi : DirichletCharacter Complex q) {sigma t a b : Real} (ht : 10 <= |t|)
    (ha : 10 <= a) (hb : 0 <= b)
    (hsigma : 1 - 1 / (a * Real.log q +
      b * Real.log |t| ^ (2 / 3 : Real) * Real.log (Real.log |t|) ^ (1 / 3 : Real)) <= sigma) :
    Ne (chi.LFunction (sigma + t * I)) 0 := by
  have hq' : (3 : Real) <= q := by exact_mod_cast hq
  have hlog : forall x : Real, 3 <= x -> 1 < Real.log x := by
    intro x hx
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact Real.exp_one_lt_d9.trans (by linarith)
  have hlt := hlog |t| (by linarith)
  have htpos : 0 < Real.log |t| := by linarith
  have hllt := Real.log_pos hlt
  have hD : 2 < a * Real.log q +
      b * Real.log |t| ^ (2 / 3 : Real) * Real.log (Real.log |t|) ^ (1 / 3 : Real) := by
    refine lt_add_of_lt_of_nonneg ?_ (by positivity)
    nlinarith [hlog q hq']
  refine LFunction_ne_zero_of_half_lt_re q chi _ ?real (Or.inr ?pole)
  case real =>
    simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : Real) < 2) hD]
  intro h
  have h0 := congrArg Complex.im h
  simp at h0
  norm_num [h0] at ht

/-- The second region also holds with the explicit threshold 10. -/
public theorem khaleThm11 : KhaleThm11 := by
  refine And.intro ?_ (Exists.intro 10 (And.intro le_rfl ?_))
  all_goals
    intro q _ hq chi sigma t ht hsigma
    exact nonvanishing hq chi ht (by norm_num) (by norm_num) hsigma

end ShortKhale
