import PrimeOrders.Kernel

noncomputable section
namespace Young.PrimeOrders

namespace PerronShift

theorem lineContinuous (X : Nat) : Continuous (line X) := by
  unfold line
  fun_prop

theorem line_re (X : Nat) (t : Real) : (line X t).re = sigma X := by
  simp [line]

theorem line_re_pos {X : Nat} (hX : 4 <= Real.log X) (t : Real) :
    1/2 < (line X t).re := by
  have h : 0 < Real.log X := by linarith
  rw [line_re, sigma]
  exact lt_add_of_pos_right _ (one_div_pos.mpr h)

theorem line_ne {X : Nat} (hX : 4 <= Real.log X) (t : Real) :
    Ne (line X t) 0 := by
  intro he
  have := line_re_pos hX t
  rw [he, Complex.zero_re] at this
  norm_num at this

theorem shifted_ne {X : Nat} (hX : 4 <= Real.log X)
    {U : Real} (hu : 0 < U) (t : Real) : Ne (line X t + (U : Complex)) 0 := by
  intro he
  have := congrArg Complex.re he
  rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
  linarith [line_re_pos hX t]

end PerronShift

open PerronShift in
theorem G.continuous_weight (g : G) {X q : Nat} [NeZero q]
    (hX : 4 <= Real.log X) (hq : Dyadic q) (chi : DirichletCharacter Complex q)
    {U : Real} (hu : 0 < U) : Continuous (weight X U chi) := by
  have hline := lineContinuous X
  have h1 (t : Real) : Ne (line X t) 1 := by
    intro he
    have hr := congrArg Complex.re he
    rw [line_re, sigma, Complex.one_re] at hr
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : Real) < 4) hX]
  let D := {s : Complex | Ne s 1}
  have hd : DifferentiableOn Complex chi.LFunction D :=
    fun s hs => (chi.differentiableAt_LFunction s (.inl hs)).differentiableWithinAt
  have hL : Continuous (fun t => chi.LFunction (line X t)) :=
    hd.continuousOn.comp_continuous hline h1
  have hL' : Continuous (fun t => deriv chi.LFunction (line X t)) :=
    (hd.deriv isOpen_ne).continuousOn.comp_continuous hline h1
  have hzero (t) := g q hq chi _ (line_re_pos hX t) (.inr (h1 t))
  exact ((hL'.neg.div hL hzero).div_const _).div
    (hline.add continuous_const) (shifted_ne hX hu)

end Young.PrimeOrders
