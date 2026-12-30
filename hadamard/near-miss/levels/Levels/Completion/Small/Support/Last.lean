module

public import Levels.Completion.Small.Support.Finish
public import Levels.Completion.Small.Support.Early

/-! The last stages for orders twelve, sixteen and twenty-four. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small.Prefix

theorem last24 : Done 6 stage6x12 := by
  apply finish24
  intro z hz
  simp [stage6x12] at hz
  rcases hz with e|e|e|e <;> subst z
  . exact And.intro rfl (Or.inl rfl)
  . exact And.intro rfl (Or.inr (Or.inl rfl))
  . exact And.intro rfl (Or.inr (Or.inr (Or.inl rfl)))
  exact And.intro rfl (Or.inr (Or.inr (Or.inr rfl)))

theorem chain12 (h : Done 3 stage3x6) (p : Pair 3) (s : Mask 3) :
    (p.pick s).Complete := by
  have main : Done 3 stage3x0 := by
    apply step stage3x0_rows stage3x0_ok
    apply step stage3x1_rows stage3x1_ok
    apply step stage3x2_rows stage3x2_ok
    apply step stage3x3_rows stage3x3_ok
    apply step stage3x4_rows stage3x4_ok
    exact step stage3x5_rows stage3x5_ok h
  have e : forall s, (p.pick s).Complete := start main p
  exact e s

theorem chain16 (h : Done 4 stage4x8) (p : Pair 4) (s : Mask 4) :
    (p.pick s).Complete := by
  have main : Done 4 stage4x0 := by
    apply step stage4x0_rows stage4x0_ok
    apply step stage4x1_rows stage4x1_ok
    apply step stage4x2_rows stage4x2_ok
    apply step stage4x3_rows stage4x3_ok
    apply step stage4x4_rows stage4x4_ok
    apply step stage4x5_rows stage4x5_ok
    apply step stage4x6_rows stage4x6_ok
    exact step stage4x7_rows stage4x7_ok h
  have e : forall s, (p.pick s).Complete := start main p
  exact e s

end NearMiss.Levels.Completion.Small.Prefix
