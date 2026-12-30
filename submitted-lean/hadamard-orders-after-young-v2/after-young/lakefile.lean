import Lake
open Lake DSL

package young where
  leanOptions := #[⟨`autoImplicit, false⟩]

require BombieriVinogradov from git
  "https://github.com/kimihiro64/bombieri-vinogradov.git" @
  "7a1748306e026825ed6a5555516cc2f28989b2ac"

require LeanArchitect from git
  "https://github.com/hanwenzhu/LeanArchitect.git" @ "v4.38.0-rc2"

require GRH from git
  "https://github.com/leanprover-community/riemann-hypothesis.git" @
  "cd181234705059a5719c24808d66945e79a23cab"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "3b556f815b813d7d43e156c4ffc2c07abb413ce0"

lean_lib ButsonTowers
@[default_target] lean_lib Young
@[default_target] lean_lib WithBV where
  srcDir := "BV"
