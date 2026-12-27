import Lake
open Lake DSL

package youngWithBV where
  leanOptions := #[⟨`autoImplicit, false⟩]

require young from ".."
require BombieriVinogradov from git
  "https://github.com/kimihiro64/bombieri-vinogradov.git" @
  "7a1748306e026825ed6a5555516cc2f28989b2ac"

@[default_target] lean_lib WithBV
