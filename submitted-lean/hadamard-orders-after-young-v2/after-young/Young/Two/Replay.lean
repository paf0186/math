/- Source: claude-six-products and codex-young-two, Young/Two/Replay.lean. -/
import Lean

/-!
Reuse proofs for a second prime scale while leaving the verified library intact.
Only declarations depending on a changed constant are replayed. Each new definition
and theorem goes through Lean's ordinary kernel checker.
-/

open Lean

namespace Young.Window.Replay

private def rename (target n : Name) : Name :=
  if (`Young.Filler).isPrefixOf n then n.replacePrefix `Young.Filler target
  else target ++ `Aux ++ n

private def relabel (names : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (names.find? n).map fun m => mkConst m us
    | _ => none

private def isProject (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let mod := env.header.moduleNames[i.toNat]!
  return [`Young.Filler, `Young.Three, `Young.Two].any (·.isPrefixOf mod)

private structure Cache where
  visited : NameSet := {}
  changed : NameMap Name := {}

private partial def visit (target n : Name) : StateRefT Cache CoreM Unit := do
  if (← get).visited.contains n then return
  let env ← getEnv
  if !isProject env n then return
  modify fun s => {s with visited := s.visited.insert n}
  let name := rename target n
  if !env.contains name then
    let some ci := env.find? n | throwError "unknown source {n}"
    let deps := ci.getUsedConstantsAsSet
    for d in deps do visit target d
    let names := (← get).changed
    if !deps.any (fun d => names.contains d) then return
    let type := relabel names ci.type
    let decl ← match ci with
      | .defnInfo v => pure <| Declaration.defnDecl {v with name, type, value := relabel names v.value, all := [name]}
      | .thmInfo v => pure <| Declaration.thmDecl {v with name, type, value := relabel names v.value, all := [name]}
      | _ => throwError "provide the replacement for {n} explicitly"
    try
      addDecl decl
      if ci.isDefinition then enableRealizationsForConst name
    catch ex =>
      throwError "while checking {name}\n{ex.toMessageData}"
  modify fun s => {s with changed := s.changed.insert n name}

/-- Recheck the selected results and their dependent declarations at the new scale. -/
def checkAs (target : Name) (roots : List Name) : CoreM Unit := do
  let (_, state) ← (roots.forM (visit target)).run {}
  for n in roots do
    unless state.changed.contains n do throwError "no replacement for {n}"

def check (roots : List Name) : CoreM Unit := checkAs `Young.Window roots

end Young.Window.Replay
