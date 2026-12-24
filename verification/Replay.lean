import Lean
import Lean.Replay

/-!
# Kernel replay of the formalization

Start with the external imports only. Read the project declarations from the
compiled modules and submit their bodies to the Lean kernel again. The project
uses ordinary Lean files, each with a single .olean data part.
-/

open Lean

namespace Verification

structure Inputs where
  deps : Array Import := #[]
  modules : NameMap ModuleData := {}
  count : Nat := 0

/-- Discover the project files through their imports, including the root. -/
def readProject : IO Inputs := do
  let mut result : Inputs := {}
  let mut seen : NameSet := {}
  let mut pending := [`StrongAdditivity]
  repeat
    let mod :: rest := pending | break
    pending := rest
    if seen.contains mod then continue
    seen := seen.insert mod
    unless (`StrongAdditivity).isPrefixOf mod do
      result := { result with deps := result.deps.push { module := mod } }
      continue
    let (data, _) ← readModuleData (← findOLean mod)
    if data.isModule then
      throw <| IO.userError s!"Multiple data parts require a separate check in {mod}"
    result := { result with modules := result.modules.insert mod data,
                            count := result.count + data.constants.size }
    for c in data.constants do
      if c.isUnsafe || c.isPartial || c.isAxiom then
        throw <| IO.userError s!"Unexpected declaration {c.name} in {mod}"
    for i in data.imports do
      pending := i.module :: pending
  return result

/-- Replay modules in import order. As in Lean's checker, repeated equation
theorems must agree with the signatures already in the environment. -/
def replay (project : Inputs) (base : Kernel.Environment) : IO Unit := do
  let mut env := base
  let mut remaining := project.modules
  repeat
    if remaining.isEmpty then break
    let mut progress := false
    for (mod, data) in remaining do
      if data.imports.any (fun i => remaining.contains i.module) then continue
      let mut cs : Std.HashMap Name ConstantInfo := {}
      for c in data.constants do
        if cs.contains c.name then throw <| IO.userError s!"Duplicate {c.name} in {mod}"
        cs := cs.insert c.name c
      try
        env ← env.replay cs
      catch e =>
        throw <| IO.userError s!"Replaying {mod} failed\n{e}"
      for c in data.constants do
        unless (env.find? c.name).isSome do
          throw <| IO.userError s!"Missing declaration {c.name} in {mod}"
      remaining := remaining.erase mod
      progress := true
    unless progress do throw <| IO.userError "Cyclic project imports"
  unless (env.find? `StrongAdditivity.strong_eligible).isSome do
    throw <| IO.userError "Missing Theorem 1"

end Verification

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← Verification.readProject
  let base ← importModules project.deps {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if (`StrongAdditivity).isPrefixOf name then
      throw <| IO.userError s!"Unexpected project import {name}"
  IO.println s!"Rechecking {project.count} declaration entries from {project.modules.size} modules."
  Verification.replay project base.toKernelEnv
  IO.println "Kernel replay succeeded."
