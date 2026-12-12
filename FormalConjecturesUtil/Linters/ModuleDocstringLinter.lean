/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Lean
meta import Std.Sync.Mutex

/-!
# The Module Docstring Linter

This file implements a linter that enforces module docstring hygiene:

1. **Missing module docstring**: warns on the first command after the header
   when no `/-! ... -/` block has been seen.
2. **Duplicate module docstrings**: warns when a file has more than one
   `/-! ... -/` block (subsequent blocks should be regular `/- ... -/`
   comments).
-/

public section

open Lean Elab Meta Command Linter

register_option linter.style.moduleDocstring : Bool := {
  defValue := true
  descr := "enable the module docstring linter"
}

namespace ModuleDocstringLinter

/-- Cache two header positions so overlapping files can reuse both parses. -/
private initialize headerEndCache : Std.Mutex (List (String × String.Pos.Raw)) ←
  Std.Mutex.new []

private def isFirstCommand : CommandElabM Bool := do
  let ctx ← read
  -- `Elab.process` starts at position zero for command strings without a parsed header.
  if ctx.cmdPos == 0 then return true
  let source := ctx.fileMap.source
  -- `cmdPos` refers to the outer command, even after `withSetOptionIn`.
  if let some pos := (← headerEndCache.atomically get).lookup source then
    return ctx.cmdPos == pos
  let (_, state, _) ← Parser.parseHeader
    { inputString := source, fileName := ctx.fileName, fileMap := ctx.fileMap }
  headerEndCache.atomically do
    modify fun cache => (cache.insert (source, state.pos)).take 2
  return ctx.cmdPos == state.pos

/-- The module docstring linter checks two things:
- A file that begins its body without a `/-! ... -/` block gets one warning
  on its first command.
- A file that has **more than one** `/-! ... -/` block gets a
  warning on each extra block. -/
def moduleDocstringLinter : Linter where run := withSetOptionIn fun stx ↦ do
  unless getLinterValue linter.style.moduleDocstring (← getLinterOptions) do return
  let env ← getEnv
  let numDocs := (getMainModuleDoc env).size + (getMainVersoModuleDocs env).snippets.size
  if stx.getKind == ``Lean.Parser.Command.moduleDoc then
    if numDocs > 1 then
      logLint linter.style.moduleDocstring stx
        "This file has more than one module docstring \
         (`/-! ... -/`). Only the first one is treated as \
         module documentation; convert additional ones to \
         regular comments (`/- ... -/`)."
  else if numDocs == 0 then
    if ← isFirstCommand then
      logLint linter.style.moduleDocstring stx
        "This file has no module docstring (`/-! ... -/`). \
         Add one after the imports to document the file."

initialize addLinter moduleDocstringLinter

end ModuleDocstringLinter
