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

meta import FormalConjecturesUtil.Linters.ModuleDocstringLinter

/-!
# Tests for missing module docstrings

The warning belongs to the first command, even when commands are linted asynchronously
or a file is elaborated again in the same process.
-/

open Lean Elab Command

private meta def checkMissingDocstring (body : String) (expected : List Position) :
    CommandElabM Unit := do
  let input := "prelude\nimport Init.Prelude -- Import comment.\n\n" ++ body
  let ctx := Parser.mkInputContext input "ModuleDocstringLinterMissing.lean"
  let (header, parserState, messages) ← Parser.parseHeader ctx
  let env ← importModules (headerToImports header) {}
  for async in [true, true, false] do
    let opts := Elab.async.set {} async
    let result ← Elab.IO.processCommands ctx parserState (Command.mkState env (opts := opts))
    let messages := (messages ++ result.commandState.messages).toList
    for msg in messages do
      unless msg.severity == .warning && msg.data.hasTag (· == `linter.style.moduleDocstring) do
        throwError "{msg.data}"
    let positions := messages.map (·.pos)
    unless positions == expected do
      throwError "Expected module docstring warnings at {repr expected}, got {repr positions}"

#guard_msgs in
run_cmd do
  let declarations := "def first : Nat := Nat.zero\n\
    def second : Nat := Nat.succ first\n"
  checkMissingDocstring declarations [{ line := 4, column := 0 }]
  -- Moving the comment changes the header position without changing the filename or file size.
  let namespaceBody := "namespace Example\n" ++ declarations ++ "end Example\n"
  checkMissingDocstring (namespaceBody ++ "-- Comment\n") [{ line := 4, column := 0 }]
  checkMissingDocstring ("-- Comment\n" ++ namespaceBody) [{ line := 5, column := 0 }]
  checkMissingDocstring ("set_option pp.universes true in\n  " ++ declarations)
    [{ line := 5, column := 2 }]
  checkMissingDocstring ("set_option linter.style.moduleDocstring false in\n" ++ declarations) []
