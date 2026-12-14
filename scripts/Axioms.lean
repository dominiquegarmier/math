import Math
import Lean

open Lean Elab Command

-- Use the source module so that the check also covers declarations outside the Math namespace.
run_cmd do
  let header := (← getEnv).header
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if (`Math).isPrefixOf mod then
      for decl in data.constNames do
        count := count + 1
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            logError m!"{decl} in {mod} depends on {ax}"
  if count == 0 then
    throwError "No project declarations found"
  logInfo m!"Checked the axioms of {count} declarations."
