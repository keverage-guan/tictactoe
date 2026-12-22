import Lean
import Main

/-! Run with `lake env lean Audit.lean`. The mathematical part must use only Lean's standard
axioms; the final theorem also depends on native evaluation. -/

open TicTacToe

#print axioms W.lift
#print axioms isolated_of_three
#print axioms xwins_sw
#print axioms exists_reps
#print axioms relabel_pattern
open Lean Elab Command in
/-- Axioms of the main theorem, with the per-call native axioms grouped by module. -/
elab "#audit_main" : command => do
  let axs ← liftCoreM <| collectAxioms ``first_player_wins
  let (nat, std) := axs.toList.partition fun a => (a.toString.splitOn "native").length > 1
  logInfo m!"standard: {std}\nnative ({nat.length}): {nat.take 4} …"
#audit_main
#check @first_player_wins
#check @xwins
