import Certificate.R0001
import Certificate.R0003
import Certificate.R0011
import Certificate.R0012
import Certificate.R0013
import Certificate.R0033
import Certificate.R0111
import Certificate.R0112
import Certificate.R0113
import Certificate.R0123
import Certificate.R0133
import Certificate.R0333
import Certificate.R1111
import Certificate.R1112
import Certificate.R1113
import Certificate.R1122
import Certificate.R1123
import Certificate.R1133
import Certificate.R1233
import Certificate.R1333
import Certificate.R3333

/-!
# Main theorem

The first player wins `4^d` for every `d ≥ 4`, within 25 moves of his own.
See `TicTacToe/Game.lean` for the definition of `XWins`.
-/

namespace TicTacToe

universe u

theorem rows_ok : ∀ r ∈ rows, RowOK.{u} r :=
  List.forall_mem_cons.2 ⟨R0001.ok,
  List.forall_mem_cons.2 ⟨R0003.ok,
  List.forall_mem_cons.2 ⟨R0011.ok,
  List.forall_mem_cons.2 ⟨R0012.ok,
  List.forall_mem_cons.2 ⟨R0013.ok,
  List.forall_mem_cons.2 ⟨R0033.ok,
  List.forall_mem_cons.2 ⟨R0111.ok,
  List.forall_mem_cons.2 ⟨R0112.ok,
  List.forall_mem_cons.2 ⟨R0113.ok,
  List.forall_mem_cons.2 ⟨R0123.ok,
  List.forall_mem_cons.2 ⟨R0133.ok,
  List.forall_mem_cons.2 ⟨R0333.ok,
  List.forall_mem_cons.2 ⟨R1111.ok,
  List.forall_mem_cons.2 ⟨R1112.ok,
  List.forall_mem_cons.2 ⟨R1113.ok,
  List.forall_mem_cons.2 ⟨R1122.ok,
  List.forall_mem_cons.2 ⟨R1123.ok,
  List.forall_mem_cons.2 ⟨R1133.ok,
  List.forall_mem_cons.2 ⟨R1233.ok,
  List.forall_mem_cons.2 ⟨R1333.ok,
  List.forall_mem_cons.2 ⟨R3333.ok,
  fun _ h => nomatch h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Theorem 1.1 for an arbitrary index set `I`, finite or infinite, with at least four elements:
starting from the empty board, X wins `{0,1,2,3}^I` within 25 moves of his own. -/
theorem xwins (I : Type u) (e : Fin 4 → I) (he : ∀ a b, e a = e b → a = b) :
    XWins 25 ([] : List (Cell I)) [] := xwins_of_rows rows_ok he

/-- Theorem 1.1: the first player wins `4^d` for every `d ≥ 4`, within 25 moves of his own. -/
theorem first_player_wins (d : Nat) (hd : 4 ≤ d) : XWins 25 ([] : List (Cell (Fin d))) [] :=
  xwins (Fin d) (Fin.castLE hd) fun a b h => Fin.ext (by simpa using congrArg Fin.val h)

end TicTacToe
