import TicTacToe.Opening

/-! The checker must reject altered certificates (the results are in the build log). -/

namespace TicTacToe.Tests

/-- Flip a bit in `k` units spread over the stream, and try some wrong inputs. -/
def corrupt (path : System.FilePath) (it : Item) (k : Nat) : IO Unit := do
  let A := Decode.decode (← IO.FS.readFile path)
  let ok := it.check A
  let mut out := s!"intact accepted: {ok} ({A.size} units)\n"
  let mut acc : List Nat := []
  for j in [0:k] do
    let i := (j * 829335751 + 13) % A.size
    if it.check (A.modify i (· ^^^ 1)) then acc := i :: acc
  out := out ++ s!"altered streams accepted: {acc.length} of {k}, at {acc}\n"
  out := out ++ s!"truncated accepted: {it.check (A.extract 0 (A.size / 2))}\n"
  out := out ++ s!"last tree dropped accepted: {it.check (A.modify 0 (· - 1))}\n"
  out := out ++ s!"wrong position accepted: {({it with O := [wd 0 0 0 2]} : Item).check A}\n"
  out := out ++ s!"bound of 5 moves accepted: {({it with n := 5} : Item).check A}"
  IO.println out

end TicTacToe.Tests
