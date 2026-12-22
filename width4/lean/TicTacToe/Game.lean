/-!
# The game `4^I`

Board, winning lines, and what it means for X to win within `n` of his own moves
(Section 1 and the start of Section 2 of the paper).

This is the only file, together with the statements in `Main.lean`, that has to be
read to know *what* is proved.
-/

namespace TicTacToe

universe u v

/-- Cells of the board `{0,1,2,3}^I`. -/
abbrev Cell (I : Type u) := I → Fin 4

/-- `L 0, …, L 3` is a winning line: every coordinate is `t`, `3 - t` or constant,
and not every coordinate is constant. (`Fin.rev t = 3 - t`.) -/
def IsLine {I : Type u} (L : Fin 4 → Cell I) : Prop :=
  (∀ i, (∀ t, L t i = t) ∨ (∀ t, L t i = Fin.rev t) ∨ (∃ c, ∀ t, L t i = c)) ∧
  (∃ i, (∀ t, L t i = t) ∨ (∀ t, L t i = Fin.rev t))

/-- The stones `S` contain a complete winning line. -/
def HasLine {I : Type u} (S : List (Cell I)) : Prop :=
  ∃ L : Fin 4 → Cell I, IsLine L ∧ ∀ t, L t ∈ S

/-- X owns the cells `X`, O owns the cells `O`, neither player has a line yet, and X is to
move. `XWins n X O` says that X can force a win using at most `n` further moves of his own:
he has a move to an empty cell that either completes a line, or after which O has at least
one legal move (so that the game is not drawn) and, for every legal move of O, O has not
completed a line and X can force a win within `n - 1` further moves. -/
def XWins {I : Type u} : Nat → List (Cell I) → List (Cell I) → Prop
  | 0, _, _ => False
  | n + 1, X, O => ∃ x, x ∉ X ∧ x ∉ O ∧
      (HasLine (x :: X) ∨
        ((∃ y, y ∉ x :: X ∧ y ∉ O) ∧
          ∀ y, y ∉ x :: X → y ∉ O → ¬ HasLine (y :: O) ∧ XWins n (x :: X) (y :: O)))

theorem HasLine.mono {I : Type u} {S T : List (Cell I)} (h : ∀ c, c ∈ S → c ∈ T) :
    HasLine S → HasLine T
  | ⟨L, hL, hS⟩ => ⟨L, hL, fun t => h _ (hS t)⟩

end TicTacToe
