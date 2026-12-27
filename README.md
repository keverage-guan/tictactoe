# Tic-tac-toe: two first-player wins

This repository holds two computer-assisted results, each in its own directory with its own paper, programs, Lean 4 formalization and README.

| directory | result | method |
|---|---|---|
| [`width4/`](width4/) | X wins 4^d tic-tac-toe for every d >= 3 (for d >= 4 within 25 moves of their own, whatever independent of d) | explicit strategy: a lifting theorem and a compression lemma reduce all d >= 4 to 109,649 positions, solved by computer |
| [`affine5/`](affine5/) | X wins tic-tac-toe on the affine space AG(m,5) exactly when m >= 3 | classification of the 2-colourings of AG(3,5) without monochromatic line, then strategy stealing for m >= 4 and an endgame argument for m = 3 |

Both main theorems are verified in Lean 4.28.0 without other packages (`width4/lean/`, `affine5/lean/`). Each directory is self-contained: see its README for how to check the proof.
