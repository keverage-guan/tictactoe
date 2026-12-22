# Tic-tac-toe on AG(m,5) is a first-player win exactly when m >= 3

**Result.** In tic-tac-toe on the affine space AG(m,5) (points of F_5^m, winning sets the affine lines of 5 points), the first player wins if and only if m >= 3. So tau(1,5) = T(1,5) = 3, in the notation of Bastioni, Giannoni and Lobillo-Olmedo (arXiv:2605.05455).

The proof does not give a strategy for X. It has three steps (`paper.tex`):

1. **Classification (computer-assisted).** Up to affine equivalence, the 2-colourings of AG(3,5) with no monochromatic line are exactly the colourings by the norm F_125 -> F_5. There are 6,000,000 of them, and all have classes of 62 and 63 points.
2. **m >= 4.** Counting over hyperplanes, a class size of 62 rules out such colourings of AG(4,5). So every final position on AG(m,5), m >= 4, contains a line, and strategy stealing applies.
3. **m = 3.** Drawn final positions exist here. But in a norm colouring every point except one lies on three lines whose other four points all have the opposite colour. So a drawn game can only end after the second player has missed an immediate win. With optimal play there is no draw, and X wins.

For m = 1 the game is a trivial draw, and m = 2 is a draw by Carroll and Dougherty (2004).

## Check the formal proof

The statement for every m >= 3 is proved in Lean 4 (4.28.0, no other packages). The proof includes the exhaustive search over colourings of AG(3,5), which is proved sound in Lean and run there as compiled code:

```
cd lean
lake build                             # about 10 minutes on 8 cores; prints the axioms of the main theorems
```

The 15 case files take about 2.5 minutes each and build in parallel; `AG5/Reduce.lean` takes about 6 minutes. The main theorems depend only on `propext`, `Classical.choice`, `Quot.sound` and, through `native_decide`, `Lean.ofReduceBool` and `Lean.trustCompiler`. So neither the C/C++ programs nor a SAT solver have to be trusted, only Lean's kernel and compiler. The identification with norm colourings, and the draws for m <= 2, are not formalized.

- `AG5/Main.lean`: the final statements `first_player_wins` (m >= 3), `first_player_wins_dim3`, `three_critical_dim3`, `ramsey_dim4`, `proper_dim3`, `class_sizes_dim3`.
- `AG5Core/Basic.lean`: coordinates and the second-moment identity. `AG5Core/Search.lean`: the search, its check of each complete colouring (class sizes, critical lines), and its soundness proof. `AG5Core/Tables.lean`: tables and checks.
- `AG5/Case00-14.lean`: the 15 exhaustive searches. `AG5/Reduce.lean`: reduction to them. `AG5/Dim4.lean`: AG(4,5).
- `AG5/Game.lean`: strategy stealing, also on boards with drawn final positions, and the endgame argument. `AG5/Dim3.lean`: critical lines and the win on AG(3,5).

## Rerun the classification

`classification/`: run `./run_all.sh` (about 15 minutes on one core; needs gcc, g++ and Python 3).
- `plane_orbits.c`: the 15 masks in `plane_masks.txt` represent all 118,600 proper plane colourings with at least 15 red points.
- `extend_plane.cpp`: all proper extensions of a plane colouring to AG(3,5), by plain backtracking.
- `norm_colourings.py`, `match_norm.c`: the norm colourings are proper, and every solution is one of them.
- `sat_crosscheck.py`: the same classification with kissat and symmetry breaking (`python3 sat_crosscheck.py /path/to/kissat`).
- `check_ag35_win.py`: in each norm colouring, and in each colouring in `solutions.txt` written by `run_all.sh`, every point but one has exactly three critical lines (Lemma 4.1).
