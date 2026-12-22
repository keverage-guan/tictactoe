# Tic-tac-toe of width four is a first-player win in every dimension at least three

**Result.** X (the first player) wins 4^d for every d >= 4, in at most 25 moves of his own, whatever d is. With Patashnik's theorem for d = 3, X wins 4^d exactly when d >= 3.

The proof is computer-assisted. The human part (Sections 2 to 4 of `paper.pdf`) reduces all d >= 4 to finitely many positions in dimension at most 8. The computer part shows X wins each of them.

## Check the proof

```
xz -dk certificate.txt.xz              # about 400 MB of text
rustc -O check.rs
./check < certificate.txt              # about 1 minute; ends with "VERIFIED"
./check full < certificate.txt         # about 2 minutes; tests every reply on the 4-dimensional boards
```

For this check, `check.rs` is the only program that has to be trusted.

## Check the formal proof

X's win on 4^d for every d >= 4, within 25 moves, is also proved in Lean 4 (4.28.0, no other packages):

```
cd lean
lake build                             # about 2 minutes
lake env lean Audit.lean               # prints the axioms used
```

Here neither `check.rs` nor `prove.cpp` has to be trusted, only Lean's kernel and compiler. The d = 3 case (Patashnik's theorem) and the draws for d <= 2 are not formalized. See `lean/README.md`.

## Files

- `paper.pdf`, `paper.tex`, `stats.tex`, `table.tex`: the paper. The last two are written by `mk_stats.py` from the saved program outputs.
- `check.rs`: independent checker.
- `certificate.txt.xz`: the winning trees.
- `prove.cpp`, `positions.txt`, `generate.sh`: the search. `bash generate.sh 2` rebuilds the certificate.
- `lean/`: the Lean formalization, with its own copy of the certificate.
- `play.py`: plays the strategy on full boards. `python3 play.py certificate.txt 400 4 9 7`
- `check_output.txt`, `check_full_output.txt`, `play_output.txt`: outputs of the runs quoted in the paper.