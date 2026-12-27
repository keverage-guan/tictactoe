# Lean 4 formalization

`Main.lean` proves Theorem 1.1 of the paper:

```lean
theorem first_player_wins (d : Nat) (hd : 4 ≤ d) : XWins 25 ([] : List (Cell (Fin d))) []
```

that is, the first player wins `4^d` for every `d ≥ 4` within 25 moves of their own. `xwins` is the
same for `{0,1,2,3}^I`, with `I` any type (finite or infinite) that has four distinct elements.

To know what is proved, read `TicTacToe/Game.lean` (44 lines): cells, lines and `XWins`.

## Build

```
lake build                    # about 2 minutes; set LEAN_NUM_THREADS=3 if memory is short
lake env lean Audit.lean      # prints the axioms used
lake build Tests              # altered certificates are rejected; 4^1 is not a win
```

It needs Lean 4.28.0 (`lean-toolchain`) and no other package.

## What is trusted

- Lean's kernel and its standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Lean's compiler, through `Lean.ofReduceBool` and `Lean.trustCompiler`. `native_decide` runs the
  checker on the certificate, and `bv_decide` proves the bit identities in `Bits.lean`.

The checker itself is proved sound. Neither `check.rs`, `prove.cpp`, the scripts in `scripts/`,
nor the decompressor is trusted.

## Files

| File | Paper |
| --- | --- |
| `TicTacToe/Game.lean` | Section 1: the game |
| `TicTacToe/Lifting.lean` | Lemma 2.3(b), Definitions 3.1 to 3.3, Theorem 3.5 |
| `TicTacToe/Bits.lean` | cells as 16-bit words |
| `TicTacToe/Checker.lean` | the checker (and the untrusted decompressor) |
| `TicTacToe/Sound.lean` | soundness of the checker, with Lemma 5.3 |
| `TicTacToe/Compress.lean` | Lemma 4.2, Definition 4.3, Lemma 4.5, Proposition 4.6 |
| `TicTacToe/Opening.lean` | Table 1, the choice of fibres, the symmetry 1 ↔ 2 |
| `Certificate/*.lean`, `data/` | Proposition 5.2, one module for each row of Table 1 |
| `Main.lean` | Theorem 1.1 |

Difference from the paper: `V' ≤ V` is witnessed by an explicit relabelling of
the fibres instead of by counts.

Not formalized: Corollary 1.2, which needs Patashnik's theorem for `d = 3` and the draws for
`d = 1, 2`.

## Regenerating the data

```
xz -dk ../certificate.txt.xz
python scripts/encode.py ../certificate.txt data
python scripts/gen_cert.py
```
