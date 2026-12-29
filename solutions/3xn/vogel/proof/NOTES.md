# Verification notes

Run `bash verify.sh` with the Linux Lean 4.19.0 distribution on PATH. The script needs only Lean, its bundled compiler driver and a shell. It produces intermediate files in this directory. All inputs are included.

## What Lean checks

- [Game.lean](Game.lean) defines the starting board, legal moves, attacks after captures, check and the inductive forced-mate relation. False means White and true means Black. Squares are numbered from d1 = 0 to f8 = 23 in rank order. Only d, e and f are playable.
- [Check.lean](Check.lean) defines the finite safety test. The theorem `sound` proves by induction that verification excludes a forced mate by the opposing color.
- [White.lean](White.lean) and [Black.lean](Black.lean) check the complete sets for the two defenders. White also proves the legality and safety of 1.d4.
- [Result.lean](Result.lean) proves `vogel_draw`, counts the openings and proves `playable`. At every covered nonterminal defender position, the list of certified moves is nonempty and every listed successor is legal and safe.
- [Play.lean](Play.lean) implements the lookup. [Examples.lean](Examples.lean) checks the reply table, the draw after 1.d4 d5, and a line returning to the same board, turn and en passant state.

## Certificate format

W.hex and B.hex are sorted sets of candidate positions. Each row is 15 lowercase hexadecimal digits followed by LF. Bits are numbered from zero, least significant first.

| Bits | Meaning |
| --- | --- |
| 0 | Turn |
| 1–5 | En passant target, or 24 |
| 6–10 | White king |
| 11–15 | Black king |
| 16–36 | Three White slots of seven bits each |
| 37–57 | Three Black slots of seven bits each |

A slot holds 24 times the piece kind plus the square. Kinds 0 through 4 denote pawn, knight, bishop, rook and queen. Unused slots contain 120. Remaining slots are sorted in increasing order.

The search that proposed these sets used a separate C program. Its evaluations, move generator and search restrictions are untrusted and unnecessary for verification. Lean generates legal moves from scratch. It checks every row and compares the full decoded board on every successful lookup. The tag and binary search only suggest a row. The proof assumes neither a collision-free tag nor a correct sorting algorithm for the input file.

## Trust

The verification script compiles Game.lean and Check.lean through Lean’s C backend for speed. It uses no handwritten native code. The verification run reported

```text
'Vogel.vogel_draw' depends on axioms: [propext, Lean.ofReduceBool, Quot.sound]
```

The `Lean.ofReduceBool` dependency comes from `native_decide`. This is a native Lean verification, with the compiler and runtime in the trust base. It is not a kernel-only reduction. There are no open proof obligations. The theorem concerns the rules defined in Game.lean. No priority claim is made.
