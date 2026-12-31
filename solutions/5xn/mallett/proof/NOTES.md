# Mallett Chess · proof notes

## Result

[Exact.lean](Exact.lean) combines a White strategy that forces checkmate within 16 White moves with a Black defense against every attempt to mate within 15. White moves first, so the optimal distance is $2\cdot16-1=31$ plies. The proof determines the value of the starting position. It leaves open whether other first moves are equally fast.

## Game

[Game.lean](Game.lean) defines the starting board, attacks, promotion, legal moves, check and the half-move clock. The board is a 25-element array with a1 at index 0 and e5 at 24. Zero denotes an empty square. Values 1 through 6 denote a White pawn, knight, bishop, rook, queen and king. Add six for Black.

The move from square $i$ to square $j$ has code $25i+j+625r$. The promotion code $r$ is zero for an ordinary move and 2 through 5 for a knight, bishop, rook or queen. For example, d2 to d3 is $25\cdot8+13=213$.

Let $W_k(s)$ mean that White can force mate from $s$ in at most $k$ more White moves. Write $L_W$ and $L_B$ for legal successors and $C_B$ for check against Black. [Base.lean](Base.lean) defines `Forced` by

$$
W_0(s)=\mathrm{false},
$$

$$
W_{k+1}(s) \iff \exists t\in L_W(s),\quad
(L_B(t)\ne\varnothing \lor C_B(t)) \land
\forall u\in L_B(t),\ W_k(u).
$$

If Black has no legal move, the first condition requires check. A stalemate cannot satisfy the recurrence.

## White strategy

[Final.lean](Final.lean) checks all 652,791 records of the strategy. Each hexadecimal row contains 32 digits for the board, four for White's move, two for the rank and two for the clock bound. The low nibble is a1.

For each row, Lean checks the proposed White move and generates every legal Black response. Each resulting position has a lower rank. [Ranking.lean](Ranking.lean) extends this decreasing measure to both players' turns. The strategy respects the 100-ply clock and cannot repeat a position with the same side to move. [Theorem.lean](Theorem.lean) proves the initial rank is 16.

## Black defense

[Remaining15.lean](Remaining15.lean) covers the eight legal White openings using [D0](D0.lean), [D1](D1.lean), [D2](D2.lean), [D3](D3.lean), [D4](D4.lean), [D5](D5.lean), [D6](D6.lean) and [D7](D7.lean). [Join.lean](Join.lean) proves how a legal Black response and defenses against all White continuations combine. The lower bound gives White the freedom to choose a different move after each history and ignores draw claims.

[Replay.lean](Replay.lean) reconstructs the 1,205 defense tables. [ReplaySound.lean](ReplaySound.lean) proves that successful checks imply the required defense. The tables contain 831,416,127 records in total, including overlaps.

## Reproduction

Use Lean 4.19.0 with its bundled leanc, Bash, GNU coreutils, xargs, gzip, xz and a GNU C compiler supporting 128-bit integers on 64-bit Linux. Run from this directory.

```sh
bash verify-upper.sh
JOBS=4 bash verify.sh
```

The first command checks the winning strategy and six examples. The second includes those checks and proves optimality. The full build can take several hours. Allow several GB of disk space. Each large table can use over 1 GB of memory. The default is one worker.

[prepare.sh](prepare.sh) expands the compressed inputs and compares them with [inputs.sha256](inputs.sha256). Each file in [tables](tables/) stores a sequence of move indices. [expand.c](expand.c) restores runs of zeroes and [unpack.c](unpack.c) converts those indices to Lean’s input format. Both are standalone C utilities for decompression. The proof does not import either utility or assume that its output is correct. Lean checks the reconstructed moves and coverage independently. No C++ program or external chess engine is needed.

The full proof uses `native_decide`. It trusts Lean's compiler and runtime through `Lean.ofReduceBool`. The other dependencies printed for both final theorems are `propext`, `Classical.choice` and `Quot.sound`. No proof depends on `sorryAx`.

## Repository files

Commit the compressed tables, strategy, source files, manifest, checksums and scripts in this directory. Generated move streams, build products and the expanded strategy are excluded by [.gitignore](.gitignore). The [illustrations](../assets/) use the same piece artwork as the other solutions.
