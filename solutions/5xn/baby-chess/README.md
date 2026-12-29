# 5 × 5 chess · Baby Chess

**The starting position is a draw under perfect play.** White can hold with **1.b3**. Black has a verified defense against every legal opening, including **1.e3**.

## Starting position

White starts with a rook, knight, bishop, queen and king along rank 1, and five pawns on rank 2. Black has the same arrangement rotated 180 degrees. White moves first.

![Baby Chess starting position, with White at the bottom and Black at the top](assets/start.svg)

Standard chess moves apply. Pawns advance one square, capture diagonally and promote to a queen, rook, bishop or knight. There is no double step, en passant or castling. A move cannot leave its own king in check. Checkmate wins. Stalemate and infinite play draw.

Read the diagrams from left to right, then top to bottom. Gold marks a move's destination and red marks a king in check.

## Exact solution

Let $S$ be the starting position. Write $V(s)$ for the value of a position from White's perspective: a win is $+1$, a draw is $0$, and a loss is $-1$. Let $v(m)$ be the value after White opens with $m$.

White has seven legal first moves. The king, queen, bishop and rook are blocked. The knight can jump to a3 or c3, and each pawn can advance one square.

$$
V(S)=\max\{v(\mathrm{Na3}),v(\mathrm{Nc3}),v(\mathrm{a3}),v(\mathrm{b3}),v(\mathrm{c3}),v(\mathrm{d3}),v(\mathrm{e3})\}.
$$

White has a strategy that avoids losing after **1.b3**, so $v(\mathrm{b3})\geq 0$. Black has a strategy that avoids losing after every opening, so every entry is at most zero.

$$
0\leq v(\mathrm{b3})\leq V(S)\leq 0
\quad\Longrightarrow\quad
\boxed{V(S)=v(\mathrm{b3})=0}.
$$

This proves that **1.b3 is optimal**. The proof does not require finding every other drawing opening.

## Proof

### How White holds

White advances the b-pawn one square.

![White opens with b3, placing the pawn directly in the center rank](assets/white-opening.svg)

Black has eight legal replies. The a- and c-pawns can capture on b3 or advance. The d- and e-pawns can advance. The knight can jump from d5 to c3 or e3.

| Black's reply | White's nonloss certificate |
| --- | --- |
| 1...a3 | Covered |
| 1...axb3 | Covered |
| 1...cxb3 | Covered |
| 1...c3 | Covered |
| 1...d3 | Covered |
| 1...e3 | Covered |
| 1...Nc3 | Covered |
| 1...Ne3 | Covered |

The White certificate contains **7,829,570 records**. Each record chooses one legal White move, checks all legal Black replies, or identifies a safe exit. The first record chooses b3 from the starting position. Since every Black reply is covered, White can avoid defeat.

### How Black holds

![The seven legal White openings, with the destinations highlighted in gold](assets/black-openings.svg)

Black needs one nonlosing continuation against each opening, not a win against all of them.

| White opens | Black's certificate | Bound for White |
| --- | --- | --- |
| 1.Na3 | Six-opening certificate | $v(\mathrm{Na3})\leq 0$ |
| 1.Nc3 | Six-opening certificate | $v(\mathrm{Nc3})\leq 0$ |
| 1.a3 | Six-opening certificate | $v(\mathrm{a3})\leq 0$ |
| 1.b3 | Six-opening certificate | $v(\mathrm{b3})\leq 0$ |
| 1.c3 | Six-opening certificate | $v(\mathrm{c3})\leq 0$ |
| 1.d3 | Six-opening certificate | $v(\mathrm{d3})\leq 0$ |
| 1.e3 | Parent certificate and its handoffs | $v(\mathrm{e3})\leq 0$ |

The six-opening certificate covers 13,597,179 records. The remaining certificates close the e3 branch.

### The e3 branch

Against **1.e3**, Black plays **1...dxe3**, capturing the e-pawn with the d-pawn.

![White advances e3 and Black captures it with the pawn from d4](assets/e3-opening.svg)

White can recapture, develop pieces or allow the black pawn to advance. The parent certificate covers every legal White continuation after the capture. Some positions are proved by smaller certificates rather than duplicated in the parent.

Consider the continuation **2.dxe3 Nxe3 3.Bxe3 Bxe3 4.a3 b3 5.Nc3**. The knight exchange and bishop recapture remove material from the center. The b-pawn advance creates a new threat on c2.

![The knight and bishop exchanges, followed by a3, b3 and Nc3, reach the cycle certificate's root](assets/knight.svg)

Another branch begins with **2.a3 e2 3.Qxe2 e3**. The advanced black pawn draws the white queen out. Black then advances its other e-pawn to e3.

![Black pushes to e2, White captures with the queen and Black advances the remaining e-pawn](assets/push.svg)

The following table lists the certificate handoffs. An arrow means the first certificate reaches a position whose nonloss is supplied by the second. It is not a claim that the illustrated moves are forced or that these are the only possible continuations.

| Certificate | Handoffs |
| --- | --- |
| Parent | Knight, QC, BC, Case7, Push |
| Knight | A3 |
| A3 | NC |
| NC | Cycle |
| Push | Strategy |
| Strategy | Bishop, Pawn, Queen, Capture |
| BC, QC, Case7, Cycle, Bishop, Pawn, Queen, Capture | None |

Lean checks the leaves first, then the certificates depending on the leaves, until the parent is closed. Every handoff is required to be the exact named board and side to move. The result is that Black can hold against **1.e3**, and thus every opening.

### How the draw is verified

Let $L(s)$ be the set of legal successors of a position $s$, including whose turn it is. Write $W_A(n)$ for the set of positions from which attacker $A$ can force mate within $n$ plies.

At depth zero, $W_A(0)$ contains exactly the positions where the opponent is checkmated. Let $T(s)$ denote the side to move. The recursive winning sets are

$$
\begin{aligned}
W_A(n+1)=\;&W_A(n)\\
&\cup\{s:T(s)=A,\ L(s)\cap W_A(n)\ne\varnothing\}\\
&\cup\{s:T(s)\ne A,\ L(s)\ne\varnothing,\ L(s)\subseteq W_A(n)\}.
\end{aligned}
$$

The attacker needs one winning move. The defender must have no safe move. The nonempty condition excludes stalemate from wins. A forced mate has a finite winning derivation with some rank $n$; Lean proves the equivalence of the ranked and ordinary definitions.

Each certificate supplies a defense strategy. If $H_A$ is the covered set of positions for defender $A$ (including safe continuations), its closure property at nonterminal positions is

$$
\begin{cases}
L(s)\cap H_A\ne\varnothing & \text{if }A\text{ moves},\\
L(s)\subseteq H_A & \text{if the opponent moves}.
\end{cases}
$$

The checker accepts stalemate, a named handoff already proved safe, or a legal defense that leaves the attacker without material other than its king. A bare king cannot legally give check; it can never regain material. Lean proves this safe-exit rule.

If a covered position admitted a winning derivation for the attacker of rank $n$, closure would yield another covered position with a winning derivation of strictly smaller rank.

$$
\exists s\in H_A:\ s\in W_{\overline A}(n)
\quad\Longrightarrow\quad
\exists t\in H_A,\ k<n:\ t\in W_{\overline A}(k).
$$

Choose the least rank of any such winning derivation. The implication contradicts its minimality. Hence no winning derivation exists against the strategy, including when the graph contains cycles.

| Strategy | Verified certificate records |
| --- | ---: |
| White | 7,829,570 |
| Black, six openings | 13,597,179 |
| Black, e3 branch and dependencies | 53,974,392 |
| Total | **75,401,141** |

The records are not globally unique board positions; separate graphs can overlap. Every certificate passed.

**White can avoid losing and Black can avoid losing. Therefore Baby Chess is a draw under perfect play.** ∎

## An example of repetition

The following legal continuation illustrates a cycle within the e3 branch.

**1.** e3 dxe3 **2.** dxe3 Nxe3 **3.** Bxe3 Bxe3 **4.** a3 b3 **5.** Nc3 bxc2 **6.** Qxc2 Qb3 **7.** Qd1 Qxd1+ **8.** Rxd1 Bc5 **9.** Ne2 Be3 **10.** Nc3 Bc5

![The position after 8...Bc5 returns after four further plies, following Ne2, Be3, Nc3 and Bc5](assets/cycle.svg)

The first and last boards are identical, including whose turn it is. Lean confirms both the legality of this line and the repeated state. The four-ply cycle can continue indefinitely. This is an illustration of repetition, not by itself a proof against every deviation. That is why the certificates also cover every legal reply.

## Formal verification

The final Lean theorem in [Finish.lean](proof/Finish.lean) is unconditional:

```lean
theorem BabyChessOrdinaryDraw :
    ¬ OrdinaryMate false start ∧ ¬ OrdinaryMate true start
```

All sixteen certificates pass in Lean 4.19.0. There are no outstanding handoffs, unproven certificate premises or `sorry` statements. The certificate checker and its mathematical soundness proof are written in Lean; the original C++ search and checker are not required.

Run:

```sh
JOBS=4 bash proof/verify.sh
```

The proof uses `native_decide`, trusting Lean's native compiler and runtime rather than reducing all large computations solely in the kernel. The game rules are specified in this package. The full rules, checker, counts by certificate, verification instructions and trust assumptions are in [proof notes](proof/NOTES.md).

