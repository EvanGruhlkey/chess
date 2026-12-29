# 3 × 8 chess · Vogel’s minigame

**The starting position is a draw under perfect play.** White can hold with **1.d4**. Black can answer **1...d5** and has a defense against every other opening.

![Starting position, 1.d4 and 1...d5 on files d, e and f](assets/opening.svg)

## Starting position

Erni Vogel, *Un enfoque comprensivo-global en ajedrez*, volume I, page 79, diagram A. The name here identifies the diagram. Vogel presents it as a teaching game.

White has Ke1 and pawns on d2, e2 and f2. Black has Ke8 and pawns on d7, e7 and f7. Only the d, e and f files exist.

We use White to move and standard pawn rules, including the initial double step, en passant and promotion to queen, rook, bishop or knight. The diagram leaves some conventions implicit. There are no initial rooks or castling rights. Checkmate wins. Stalemate and infinite play draw. The proof gives neither side a move limit or a repetition claim to help it defend. Adding draw rules that only stop play earlier cannot give either side a forced mate.

## Black’s defense

There are eight legal first moves. Each king move stays on rank 1 and each of the three pawns can advance one or two squares. One verified reply to each is given below.

| White | Black |
| --- | --- |
| 1.Kd1 | d5 |
| 1.Kf1 | f5 |
| 1.d3 | d5 |
| 1.d4 | d5 |
| 1.e3 | f5 |
| 1.e4 | e5 |
| 1.f3 | d5 |
| 1.f4 | d5 |

These replies guarantee Black at least a draw. They need not be unique or the fastest way to win against a mistake.

## Proof

Let $M(s)$ be the legal successors of position $s$. For each defender $D$, we give a finite set $S_D$ containing the initial position. For every $s$ in that set, Lean checks the following.

- On the opponent’s turn, $M(s) \subseteq S_D$.
- On the defender’s turn, if a move exists, $M(s) \cap S_D \ne \varnothing$.
- If the defender has no move, the king is not in check.

| Defender | Positions in the certificate |
| --- | ---: |
| White | 309,981 |
| Black | 569,819 |

The sets can overlap. A position includes the side to move and the en passant target.

Suppose the opponent can force mate from a position in $S_D$. Induct on the proof of forced mate. Immediate mate contradicts the third condition. An attacking move stays in the set by the first condition. Against a forced mate covering every defense, choose the reply supplied by the second condition. In both recursive cases the smaller proof contradicts the induction hypothesis.

Thus neither player can force mate. If $V$ is the result for White with a win worth $1$, a draw $0$ and a loss $-1$, then

$$
0 \le V(s_0) \le 0.
$$

**Therefore $V(s_0)=0$.** The same conclusion holds after **1.d4 d5**.

## A line of play

**1.** d4 d5 **2.** e3 Kd7 **3.** Ke2 Kd6 **4.** Kd3 e5 **5.** e4 dxe4+ **6.** Kxe4 exd4 **7.** Kxd4 Ke6 **8.** Kd3 Ke5 **9.** Ke3 Kd5

White has Ke3 and a pawn on f2. Black has Kd5 and a pawn on f7. After **10.Kf4 Ke6 11.Ke3 Kd5** the same position returns with White to move. Lean checks every step and the repetition. The two certificates cover deviations from this example.

## Formal verification

The main theorem in [Result.lean](proof/Result.lean) is

```lean
theorem vogel_draw : Draw start := ⟨black_safe, white_safe⟩
```

Use Lean 4.19.0 on Linux. From this folder, run

```sh
bash proof/verify.sh
```

All game rules, certificate checks and proofs are in Lean. The large computations use `native_decide`, so the trust base includes Lean’s compiler and runtime. No separate solver or C++ code is required. See [verification notes](proof/NOTES.md).



