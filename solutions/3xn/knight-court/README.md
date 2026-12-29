# 3 × 3 chess · Knight Court Chess

**Perfect play gives a draw.** White can open with **1.Rc2**. Black can take the rook, but White gets it back in reserve and can immediately put it on c3.

## Starting position

White starts with a knight on a1, a bishop on b1 and a rook on c1. Black has the same arrangement on the third rank. White moves first.

![Both sides start with knight, bishop and rook from left to right.](assets/start.svg)

The **knight is royal**. It moves like an ordinary knight, but leaving it in check is illegal. Checkmating it wins. Stalemate and infinite play draw.

A captured bishop or rook returns to its original owner. Instead of moving a piece, a player may put one reserve piece on any empty square, provided their knight is safe afterward. **R@c3** means placing a rook from reserve on c3.

This solution uses the NBR arrangement in D. B. Pritchard, *The Classified Encyclopedia of Chess Variants*, §13.2, p. 113. It covers the 3×3 starting position only.

## Exact solution

Let $S$ be the start and $T$ the position after **1.Rc2**. From White’s perspective, a win is $+1$, a draw is $0$ and a loss is $-1$.

White can hold from $T$. Black can hold against every opening from $S$. Since White chooses the first move,

$$
0 \leq V(T) \leq V(S) \leq 0
\quad\Longrightarrow\quad
\boxed{V(S)=V(T)=0}.
$$

## Proof

### Why Black can hold

The knight on a1 has two possible destinations. Black’s rook attacks c2 and Black’s bishop occupies b3, which the rook on c3 protects. Neither knight move is legal. That leaves two bishop moves and two rook moves.

| White opens | Black can play |
| --- | --- |
| 1.Ba2 | 1...Rxc1 |
| 1.Bc2 | 1...Rxc2 |
| 1.Rc2 | 1...Rxc2 |
| 1.Rxc3 | 1...R@a2+ |

In the last row White captures the rook. Black can drop it next to White’s knight and give check.

### Why White can hold

After **1.Rc2 Rxc2**, White can place the captured rook behind Black’s rook. Black can then move across the second rank with check. Gold marks the destination of each move.

![White plays Rc2, Black captures, White drops a rook on c3 and Black checks from a2.](assets/opening.svg)

| Black replies to 1.Rc2 | White can play |
| --- | --- |
| 1...Nxb1 | 2.Rb2 |
| 1...Ba2 | 2.Rxa2 |
| 1...Bxc2 | 2.R@a2 |
| 1...Rxc2 | 2.R@c3 |

### Why the defenses keep working

The certificate stores **4,275 positions** with the attacking side to move. Call this set $H$. The player to move is always listed first, so either color can use the same set.

Let $L(s)$ be the legal successors of $s$. Lean checks the following condition for every $s\in H$ and every $t\in L(s)$.

$$
\operatorname{Stalemate}(t)\quad\lor\quad
\exists u\in L(t),\;u\in H.
$$

Suppose the attacker could force mate from some position in $H$. Choose a shortest such forced mate. After the first move, the defender can either be stalemated or return to $H$ with fewer moves left until forced mate. The first contradicts a win and the second contradicts minimality.

The starting position belongs to $H$, so Black can hold. After **1.Rc2**, Black is the attacker and the position also belongs to $H$, so White can hold. **Knight Court Chess is a draw.** ∎

## One game under perfect play

**1.** Rc2 Rxc2 **2.** R@c3 Ra2+ **3.** Nxb3 B@b2 **4.** Rc2 Ra1 **5.** Rc1 Rxb1 **6.** B@c3 Bxc1 **7.** R@b2 Bxb2 **8.** R@a1 Bxa1 **9.** R@b2 Bxb2

![Black’s bishop captures a dropped rook on a1 and then b2, restoring the first position.](assets/cycle.svg)

After **9...Bxb2** the board, reserves and side to move are identical to those after **7...Bxb2**. White can keep dropping the rook. The cycle illustrates one line. The proof covers all 9,573 opponent moves in the certificate.

## Verification

From this directory, with Lean 4.19.0 installed, run

```sh
cd proof
sh verify.sh
```

[Core.lean](proof/Core.lean) defines legal play. [Sound.lean](proof/Sound.lean) proves the defensive argument. [Result.lean](proof/Result.lean) combines the certificate checks and proves the draw, the opening result and the illustrated line.

The proof uses Lean’s kernel with no C++ solver, external tablebase, `sorry` or `native_decide`. See [verification notes](proof/NOTES.md) for the encoding.
