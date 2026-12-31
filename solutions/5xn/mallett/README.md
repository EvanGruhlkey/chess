# 5 × 5 chess · Mallett Chess

**White can force checkmate in exactly 31 plies.** White opens with **1.d3** and can force mate by move 16. Black can hold out through move 15 against every opening.

## Starting position

From a1 to e1, White starts with a rook, knight, king, queen and knight. Black has the same arrangement on rank 5 with bishops in place of the knights. White has five pawns on rank 2 and Black has five on rank 4. White moves first.

![Mallett Chess starting position, with White at the bottom and Black at the top](assets/start.svg)

Pawns advance one square, capture diagonally and promote to a queen, rook, bishop or knight. There is no double step, en passant or castling. A move cannot leave your king in check. Checkmate wins. Stalemate and infinite play draw.

Read the diagrams from left to right. Gold marks a move's destination and red marks a king in check.

## Exact solution

Mehdi Mhalla and Frédéric Prost reported a forced win for White in 25 moves on their [Mini Chess Resolution](https://membres-lig.imag.fr/prost/MiniChessResolution/) page. We improve this upper bound to 16 moves and prove that it is optimal.

Let $S$ be the starting position and $\mathrm{DTM}(S)$ denote the
distance to mate under optimal play, measured in plies.

White can force checkmate within 31 plies. Black can prevent
checkmate through ply 29. Since White can only deliver checkmate
on an odd ply,

$$
29 < \mathrm{DTM}(S) \leq 31
\quad\Longrightarrow\quad
\boxed{\mathrm{DTM}(S)=31}.
$$

This proves that **1.d3 is optimal**. Other openings may be equally fast.

## Proof

### How White wins

White advances the d-pawn one square, freeing d2 for the queen.

![White advances the pawn from d2 to d3](assets/white-opening.svg)

Black has six legal replies. The d-pawn is blocked. The a- and b-pawns can advance. The c- and e-pawns can either advance or take on d3.

| Black's reply | White's continuation |
| --- | --- |
| 1...a3 | 2.b3 |
| 1...b3 | 2.axb3 |
| 1...c3 | 2.b3 |
| 1...cxd3 | 2.cxd3 |
| 1...exd3 | 2.Nxd3+ |
| 1...e3 | 2.b3 |

White's recapture on d3 depends on which pawn Black used.

After **1...cxd3**, White recaptures with **2.cxd3**. The c-file is now open in front of both kings.

![Black takes from c4 and White recaptures from c2, clearing the c-file](assets/c-file.svg)

After **1...exd3**, White plays **2.Nxd3+**. The knight comes from e1. From d3 it checks the king on c5 and attacks the bishop on e5.

![Black takes from e4 and the knight jumps from e1 to d3, giving check and attacking the bishop on e5](assets/e-file.svg)

The strategy assigns each position a legal White move and a positive integer called its rank. A rank of $r$ means White can force mate in at most $r$ more moves. The starting rank is 16. Every legal Black reply leads to a position of smaller rank.

At rank 1, White's move must leave Black without a reply, since no smaller positive rank exists. Lean checks that every such ending is checkmate. By induction on the rank, White can force mate within 16 moves.

### How Black holds out

White has eight legal first moves. The knight on b1 can jump to a3 or c3. The knight on e1 can jump to d3. Each of the five pawns can advance.

![The three knight destinations and five pawn destinations highlighted in gold](assets/opening-choices.svg)

To rule out a shorter mate, Black needs one defense against each opening.

| White opens | Black replies |
| --- | --- |
| 1.Na3 | 1...bxa3 |
| 1.Nc3 | 1...dxc3 |
| 1.Nd3+ | 1...cxd3 |
| 1.a3 | 1...bxa3 |
| 1.b3 | 1...axb3 |
| 1.c3 | 1...dxc3 |
| 1.d3 | 1...c3 |
| 1.e3 | 1...dxe3 |

The [defense proof](proof/Remaining15.lean) covers every White continuation after each of these replies. White can change plans at any point.

### The d3 branch

After **1.d3**, Black plays **1...c3**. White continues with **2.b3**.

![White plays d3, Black answers c3 and White continues with b3](assets/defense.svg)

Let $T$ be the position after **1.d3 c3**. Beginning with **2.b3**, White can force mate in 15 more White moves. [D6.lean](proof/D6.lean) rules out mate in 14 against best defense for all nine legal second moves.

Against **2.b3**, Black plays **2...e3**. White now has six legal moves. The knight on b1 has three, the queen has one and the pawns have two.

![After 2...e3 the knight can play Na3, Nxc3 or Nd2, the queen can play Qd2, and the pawns can play a3 or bxa4](assets/e3-replies.svg)

[D6_5.lean](proof/D6_5.lean) checks a defense against each of these six moves. Together, the two bounds give $D(T)=2\cdot 15-1=29$ plies. Counting **1.d3 c3** gives 31 plies from the start.

### How the bounds are verified

For a position $s$ with White to move, let $W_k(s)$ mean that White can force checkmate in at most $k$ more White moves. Write $L_W(s)$ and $L_B(s)$ for the positions reachable by one legal White or Black move, respectively. Let $C_B(t)$ mean that Black is in check.

With no White moves left, $W_0(s)$ is false. For the next step, [Base.lean](proof/Base.lean) uses the recurrence

$$
\begin{aligned}
W_{k+1}(s) \iff {} & \exists t \in L_W(s), \\
& (L_B(t) \ne \varnothing \lor C_B(t)) \\
& {} \land \bigl(\forall u \in L_B(t),\ W_k(u)\bigr).
\end{aligned}
$$

White needs one move that works against every Black reply. If there are no replies, the last condition holds automatically. The check condition then distinguishes checkmate from stalemate.

For the lower bound, the choices reverse. For every White move, Black needs just one reply that rules out mate in the remaining moves. A move that stalemates Black also fails to win. Repeating this argument through White's fifteenth move rules out every shorter forced mate.

Applying the two arguments at the starting position gives

$$
W_{16}(S) \land \neg W_{15}(S).
$$

**White can force mate in 31 plies and Black can prevent any faster forced mate.** ∎

## An example of checkmate

**1.** d3 c3 **2.** b3 e3 **3.** a3 bxa3 **4.** b4+ Kxb4 **5.** Nxa3 Kc5 **6.** Kb1 Bc4 **7.** dxc4 Qxc4 **8.** Nd3+ Kd5 **9.** Nxc4 a3 **10.** Nxa5 Ke4 **11.** Rxa3 Kd5 **12.** Kc1 Ke4 **13.** Nc5+ Kd5 **14.** Rxc3 d3 **15.** Qxd3+ Bd4 **16.** Qe4#

![The queen checks from d3, Black blocks with Bd4 and White mates on e4](assets/mate.svg)

From **11.Rxa3** onward, each Black reply in this line is forced. After **15.Qxd3+**, Black can only block with **15...Bd4**. White then plays **16.Qe4#**. The queen checks from the square next to the king, leaving no room for a second block.

The knight on c5 protects the queen on e4. The rook on c3 protects that knight. The knight on a5 covers c4, the queen covers e5 and Black's own bishop occupies d4. The king has no escape.

[Examples.lean](proof/Examples.lean) verifies a 31-ply game for each of Black's six replies. The winning strategy covers every other legal Black reply along the way.

## Formal verification

[Exact.lean](proof/Exact.lean) proves that 16 is the unique minimum.

```lean
theorem mallett_minimum (n : Nat) : Shortest n ↔ n = 16
```

Here $n$ counts White moves. [Theorem.lean](proof/Theorem.lean) proves the upper bound and [Remaining15.lean](proof/Remaining15.lean) proves the lower bound.

| Verified component | Count |
| --- | ---: |
| White strategy records | 652,791 |
| Black defense tables | 1,205 |
| Black defense records | 831,416,127 |
| Lean source modules | 1,387 |

A position can appear in several defense tables. The record count includes these overlaps.

[Ranking.lean](proof/Ranking.lean) proves that the winning strategy cannot repeat a position with the same side to move and respects the 100-ply clock. The lower bound holds even if White can ignore draw claims.

Run the full proof from this directory with Lean 4.19.0 on Linux.

```sh
JOBS=4 bash proof/verify.sh
```

The full check can take several hours. Two C utilities decompress the inputs. Lean checks the resulting moves independently using `native_decide`, which trusts Lean's compiler and runtime. No C++ chess engine is required. See the [proof notes](proof/NOTES.md) for the rules, certificate format and verification steps.
