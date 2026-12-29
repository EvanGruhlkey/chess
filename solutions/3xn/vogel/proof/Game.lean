import Std
namespace Vogel
-- Squares 0,1,2 = d1,e1,f1; 21,22,23 = d8,e8,f8.
-- A nonking is 24 * kind + square. Kinds 0..4 are P,N,B,R,Q.
structure Team where
  king : Nat
  men : List Nat
  deriving Repr, DecidableEq
structure Board where
  white : Team
  black : Team
  ep : Nat   -- target of en passant, or 24
  turn : Bool -- true for Black
  deriving Repr, DecidableEq

def start : Board := ⟨⟨1,[3,4,5]⟩,⟨22,[18,19,20]⟩,24,false⟩

def us (b : Board) := if b.turn then b.black else b.white
def them (b : Board) := if b.turn then b.white else b.black

def occ (a : Team) (j : Nat) : Bool :=
  a.king == j || a.men.any fun x => x % 24 == j

def delta (i j : Nat) := (i-j)+(j-i)
def dx (i j : Nat) := delta (i%3) (j%3)
def dy (i j : Nat) := delta (i/3) (j/3)
def adjacent (i j : Nat) : Bool := max (dx i j) (dy i j) == 1

-- Intermediate squares on an aligned line (vertical, horizontal or diagonal).
def clear (a b : Team) (i j : Nat) : Bool :=
  let n := max (dx i j) (dy i j)
  let step := delta i j / n
  (List.range (n-1)).all fun r =>
    let sq := min i j + step * (r+1)
    !(occ a sq || occ b sq)

def forward (black : Bool) (i : Nat) := if black then i-3 else i+3
def attacks (black : Bool) (a b : Team) (x j : Nat) : Bool :=
  let i := x%24
  let p := x/24
  let u := dx i j
  let v := dy i j
  if i == j then false
  else if p == 0 then u == 1 && j/3 == forward black i / 3
  else if p == 1 then u*v == 2
  else (((p == 2 || p == 4) && u == v) ||
        ((p == 3 || p == 4) && u*v == 0)) && clear a b i j

def danger (black : Bool) (a b : Team) : Bool :=
  adjacent a.king b.king || b.men.any fun x => attacks (!black) b a x a.king
def check (b : Board) := danger b.turn (us b) (them b)

def allowed (b : Board) (x j : Nat) : Bool :=
  let a := us b
  let e := them b
  if j == e.king || occ a j then false
  else if x == 120 then adjacent a.king j
  else if x >= 24 then attacks b.turn a e x j
  else if x%3 != j%3 then
    attacks b.turn a e x j && (occ e j || j == b.ep)
  else
    let z := forward b.turn x
    !occ e j && (j == z ||
      (x/3 == (if b.turn then 6 else 1) && j == forward b.turn z &&
       !occ a z && !occ e z))

def put (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::put x ys

def place (b : Board) (x j kind : Nat) : Option Board :=
  let a := us b
  let e := them b
  let captured := if x < 24 && j == b.ep then forward (!b.turn) j else j
  let enemy : Team := ⟨e.king, e.men.filter fun y => y%24 != captured⟩
  let own : Team := if x == 120 then ⟨j,a.men⟩ else
    ⟨a.king, put (kind*24+j) (a.men.erase x)⟩
  let ep := if x < 24 && delta x j == 6 then (x+j)/2 else 24
  if danger b.turn own enemy then none
  else if b.turn then some ⟨enemy,own,ep,false⟩
  else some ⟨own,enemy,ep,true⟩

def moves (b : Board) : List Board :=
  (120 :: (us b).men).flatMap fun x =>
    (List.range 24).flatMap fun j =>
      if allowed b x j then
        if x < 24 && (j < 3 || j >= 21) then [1,2,3,4].filterMap (place b x j)
        else (place b x j (x/24)).toList
      else []

-- Least winning relation. Stalemate and perpetual play cannot prove a win.
inductive Force (attacker : Bool) : Board → Prop where
  | mate {b} : b.turn ≠ attacker → moves b = [] → check b = true → Force attacker b
  | choose {b c} : b.turn = attacker → c ∈ moves b → Force attacker c → Force attacker b
  | all {b} : b.turn ≠ attacker → moves b ≠ [] →
      (∀ c ∈ moves b, Force attacker c) → Force attacker b

def Draw (b : Board) : Prop := ¬ Force false b ∧ ¬ Force true b
end Vogel
