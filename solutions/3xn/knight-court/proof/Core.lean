import Std
namespace Court
-- Current side N,B,R followed by the other side N,B,R. Square 9 = reserve.
abbrev Pos := Nat
def pack (n b r x y z : Nat) := (((((n*10+b)*10+r)*10+x)*10+y)*10+z)
def start := pack 0 1 2 6 7 8
def dx (a b : Nat) := a-b + (b-a)
def hit (p i j n b r x y z : Nat) : Bool :=
  if i == 9 || i == j then false else
  let u := dx (i%3) (j%3)
  let v := dx (i/3) (j/3)
  if p == 0 then u*v == 2 else
  (if p == 1 then u == v else u*v == 0) &&
    (max u v == 1 || (let h := (i+j)/2;
                       h != n && h != b && h != r && h != x && h != y && h != z))
def danger (n b r x y z : Nat) : Bool :=
  hit 0 x n n b r x y z || hit 1 y n n b r x y z || hit 2 z n n b r x y z
def check (s : Pos) := danger (s/100000) (s/10000%10) (s/1000%10) (s/100%10) (s/10%10) (s%10)
-- Move 9*p+j selects piece p and target j. The next player becomes the first triple.
def step (s m : Nat) : Option Pos :=
  let n := s/100000
  let b := s/10000%10
  let r := s/1000%10
  let x := s/100%10
  let y := s/10%10
  let z := s%10
  let p := m/9
  let j := m%9
  let i := if p == 0 then n else if p == 1 then b else r
  if m >= 27 || j == n || j == b || j == r || j == x then none else
  if !(if i == 9 then j != y && j != z else hit p i j n b r x y z) then none else
  let nn := if p == 0 then j else n
  let bb := if p == 1 then j else b
  let rr := if p == 2 then j else r
  let yy := if j == y then 9 else y
  let zz := if j == z then 9 else z
  if danger nn bb rr x yy zz then none else some (pack x yy zz nn bb rr)
def moves (s : Pos) := (List.range 27).filterMap (step s)
inductive Force : Bool → Pos → Prop where
 | mate (s) : moves s = [] → check s = true → Force false s
 | attack (s t) : t ∈ moves s → Force false t → Force true s
 | defend (s) : moves s ≠ [] → (∀ t ∈ moves s, Force true t) → Force false s
def Draw (s : Pos) := ¬ Force true s ∧ ¬ Force false s

inductive Tree where
 | leaf (s : Nat) (plan : List Nat)
 | fork (cut : Nat) (l r : Tree)
open Tree
def mem (s : Nat) : Tree → Bool
 | leaf t _ => s == t
 | fork k l r => if s < k then mem s l else mem s r
def reply (root : Tree) (t m : Nat) : Bool :=
 if m == 27 then (moves t).isEmpty && !check t else
 match step t m with
 | none => false
 | some u => m < 27 && mem u root
def covers (root : Tree) : List Nat → List Nat → Bool
 | [], [] => true
 | t::ts, m::ms => reply root t m && covers root ts ms
 | _,_ => false
def verify (root : Tree) : Tree → Bool
 | leaf s ms => covers root (moves s) ms
 | fork _ l r => verify root l && verify root r
#eval moves start
