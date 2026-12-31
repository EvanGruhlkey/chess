import Std
local instance : Monad List where
 pure a := [a]
 bind l f := l.flatMap f
local instance : Alternative List where
 failure := []
 orElse l f := l ++ f ()
abbrev M := Nat × Nat × Nat × Nat × Nat
def decode : List Nat → List M
 | a::b::c::d::e::xs => (a,b,c,d,e)::decode xs
 | _ => []
abbrev B := Array Nat
def start : B := #[4,2,6,5,2,1,1,1,1,1,0,0,0,0,0,7,7,7,7,7,10,9,12,11,9]
def sq := List.range 25
def owns (b : B) (w : Bool) (i : Nat) : Bool := b[i]! != 0 && (b[i]! <= 6) == w
def kind (b : B) (i : Nat) := (b[i]! - 1)%6+1
def reaches (b : B) (w : Bool) (i j : Nat) : Bool :=
 let x := Int.ofNat (j%5) - Int.ofNat (i%5)
 let y := Int.ofNat (j/5) - Int.ofNat (i/5)
 let a := x.natAbs
 let d := y.natAbs
 let n := max a d
 let k := kind b i
 if i == j then false
 else if k == 1 then y == (if w then 1 else -1) && (if b[j]! == 0 then a == 0 else a == 1)
 else if k == 2 then a*d == 2
 else if k == 6 then n == 1
 else ((k != 4 && a == d) || (k != 3 && a*d == 0)) &&
   (List.range (n-1)).all fun h => b[(Int.ofNat i + (x.sign + 5*y.sign)*(Int.ofNat h+1)).toNat]! == 0
def check (b : B) (w : Bool) : Bool :=
 sq.any fun j => b[j]! == (if w then 6 else 12) && sq.any fun i => owns b (!w) i && reaches b (!w) i j
def moves (b : B) (w : Bool) : List (M × B) := do
 let i ← sq
 guard (owns b w i)
 let j ← sq
 guard (!owns b w j && kind b j != 6 && reaches b w i j)
 let r ← if kind b i == 1 && j/5 == (if w then 4 else 0) then [2,3,4,5] else [0]
 let c := (b.set! i 0).set! j (if r == 0 then b[i]! else r + (if w then 0 else 6))
 guard (!check c w)
 return ((kind b i,j,r,i%5,i/5),c)

-- Clock counts half-moves since the most recent pawn move or capture.
def reset (b : B) (m : M) : Bool := m.1 == 1 || b[m.2.1]! != 0
def tick (b : B) (m : M) (c : Nat) := if reset b m then 0 else c+1

-- A fixed positional policy must force checkmate, against all legal replies.
-- Both players' turns must begin below the 100-ply threshold.
def Wins (policy : B → Nat) (encode : M → Nat) : Nat → Nat → B → Prop
 | 0, _, _ => False
 | n+1, c, b => c < 100 ∧ ∃ t ∈ moves b true,
    encode t.1 = policy b ∧ tick b t.1 c < 100 ∧
    (moves t.2 false = [] → check t.2 false = true) ∧
    ∀ u ∈ moves t.2 false, Wins policy encode n (tick t.2 u.1 (tick b t.1 c)) u.2
structure Row where
 b : B
 m : Nat
 d : Nat
 q : Nat
 deriving Inhabited
abbrev Table := Array Row
abbrev Index := Std.HashMap B Nat
def index (a : Table) : Index := Id.run do
 let mut s : Index := {}
 for i in [:a.size] do s := s.insert a[i]!.b i
 return s
def code (m : M) :=
 let (_,j,r,x,y) := m
 (x+5*y)*25+j+625*r

def findRow (a : Table) (s : Index) (b : B) : Row :=
  a[s.getD b a.size]?.getD default

def link (a : Table) (s : Index) (b : B) (p : Nat) (q : Nat) (zero : Bool) : Bool :=
 let i := s.getD b a.size
 if h : i < a.size then
   decide (a[i].b = b ∧ a[i].d < p ∧ (zero = true ∨ a[i].q < q))
 else false

def valid (a : Table) (s : Index) (r : Row) : Bool :=
 r.d > 0 && r.q ≤ 47 && (moves r.b true).any fun t =>
   code t.1 == r.m &&
   let l := moves t.2 false
   (!l.isEmpty || check t.2 false) && l.all fun u =>
     link a s u.2 r.d r.q (reset r.b t.1 || reset t.2 u.1)

def policy (a : Table) (s : Index) (b : B) := (findRow a s b).m

theorem sound {a : Table} {s : Index} (ok : a.all (valid a s) = true)
    (d c : Nat) (b : B) (h : link a s b (d+1) 0 true = true)
    (hc : c + 2*(findRow a s b).q ≤ 97) : Wins (policy a s) code d c b := by
 induction d generalizing b c with
 | _ =>
   simp only [link] at h
   split at h
   · rename_i hi
     obtain ⟨eq,le,_⟩ := of_decide_eq_true h
     have hv := Array.all_eq_true.mp ok _ hi
     simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
       List.all_eq_true, beq_iff_eq] at hv
     obtain ⟨⟨pos,small⟩,t,ht,hm,safe,all⟩ := hv
     first
     | omega
     | rename_i n ih hor
       have fr : findRow a s b = a[s.getD b a.size] := by
         simp [findRow,Array.getElem?_eq_getElem hi]
       rw [fr] at hc
       rw [Wins]
       refine ⟨by omega,t,?_,?_,?_,?_,?_⟩
       · rwa [eq] at ht
       · rw [policy,fr]; exact hm
       · unfold tick; split <;> omega
       · intro e
         simpa [e] using safe
       · intro u hu
         have hh := all u hu
         simp only [link] at hh
         split at hh
         · rename_i hi'
           obtain ⟨a1,a2,a3⟩ := of_decide_eq_true hh
           have hv' := Array.all_eq_true.mp ok _ hi'
           simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv'
           have q' := hv'.1.2
           apply ih
           · simp only [link,dif_pos hi']
             exact decide_eq_true ⟨a1,by omega,Or.inl trivial⟩
           · simp only [findRow, Array.getElem?_eq_getElem hi',Option.getD_some]
             rw [eq] at a3
             simp only [Bool.or_eq_true] at a3
             unfold tick
             rcases a3 with (ha | ha) | ha
             · simp only [ha, if_true]; split <;> omega
             · simp only [ha, if_true]; omega
             · split
               · omega
               · split <;> omega
         · contradiction
   · contradiction
def parse (str : String) : Table := Id.run do
 let bs := str.toUTF8
 let mut a := #[]
 for i in [:bs.size/41] do
   let mut v := 0
   for j in [:40] do
     let c := (bs.get! (41*i+j)).toNat
     v := 16*v + if c < 58 then c-48 else c-87
   let b := (Array.range 25).map fun j => (v >>> (32+4*j))%16
   a := a.push (Row.mk b (v/65536%65536) (v/256%256) (v%256))
 return a
