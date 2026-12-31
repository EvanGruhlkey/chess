import End

namespace Replay
-- The stream supplies hints only. Even an arbitrary replay state has to
-- pass the defense predicate and cover the requested root.
abbrev State := Table × Index

def readCode (data : ByteArray) (i : Nat) : Nat :=
 if h : 2*i+1 < data.size then
  (data[2*i]'(by omega)).toNat - 33 + 64 * (data[2*i+1].toNat - 33)
 else 0

def insert (data : ByteArray) (b : B) (k : Nat) (st : State) : Nat × State :=
 let (a,s) := st
 let i := s.getD b a.size
 if h : i < a.size then
   let r := a[i]
   if k ≤ r.d then (0,(a,s))
   else (r.m,(a.set i {r with d := k},s))
 else
   let m := readCode data a.size
   (m,(a.push ⟨b,m,k,0⟩,s.insert b a.size))

def visit (data : ByteArray) (b : B) (k : Nat) (st : State) : State :=
 match k with
 | 0 => st
 | n+1 =>
   let (m,next) := insert data b (n+1) st
   if n < 2 || m == 0 then next
   else
    match (Fast.mk b false (m/25%25) (m%25)).find? (fun t => code t.1 == m) with
    | none => next
    | some u => (moves u.2 true).foldl (fun cur t => visit data t.2 n cur) next

def rebuild (data : String) (b : B) (k : Nat) : State :=
 visit data.toUTF8 b k (#[],{})

def verify (st : State) (b : B) (k : Nat) : Bool :=
 st.1.all (Fast.finalRow st.1 st.2) && covered st.1 st.2 b k

end Replay
