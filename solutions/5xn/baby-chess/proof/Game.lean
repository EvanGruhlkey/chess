import Std
namespace FB
structure State where
  lo : UInt64
  hi : UInt64
  black : Bool
  deriving Repr, DecidableEq, Hashable

instance : BEq State := ⟨fun a b => a.lo == b.lo && a.hi == b.hi && a.black == b.black⟩
instance : LawfulBEq State where
  eq_of_beq := by intro a b h; cases a; cases b; simp_all [BEq.beq]
  rfl := by intro a; cases a; simp [BEq.beq]

abbrev Move := Nat × Nat × Nat
def sq := List.range 25
@[inline] def get (s : State) (i : Nat) : Nat :=
  if i < 16 then ((s.lo >>> (UInt64.ofNat (4*i))) &&& 15).toNat
  else ((s.hi >>> (UInt64.ofNat (4*(i-16)))) &&& 15).toNat
@[inline] def put (s : State) (i v : Nat) : State :=
  if i < 16 then
    let k := UInt64.ofNat (4*i)
    {s with lo := (s.lo &&& ~~~(15 <<< k)) ||| (UInt64.ofNat v <<< k)}
  else
    let k := UInt64.ofNat (4*(i-16))
    {s with hi := (s.hi &&& ~~~(15 <<< k)) ||| (UInt64.ofNat v <<< k)}
def start : State :=
  ([4,2,3,5,6,1,1,1,1,1,0,0,0,0,0,9,9,9,9,9,14,13,11,10,12].zipIdx).foldl
    (fun s (v,i) => put s i v) ⟨0,0,false⟩
@[inline] def own (p : Nat) (c : Bool) := p != 0 && (decide (p > 8) == c)
def delta (i j : Nat) : Int := Int.ofNat i - Int.ofNat j
def geom (p i j : Nat) : Bool :=
  let dx := (delta (j%5) (i%5)).natAbs
  let dy := (delta (j/5) (i/5)).natAbs
  i != j && match p%8 with
  | 1 => dx == 1 && delta (j/5) (i/5) == (if p > 8 then -1 else 1)
  | 2 => dx*dy == 2
  | 3 => dx == dy
  | 4 => dx == 0 || dy == 0
  | 5 => dx == dy || dx == 0 || dy == 0
  | 6 => max dx dy == 1
  | _ => false
def between (p i j : Nat) : List Nat :=
  if p%8 < 3 || p%8 == 6 then [] else
  let x := delta (j%5) (i%5)
  let y := delta (j/5) (i/5)
  (List.range (max x.natAbs y.natAbs-1)).map fun t =>
    (Int.ofNat i + (Int.ofNat t + 1) * (x.sign + 5*y.sign)).toNat
def geometry : Array (Array (List (Nat × List Nat))) :=
  (List.range 16).toArray.map fun p =>
    sq.toArray.map fun i => (sq.filter fun j => geom p i j).map fun j => (j,between p i j)
@[inline] def rays (p i : Nat) := geometry[p]![i]!
@[inline] def eqMask (w v : UInt64) : UInt64 :=
  let x := w ^^^ (v * 0x1111111111111111)
  ~~~(x ||| (x >>> 1) ||| (x >>> 2) ||| (x >>> 3)) &&& 0x1111111111111111
def king (s : State) (c : Bool) : Nat :=
  let v : UInt64 := if c then 14 else 6
  let l := eqMask s.lo v
  let h := eqMask s.hi v
  if l != 0 then l.log2.toNat / 4 else
  if h != 0 then 16 + h.log2.toNat / 4 else 25
def adjacent (s : State) : Bool :=
  geom 6 (king s false) (king s true)
@[inline] def materialWord (w : UInt64) (c : Bool) : Bool :=
  let color := (w >>> 3) &&& 0x1111111111111111
  let mask := if c then color else ~~~color &&& 0x1111111111111111
  (mask &&& ~~~(eqMask w 0 ||| eqMask w (if c then 14 else 6))) != 0
def material (s : State) (c : Bool) : Bool :=
  materialWord s.lo c || materialWord s.hi c
-- In-check test separates king contact and attacks by other pieces.
def checked (s : State) (c : Bool) : Bool :=
  let k := king s c
  k == 25 || adjacent s ||
    (material s (!c) && (List.range 5).any fun z =>
      let p := z+1
      let enemy := p + (if c then 0 else 8)
      let reverse := if p == 1 then p + (if c then 8 else 0) else p
      (rays reverse k).any fun (i,path) =>
        get s i == enemy && path.all (fun j => get s j == 0))
def play (s : State) (m : Move) : State :=
  let (i,j,r) := m
  let piece := if r == 0 then get s i else r + (if s.black then 8 else 0)
  {put (put s i 0) j piece with black := !s.black}
def pseudo (s : State) : List Move :=
  sq.flatMap fun i =>
    let p := get s i
    if !own p s.black then [] else
    let base := (rays p i).filterMap fun (j,path) =>
      let q := get s j
      if own q s.black || (p%8 == 1 && q == 0) || !path.all (fun k => get s k == 0) then none else some j
    let dest := if p%8 == 1 then
      let j := if s.black then i-5 else i+5
      if (if s.black then i >= 5 else j < 25) && get s j == 0 then
        if s.black then base.filter (· < j) ++ [j] ++ base.filter (· > j)
        else base.filter (· < j) ++ [j] ++ base.filter (· > j)
      else base
      else base
    dest.flatMap fun j =>
      (if p%8 == 1 && (j < 5 || j >= 20) then [5,4,3,2] else [0]).map fun r => (i,j,r)
-- The two material guards and separate king-contact guard are explicit
-- legal-state invariants. Ordinary chess moves cannot revive captured material.
def validMove (s : State) (m : Move) : Bool :=
  let t := play s m
  (get s m.2.1)%8 != 6 && !checked t s.black &&
  !adjacent t && king t false != 25 && king t true != 25 &&
  (material s false || !material t false) &&
  (material s true || !material t true)
def moves (s : State) := (pseudo s).filter (validMove s)

inductive Win (a : Bool) : Nat → State → Prop where
  | mate {s n} : s.black ≠ a → checked s s.black = true → moves s = [] → Win a n s
  | choose {s m n} : s.black = a → m ∈ moves s → Win a n (play s m) → Win a (n+1) s
  | allReplies {s n} : s.black ≠ a → moves s ≠ [] →
      (∀ m ∈ moves s, Win a n (play s m)) → Win a (n+1) s
def Draw (s : State) := ∀ a n, ¬ Win a n s

theorem next_invariants {s m} (h : m ∈ moves s) :
    adjacent (play s m) = false ∧ king (play s m) false ≠ 25 ∧ king (play s m) true ≠ 25 ∧
    (∀ c, material s c = false → material (play s m) c = false) := by
  have h := (List.mem_filter.mp h).2
  simp only [validMove, Bool.and_eq_true, Bool.not_eq_true, bne_iff_ne, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_,ha⟩,hk0⟩,hk1⟩,hm0⟩,hm1⟩ := h
  refine ⟨by simpa using ha,hk0,hk1,?_⟩
  intro c hc
  cases c
  · simp [hc] at hm0; exact hm0
  · simp [hc] at hm1; exact hm1

theorem bare_safe {a s} (h : material s a = false)
    (ha : adjacent s = false) (hk0 : king s false ≠ 25) (hk1 : king s true ≠ 25) :
    ∀ n, ¬ Win a n s := by
  intro n w
  induction w with
  | @mate t n turn chk empty =>
    have : (!t.black) = a := by cases a <;> cases ht : t.black <;> simp_all
    have hk : king t t.black ≠ 25 := by cases t.black <;> assumption
    simp [checked, hk, ha, this, h] at chk
  | @choose t m n turn legal sub ih =>
    obtain ⟨h1,h2,h3,h4⟩ := next_invariants legal
    exact ih (h4 a h) h1 h2 h3
  | @allReplies t n turn nonempty sub ih =>
    obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨h1,h2,h3,h4⟩ := next_invariants hm
    exact ih m hm (h4 a h) h1 h2 h3

end FB
