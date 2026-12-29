import Game
namespace Vogel

-- This codec is used only for hints. Successful membership requires full
-- Board equality. Neither injectivity, sortedness nor file integrity is assumed.
abbrev Table := Array Nat

def readRow (bs : ByteArray) (i : Nat) : Nat := Id.run do
  let mut a := 0
  for j in [0:15] do
    let c := (bs.get! (16*i+j)).toNat
    a := a*16 + (if c < 58 then c-48 else c-87)
  return a

def readTable (s : String) : Table :=
  let bs := s.toUTF8
  (Array.range (bs.size/16)).map (readRow bs)

def menOf (n : Nat) := [n%128, n/128%128, n/16384%128].filter (· != 120)

def decode (v : Nat) : Board :=
  ⟨⟨v/64%32, menOf (v/65536)⟩, ⟨v/2048%32, menOf (v/137438953472)⟩,
    v/2%32, v%2 == 1⟩

def triple (l : List Nat) : Nat :=
  l[0]?.getD 120 + 128 * (l[1]?.getD 120 + 128 * l[2]?.getD 120)

def tag (s : Board) :=
  s.turn.toNat + 2*s.ep + 64*s.white.king + 2048*s.black.king +
  65536 * triple s.white.men + 137438953472 * triple s.black.men

def locate (a : Table) (v lo hi : Nat) : Nat → Nat
  | 0 => lo
  | k+1 =>
    let m := (lo+hi)/2
    if h : m < a.size then
      let w := a[m]
      if w == v then m else if lo >= hi then lo else
      if v < w then locate a v lo m k else locate a v (m+1) hi k
    else lo

def inside (a : Table) (b : Board) : Bool :=
  let i := locate a (tag b) 0 a.size 32
  if h : i < a.size then decide (decode a[i] = b) else false

def safeAt (defender : Bool) (a : Table) (b : Board) : Bool :=
  if b.turn = defender then
    match moves b with
    | [] => !check b
    | c::cs => (c::cs).any (inside a)
  else (moves b).all (inside a)

def verify (d : Bool) (a : Table) (b : Board) :=
  inside a b && a.all (fun v => safeAt d a (decode v))

theorem transfer {a : Table} {b : Board} {p : Board → Bool}
    (all : a.all (fun v => p (decode v)) = true) (h : inside a b = true) : p b = true := by
  simp only [inside] at h
  split at h
  · rename_i hi
    rw [← of_decide_eq_true h]
    exact Array.all_eq_true.mp all _ hi
  · contradiction

theorem sound {d : Bool} {a : Table} {b : Board}
    (h : verify d a b = true) : ¬ Force (!d) b := by
  obtain ⟨root,ok⟩ := Bool.and_eq_true_iff.mp h
  have good : ∀ c, inside a c = true → safeAt d a c = true :=
    fun _ hin => transfer (p := safeAt d a) ok hin
  clear h
  intro win
  induction win with
  | @mate s ht hm hc =>
    have eq : s.turn = d := by cases d <;> cases e : s.turn <;> simp_all
    have := good s root
    simp [safeAt,eq,hm,hc] at this
  | @choose s t ht hm _ ih =>
    have ne : s.turn ≠ d := by simp [ht]
    have hs := good s root
    simp only [safeAt,if_neg ne,List.all_eq_true] at hs
    exact ih (hs t hm)
  | @all s ht hn _ ih =>
    have eq : s.turn = d := by cases d <;> cases e : s.turn <;> simp_all
    have hs := good s root
    cases hm : moves s with
    | nil => exact hn hm
    | cons c cs =>
      simp only [safeAt, if_pos eq,hm,List.any_eq_true] at hs
      obtain ⟨t, mem, hmem⟩ := hs
      exact ih t (hm.symm ▸ mem) hmem
end Vogel
