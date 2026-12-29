import Game
namespace FB
open Std
set_option maxHeartbeats 2000000

def advance (a : Bool) (holes : List State) (s : State) (b : Nat) : Option (List State) :=
  if s.black == a then none else
  if b == 254 then if holes.contains s then some [] else none
  else if b == 255 then if !checked s s.black && (moves s).isEmpty then some [] else none
  else match (pseudo s)[b]? with
  | none => none
  | some m => if validMove s m then
      let t := play s m
      if !material t a then some [] else some ((moves t).map (play t))
    else none

theorem advance_sound {a holes s b xs}
    (hsafe : ∀ h ∈ holes, ∀ n, ¬ Win a n h)
    (h : advance a holes s b = some xs) :
    ∀ n, Win a n s → ∃ t ∈ xs, ∃ k < n, Win a k t := by
  unfold advance at h
  split at h
  · contradiction
  rename_i ht
  have turn : s.black ≠ a := by simpa using ht
  split at h
  · split at h
    · rename_i hh
      intro n w
      exact False.elim (hsafe s (by simpa using hh) n w)
    · contradiction
  split at h
  · split at h
    · rename_i hh
      have hh : checked s s.black = false ∧ moves s = [] := by simpa using hh
      intro n w
      cases w with
      | mate _ chk _ => simp [hh.1] at chk
      | choose h _ _ => contradiction
      | allReplies _ ne _ => exact False.elim (ne hh.2)
    · contradiction
  split at h
  · contradiction
  rename_i m hm
  split at h
  · rename_i hv
    have legal : m ∈ moves s := List.mem_filter.mpr ⟨List.mem_of_getElem? hm,hv⟩
    obtain ⟨h1,h2,h3,_⟩ := next_invariants legal
    dsimp only at h
    split at h
    · rename_i bare
      have hb : material (play s m) a = false := by simpa using bare
      intro n w
      cases w with
      | mate _ _ empty => simp [empty] at legal
      | choose h _ _ => contradiction
      | allReplies _ _ sub => exact False.elim (bare_safe hb h1 h2 h3 _ (sub m legal))
    · simp only [Option.some.injEq] at h
      subst xs
      intro n w
      cases w with
      | mate _ _ empty => simp [empty] at legal
      | choose h _ _ => contradiction
      | @allReplies _ k _ _ sub =>
        have w := sub m legal
        have turn' : (play s m).black = a := by
          simp [play]; cases a <;> cases e : s.black <;> simp_all
        cases w with
        | mate hn _ _ => contradiction
        | @choose _ mm j _ hm w =>
          exact ⟨play (play s m) mm, List.mem_map.mpr ⟨mm,hm,rfl⟩,j,by omega,w⟩
        | allReplies hn _ _ => contradiction
  · contradiction

-- Every byte is represented by two lowercase hex digits.
def nibble (v : UInt8) : Nat := if v.toNat < 58 then v.toNat-48 else v.toNat-87
def code (data : ByteArray) (i : Nat) := 16*nibble data[2*i]! + nibble data[2*i+1]!

def scan (a : Bool) (holes : List State) (data : ByteArray) :
    Nat → Nat → HashSet State → List State → Bool
  | 0, _, _, _ => false
  | fuel+1, i, seen, todo =>
    match todo with
    | [] => 2*i == data.size
    | s::rest =>
      if seen.contains s then scan a holes data fuel i seen rest
      else if 2*i+1 < data.size then
        match advance a holes s (code data i) with
        | none => false
        | some children => scan a holes data fuel (i+1) (seen.insert s) (children.reverse ++ rest)
      else false

def Inv (a : Bool) (seen : HashSet State) (todo : List State) : Prop :=
  ∀ s ∈ seen, ∀ n, Win a n s →
    ∃ t, (t ∈ seen ∨ t ∈ todo) ∧ ∃ k < n, Win a k t

theorem inv_done {a seen} (h : Inv a seen []) : ∀ s ∈ seen, ∀ n, ¬ Win a n s := by
  intro s hs n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    intro w
    obtain ⟨t,ht,k,hk,wt⟩ := h s hs n w
    have ht : t ∈ seen := by simpa using ht
    exact ih k hk t ht wt

theorem scan_sound {a holes data fuel i seen todo}
    (safe : ∀ h ∈ holes, ∀ n, ¬ Win a n h)
    (inv : Inv a seen todo)
    (ok : scan a holes data fuel i seen todo = true) :
    ∀ s, (s ∈ seen ∨ s ∈ todo) → ∀ n, ¬ Win a n s := by
  induction fuel generalizing i seen todo with
  | zero => simp [scan] at ok
  | succ fuel ih =>
    cases todo with
    | nil =>
      intro s hs
      exact inv_done inv s (by simpa using hs)
    | cons p rest =>
      simp only [scan] at ok
      split at ok
      · rename_i hp
        have hp : p ∈ seen := hp
        have bridge : ∀ t, (t ∈ seen ∨ t ∈ p::rest) → t ∈ seen ∨ t ∈ rest := by
          intro t ht
          rcases ht with h|h
          · exact Or.inl h
          · rcases List.mem_cons.mp h with rfl|h
            · exact Or.inl hp
            · exact Or.inr h
        apply fun s hs => ih (fun t ht n w => by
          obtain ⟨u,hu,k,hk,wu⟩ := inv t ht n w
          exact ⟨u,bridge u hu,k,hk,wu⟩) ok s (bridge s hs)
      · split at ok
        · split at ok
          · contradiction
          rename_i children hc
          have bridge : ∀ t, (t ∈ seen ∨ t ∈ p::rest) → t ∈ seen.insert p ∨ t ∈ children.reverse ++ rest := by
            intro t ht
            rcases ht with h|h
            · exact Or.inl (HashSet.mem_insert.mpr (Or.inr h))
            · rcases List.mem_cons.mp h with rfl|h
              · exact Or.inl (HashSet.mem_insert_self)
              · exact Or.inr (List.mem_append.mpr (Or.inr h))
          have nextInv : Inv a (seen.insert p) (children.reverse ++ rest) := by
            intro t ht n w
            rw [HashSet.mem_insert] at ht
            rcases ht with eq|ht
            · have eq : p = t := eq_of_beq eq
              subst t
              obtain ⟨u,hu,k,hk,wu⟩ := advance_sound safe hc n w
              exact ⟨u,Or.inr (List.mem_append.mpr (Or.inl (by simpa using hu))),k,hk,wu⟩
            · obtain ⟨u,hu,k,hk,wu⟩ := inv t ht n w
              exact ⟨u,bridge u hu,k,hk,wu⟩
          exact fun s hs => ih nextInv ok s (bridge s hs)
        · contradiction

def verify (a : Bool) (holes roots : List State) (data : ByteArray) :=
  scan a holes data (data.size*100+roots.length+1) 0 (HashSet.emptyWithCapacity (data.size/2)) roots

theorem verify_sound {a holes roots data}
    (safe : ∀ h ∈ holes, ∀ n, ¬ Win a n h)
    (ok : verify a holes roots data = true) :
    ∀ s ∈ roots, ∀ n, ¬ Win a n s := by
  intro s hs
  exact scan_sound safe (by simp [Inv]) ok s (Or.inr hs)
#print axioms verify_sound
end FB
