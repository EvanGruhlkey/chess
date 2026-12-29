import Core
namespace Court
open Tree
def Ready (h : Tree) (s : Nat) : Prop :=
 (moves s = [] ∧ check s = false) ∨ ∃ t ∈ moves s, mem t h = true

theorem reply_sound {h t m} (a : reply h t m = true) : Ready h t := by
  unfold reply at a
  split at a
  · left
    simpa using a
  · right
    split at a
    · contradiction
    · rename_i u hu
      simp at a
      exact ⟨u,List.mem_filterMap.mpr ⟨m,List.mem_range.mpr a.1,hu⟩,a.2⟩

theorem covers_sound {h ts ms} (a : covers h ts ms = true) :
    ∀ t ∈ ts, Ready h t := by
  induction ts generalizing ms with
  | nil => simp
  | cons x xs ih =>
    cases ms with
    | nil => contradiction
    | cons m ms =>
      simp only [covers,Bool.and_eq_true] at a
      intro t ht
      rcases List.mem_cons.mp ht with rfl|e
      · exact reply_sound a.1
      · exact ih a.2 _ e

theorem verify_sound {h b} (a : verify h b = true) {s} (hs : mem s b = true) :
    ∀ t ∈ moves s, Ready h t := by
  induction b with
  | leaf x ms =>
    simp [mem] at hs
    subst s
    exact covers_sound (ms := ms) a
  | fork k l r il ir =>
    simp only [verify,Bool.and_eq_true] at a
    simp only [mem] at hs
    split at hs
    · exact il a.1 hs
    · exact ir a.2 hs

def Holds (h : Tree) (attacking : Bool) (s : Pos) : Prop :=
 if attacking then mem s h = true else Ready h s

theorem exclude {h} (ok : verify h h = true) {a s} (f : Force a s) :
    ¬ Holds h a s := by
  induction f with
  | mate s empty chk =>
    change ¬ Ready h s
    simp [Ready, empty, chk]
  | attack s t ht _ ih =>
    intro hs
    exact ih (verify_sound ok hs t ht)
  | defend s ne _ ih =>
    intro hs
    change Ready h s at hs
    rcases hs with ⟨e,_⟩ | ⟨t,ht,hm⟩
    · exact ne e
    · exact ih t ht hm

theorem solve {h s m} (ok : verify h h = true) (a : mem s h = true)
    (b : reply h s m = true) : Draw s :=
  ⟨fun f => exclude ok f a, fun f => exclude ok f (reply_sound b)⟩
theorem combine (k : Nat) {h l r} (a : verify h l = true) (b : verify h r = true) :
    verify h (fork k l r) = true := by simp [verify,a,b]
