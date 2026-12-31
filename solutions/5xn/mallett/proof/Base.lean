import Game
import Defense

-- White may choose a new move after each Black reply, with no requirement
-- that the choice agree across transpositions.
def Forced : Nat → B → Prop
 | 0, _ => False
 | n+1, b => ∃ t ∈ moves b true,
    (moves t.2 false = [] → check t.2 false = true) ∧
    ∀ u ∈ moves t.2 false, Forced n u.2

theorem fromWins {p : B → Nat} {k c : Nat} {b : B}
    (w : Wins p code k c b) : Forced k b := by
 induction k generalizing b c with
 | zero => exact False.elim w
 | succ n ih =>
   rw [Wins] at w
   obtain ⟨_,t,ht,_,_,mate,next⟩ := w
   exact ⟨t,ht,mate,fun u hu => ih (next u hu)⟩
theorem unrestrictedLower {a : Table} {s : Index} (ok : a.all (defend a s) = true)
    (k : Nat) (b : B) (bound : Nat) (le : k ≤ bound)
    (root : ∀ t ∈ moves b true, covered a s t.2 bound = true) :
    ¬ Forced k b := by
 induction k generalizing b bound with
 | zero => exact fun h => False.elim h
 | succ n ih =>
   intro w
   rw [Forced] at w
   obtain ⟨t,ht,mate,next⟩ := w
   have h := root t ht
   simp only [covered,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
   rcases h with ⟨lim,nonmate⟩|h
   · have hn : n = 0 := by omega
     cases he : moves t.2 false with
     | nil => simp [he,mate he] at nonmate
     | cons x xs =>
       have hx := next x (by simp [he])
       rw [hn,Forced] at hx
       exact hx
   · split at h
     · rename_i hi
       obtain ⟨eq,d⟩ := of_decide_eq_true h
       have hv := Array.all_eq_true.mp ok _ hi
       simp only [defend,eq,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
         List.all_eq_true,List.isEmpty_iff] at hv
       rcases hv with ⟨empty,safe⟩|⟨u,hu,_,all⟩
       · simp [mate empty] at safe
       · exact ih u.2 (_ - 1) (by omega) all (next u hu)
     · contradiction

def rootB (i : Nat) := (moves start true)[i]!.2
def SafeRoot (b : B) : Prop :=
  ∀ n < 12, (moves b false = [] → check b false = true) →
  (∀ u ∈ moves b false, Forced n u.2) → False
theorem defensible {a : Table} {s : Index} (ok : a.all (defend a s) = true)
    (b : B) (h : covered a s b 12 = true) : SafeRoot b := by
 intro n lim mate next
 simp only [covered,show ¬ (12 : Nat) ≤ 1 by decide,decide_false,Bool.false_and,
    Bool.false_or] at h
 split at h
 · rename_i hi
   obtain ⟨eq,d⟩ := of_decide_eq_true h
   have hv := Array.all_eq_true.mp ok _ hi
   simp only [defend,eq,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
      List.all_eq_true,List.isEmpty_iff] at hv
   rcases hv with ⟨empty,safe⟩|⟨u,hu,_,all⟩
   · simp [mate empty] at safe
   · exact unrestrictedLower ok n u.2 (_ - 1) (by omega) all (next u hu)
 · contradiction
