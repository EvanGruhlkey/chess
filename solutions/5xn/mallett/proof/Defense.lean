import Game

-- b is a Black-to-move board.  k counts the possible mating move
-- just made by White, as well as all future White moves.
def covered (a : Table) (s : Index) (b : B) (k : Nat) : Bool :=
 (k ≤ 1 && !(check b false && (moves b false).isEmpty)) ||
 let i := s.getD b a.size
 if h : i < a.size then decide (a[i].b = b ∧ k ≤ a[i].d) else false

def defend (a : Table) (s : Index) (r : Row) : Bool :=
 let l := moves r.b false
 (l.isEmpty && !check r.b false) ||
 l.any fun u => code u.1 == r.m &&
   (moves u.2 true).all fun t => covered a s t.2 (r.d-1)

theorem lowerSound {a : Table} {s : Index} (ok : a.all (defend a s) = true)
    (k : Nat) (p : B → Nat) (b : B) (c bound : Nat) (le : k ≤ bound)
    (root : ∀ t ∈ moves b true, covered a s t.2 bound = true) :
    ¬ Wins p code k c b := by
 induction k generalizing b c bound with
 | zero => exact fun h => False.elim h
 | succ n ih =>
   intro w
   rw [Wins] at w
   obtain ⟨_,t,ht,_,_,mate,next⟩ := w
   have h := root t ht
   simp only [covered,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
   rcases h with ⟨lim,nonmate⟩|h
   · have hn : n = 0 := by omega
     cases he : moves t.2 false with
     | nil => simp [he,mate he] at nonmate
     | cons x xs =>
       have hx := next x (by simp [he])
       rw [hn,Wins] at hx
       exact hx
   · split at h
     · rename_i hi
       obtain ⟨eq,d⟩ := of_decide_eq_true h
       have hv := Array.all_eq_true.mp ok _ hi
       simp only [defend,eq,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
         List.all_eq_true,List.isEmpty_iff] at hv
       rcases hv with ⟨empty,safe⟩|⟨u,hu,_,all⟩
       · simp [mate empty] at safe
       · exact ih u.2 _ (_ - 1) (by omega) all (next u hu)
     · contradiction
