import Depth13

def SafeAt (k : Nat) (b : B) : Prop :=
  ∀ n < k, (moves b false = [] → check b false = true) →
  (∀ u ∈ moves b false, Forced n u.2) → False
theorem useTable {k : Nat} (hk : 1 < k) {a : Table} {s : Index} (ok : a.all (defend a s) = true)
    (b : B) (h : covered a s b k = true) : SafeAt k b := by
 intro n lim mate next
 simp only [covered,show ¬ k ≤ 1 by omega,decide_false,Bool.false_and,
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

def answer (b : B) (m : Nat) : B :=
 ((moves b false).filter fun t => code t.1 == m).head!.2

def child (b : B) (m i : Nat) : B := (moves (answer b m) true)[i]!.2

theorem joinChildren {b : B} {k : Nat} {r : B}
    (legal : ∃ u ∈ moves b false, u.2 = r)
    (safe : ∀ t ∈ moves r true, SafeAt k t.2) : SafeAt (k+1) b := by
 intro n hn _ next
 obtain ⟨u,hu,he⟩ := legal
 have win := next u hu
 rw [he] at win
 cases n with
 | zero => exact False.elim win
 | succ j =>
   rw [Forced] at win
   obtain ⟨t,ht,mate,cont⟩ := win
   exact safe t ht j (by omega) mate cont
