import Base
def Survive13 (b : B) : Prop :=
  ∀ n < 13, (moves b false = [] → check b false = true) →
  (∀ u ∈ moves b false, Forced n u.2) → False
theorem defense13 {a : Table} {s : Index} (ok : a.all (defend a s) = true)
    (b : B) (h : covered a s b 13 = true) : Survive13 b := by
 intro n lim mate next
 simp only [covered,show ¬ (13 : Nat) ≤ 1 by decide,decide_false,Bool.false_and,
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
