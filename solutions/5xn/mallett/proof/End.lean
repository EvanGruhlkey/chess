import Fast
namespace Fast

def escapes (b : B) : Bool :=
 sq.any fun i => owns b false i && sq.any fun j => !(mk b false i j).isEmpty

theorem escapes_ok {b : B} (h : escapes b = true) : (moves b false).isEmpty = false := by
 rw [expanded]
 simp only [escapes,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at h
 obtain ⟨i,hi,own,j,hj,ne⟩ := h
 cases hc : mk b false i j with
 | nil => simp [hc] at ne
 | cons x xs =>
   have a : x ∈ sq.flatMap (fun i => if owns b false i then sq.flatMap (mk b false i) else []) := by
     apply List.mem_flatMap.mpr
     refine ⟨i,hi,?_⟩
     rw [if_pos own]
     exact List.mem_flatMap.mpr ⟨j,hj,by simp [hc]⟩
   cases he : sq.flatMap (fun i => if owns b false i then sq.flatMap (mk b false i) else []) with
   | nil => simp [he] at a
   | cons => rfl

def safeDest (b : B) (i j : Nat) : Bool :=
 if (!owns b true j && kind b j != 6 && reaches b true i j) then
   (if kind b i == 1 && j/5 == 4 then [2,3,4,5] else [0]).all fun r =>
     let c := (b.set! i 0).set! j (if r == 0 then b[i]! else r)
     !check c false || check c true || escapes c
 else true

theorem dest_ok {b : B} {i j : Nat} (h : safeDest b i j = true) (a : Table) (s : Index) :
    (mk b true i j).all (fun t => covered a s t.2 1) = true := by
 unfold mk safeDest at *
 simp only [if_true,Nat.add_zero] at *
 split at h
 · rename_i good
   rw [if_pos good]
   apply List.all_eq_true.mpr
   intro t ht
   obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp ht
   have q := List.all_eq_true.mp h r hr
   simp only [Bool.or_eq_true,Bool.not_eq_true'] at q
   generalize ((b.set! i 0).set! j (if r == 0 then b[i]! else r)) = c at mem q
   split at mem
   · rename_i legal
     simp only [List.mem_singleton] at mem
     subst t
     rcases q with (no|bad)|yes
     · simp [covered,no]
     · simp [bad] at legal
     · simp [covered,escapes_ok yes]
   · contradiction
 · rename_i bad
   rw [if_neg bad]
   rfl

def endSafe (b : B) : Bool := sq.all fun i => !owns b true i || sq.all (safeDest b i)
theorem end_ok {b : B} (h : endSafe b = true) (a : Table) (s : Index) :
    (moves b true).all (fun t => covered a s t.2 1) = true := by
 rw [expanded]
 apply List.all_eq_true.mpr
 intro t ht
 obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp ht
 have q := List.all_eq_true.mp h i hi
 split at mem
 · rename_i own
   simp only [own,Bool.not_true,Bool.false_or] at q
   obtain ⟨j,hj,m⟩ := List.mem_flatMap.mp mem
   exact List.all_eq_true.mp (dest_ok (List.all_eq_true.mp q j hj) a s) t m
 · contradiction
end Fast
namespace Fast
def finalRow (a : Table) (s : Index) (r : Row) : Bool :=
 if r.m == 0 then defend a s r else
 let i := r.m / 25 % 25
 let j := r.m % 25
 owns r.b false i && (mk r.b false i j).any fun u =>
   code u.1 == r.m && (if r.d == 2 then endSafe u.2 else
     (moves u.2 true).all fun t => covered a s t.2 (r.d-1))

theorem finalSound {a : Table} {s : Index} (h : a.all (finalRow a s) = true) :
    a.all (defend a s) = true := by
 apply soundTable
 apply Array.all_eq_true.mpr
 intro i hi
 have hr := Array.all_eq_true.mp h i hi
 unfold finalRow at hr
 unfold direct
 split at hr
 · rename_i z
   simp only [if_pos z]
   exact hr
 · rename_i z
   simp only [if_neg z,Bool.and_eq_true,List.any_eq_true] at hr ⊢
   obtain ⟨own,u,mem,c,ok⟩ := hr
   refine ⟨own,u,mem,c,?_⟩
   split at ok
   · rename_i eq
     rw [beq_iff_eq.mp eq]
     exact end_ok ok a s
   · exact ok
#print axioms finalSound
end Fast
