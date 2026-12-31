import Defense

namespace Fast
open List

def mk (b : B) (w : Bool) (i j : Nat) : List (M × B) :=
 if (!owns b w j && kind b j != 6 && reaches b w i j) then
  (if kind b i == 1 && j/5 == (if w then 4 else 0) then [2,3,4,5] else [0]).flatMap fun r =>
    let c := (b.set! i 0).set! j (if r == 0 then b[i]! else r + (if w then 0 else 6))
    if !check c w then [((kind b i,j,r,i%5,i/5),c)] else []
 else []

theorem step {α β : Type} (f : α → List β) (x : α) : [x].flatMap f = f x := by simp

theorem expanded (b : B) (w : Bool) : moves b w = sq.flatMap fun i =>
     if owns b w i then sq.flatMap (mk b w i) else [] := by
 unfold moves
 apply congrArg (fun f : Nat → List (M × B) => sq.flatMap f)
 funext i
 simp only [guard]
 split
 · refine Eq.trans (step _ ()) ?_
   apply congrArg (fun f : Nat → List (M × B) => sq.flatMap f)
   funext j
   unfold mk
   split
   · refine Eq.trans (step _ ()) ?_
     by_cases hp : (kind b i == 1 && j/5 == (if w then 4 else 0)) = true
     · simp only [if_pos hp]
       apply congrArg (fun f : Nat → List (M × B) => List.flatMap f [2,3,4,5])
       funext r
       generalize check ((b.set! i 0).set! j (if r == 0 then b[i]! else r + (if w then 0 else 6))) w = z
       cases z <;> rfl
     · simp only [if_neg hp]
       apply congrArg (fun f : Nat → List (M × B) => List.flatMap f [0])
       funext r
       generalize check ((b.set! i 0).set! j (if r == 0 then b[i]! else r + (if w then 0 else 6))) w = z
       cases z <;> rfl
   · rfl
 · rfl

def direct (a : Table) (s : Index) (r : Row) : Bool :=
 if r.m == 0 then defend a s r else
 let i := r.m / 25 % 25
 let j := r.m % 25
 owns r.b false i && (mk r.b false i j).any fun u =>
   code u.1 == r.m && (moves u.2 true).all fun t => covered a s t.2 (r.d-1)

theorem soundRow {a : Table} {s : Index} {r : Row} (h : direct a s r = true) :
    defend a s r = true := by
 unfold direct at h
 split at h
 · exact h
 simp only [Bool.and_eq_true,List.any_eq_true] at h
 obtain ⟨own,u,mem,codeok,ok⟩ := h
 simp only [defend,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true]
 refine Or.inr ⟨u,?_,codeok,ok⟩
 rw [expanded]
 refine List.mem_flatMap.mpr ⟨r.m / 25 % 25,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
 rw [if_pos own]
 exact List.mem_flatMap.mpr ⟨r.m % 25,List.mem_range.mpr (Nat.mod_lt _ (by decide)),mem⟩

theorem soundTable {a : Table} {s : Index} (h : a.all (direct a s) = true) :
    a.all (defend a s) = true :=
 Array.all_eq_true.mpr fun i hi => soundRow (Array.all_eq_true.mp h i hi)
#print axioms soundTable
end Fast
