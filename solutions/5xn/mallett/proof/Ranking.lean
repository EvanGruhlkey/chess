import Game

def height (a : Table) (s : Index) (b : B) := (findRow a s b).d
-- A fixed positional policy must force checkmate, against all legal replies.
-- Both players' turns must begin below the 100-ply threshold.
def RankedWins (rank : B → Nat) (policy : B → Nat) (encode : M → Nat) : Nat → Nat → B → Prop
 | 0, _, _ => False
 | n+1, c, b => 0 < rank b ∧ c < 100 ∧ ∃ t ∈ moves b true,
    encode t.1 = policy b ∧ tick b t.1 c < 100 ∧
    (moves t.2 false = [] → check t.2 false = true) ∧
    ∀ u ∈ moves t.2 false, rank u.2 < rank b ∧ RankedWins rank policy encode n (tick t.2 u.1 (tick b t.1 c)) u.2
theorem rankedSound {a : Table} {s : Index} (ok : a.all (valid a s) = true)
    (d c : Nat) (b : B) (h : link a s b (d+1) 0 true = true)
    (hc : c + 2*(findRow a s b).q ≤ 97) : RankedWins (height a s) (policy a s) code d c b := by
 induction d generalizing b c with
 | _ =>
   simp only [link] at h
   split at h
   · rename_i hi
     obtain ⟨eq,le,_⟩ := of_decide_eq_true h
     have hv := Array.all_eq_true.mp ok _ hi
     simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
       List.all_eq_true, beq_iff_eq] at hv
     obtain ⟨⟨pos,small⟩,t,ht,hm,safe,all⟩ := hv
     first
     | omega
     | rename_i n ih hor
       have fr : findRow a s b = a[s.getD b a.size] := by
         simp [findRow,Array.getElem?_eq_getElem hi]
       rw [fr] at hc
       rw [RankedWins]
       refine ⟨by simp only [height,fr]; exact pos,by omega,t,?_,?_,?_,?_,?_⟩
       · rwa [eq] at ht
       · rw [policy,fr]; exact hm
       · unfold tick; split <;> omega
       · intro e
         simpa [e] using safe
       · intro u hu
         have hh := all u hu
         simp only [link] at hh
         split at hh
         · rename_i hi'
           obtain ⟨a1,a2,a3⟩ := of_decide_eq_true hh
           have hv' := Array.all_eq_true.mp ok _ hi'
           simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv'
           have q' := hv'.1.2
           constructor
           · simp only [height,findRow,Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hi',Option.getD_some]
             exact a2
           apply ih
           · simp only [link,dif_pos hi']
             exact decide_eq_true ⟨a1,by omega,Or.inl trivial⟩
           · simp only [findRow, Array.getElem?_eq_getElem hi',Option.getD_some]
             rw [eq] at a3
             simp only [Bool.or_eq_true] at a3
             unfold tick
             rcases a3 with (ha | ha) | ha
             · simp only [ha, if_true]; split <;> omega
             · simp only [ha, if_true]; omega
             · split
               · omega
               · split <;> omega
         · contradiction
   · contradiction

-- The same rank function works on both sides of the board.
-- White ranks are doubled. Black ranks are odd and exceed the rank
-- of every possible White successor.
def largest (r : B → Nat) : List (M × B) → Nat
 | [] => 0
 | t::ts => max (r t.2) (largest r ts)

def potential (r : B → Nat) (whiteToMove : Bool) (b : B) : Nat :=
 if whiteToMove then 2*r b else 2*largest r (moves b false)+1

theorem belowLargest {r : B → Nat} {l : List (M × B)} {t : M × B}
    (ht : t ∈ l) : r t.2 ≤ largest r l := by
 induction l with
 | nil => contradiction
 | cons x xs ih =>
   rw [largest]
   rcases List.mem_cons.mp ht with e|e
   · subst t; exact Nat.le_max_left _ _
   · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem largestBound {r : B → Nat} {l : List (M × B)} {n : Nat}
    (hn : 0 < n) (h : ∀ t ∈ l, r t.2 < n) : largest r l < n := by
 induction l with
 | nil => exact hn
 | cons x xs ih =>
   rw [largest]
   have h₁ := h x (by simp)
   have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
   omega

theorem whiteDecrease {r : B → Nat} {b c : B} (hn : 0 < r b)
    (h : ∀ t ∈ moves c false, r t.2 < r b) :
    potential r false c < potential r true b := by
 have h' := largestBound hn h
 simp only [potential, Bool.false_eq_true, if_false, if_true]
 omega

theorem blackDecrease {r : B → Nat} {c : B} {t : M × B} (ht : t ∈ moves c false) :
    potential r true t.2 < potential r false c := by
 have h := belowLargest (r := r) ht
 simp only [potential, Bool.false_eq_true, if_false, if_true]
 omega

-- Along every legal continuation supplied by the policy the potential
-- strictly decreases on every single ply, ruling out repeated positions.
def StrictWins (v : Bool → B → Nat) (p : B → Nat) : Nat → Nat → B → Prop
 | 0, _, _ => False
 | n+1, c, b => c < 100 ∧ ∃ t ∈ moves b true,
   code t.1 = p b ∧ tick b t.1 c < 100 ∧ v false t.2 < v true b ∧
   (moves t.2 false = [] → check t.2 false = true) ∧
   ∀ u ∈ moves t.2 false, v true u.2 < v false t.2 ∧
     StrictWins v p n (tick t.2 u.1 (tick b t.1 c)) u.2

theorem strict {r p : B → Nat} {d c : Nat} {b : B}
    (h : RankedWins r p code d c b) : StrictWins (potential r) p d c b := by
 induction d generalizing b c with
 | zero => exact False.elim h
 | succ n ih =>
   rw [RankedWins] at h
   rw [StrictWins]
   obtain ⟨pos,hc,t,ht,hm,clock,mate,all⟩ := h
   exact ⟨hc,t,ht,hm,clock,whiteDecrease pos (fun u hu => (all u hu).1),
     mate,fun u hu => ⟨blackDecrease hu,ih (all u hu).2⟩⟩
