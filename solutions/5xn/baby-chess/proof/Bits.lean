import Game
import Std.Tactic.BVDecide
namespace FB
set_option maxHeartbeats 0
-- For each nibble, the low bit of eqMask is the equality flag.
theorem mask_bit (w v i : UInt64) (hv : v < 16) (hi : i < 16) :
    ((eqMask w v >>> (4*i)) &&& 1) = (if ((w >>> (4*i)) &&& 15) = v then 1 else 0) := by
  unfold eqMask
  bv_decide
end FB
namespace FB
theorem putWord_same (w i v : UInt64) (hi : i < 16) (hv : v < 16) :
    ((((w &&& ~~~(15 <<< (4*i))) ||| (v <<< (4*i))) >>> (4*i)) &&& 15) = v := by
  bv_decide

theorem putWord_other (w i j v : UInt64) (hi : i < 16) (hj : j < 16) (hv : v < 16) (hne : i ≠ j) :
    ((((w &&& ~~~(15 <<< (4*i))) ||| (v <<< (4*i))) >>> (4*j)) &&& 15) =
       ((w >>> (4*j)) &&& 15) := by
  bv_decide
#print axioms mask_bit
#print axioms putWord_same
#print axioms putWord_other
end FB
namespace FB
theorem get_put_same (s : State) (i v : Nat) (hi : i < 25) (hv : v < 16) :
    get (put s i v) i = v := by
  by_cases h : i < 16
  · simp only [get, put, h, if_true]
    have h' : UInt64.ofNat i < 16 := by
      change (UInt64.ofNat i).toNat < 16
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),h]
    have hv' : UInt64.ofNat v < 16 := by
      change (UInt64.ofNat v).toNat < 16
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2^64 by omega),hv]
    have hh := congrArg UInt64.toNat (putWord_same s.lo (UInt64.ofNat i) (UInt64.ofNat v) h' hv')
    simpa [UInt64.ofNat_mul, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2^64 by omega)] using hh
  · simp only [get, put, h, if_false]
    have h' : UInt64.ofNat (i-16) < 16 := by
      change (UInt64.ofNat (i-16)).toNat < 16
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show i-16 < 2^64 by omega)]
      omega
    have hv' : UInt64.ofNat v < 16 := by
      change (UInt64.ofNat v).toNat < 16
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2^64 by omega),hv]
    have hh := congrArg UInt64.toNat (putWord_same s.hi (UInt64.ofNat (i-16)) (UInt64.ofNat v) h' hv')
    simpa [UInt64.ofNat_mul, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2^64 by omega)] using hh
end FB
namespace FB
def matNibble (v : UInt64) (c : Bool) : Prop :=
  v ≠ 0 ∧ (if c then 8 ≤ v else v < 8) ∧ v ≠ (if c then 14 else 6)
def matMask (w : UInt64) (c : Bool) : UInt64 :=
  let color := (w >>> 3) &&& 0x1111111111111111
  let mask := if c then color else ~~~color &&& 0x1111111111111111
  mask &&& ~~~(eqMask w 0 ||| eqMask w (if c then 14 else 6))
theorem material_iff (w : UInt64) (c : Bool) : materialWord w c = false ↔ matMask w c = 0 := by
  unfold materialWord matMask
  rw [← Bool.not_eq_true, bne_iff_ne]
  exact Classical.not_not
theorem material_get (w i : UInt64) (c : Bool) (hi : i < 16)
    (h : materialWord w c = false) : ¬ matNibble ((w >>> (4*i)) &&& 15) c := by
  rw [material_iff] at h
  cases c <;> simp only [matMask,eqMask,matNibble, Bool.false_eq_true, if_false, if_true] at *
  all_goals bv_decide
theorem material_put (w i v : UInt64) (c : Bool) (hi : i < 16) (hv : v < 16)
    (h : materialWord w c = false) (hn : ¬ matNibble v c) :
    materialWord ((w &&& ~~~(15 <<< (4*i))) ||| (v <<< (4*i))) c = false := by
  rw [material_iff] at h ⊢
  cases c <;> simp only [matMask,eqMask,matNibble, Bool.false_eq_true, if_false, if_true] at *
  all_goals bv_decide
end FB
namespace FB
def natMat (v : Nat) (c : Bool) : Prop :=
  v ≠ 0 ∧ (if c then 8 ≤ v else v < 8) ∧ v ≠ (if c then 14 else 6)
theorem get_bound (s : State) (i : Nat) : get s i < 16 := by
  unfold get
  split <;> rw [UInt64.toNat_and] <;> exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem mat_convert (v : Nat) (c : Bool) (hv : v < 16) :
    matNibble (UInt64.ofNat v) c ↔ natMat v c := by
  cases c <;> simp [matNibble,natMat,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,← UInt64.toNat_inj, UInt64.toNat_ofNat,Nat.mod_eq_of_lt (show v < 2^64 by omega)]
theorem material_get_state (s : State) (i : Nat) (c : Bool) (hi : i < 25)
    (h : material s c = false) : ¬ natMat (get s i) c := by
  have hh : materialWord s.lo c = false ∧ materialWord s.hi c = false := by simpa [material] using h
  rw [← mat_convert _ _ (get_bound s i)]
  unfold get
  split
  · rename_i hb
    have h' : UInt64.ofNat i < 16 := by
      change (UInt64.ofNat i).toNat < 16
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),hb]
    simpa only [UInt64.ofNat_mul, UInt64.ofNat_toNat] using material_get s.lo (UInt64.ofNat i) c h' hh.1
  · have h' : UInt64.ofNat (i-16) < 16 := by
      change (UInt64.ofNat (i-16)).toNat < 16
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show i-16 < 2^64 by omega)]
      omega
    simpa only [UInt64.ofNat_mul, UInt64.ofNat_toNat] using material_get s.hi (UInt64.ofNat (i-16)) c h' hh.2

theorem material_put_state (s : State) (i v : Nat) (c : Bool) (hi : i < 25) (hv : v < 16)
    (h : material s c = false) (hn : ¬ natMat v c) : material (put s i v) c = false := by
  have hh : materialWord s.lo c = false ∧ materialWord s.hi c = false := by simpa [material] using h
  have hn' : ¬ matNibble (UInt64.ofNat v) c := fun h => hn ((mat_convert v c hv).mp h)
  have hv' : UInt64.ofNat v < 16 := by
    change (UInt64.ofNat v).toNat < 16
    simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show v < 2^64 by omega),hv]
  unfold material put
  split
  · rename_i hb
    have h' : UInt64.ofNat i < 16 := by
      change (UInt64.ofNat i).toNat < 16
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),hb]
    have hp := material_put s.lo (UInt64.ofNat i) (UInt64.ofNat v) c h' hv' hh.1 hn'
    simp [UInt64.ofNat_mul, hp, hh.2]
  · have h' : UInt64.ofNat (i-16) < 16 := by
      change (UInt64.ofNat (i-16)).toNat < 16
      simp [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show i-16 < 2^64 by omega)]
      omega
    have hp := material_put s.hi (UInt64.ofNat (i-16)) (UInt64.ofNat v) c h' hv' hh.2 hn'
    simp [UInt64.ofNat_mul, hp, hh.1]
end FB
namespace FB
theorem rays_bounded : (List.range 16).all (fun p => sq.all (fun i => (rays p i).all (fun q => decide (q.1 < 25)))) = true := by native_decide
theorem ray_bound {p i j path} (hp : p < 16) (hi : i < 25) (hj : (j,path) ∈ rays p i) : j < 25 := by
  have h := List.all_eq_true.mp rays_bounded p (by simp [hp])
  have h := List.all_eq_true.mp h i (by simp [sq,hi])
  have h := List.all_eq_true.mp h (j,path) hj
  simpa using h
theorem pseudo_info {s m} (h : m ∈ pseudo s) :
    m.1 < 25 ∧ m.2.1 < 25 ∧ own (get s m.1) s.black = true ∧
    (m.2.2 = 0 ∨ ((get s m.1)%8 = 1 ∧ (m.2.2 = 2 ∨ m.2.2 = 3 ∨ m.2.2 = 4 ∨ m.2.2 = 5))) := by
  unfold pseudo at h
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  have hi : i < 25 := by simpa [sq] using hi
  dsimp only at h
  split at h
  · simp at h
  rename_i ho
  have ho : own (get s i) s.black = true := by simpa using ho
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,hh⟩ := List.mem_map.mp h
  subst m
  refine ⟨hi,?_,ho,?_⟩
  · have base : ∀ k ∈ (rays (get s i) i).filterMap (fun (j,path) =>
        let q := get s j
        if own q s.black || (get s i % 8 == 1 && q == 0) || !path.all (fun k => get s k == 0) then none else some j), k < 25 := by
      intro k hk
      obtain ⟨⟨j,path⟩,hm,he⟩ := List.mem_filterMap.mp hk
      dsimp only at he
      split at he
      · contradiction
      · simp only [Option.some.injEq] at he
        subst k
        exact ray_bound (get_bound s i) hi hm
    change j < 25
    have hh := hj
    by_cases hp : get s i % 8 = 1
    · cases hb : s.black
      · by_cases hc : i+5 < 25 ∧ get s (i+5) = 0
        · simp only [hp, beq_self_eq_true, if_true,hb, hc.1, decide_true, hc.2, Bool.true_and, Bool.false_eq_true, if_false] at hh
          try simp only [List.mem_append,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false] at hh
          rcases hh with (h|h)|h
          · exact base _ (by simpa [hb,hp] using h.1)
          · subst j; exact hc.1
          · exact base _ (by simpa [hb,hp] using h.1)
        · have hd : (decide (i+5 < 25) && (get s (i+5) == 0)) = false := by simpa using hc
          simp only [hp, beq_self_eq_true, if_true,hb, hd, if_false, Bool.false_eq_true] at hh
          exact base _ (by simpa [hb,hp] using hh)
      · by_cases hc : 5 ≤ i ∧ get s (i-5) = 0
        · simp only [hp, beq_self_eq_true, if_true,hb, hc.1, decide_true, hc.2, Bool.true_and, Bool.false_eq_true, if_false] at hh
          try simp only [List.mem_append,List.mem_filter,List.mem_cons,List.not_mem_nil,or_false] at hh
          rcases hh with (h|h)|h
          · exact base _ (by simpa [hb,hp] using h.1)
          · subst j; omega
          · exact base _ (by simpa [hb,hp] using h.1)
        · have hd : (decide (5 ≤ i) && (get s (i-5) == 0)) = false := by simpa using hc
          simp only [hp, beq_self_eq_true, if_true,hb, hd, if_false, Bool.false_eq_true] at hh
          exact base _ (by simpa [hb,hp] using hh)
    · have he : (get s i % 8 == 1) = false := by simpa using hp
      simp only [he, if_false, Bool.false_eq_true] at hh
      exact base _ (by simpa [hp] using hh)
  · split at hr
    · rename_i hh
      have hh : get s i % 8 = 1 := by simpa using ((Bool.and_eq_true_iff.mp hh)).1
      right; refine ⟨hh,?_⟩
      simpa [or_assoc,or_comm,or_left_comm] using hr
    · left; simpa using hr
end FB
namespace FB
theorem material_guard_redundant {s m} (hm : m ∈ pseudo s) (c : Bool)
    (h : material s c = false) : material (play s m) c = false := by
  obtain ⟨i,j,r⟩ := m
  obtain ⟨hi,hj,ho,hr⟩ := pseudo_info hm
  simp only at hi hj ho hr
  have hclear := material_put_state s i 0 c hi (by decide) h (by simp [natMat])
  have hpiece := material_get_state s i c hi h
  unfold play
  change material (put (put s i 0) j (if r == 0 then get s i else r + (if s.black then 8 else 0))) c = false
  rcases hr with hr|⟨hp,hr⟩
  · subst r
    exact material_put_state _ _ _ _ hj (get_bound s i) hclear hpiece
  · have hown : get s i ≠ 0 ∧ (decide (get s i > 8) = s.black) := by
      simpa [own] using ho
    have hc : c ≠ s.black := by
      intro eq; subst c
      apply hpiece
      cases hb : s.black <;> simp [natMat,hb] at *
      · omega
      · omega
    have hn : ¬ natMat (if r == 0 then get s i else r + (if s.black then 8 else 0)) c := by
      rcases hr with h|h|h|h <;> subst r <;> cases h1 : c <;> cases h2 : s.black <;> simp_all [natMat]
    have hv : (if r == 0 then get s i else r + (if s.black then 8 else 0)) < 16 := by
      rcases hr with h|h|h|h <;> subst r <;> cases h2 : s.black <;> simp
    exact material_put_state _ _ _ _ hj hv hclear hn
end FB
namespace FB
-- Same legal moves with the two material invariants omitted.
def movesNoMaterialGuard (s : State) : List Move :=
  (pseudo s).filter fun m =>
    let t := play s m
    (get s m.2.1)%8 != 6 && !checked t s.black &&
    !adjacent t && king t false != 25 && king t true != 25

theorem material_guards_do_not_change_moves (s : State) :
    ∀ m, m ∈ moves s ↔ m ∈ movesNoMaterialGuard s := by
  intro m
  simp only [moves,movesNoMaterialGuard,List.mem_filter,validMove,Bool.and_eq_true]
  constructor
  · rintro ⟨hm,⟨⟨h, _⟩,_⟩⟩
    exact ⟨hm,h⟩
  · rintro ⟨hm,h⟩
    have hg : ∀ c, (material s c || !material (play s m) c) = true := by
      intro c
      cases hc : material s c
      · simp [hc,material_guard_redundant hm c hc]
      · simp
    exact ⟨hm,⟨⟨h,hg false⟩,hg true⟩⟩
#print axioms material_guards_do_not_change_moves
end FB
