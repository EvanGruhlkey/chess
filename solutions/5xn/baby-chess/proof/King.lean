import Bits
import Rank
namespace FB
set_option maxHeartbeats 0
theorem u64_small (i : Nat) (h : i < 16) : UInt64.ofNat i < 16 := by
  change (UInt64.ofNat i).toNat < 16
  simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)] using h

theorem u64_ne (i j : Nat) (hi : i < 16) (hj : j < 16) (h : i ≠ j) :
    UInt64.ofNat i ≠ UInt64.ofNat j := by
  intro eq
  apply h
  have hh := congrArg UInt64.toNat eq
  simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)] using hh

theorem get_put_other (s : State) (i j v : Nat) (hi : i < 25) (hj : j < 25)
    (hv : v < 16) (hne : i ≠ j) : get (put s i v) j = get s j := by
  unfold put get
  split <;> split
  · rename_i hj' hi'
    have hh := congrArg UInt64.toNat (putWord_other s.lo (UInt64.ofNat i) (UInt64.ofNat j) (UInt64.ofNat v) (u64_small i hi') (u64_small j hj') (u64_small v hv) (u64_ne i j hi' hj' hne))
    simpa [UInt64.ofNat_mul] using hh
  · rfl
  · rfl
  · have hi' : i-16 < 16 := by omega
    have hj' : j-16 < 16 := by omega
    have hh := congrArg UInt64.toNat (putWord_other s.hi (UInt64.ofNat (i-16)) (UInt64.ofNat (j-16)) (UInt64.ofNat v) (u64_small _ hi') (u64_small _ hj') (u64_small _ hv) (u64_ne _ _ hi' hj' (by omega)))
    simpa [UInt64.ofNat_mul] using hh

def padding (s : State) : Prop := s.hi < 68719476736
theorem put_padding_word (w i v : UInt64) (hw : w < 68719476736) (hi : i < 9) (hv : v < 16) :
    (w &&& ~~~(15 <<< (4*i))) ||| (v <<< (4*i)) < 68719476736 := by bv_decide
theorem put_padding (s : State) (i v : Nat) (hs : padding s) (hi : i < 25) (hv : v < 16) :
    padding (put s i v) := by
  unfold padding at *
  unfold put
  split
  · exact hs
  · have h' : UInt64.ofNat (i-16) < 9 := by
      change (UInt64.ofNat (i-16)).toNat < 9
      simp [UInt64.toNat_ofNat,Nat.mod_eq_of_lt (show i-16 < 2^64 by omega)]
      omega
    simpa only [UInt64.ofNat_mul] using put_padding_word s.hi (UInt64.ofNat (i-16)) (UInt64.ofNat v) hs h' (u64_small v hv)

theorem mask_nonzero (w v i : UInt64) (hv : v < 16) (hi : i < 16)
    (h : ((w >>> (4*i)) &&& 15) = v) : eqMask w v ≠ 0 := by
  intro hz
  have hh := mask_bit w v i hv hi
  simp [h,hz] at hh

theorem mask_padding (w v : UInt64) (hw : w < 68719476736) (hv : v = 6 ∨ v = 14) :
    eqMask w v < 68719476736 := by
  unfold eqMask
  bv_decide

-- log2 returns the index of the highest set bit.
theorem log2_nat (w : UInt64) : w.log2.toNat = w.toNat.log2 := by rfl

theorem king_present (s : State) (c : Bool) (hs : padding s)
    (h : ∃ i < 25, get s i = if c then 14 else 6) : king s c < 25 := by
  obtain ⟨i,hi,h⟩ := h
  let v : UInt64 := if c then 14 else 6
  have hv : v < 16 := by cases c <;> decide
  have hv' : v = 6 ∨ v = 14 := by cases c <;> decide
  have hmask : eqMask s.lo v ≠ 0 ∨ eqMask s.hi v ≠ 0 := by
    unfold get at h
    split at h
    · rename_i hi'
      left
      apply mask_nonzero _ _ (UInt64.ofNat i) hv (u64_small i hi')
      apply UInt64.toNat_inj.mp
      cases c <;> simpa [UInt64.ofNat_mul,v] using h
    · right
      apply mask_nonzero _ _ (UInt64.ofNat (i-16)) hv (u64_small _ (by omega))
      apply UInt64.toNat_inj.mp
      cases c <;> simpa [UInt64.ofNat_mul,v] using h
  unfold king
  change (if eqMask s.lo v != 0 then (eqMask s.lo v).log2.toNat / 4 else if eqMask s.hi v != 0 then 16 + (eqMask s.hi v).log2.toNat / 4 else 25) < 25
  split
  · rename_i hn
    have hne : (eqMask s.lo v).toNat ≠ 0 := by
      intro h; have hh : eqMask s.lo v = 0 := UInt64.toNat_inj.mp h
      simp [hh] at hn
    have hb : (eqMask s.lo v).toNat < 2^64 := (eqMask s.lo v).toNat_lt
    have hh := (Nat.log2_lt hne).mpr hb
    rw [log2_nat]; omega
  · split
    · rename_i hn
      have hne : (eqMask s.hi v).toNat ≠ 0 := by
        intro h; have hh : eqMask s.hi v = 0 := UInt64.toNat_inj.mp h
        simp [hh] at hn
      have hb : (eqMask s.hi v).toNat < 68719476736 := mask_padding _ _ hs hv'
      have hh : (eqMask s.hi v).toNat.log2 < 36 := (Nat.log2_lt hne).mpr hb
      rw [log2_nat]; omega
    · rename_i h1 h2
      simp at h1 h2
      exact False.elim (hmask.elim (fun h => h h1) (fun h => h h2))

def BoardValid (s : State) : Prop := padding s ∧ ∀ c : Bool, ∃ i < 25, get s i = if c then 14 else 6

theorem start_valid : BoardValid start := by
  constructor
  · unfold padding; decide
  · intro c
    cases c
    · exact ⟨4,by decide,by decide⟩
    · exact ⟨20,by decide,by decide⟩

theorem pseudo_preserves_valid {s m} (hs : BoardValid s) (hm : m ∈ pseudo s)
    (hn : get s m.2.1 % 8 ≠ 6) : BoardValid (play s m) := by
  obtain ⟨i,j,r⟩ := m
  obtain ⟨hi,hj,ho,hr⟩ := pseudo_info hm
  simp only at hi hj ho hr hn
  let piece := if r == 0 then get s i else r + (if s.black then 8 else 0)
  have hp : piece < 16 := by
    rcases hr with hr|⟨_,hr⟩
    · subst r; exact get_bound s i
    · rcases hr with h|h|h|h <;> subst r <;> cases hb : s.black <;> simp [piece,hb]
  change BoardValid { put (put s i 0) j piece with black := !s.black }
  constructor
  · exact put_padding _ _ _ (put_padding s i 0 hs.1 hi (by decide)) hj hp
  · intro c
    obtain ⟨k,hk,hkval⟩ := hs.2 c
    have hkj : j ≠ k := by
      intro eq; subst j
      cases c <;> simp_all
    by_cases hki : i = k
    · subst i
      have hrzero : r = 0 := by
        rcases hr with hz|⟨hz,_⟩
        · exact hz
        · cases c <;> simp_all
      subst r
      refine ⟨j,hj,?_⟩
      have hh := get_put_same (put s k 0) j piece hj hp
      change get (put (put s k 0) j piece) j = _
      simpa [piece,hkval] using hh
    · refine ⟨k,hk,?_⟩
      change get (put (put s i 0) j piece) k = _
      rw [get_put_other _ _ _ _ hj hk hp hkj, get_put_other s i k 0 hi hk (by decide) hki, hkval]
end FB
namespace FB
-- Conventional legal moves: no king capture, own king not in check.
def ordinaryMoves (s : State) : List Move :=
  (pseudo s).filter fun m =>
    (get s m.2.1)%8 != 6 && !checked (play s m) s.black

theorem ordinary_preserves_valid {s m} (hs : BoardValid s) (hm : m ∈ ordinaryMoves s) :
    BoardValid (play s m) := by
  obtain ⟨hp,h⟩ := List.mem_filter.mp hm
  simp only [ordinaryMoves,Bool.and_eq_true,bne_iff_ne] at h
  exact pseudo_preserves_valid hs hp h.1

theorem ordinary_moves_equiv {s} (hs : BoardValid s) :
    ∀ m, m ∈ moves s ↔ m ∈ ordinaryMoves s := by
  intro m
  rw [material_guards_do_not_change_moves]
  simp only [movesNoMaterialGuard,ordinaryMoves,List.mem_filter,Bool.and_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨hm,⟨⟨⟨h,_⟩,_⟩,_⟩⟩
    exact ⟨hm,h⟩
  · rintro ⟨hm,h⟩
    have hv := pseudo_preserves_valid hs hm h.1
    have h0 := king_present (play s m) false hv.1 (hv.2 false)
    have h1 := king_present (play s m) true hv.1 (hv.2 true)
    have hc : checked (play s m) s.black = false := by simpa using h.2
    have ha : adjacent (play s m) = false := by
      cases ha : adjacent (play s m)
      · rfl
      · simp [checked,ha] at hc
    exact ⟨hm,⟨⟨⟨h,by simp [ha]⟩,by omega⟩,by omega⟩⟩

#print axioms ordinary_moves_equiv
end FB
namespace FB
inductive OrdinaryMate (a : Bool) : State → Prop where
  | mate {s} : s.black ≠ a → checked s s.black = true → ordinaryMoves s = [] → OrdinaryMate a s
  | choose {s m} : s.black = a → m ∈ ordinaryMoves s → OrdinaryMate a (play s m) → OrdinaryMate a s
  | allReplies {s} : s.black ≠ a → ordinaryMoves s ≠ [] →
      (∀ m ∈ ordinaryMoves s, OrdinaryMate a (play s m)) → OrdinaryMate a s

theorem ordinary_mate_sound {a s} (hv : BoardValid s) (w : OrdinaryMate a s) : ForcesMate a s := by
  induction w with
  | @mate s ht hc hempty =>
    apply ForcesMate.mate ht hc
    by_cases h : moves s = []
    · exact h
    · obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ h
      have hh := (ordinary_moves_equiv hv m).mp hm
      simp [hempty] at hh
  | @choose s m ht hm w ih =>
    exact ForcesMate.choose ht ((ordinary_moves_equiv hv m).mpr hm) (ih (ordinary_preserves_valid hv hm))
  | @allReplies s ht hne w ih =>
    apply ForcesMate.allReplies ht
    · intro he
      obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ hne
      have hh := (ordinary_moves_equiv hv m).mpr hm
      simp [he] at hh
    · intro m hm
      have h := (ordinary_moves_equiv hv m).mp hm
      exact ih m h (ordinary_preserves_valid hv h)
#print axioms ordinary_mate_sound
end FB
