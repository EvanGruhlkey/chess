import D0
import D1
import D2
import D3
import D4
import D5
import D6
import D7

theorem codeList : (moves start true).all (fun t =>
    [35, 37, 113, 135, 161, 187, 213, 239].contains (code t.1) || ([] : List Nat).contains (code t.1)) = true := by native_decide
theorem matchingMoves : ((moves start true).filter (fun t => [35, 37, 113, 135, 161, 187, 213, 239].contains (code t.1))).map Prod.snd =
      [rootB 0,rootB 1,rootB 2,rootB 3,rootB 4,rootB 5,rootB 6,rootB 7] := by native_decide
theorem remaining {n : Nat} (lim : n < 15) (h : Forced (n+1) start) :
    ∃ t ∈ moves start true, ([] : List Nat).contains (code t.1) = true ∧
      (moves t.2 false = [] → check t.2 false = true) ∧
      ∀ u ∈ moves t.2 false, Forced n u.2 := by
  rw [Forced] at h
  obtain ⟨t,ht,mate,next⟩ := h
  have hh := List.all_eq_true.mp codeList t ht
  simp only [Bool.or_eq_true] at hh
  rcases hh with hbad|hgood
  · have mem : t.2 ∈ ((moves start true).filter (fun x => [35, 37, 113, 135, 161, 187, 213, 239].contains (code x.1))).map Prod.snd :=
      List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,hbad⟩,rfl⟩
    rw [matchingMoves] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have safe : SafeAt 15 t.2 := by
      rcases mem with e|e|e|e|e|e|e|e
      · rw [e]; exact D0.holds
      · rw [e]; exact D1.holds
      · rw [e]; exact D2.holds
      · rw [e]; exact D3.holds
      · rw [e]; exact D4.holds
      · rw [e]; exact D5.holds
      · rw [e]; exact D6.holds
      · rw [e]; exact D7.holds
    exact False.elim (safe n lim mate next)
  · exact ⟨t,ht,hgood,mate,next⟩
#print axioms remaining

theorem noShorter : ∀ k ≤ 15, ¬ Forced k start := by
 intro k hk h
 cases k with
 | zero => exact h
 | succ n =>
   obtain ⟨_,_,impossible,_⟩ := remaining hk h
   simp at impossible
#print axioms noShorter
