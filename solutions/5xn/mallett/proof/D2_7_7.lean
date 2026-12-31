import Fast
import Join
import D2_7_7_0
import D2_7_7_1
import D2_7_7_2
import D2_7_7_3
import D2_7_7_4
import D2_7_7_5
import D2_7_7_6
import D2_7_7_7
namespace D2_7_7
def b := (child (child (rootB 2) 438 7) 488 7)
def r := answer b 411
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D2_7_7_0.b,D2_7_7_1.b,D2_7_7_2.b,D2_7_7_3.b,D2_7_7_4.b,D2_7_7_5.b,D2_7_7_6.b,D2_7_7_7.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e
 · rw [e]; exact D2_7_7_0.holds
 · rw [e]; exact D2_7_7_1.holds
 · rw [e]; exact D2_7_7_2.holds
 · rw [e]; exact D2_7_7_3.holds
 · rw [e]; exact D2_7_7_4.holds
 · rw [e]; exact D2_7_7_5.holds
 · rw [e]; exact D2_7_7_6.holds
 · rw [e]; exact D2_7_7_7.holds
#print axioms holds
end D2_7_7
