import Fast
import Join
import D2_1_0
import D2_1_1
import D2_1_2
import D2_1_3
import D2_1_4
import D2_1_5
import D2_1_6
import D2_1_7
import D2_1_8
import D2_1_9
namespace D2_1
def b := (child (rootB 2) 438 1)
def r := answer b 412
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D2_1_0.b,D2_1_1.b,D2_1_2.b,D2_1_3.b,D2_1_4.b,D2_1_5.b,D2_1_6.b,D2_1_7.b,D2_1_8.b,D2_1_9.b] := by native_decide
theorem holds : SafeAt 14 b := by
 apply joinChildren (k := 13) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D2_1_0.holds
 · rw [e]; exact D2_1_1.holds
 · rw [e]; exact D2_1_2.holds
 · rw [e]; exact D2_1_3.holds
 · rw [e]; exact D2_1_4.holds
 · rw [e]; exact D2_1_5.holds
 · rw [e]; exact D2_1_6.holds
 · rw [e]; exact D2_1_7.holds
 · rw [e]; exact D2_1_8.holds
 · rw [e]; exact D2_1_9.holds
#print axioms holds
end D2_1
