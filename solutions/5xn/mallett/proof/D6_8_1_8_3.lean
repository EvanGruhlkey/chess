import Fast
import Join
import D6_8_1_8_3_0
import D6_8_1_8_3_1
import D6_8_1_8_3_2
import D6_8_1_8_3_3
import D6_8_1_8_3_4
import D6_8_1_8_3_5
import D6_8_1_8_3_6
import D6_8_1_8_3_7
import D6_8_1_8_3_8
import D6_8_1_8_3_9
import D6_8_1_8_3_10
import D6_8_1_8_3_11
import D6_8_1_8_3_12
namespace D6_8_1_8_3
def b := (child (child (child (child (rootB 6) 437 8) 306 1) 3275 11) 573 3)
def r := answer b 1
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D6_8_1_8_3_0.b,D6_8_1_8_3_1.b,D6_8_1_8_3_2.b,D6_8_1_8_3_3.b,D6_8_1_8_3_4.b,D6_8_1_8_3_5.b,D6_8_1_8_3_6.b,D6_8_1_8_3_7.b,D6_8_1_8_3_8.b,D6_8_1_8_3_9.b,D6_8_1_8_3_10.b,D6_8_1_8_3_11.b,D6_8_1_8_3_12.b] := by native_decide
theorem holds : SafeAt 11 b := by
 apply joinChildren (k := 10) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D6_8_1_8_3_0.holds
 · rw [e]; exact D6_8_1_8_3_1.holds
 · rw [e]; exact D6_8_1_8_3_2.holds
 · rw [e]; exact D6_8_1_8_3_3.holds
 · rw [e]; exact D6_8_1_8_3_4.holds
 · rw [e]; exact D6_8_1_8_3_5.holds
 · rw [e]; exact D6_8_1_8_3_6.holds
 · rw [e]; exact D6_8_1_8_3_7.holds
 · rw [e]; exact D6_8_1_8_3_8.holds
 · rw [e]; exact D6_8_1_8_3_9.holds
 · rw [e]; exact D6_8_1_8_3_10.holds
 · rw [e]; exact D6_8_1_8_3_11.holds
 · rw [e]; exact D6_8_1_8_3_12.holds
#print axioms holds
end D6_8_1_8_3
