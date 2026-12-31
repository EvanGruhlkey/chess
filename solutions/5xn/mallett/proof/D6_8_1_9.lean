import Fast
import Join
import D6_8_1_8_0
import D6_8_1_8_1
import D6_8_1_8_2
import D6_8_1_8_3
import D6_8_1_8_4
import D6_8_1_8_5
import D6_8_1_8_6
import D6_8_1_8_7
namespace D6_8_1_9
def b := (child (child (child (rootB 6) 437 8) 306 1) 3275 10)
def r := answer b 573
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D6_8_1_8_0.b,D6_8_1_8_1.b,D6_8_1_8_2.b,D6_8_1_8_3.b,D6_8_1_8_4.b,D6_8_1_8_5.b,D6_8_1_8_6.b,D6_8_1_8_7.b] := by native_decide
theorem holds : SafeAt 12 b := by
 apply joinChildren (k := 11) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e
 · rw [e]; exact D6_8_1_8_0.holds
 · rw [e]; exact D6_8_1_8_1.holds
 · rw [e]; exact D6_8_1_8_2.holds
 · rw [e]; exact D6_8_1_8_3.holds
 · rw [e]; exact D6_8_1_8_4.holds
 · rw [e]; exact D6_8_1_8_5.holds
 · rw [e]; exact D6_8_1_8_6.holds
 · rw [e]; exact D6_8_1_8_7.holds
#print axioms holds
end D6_8_1_9
