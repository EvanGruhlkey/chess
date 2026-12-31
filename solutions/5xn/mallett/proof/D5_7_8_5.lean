import Fast
import Join
import D5_7_8_5_0
import D5_7_8_5_1
import D5_7_8_5_2
import D5_7_8_5_3
import D5_7_8_5_4
import D5_7_8_5_5
import D5_7_8_5_6
import D5_7_8_5_7
import D5_7_8_5_8
import D5_7_8_5_9
import D5_7_8_5_10
import D5_7_8_5_11
import D5_7_8_5_12
namespace D5_7_8_5
def b := (child (child (child (rootB 5) 462 7) 438 8) 586 5)
def r := answer b 334
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_7_8_5_0.b,D5_7_8_5_1.b,D5_7_8_5_2.b,D5_7_8_5_3.b,D5_7_8_5_4.b,D5_7_8_5_5.b,D5_7_8_5_6.b,D5_7_8_5_7.b,D5_7_8_5_8.b,D5_7_8_5_9.b,D5_7_8_5_10.b,D5_7_8_5_11.b,D5_7_8_5_12.b] := by native_decide
theorem holds : SafeAt 12 b := by
 apply joinChildren (k := 11) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D5_7_8_5_0.holds
 · rw [e]; exact D5_7_8_5_1.holds
 · rw [e]; exact D5_7_8_5_2.holds
 · rw [e]; exact D5_7_8_5_3.holds
 · rw [e]; exact D5_7_8_5_4.holds
 · rw [e]; exact D5_7_8_5_5.holds
 · rw [e]; exact D5_7_8_5_6.holds
 · rw [e]; exact D5_7_8_5_7.holds
 · rw [e]; exact D5_7_8_5_8.holds
 · rw [e]; exact D5_7_8_5_9.holds
 · rw [e]; exact D5_7_8_5_10.holds
 · rw [e]; exact D5_7_8_5_11.holds
 · rw [e]; exact D5_7_8_5_12.holds
#print axioms holds
end D5_7_8_5
