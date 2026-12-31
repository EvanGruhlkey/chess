import Fast
import Join
import D5_10_0_1_10_0
import D5_10_0_1_10_1
import D5_10_0_1_10_2
import D5_10_0_1_10_3
import D5_10_0_1_10_4
import D5_10_0_1_10_5
import D5_10_0_1_10_6
import D5_10_0_1_10_7
import D5_10_0_1_10_8
import D5_10_0_1_10_9
import D5_10_0_1_10_10
import D5_10_0_1_10_11
import D5_10_0_1_10_12
namespace D5_10_0_1_10
def b := (child (child (child (child (rootB 5) 462 10) 411 0) 281 1) 489 10)
def r := answer b 594
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_10_0_1_10_0.b,D5_10_0_1_10_1.b,D5_10_0_1_10_2.b,D5_10_0_1_10_3.b,D5_10_0_1_10_4.b,D5_10_0_1_10_5.b,D5_10_0_1_10_6.b,D5_10_0_1_10_7.b,D5_10_0_1_10_8.b,D5_10_0_1_10_9.b,D5_10_0_1_10_10.b,D5_10_0_1_10_11.b,D5_10_0_1_10_12.b] := by native_decide
theorem holds : SafeAt 11 b := by
 apply joinChildren (k := 10) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D5_10_0_1_10_0.holds
 · rw [e]; exact D5_10_0_1_10_1.holds
 · rw [e]; exact D5_10_0_1_10_2.holds
 · rw [e]; exact D5_10_0_1_10_3.holds
 · rw [e]; exact D5_10_0_1_10_4.holds
 · rw [e]; exact D5_10_0_1_10_5.holds
 · rw [e]; exact D5_10_0_1_10_6.holds
 · rw [e]; exact D5_10_0_1_10_7.holds
 · rw [e]; exact D5_10_0_1_10_8.holds
 · rw [e]; exact D5_10_0_1_10_9.holds
 · rw [e]; exact D5_10_0_1_10_10.holds
 · rw [e]; exact D5_10_0_1_10_11.holds
 · rw [e]; exact D5_10_0_1_10_12.holds
#print axioms holds
end D5_10_0_1_10
