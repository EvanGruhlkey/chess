import Join
import D4_4_0_1_3_0
import D4_4_0_1_3_1
import D4_4_0_1_3_2
import D4_4_0_1_3_3
import D4_4_0_1_3_4
import D4_4_0_1_3_5
import D4_4_0_1_3_6
import D4_4_0_1_3_7
import D4_4_0_1_3_8
import D4_4_0_1_3_9
import D4_4_0_1_3_10
import D4_4_0_1_3_11
import D4_4_0_1_3_12
import D4_4_0_1_3_13
import D4_4_0_1_3_14
namespace D4_4_0_1_3
def b := (child (child (child (child (rootB 4) 386 4) 281 0) 437 1) 308 3)
def r := answer b 410
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D4_4_0_1_3_0.b,D4_4_0_1_3_1.b,D4_4_0_1_3_2.b,D4_4_0_1_3_3.b,D4_4_0_1_3_4.b,D4_4_0_1_3_5.b,D4_4_0_1_3_6.b,D4_4_0_1_3_7.b,D4_4_0_1_3_8.b,D4_4_0_1_3_9.b,D4_4_0_1_3_10.b,D4_4_0_1_3_11.b,D4_4_0_1_3_12.b,D4_4_0_1_3_13.b,D4_4_0_1_3_14.b] := by native_decide
theorem holds : SafeAt 11 b := by
 apply joinChildren (k := 10) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D4_4_0_1_3_0.holds
 · rw [e]; exact D4_4_0_1_3_1.holds
 · rw [e]; exact D4_4_0_1_3_2.holds
 · rw [e]; exact D4_4_0_1_3_3.holds
 · rw [e]; exact D4_4_0_1_3_4.holds
 · rw [e]; exact D4_4_0_1_3_5.holds
 · rw [e]; exact D4_4_0_1_3_6.holds
 · rw [e]; exact D4_4_0_1_3_7.holds
 · rw [e]; exact D4_4_0_1_3_8.holds
 · rw [e]; exact D4_4_0_1_3_9.holds
 · rw [e]; exact D4_4_0_1_3_10.holds
 · rw [e]; exact D4_4_0_1_3_11.holds
 · rw [e]; exact D4_4_0_1_3_12.holds
 · rw [e]; exact D4_4_0_1_3_13.holds
 · rw [e]; exact D4_4_0_1_3_14.holds
#print axioms holds
end D4_4_0_1_3
