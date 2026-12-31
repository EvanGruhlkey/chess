import Fast
import Join
import D5_1_10_0
import D5_1_10_1
import D5_1_10_2
import D5_1_10_3
import D5_1_10_4
import D5_1_10_5
import D5_1_10_6
import D5_1_10_7
import D5_1_10_8
import D5_1_10_9
namespace D5_1_10
def b := (child (child (rootB 5) 462 1) 412 10)
def r := answer b 385
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_1_10_0.b,D5_1_10_1.b,D5_1_10_2.b,D5_1_10_3.b,D5_1_10_4.b,D5_1_10_5.b,D5_1_10_6.b,D5_1_10_7.b,D5_1_10_8.b,D5_1_10_9.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D5_1_10_0.holds
 · rw [e]; exact D5_1_10_1.holds
 · rw [e]; exact D5_1_10_2.holds
 · rw [e]; exact D5_1_10_3.holds
 · rw [e]; exact D5_1_10_4.holds
 · rw [e]; exact D5_1_10_5.holds
 · rw [e]; exact D5_1_10_6.holds
 · rw [e]; exact D5_1_10_7.holds
 · rw [e]; exact D5_1_10_8.holds
 · rw [e]; exact D5_1_10_9.holds
#print axioms holds
end D5_1_10
