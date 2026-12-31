import Fast
import Join
import D5_1_1_4_0
import D5_1_1_4_1
import D5_1_1_4_2
import D5_1_1_4_3
import D5_1_1_4_4
import D5_1_1_4_5
import D5_1_1_4_6
import D5_1_1_4_7
import D5_1_1_4_8
import D5_1_1_4_9
import D5_1_1_4_10
namespace D5_1_1_4
def b := (child (child (child (rootB 5) 462 1) 412 1) 588 4)
def r := answer b 306
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_1_1_4_0.b,D5_1_1_4_1.b,D5_1_1_4_2.b,D5_1_1_4_3.b,D5_1_1_4_4.b,D5_1_1_4_5.b,D5_1_1_4_6.b,D5_1_1_4_7.b,D5_1_1_4_8.b,D5_1_1_4_9.b,D5_1_1_4_10.b] := by native_decide
theorem holds : SafeAt 12 b := by
 apply joinChildren (k := 11) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D5_1_1_4_0.holds
 · rw [e]; exact D5_1_1_4_1.holds
 · rw [e]; exact D5_1_1_4_2.holds
 · rw [e]; exact D5_1_1_4_3.holds
 · rw [e]; exact D5_1_1_4_4.holds
 · rw [e]; exact D5_1_1_4_5.holds
 · rw [e]; exact D5_1_1_4_6.holds
 · rw [e]; exact D5_1_1_4_7.holds
 · rw [e]; exact D5_1_1_4_8.holds
 · rw [e]; exact D5_1_1_4_9.holds
 · rw [e]; exact D5_1_1_4_10.holds
#print axioms holds
end D5_1_1_4
