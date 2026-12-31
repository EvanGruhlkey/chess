import Fast
import Join
import D5_10_7_0
import D5_10_7_1
import D5_10_7_2
import D5_10_7_3
import D5_10_7_4
import D5_10_7_5
import D5_10_7_6
import D5_10_7_7
import D5_10_7_8
import D5_10_7_9
import D5_10_7_10
import D5_10_7_11
namespace D5_10_7
def b := (child (child (rootB 5) 462 10) 411 7)
def r := answer b 436
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_10_7_0.b,D5_10_7_1.b,D5_10_7_2.b,D5_10_7_3.b,D5_10_7_4.b,D5_10_7_5.b,D5_10_7_6.b,D5_10_7_7.b,D5_10_7_8.b,D5_10_7_9.b,D5_10_7_10.b,D5_10_7_11.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D5_10_7_0.holds
 · rw [e]; exact D5_10_7_1.holds
 · rw [e]; exact D5_10_7_2.holds
 · rw [e]; exact D5_10_7_3.holds
 · rw [e]; exact D5_10_7_4.holds
 · rw [e]; exact D5_10_7_5.holds
 · rw [e]; exact D5_10_7_6.holds
 · rw [e]; exact D5_10_7_7.holds
 · rw [e]; exact D5_10_7_8.holds
 · rw [e]; exact D5_10_7_9.holds
 · rw [e]; exact D5_10_7_10.holds
 · rw [e]; exact D5_10_7_11.holds
#print axioms holds
end D5_10_7
