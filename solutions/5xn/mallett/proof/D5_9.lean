import Fast
import Join
import D5_9_0
import D5_9_1
import D5_9_2
import D5_9_3
import D5_9_4
import D5_9_5
import D5_9_6
import D5_9_7
import D5_9_8
import D5_9_9
import D5_9_10
namespace D5_9
def b := (child (rootB 5) 462 9)
def r := answer b 436
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_9_0.b,D5_9_1.b,D5_9_2.b,D5_9_3.b,D5_9_4.b,D5_9_5.b,D5_9_6.b,D5_9_7.b,D5_9_8.b,D5_9_9.b,D5_9_10.b] := by native_decide
theorem holds : SafeAt 14 b := by
 apply joinChildren (k := 13) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D5_9_0.holds
 · rw [e]; exact D5_9_1.holds
 · rw [e]; exact D5_9_2.holds
 · rw [e]; exact D5_9_3.holds
 · rw [e]; exact D5_9_4.holds
 · rw [e]; exact D5_9_5.holds
 · rw [e]; exact D5_9_6.holds
 · rw [e]; exact D5_9_7.holds
 · rw [e]; exact D5_9_8.holds
 · rw [e]; exact D5_9_9.holds
 · rw [e]; exact D5_9_10.holds
#print axioms holds
end D5_9
