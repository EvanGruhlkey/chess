import Fast
import Join
import D5_0
import D5_1
import D5_2
import D5_3
import D5_4
import D5_5
import D5_6
import D5_7
import D5_8
import D5_9
import D5_10
import D5_11
import D5_12
import D5_13
namespace D5
def b := (rootB 5)
def r := answer b 462
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_0.b,D5_1.b,D5_2.b,D5_3.b,D5_4.b,D5_5.b,D5_6.b,D5_7.b,D5_8.b,D5_9.b,D5_10.b,D5_11.b,D5_12.b,D5_13.b] := by native_decide
theorem holds : SafeAt 15 b := by
 apply joinChildren (k := 14) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D5_0.holds
 · rw [e]; exact D5_1.holds
 · rw [e]; exact D5_2.holds
 · rw [e]; exact D5_3.holds
 · rw [e]; exact D5_4.holds
 · rw [e]; exact D5_5.holds
 · rw [e]; exact D5_6.holds
 · rw [e]; exact D5_7.holds
 · rw [e]; exact D5_8.holds
 · rw [e]; exact D5_9.holds
 · rw [e]; exact D5_10.holds
 · rw [e]; exact D5_11.holds
 · rw [e]; exact D5_12.holds
 · rw [e]; exact D5_13.holds
#print axioms holds
end D5
