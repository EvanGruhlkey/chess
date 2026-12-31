import Join
import D7_6_0_0
import D7_6_0_1
import D7_6_0_2
import D7_6_0_3
import D7_6_0_4
import D7_6_0_5
import D7_6_0_6
import D7_6_0_7
import D7_6_0_8
import D7_6_0_9
import D7_6_0_10
import D7_6_0_11
import D7_6_0_12
import D7_6_0_13
import D7_6_0_14
import D7_6_0_15
namespace D7_6_0
def b := (child (child (rootB 7) 464 6) 358 0)
def r := answer b 412
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D7_6_0_0.b,D7_6_0_1.b,D7_6_0_2.b,D7_6_0_3.b,D7_6_0_4.b,D7_6_0_5.b,D7_6_0_6.b,D7_6_0_7.b,D7_6_0_8.b,D7_6_0_9.b,D7_6_0_10.b,D7_6_0_11.b,D7_6_0_12.b,D7_6_0_13.b,D7_6_0_14.b,D7_6_0_15.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D7_6_0_0.holds
 · rw [e]; exact D7_6_0_1.holds
 · rw [e]; exact D7_6_0_2.holds
 · rw [e]; exact D7_6_0_3.holds
 · rw [e]; exact D7_6_0_4.holds
 · rw [e]; exact D7_6_0_5.holds
 · rw [e]; exact D7_6_0_6.holds
 · rw [e]; exact D7_6_0_7.holds
 · rw [e]; exact D7_6_0_8.holds
 · rw [e]; exact D7_6_0_9.holds
 · rw [e]; exact D7_6_0_10.holds
 · rw [e]; exact D7_6_0_11.holds
 · rw [e]; exact D7_6_0_12.holds
 · rw [e]; exact D7_6_0_13.holds
 · rw [e]; exact D7_6_0_14.holds
 · rw [e]; exact D7_6_0_15.holds
#print axioms holds
end D7_6_0
