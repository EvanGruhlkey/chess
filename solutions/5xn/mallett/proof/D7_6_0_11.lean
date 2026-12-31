import Join
import D7_6_0_11_0
import D7_6_0_11_1
import D7_6_0_11_2
import D7_6_0_11_3
import D7_6_0_11_4
import D7_6_0_11_5
import D7_6_0_11_6
import D7_6_0_11_7
import D7_6_0_11_8
import D7_6_0_11_9
import D7_6_0_11_10
import D7_6_0_11_11
import D7_6_0_11_12
namespace D7_6_0_11
def b := (child (child (child (rootB 7) 464 6) 358 0) 412 11)
def r := answer b 385
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D7_6_0_11_0.b,D7_6_0_11_1.b,D7_6_0_11_2.b,D7_6_0_11_3.b,D7_6_0_11_4.b,D7_6_0_11_5.b,D7_6_0_11_6.b,D7_6_0_11_7.b,D7_6_0_11_8.b,D7_6_0_11_9.b,D7_6_0_11_10.b,D7_6_0_11_11.b,D7_6_0_11_12.b] := by native_decide
theorem holds : SafeAt 12 b := by
 apply joinChildren (k := 11) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D7_6_0_11_0.holds
 · rw [e]; exact D7_6_0_11_1.holds
 · rw [e]; exact D7_6_0_11_2.holds
 · rw [e]; exact D7_6_0_11_3.holds
 · rw [e]; exact D7_6_0_11_4.holds
 · rw [e]; exact D7_6_0_11_5.holds
 · rw [e]; exact D7_6_0_11_6.holds
 · rw [e]; exact D7_6_0_11_7.holds
 · rw [e]; exact D7_6_0_11_8.holds
 · rw [e]; exact D7_6_0_11_9.holds
 · rw [e]; exact D7_6_0_11_10.holds
 · rw [e]; exact D7_6_0_11_11.holds
 · rw [e]; exact D7_6_0_11_12.holds
#print axioms holds
end D7_6_0_11
