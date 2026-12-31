import Fast
import Join
import D5_11_0_0_0
import D5_11_0_0_1
import D5_11_0_0_2
import D5_11_0_0_3
import D5_11_0_0_4
import D5_11_0_0_5
import D5_11_0_0_6
import D5_11_0_0_7
import D5_11_0_0_8
import D5_11_0_0_9
import D5_11_0_0_10
import D5_11_0_0_11
namespace D5_11_0_0
def b := (child (child (child (rootB 5) 462 11) 578 0) 411 0)
def r := answer b 573
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_11_0_0_0.b,D5_11_0_0_1.b,D5_11_0_0_2.b,D5_11_0_0_3.b,D5_11_0_0_4.b,D5_11_0_0_5.b,D5_11_0_0_6.b,D5_11_0_0_7.b,D5_11_0_0_8.b,D5_11_0_0_9.b,D5_11_0_0_10.b,D5_11_0_0_11.b] := by native_decide
theorem holds : SafeAt 12 b := by
 apply joinChildren (k := 11) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D5_11_0_0_0.holds
 · rw [e]; exact D5_11_0_0_1.holds
 · rw [e]; exact D5_11_0_0_2.holds
 · rw [e]; exact D5_11_0_0_3.holds
 · rw [e]; exact D5_11_0_0_4.holds
 · rw [e]; exact D5_11_0_0_5.holds
 · rw [e]; exact D5_11_0_0_6.holds
 · rw [e]; exact D5_11_0_0_7.holds
 · rw [e]; exact D5_11_0_0_8.holds
 · rw [e]; exact D5_11_0_0_9.holds
 · rw [e]; exact D5_11_0_0_10.holds
 · rw [e]; exact D5_11_0_0_11.holds
#print axioms holds
end D5_11_0_0
