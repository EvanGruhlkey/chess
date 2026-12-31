import Fast
import Join
import D5_1_1_0
import D5_1_1_1
import D5_1_1_2
import D5_1_1_3
import D5_1_1_4
namespace D5_1_1
def b := (child (child (rootB 5) 462 1) 412 1)
def r := answer b 588
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_1_1_0.b,D5_1_1_1.b,D5_1_1_2.b,D5_1_1_3.b,D5_1_1_4.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e
 · rw [e]; exact D5_1_1_0.holds
 · rw [e]; exact D5_1_1_1.holds
 · rw [e]; exact D5_1_1_2.holds
 · rw [e]; exact D5_1_1_3.holds
 · rw [e]; exact D5_1_1_4.holds
#print axioms holds
end D5_1_1
