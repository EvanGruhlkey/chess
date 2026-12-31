import Fast
import Join
import D0_3_0
import D0_3_1
import D0_3_2
import D0_3_3
import D0_3_4
import D0_3_5
namespace D0_3
def b := (child (rootB 0) 410 3)
def r := answer b 437
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D0_3_0.b,D0_3_1.b,D0_3_2.b,D0_3_3.b,D0_3_4.b,D0_3_5.b] := by native_decide
theorem holds : SafeAt 14 b := by
 apply joinChildren (k := 13) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e
 · rw [e]; exact D0_3_0.holds
 · rw [e]; exact D0_3_1.holds
 · rw [e]; exact D0_3_2.holds
 · rw [e]; exact D0_3_3.holds
 · rw [e]; exact D0_3_4.holds
 · rw [e]; exact D0_3_5.holds
#print axioms holds
end D0_3
