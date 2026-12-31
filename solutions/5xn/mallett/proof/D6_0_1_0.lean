import Fast
import Join
import D6_0_1_0_0
import D6_0_1_0_1
import D6_0_1_0_2
import D6_0_1_0_3
import D6_0_1_0_4
import D6_0_1_0_5
import D6_0_1_0_6
namespace D6_0_1_0
def b := (child (child (child (rootB 6) 437 0) 308 1) 489 0)
def r := answer b 542
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D6_0_1_0_0.b,D6_0_1_0_1.b,D6_0_1_0_2.b,D6_0_1_0_3.b,D6_0_1_0_4.b,D6_0_1_0_5.b,D6_0_1_0_6.b] := by native_decide
theorem holds : SafeAt 12 b := by
 apply joinChildren (k := 11) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e
 · rw [e]; exact D6_0_1_0_0.holds
 · rw [e]; exact D6_0_1_0_1.holds
 · rw [e]; exact D6_0_1_0_2.holds
 · rw [e]; exact D6_0_1_0_3.holds
 · rw [e]; exact D6_0_1_0_4.holds
 · rw [e]; exact D6_0_1_0_5.holds
 · rw [e]; exact D6_0_1_0_6.holds
#print axioms holds
end D6_0_1_0
