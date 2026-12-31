import Join
import D7_6_2_1_0
import D7_6_2_1_1
import D7_6_2_1_2
import D7_6_2_1_3
import D7_6_2_1_4
namespace D7_6_2_1
def b := (child (child (child (rootB 7) 464 6) 358 2) 583 1)
def r := answer b 489
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D7_6_2_1_0.b,D7_6_2_1_1.b,D7_6_2_1_2.b,D7_6_2_1_3.b,D7_6_2_1_4.b] := by native_decide
theorem holds : SafeAt 12 b := by
 apply joinChildren (k := 11) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e
 · rw [e]; exact D7_6_2_1_0.holds
 · rw [e]; exact D7_6_2_1_1.holds
 · rw [e]; exact D7_6_2_1_2.holds
 · rw [e]; exact D7_6_2_1_3.holds
 · rw [e]; exact D7_6_2_1_4.holds
#print axioms holds
end D7_6_2_1
