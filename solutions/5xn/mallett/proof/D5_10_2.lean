import Fast
import Join
import D5_10_2_0
import D5_10_2_1
import D5_10_2_2
import D5_10_2_3
import D5_10_2_4
import D5_10_2_5
import D5_10_2_6
import D5_10_2_7
namespace D5_10_2
def b := (child (child (rootB 5) 462 10) 411 2)
def r := answer b 282
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_10_2_0.b,D5_10_2_1.b,D5_10_2_2.b,D5_10_2_3.b,D5_10_2_4.b,D5_10_2_5.b,D5_10_2_6.b,D5_10_2_7.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e
 · rw [e]; exact D5_10_2_0.holds
 · rw [e]; exact D5_10_2_1.holds
 · rw [e]; exact D5_10_2_2.holds
 · rw [e]; exact D5_10_2_3.holds
 · rw [e]; exact D5_10_2_4.holds
 · rw [e]; exact D5_10_2_5.holds
 · rw [e]; exact D5_10_2_6.holds
 · rw [e]; exact D5_10_2_7.holds
#print axioms holds
end D5_10_2
