import Fast
import Join
import D2_6_7_0
import D2_6_7_1
import D2_6_7_2
import D2_6_7_3
import D2_6_7_4
import D2_6_7_5
import D2_6_7_6
import D2_6_7_7
import D2_6_7_8
namespace D2_6_7
def b := (child (child (rootB 2) 438 6) 538 7)
def r := answer b 326
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D2_6_7_0.b,D2_6_7_1.b,D2_6_7_2.b,D2_6_7_3.b,D2_6_7_4.b,D2_6_7_5.b,D2_6_7_6.b,D2_6_7_7.b,D2_6_7_8.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e
 · rw [e]; exact D2_6_7_0.holds
 · rw [e]; exact D2_6_7_1.holds
 · rw [e]; exact D2_6_7_2.holds
 · rw [e]; exact D2_6_7_3.holds
 · rw [e]; exact D2_6_7_4.holds
 · rw [e]; exact D2_6_7_5.holds
 · rw [e]; exact D2_6_7_6.holds
 · rw [e]; exact D2_6_7_7.holds
 · rw [e]; exact D2_6_7_8.holds
#print axioms holds
end D2_6_7
