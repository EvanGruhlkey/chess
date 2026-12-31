import Fast
import Join
import D5_11_0_3_2_0
import D5_11_0_3_2_1
import D5_11_0_3_2_2
import D5_11_0_3_2_3
import D5_11_0_3_2_4
import D5_11_0_3_2_5
import D5_11_0_3_2_6
import D5_11_0_3_2_7
import D5_11_0_3_2_8
namespace D5_11_0_3_2
def b := (child (child (child (child (rootB 5) 462 11) 578 0) 411 3) 489 2)
def r := answer b 612
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_11_0_3_2_0.b,D5_11_0_3_2_1.b,D5_11_0_3_2_2.b,D5_11_0_3_2_3.b,D5_11_0_3_2_4.b,D5_11_0_3_2_5.b,D5_11_0_3_2_6.b,D5_11_0_3_2_7.b,D5_11_0_3_2_8.b] := by native_decide
theorem holds : SafeAt 11 b := by
 apply joinChildren (k := 10) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e
 · rw [e]; exact D5_11_0_3_2_0.holds
 · rw [e]; exact D5_11_0_3_2_1.holds
 · rw [e]; exact D5_11_0_3_2_2.holds
 · rw [e]; exact D5_11_0_3_2_3.holds
 · rw [e]; exact D5_11_0_3_2_4.holds
 · rw [e]; exact D5_11_0_3_2_5.holds
 · rw [e]; exact D5_11_0_3_2_6.holds
 · rw [e]; exact D5_11_0_3_2_7.holds
 · rw [e]; exact D5_11_0_3_2_8.holds
#print axioms holds
end D5_11_0_3_2
