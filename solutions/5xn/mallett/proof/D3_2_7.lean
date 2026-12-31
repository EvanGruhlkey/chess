import Fast
import Join
import D3_2_7_0
import D3_2_7_1
import D3_2_7_2
import D3_2_7_3
import D3_2_7_4
import D3_2_7_5
import D3_2_7_6
import D3_2_7_7
import D3_2_7_8
import D3_2_7_9
import D3_2_7_10
namespace D3_2_7
def b := (child (child (rootB 3) 410 2) 437 7)
def r := answer b 566
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_2_7_0.b,D3_2_7_1.b,D3_2_7_2.b,D3_2_7_3.b,D3_2_7_4.b,D3_2_7_5.b,D3_2_7_6.b,D3_2_7_7.b,D3_2_7_8.b,D3_2_7_9.b,D3_2_7_10.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D3_2_7_0.holds
 · rw [e]; exact D3_2_7_1.holds
 · rw [e]; exact D3_2_7_2.holds
 · rw [e]; exact D3_2_7_3.holds
 · rw [e]; exact D3_2_7_4.holds
 · rw [e]; exact D3_2_7_5.holds
 · rw [e]; exact D3_2_7_6.holds
 · rw [e]; exact D3_2_7_7.holds
 · rw [e]; exact D3_2_7_8.holds
 · rw [e]; exact D3_2_7_9.holds
 · rw [e]; exact D3_2_7_10.holds
#print axioms holds
end D3_2_7
