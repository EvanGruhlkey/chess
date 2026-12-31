import Fast
import Join
import D3_1_2_0
import D3_1_2_1
import D3_1_2_2
import D3_1_2_3
import D3_1_2_4
import D3_1_2_5
import D3_1_2_6
import D3_1_2_7
import D3_1_2_8
import D3_1_2_9
namespace D3_1_2
def b := (child (child (rootB 3) 410 1) 437 2)
def r := answer b 534
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_1_2_0.b,D3_1_2_1.b,D3_1_2_2.b,D3_1_2_3.b,D3_1_2_4.b,D3_1_2_5.b,D3_1_2_6.b,D3_1_2_7.b,D3_1_2_8.b,D3_1_2_9.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D3_1_2_0.holds
 · rw [e]; exact D3_1_2_1.holds
 · rw [e]; exact D3_1_2_2.holds
 · rw [e]; exact D3_1_2_3.holds
 · rw [e]; exact D3_1_2_4.holds
 · rw [e]; exact D3_1_2_5.holds
 · rw [e]; exact D3_1_2_6.holds
 · rw [e]; exact D3_1_2_7.holds
 · rw [e]; exact D3_1_2_8.holds
 · rw [e]; exact D3_1_2_9.holds
#print axioms holds
end D3_1_2
