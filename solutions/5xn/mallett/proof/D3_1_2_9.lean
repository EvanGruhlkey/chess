import Fast
import Join
import D3_1_2_9_0
import D3_1_2_9_1
import D3_1_2_9_2
import D3_1_2_9_3
import D3_1_2_9_4
import D3_1_2_9_5
import D3_1_2_9_6
import D3_1_2_9_7
import D3_1_2_9_8
import D3_1_2_9_9
namespace D3_1_2_9
def b := (child (child (child (rootB 3) 410 1) 437 2) 534 9)
def r := answer b 566
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_1_2_9_0.b,D3_1_2_9_1.b,D3_1_2_9_2.b,D3_1_2_9_3.b,D3_1_2_9_4.b,D3_1_2_9_5.b,D3_1_2_9_6.b,D3_1_2_9_7.b,D3_1_2_9_8.b,D3_1_2_9_9.b] := by native_decide
theorem holds : SafeAt 12 b := by
 apply joinChildren (k := 11) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D3_1_2_9_0.holds
 · rw [e]; exact D3_1_2_9_1.holds
 · rw [e]; exact D3_1_2_9_2.holds
 · rw [e]; exact D3_1_2_9_3.holds
 · rw [e]; exact D3_1_2_9_4.holds
 · rw [e]; exact D3_1_2_9_5.holds
 · rw [e]; exact D3_1_2_9_6.holds
 · rw [e]; exact D3_1_2_9_7.holds
 · rw [e]; exact D3_1_2_9_8.holds
 · rw [e]; exact D3_1_2_9_9.holds
#print axioms holds
end D3_1_2_9
