import Fast
import Join
import D3_1_2_9_1_0
import D3_1_2_9_1_1
import D3_1_2_9_1_2
import D3_1_2_9_1_3
import D3_1_2_9_1_4
import D3_1_2_9_1_5
import D3_1_2_9_1_6
import D3_1_2_9_1_7
import D3_1_2_9_1_8
import D3_1_2_9_1_9
import D3_1_2_9_1_10
import D3_1_2_9_1_11
import D3_1_2_9_1_12
import D3_1_2_9_1_13
import D3_1_2_9_1_14
import D3_1_2_9_1_15
namespace D3_1_2_9_1
def b := (child (child (child (child (rootB 3) 410 1) 437 2) 534 9) 566 1)
def r := answer b 422
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_1_2_9_1_0.b,D3_1_2_9_1_1.b,D3_1_2_9_1_2.b,D3_1_2_9_1_3.b,D3_1_2_9_1_4.b,D3_1_2_9_1_5.b,D3_1_2_9_1_6.b,D3_1_2_9_1_7.b,D3_1_2_9_1_8.b,D3_1_2_9_1_9.b,D3_1_2_9_1_10.b,D3_1_2_9_1_11.b,D3_1_2_9_1_12.b,D3_1_2_9_1_13.b,D3_1_2_9_1_14.b,D3_1_2_9_1_15.b] := by native_decide
theorem holds : SafeAt 11 b := by
 apply joinChildren (k := 10) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D3_1_2_9_1_0.holds
 · rw [e]; exact D3_1_2_9_1_1.holds
 · rw [e]; exact D3_1_2_9_1_2.holds
 · rw [e]; exact D3_1_2_9_1_3.holds
 · rw [e]; exact D3_1_2_9_1_4.holds
 · rw [e]; exact D3_1_2_9_1_5.holds
 · rw [e]; exact D3_1_2_9_1_6.holds
 · rw [e]; exact D3_1_2_9_1_7.holds
 · rw [e]; exact D3_1_2_9_1_8.holds
 · rw [e]; exact D3_1_2_9_1_9.holds
 · rw [e]; exact D3_1_2_9_1_10.holds
 · rw [e]; exact D3_1_2_9_1_11.holds
 · rw [e]; exact D3_1_2_9_1_12.holds
 · rw [e]; exact D3_1_2_9_1_13.holds
 · rw [e]; exact D3_1_2_9_1_14.holds
 · rw [e]; exact D3_1_2_9_1_15.holds
#print axioms holds
end D3_1_2_9_1
