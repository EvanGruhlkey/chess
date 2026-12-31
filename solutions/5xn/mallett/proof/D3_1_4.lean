import Fast
import Join
import D3_1_4_0
import D3_1_4_1
import D3_1_4_2
import D3_1_4_3
import D3_1_4_4
import D3_1_4_5
import D3_1_4_6
import D3_1_4_7
import D3_1_4_8
import D3_1_4_9
import D3_1_4_10
import D3_1_4_11
import D3_1_4_12
import D3_1_4_13
import D3_1_4_14
namespace D3_1_4
def b := (child (child (rootB 3) 410 1) 437 4)
def r := answer b 462
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_1_4_0.b,D3_1_4_1.b,D3_1_4_2.b,D3_1_4_3.b,D3_1_4_4.b,D3_1_4_5.b,D3_1_4_6.b,D3_1_4_7.b,D3_1_4_8.b,D3_1_4_9.b,D3_1_4_10.b,D3_1_4_11.b,D3_1_4_12.b,D3_1_4_13.b,D3_1_4_14.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D3_1_4_0.holds
 · rw [e]; exact D3_1_4_1.holds
 · rw [e]; exact D3_1_4_2.holds
 · rw [e]; exact D3_1_4_3.holds
 · rw [e]; exact D3_1_4_4.holds
 · rw [e]; exact D3_1_4_5.holds
 · rw [e]; exact D3_1_4_6.holds
 · rw [e]; exact D3_1_4_7.holds
 · rw [e]; exact D3_1_4_8.holds
 · rw [e]; exact D3_1_4_9.holds
 · rw [e]; exact D3_1_4_10.holds
 · rw [e]; exact D3_1_4_11.holds
 · rw [e]; exact D3_1_4_12.holds
 · rw [e]; exact D3_1_4_13.holds
 · rw [e]; exact D3_1_4_14.holds
#print axioms holds
end D3_1_4
