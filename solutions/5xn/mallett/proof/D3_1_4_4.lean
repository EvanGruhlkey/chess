import Fast
import Join
import D3_1_4_4_0
import D3_1_4_4_1
import D3_1_4_4_2
import D3_1_4_4_3
import D3_1_4_4_4
import D3_1_4_4_5
import D3_1_4_4_6
import D3_1_4_4_7
import D3_1_4_4_8
import D3_1_4_4_9
import D3_1_4_4_10
import D3_1_4_4_11
namespace D3_1_4_4
def b := (child (child (child (rootB 3) 410 1) 437 4) 462 4)
def r := answer b 568
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_1_4_4_0.b,D3_1_4_4_1.b,D3_1_4_4_2.b,D3_1_4_4_3.b,D3_1_4_4_4.b,D3_1_4_4_5.b,D3_1_4_4_6.b,D3_1_4_4_7.b,D3_1_4_4_8.b,D3_1_4_4_9.b,D3_1_4_4_10.b,D3_1_4_4_11.b] := by native_decide
theorem holds : SafeAt 12 b := by
 apply joinChildren (k := 11) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D3_1_4_4_0.holds
 · rw [e]; exact D3_1_4_4_1.holds
 · rw [e]; exact D3_1_4_4_2.holds
 · rw [e]; exact D3_1_4_4_3.holds
 · rw [e]; exact D3_1_4_4_4.holds
 · rw [e]; exact D3_1_4_4_5.holds
 · rw [e]; exact D3_1_4_4_6.holds
 · rw [e]; exact D3_1_4_4_7.holds
 · rw [e]; exact D3_1_4_4_8.holds
 · rw [e]; exact D3_1_4_4_9.holds
 · rw [e]; exact D3_1_4_4_10.holds
 · rw [e]; exact D3_1_4_4_11.holds
#print axioms holds
end D3_1_4_4
