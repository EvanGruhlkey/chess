import Fast
import Join
import D3_2_0
import D3_2_1
import D3_2_2
import D3_2_3
import D3_2_4
import D3_2_5
import D3_2_6
import D3_2_7
import D3_2_8
import D3_2_9
import D3_2_10
import D3_2_11
namespace D3_2
def b := (child (rootB 3) 410 2)
def r := answer b 437
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_2_0.b,D3_2_1.b,D3_2_2.b,D3_2_3.b,D3_2_4.b,D3_2_5.b,D3_2_6.b,D3_2_7.b,D3_2_8.b,D3_2_9.b,D3_2_10.b,D3_2_11.b] := by native_decide
theorem holds : SafeAt 14 b := by
 apply joinChildren (k := 13) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D3_2_0.holds
 · rw [e]; exact D3_2_1.holds
 · rw [e]; exact D3_2_2.holds
 · rw [e]; exact D3_2_3.holds
 · rw [e]; exact D3_2_4.holds
 · rw [e]; exact D3_2_5.holds
 · rw [e]; exact D3_2_6.holds
 · rw [e]; exact D3_2_7.holds
 · rw [e]; exact D3_2_8.holds
 · rw [e]; exact D3_2_9.holds
 · rw [e]; exact D3_2_10.holds
 · rw [e]; exact D3_2_11.holds
#print axioms holds
end D3_2
