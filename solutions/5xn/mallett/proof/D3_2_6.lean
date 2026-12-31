import Fast
import Join
import D3_2_6_0
import D3_2_6_1
import D3_2_6_2
import D3_2_6_3
import D3_2_6_4
import D3_2_6_5
import D3_2_6_6
import D3_2_6_7
import D3_2_6_8
import D3_2_6_9
import D3_2_6_10
import D3_2_6_11
import D3_2_6_12
import D3_2_6_13
namespace D3_2_6
def b := (child (child (rootB 3) 410 2) 437 6)
def r := answer b 462
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_2_6_0.b,D3_2_6_1.b,D3_2_6_2.b,D3_2_6_3.b,D3_2_6_4.b,D3_2_6_5.b,D3_2_6_6.b,D3_2_6_7.b,D3_2_6_8.b,D3_2_6_9.b,D3_2_6_10.b,D3_2_6_11.b,D3_2_6_12.b,D3_2_6_13.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D3_2_6_0.holds
 · rw [e]; exact D3_2_6_1.holds
 · rw [e]; exact D3_2_6_2.holds
 · rw [e]; exact D3_2_6_3.holds
 · rw [e]; exact D3_2_6_4.holds
 · rw [e]; exact D3_2_6_5.holds
 · rw [e]; exact D3_2_6_6.holds
 · rw [e]; exact D3_2_6_7.holds
 · rw [e]; exact D3_2_6_8.holds
 · rw [e]; exact D3_2_6_9.holds
 · rw [e]; exact D3_2_6_10.holds
 · rw [e]; exact D3_2_6_11.holds
 · rw [e]; exact D3_2_6_12.holds
 · rw [e]; exact D3_2_6_13.holds
#print axioms holds
end D3_2_6
