import Fast
import Join
import D3_5_5_3_0
import D3_5_5_3_1
import D3_5_5_3_2
import D3_5_5_3_3
import D3_5_5_3_4
import D3_5_5_3_5
import D3_5_5_3_6
import D3_5_5_3_7
import D3_5_5_3_8
import D3_5_5_3_9
import D3_5_5_3_10
import D3_5_5_3_11
import D3_5_5_3_12
import D3_5_5_3_13
namespace D3_5_5_3
def b := (child (child (child (rootB 3) 410 5) 437 5) 308 3)
def r := answer b 592
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_5_5_3_0.b,D3_5_5_3_1.b,D3_5_5_3_2.b,D3_5_5_3_3.b,D3_5_5_3_4.b,D3_5_5_3_5.b,D3_5_5_3_6.b,D3_5_5_3_7.b,D3_5_5_3_8.b,D3_5_5_3_9.b,D3_5_5_3_10.b,D3_5_5_3_11.b,D3_5_5_3_12.b,D3_5_5_3_13.b] := by native_decide
theorem holds : SafeAt 12 b := by
 apply joinChildren (k := 11) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D3_5_5_3_0.holds
 · rw [e]; exact D3_5_5_3_1.holds
 · rw [e]; exact D3_5_5_3_2.holds
 · rw [e]; exact D3_5_5_3_3.holds
 · rw [e]; exact D3_5_5_3_4.holds
 · rw [e]; exact D3_5_5_3_5.holds
 · rw [e]; exact D3_5_5_3_6.holds
 · rw [e]; exact D3_5_5_3_7.holds
 · rw [e]; exact D3_5_5_3_8.holds
 · rw [e]; exact D3_5_5_3_9.holds
 · rw [e]; exact D3_5_5_3_10.holds
 · rw [e]; exact D3_5_5_3_11.holds
 · rw [e]; exact D3_5_5_3_12.holds
 · rw [e]; exact D3_5_5_3_13.holds
#print axioms holds
end D3_5_5_3
