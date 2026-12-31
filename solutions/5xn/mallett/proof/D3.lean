import Fast
import Join
import D3_0
import D3_1
import D3_2
import D3_3
import D3_4
import D3_5
import D3_6
import D3_7
import D3_8
import D3_9
namespace D3
def b := (rootB 3)
def r := answer b 410
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_0.b,D3_1.b,D3_2.b,D3_3.b,D3_4.b,D3_5.b,D3_6.b,D3_7.b,D3_8.b,D3_9.b] := by native_decide
theorem holds : SafeAt 15 b := by
 apply joinChildren (k := 14) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D3_0.holds
 · rw [e]; exact D3_1.holds
 · rw [e]; exact D3_2.holds
 · rw [e]; exact D3_3.holds
 · rw [e]; exact D3_4.holds
 · rw [e]; exact D3_5.holds
 · rw [e]; exact D3_6.holds
 · rw [e]; exact D3_7.holds
 · rw [e]; exact D3_8.holds
 · rw [e]; exact D3_9.holds
#print axioms holds
end D3
