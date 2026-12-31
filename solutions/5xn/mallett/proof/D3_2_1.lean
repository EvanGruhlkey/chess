import Fast
import Join
import D3_2_1_0
import D3_2_1_1
import D3_2_1_2
namespace D3_2_1
def b := (child (child (rootB 3) 410 2) 437 1)
def r := answer b 306
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_2_1_0.b,D3_2_1_1.b,D3_2_1_2.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e
 · rw [e]; exact D3_2_1_0.holds
 · rw [e]; exact D3_2_1_1.holds
 · rw [e]; exact D3_2_1_2.holds
#print axioms holds
end D3_2_1
