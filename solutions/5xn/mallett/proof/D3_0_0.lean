import Fast
import Join
import D3_0_0_0
import D3_0_0_1
import D3_0_0_2
import D3_0_0_3
import D3_0_0_4
namespace D3_0_0
def b := (child (child (rootB 3) 410 0) 256 0)
def r := answer b 437
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_0_0_0.b,D3_0_0_1.b,D3_0_0_2.b,D3_0_0_3.b,D3_0_0_4.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e
 · rw [e]; exact D3_0_0_0.holds
 · rw [e]; exact D3_0_0_1.holds
 · rw [e]; exact D3_0_0_2.holds
 · rw [e]; exact D3_0_0_3.holds
 · rw [e]; exact D3_0_0_4.holds
#print axioms holds
end D3_0_0
