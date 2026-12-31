import Fast
import Join
import D3_0_0
import D3_0_1
namespace D3_0
def b := (child (rootB 3) 410 0)
def r := answer b 256
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D3_0_0.b,D3_0_1.b] := by native_decide
theorem holds : SafeAt 14 b := by
 apply joinChildren (k := 13) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e
 · rw [e]; exact D3_0_0.holds
 · rw [e]; exact D3_0_1.holds
#print axioms holds
end D3_0
