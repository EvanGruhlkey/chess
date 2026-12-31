import Join
import D0_0_0
import D0_0_1
namespace D0_0
def b := (child (rootB 0) 410 0)
def r := answer b 256
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D0_0_0.b,D0_0_1.b] := by native_decide
theorem holds : SafeAt 14 b := by
 apply joinChildren (k := 13) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e
 · rw [e]; exact D0_0_0.holds
 · rw [e]; exact D0_0_1.holds
#print axioms holds
end D0_0
