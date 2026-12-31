import Fast
import Join
import D6_8_0
import D6_8_1
namespace D6_8
def b := (child (rootB 6) 437 8)
def r := answer b 306
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D6_8_0.b,D6_8_1.b] := by native_decide
theorem holds : SafeAt 14 b := by
 apply joinChildren (k := 13) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e
 · rw [e]; exact D6_8_0.holds
 · rw [e]; exact D6_8_1.holds
#print axioms holds
end D6_8
