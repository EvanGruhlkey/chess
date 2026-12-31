import Fast
import Join
import D2_2_5_0
import D2_2_5_1
namespace D2_2_5
def b := (child (child (rootB 2) 438 2) 332 5)
def r := answer b 3301
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D2_2_5_0.b,D2_2_5_1.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e
 · rw [e]; exact D2_2_5_0.holds
 · rw [e]; exact D2_2_5_1.holds
#print axioms holds
end D2_2_5
