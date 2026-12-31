import Fast
import Join
import D6_0_1_0
namespace D6_0_1
def b := (child (child (rootB 6) 437 0) 308 1)
def r := answer b 489
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D6_0_1_0.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rw [mem]; exact D6_0_1_0.holds
#print axioms holds
end D6_0_1
