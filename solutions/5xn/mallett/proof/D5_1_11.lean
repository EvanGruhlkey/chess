import Fast
import Join
import D5_1_11_0
namespace D5_1_11
def b := (child (child (rootB 5) 462 1) 412 11)
def r := answer b 578
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_1_11_0.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rw [mem]; exact D5_1_11_0.holds
#print axioms holds
end D5_1_11
