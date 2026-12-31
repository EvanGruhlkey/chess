import Join
import D4_4_0
namespace D4_4
def b := (child (rootB 4) 386 4)
def r := answer b 281
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D4_4_0.b] := by native_decide
theorem holds : SafeAt 14 b := by
 apply joinChildren (k := 13) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rw [mem]; exact D4_4_0.holds
#print axioms holds
end D4_4
