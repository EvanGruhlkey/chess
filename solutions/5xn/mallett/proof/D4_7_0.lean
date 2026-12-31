import Join
import D4_7_0_0
import D4_7_0_1
import D4_7_0_2
import D4_7_0_3
namespace D4_7_0
def b := (child (child (rootB 4) 386 7) 281 0)
def r := answer b 412
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D4_7_0_0.b,D4_7_0_1.b,D4_7_0_2.b,D4_7_0_3.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e
 · rw [e]; exact D4_7_0_0.holds
 · rw [e]; exact D4_7_0_1.holds
 · rw [e]; exact D4_7_0_2.holds
 · rw [e]; exact D4_7_0_3.holds
#print axioms holds
end D4_7_0
