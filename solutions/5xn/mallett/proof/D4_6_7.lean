import Join
import D4_6_7_0
import D4_6_7_1
import D4_6_7_2
namespace D4_6_7
def b := (child (child (rootB 4) 386 6) 505 7)
def r := answer b 132
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D4_6_7_0.b,D4_6_7_1.b,D4_6_7_2.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e
 · rw [e]; exact D4_6_7_0.holds
 · rw [e]; exact D4_6_7_1.holds
 · rw [e]; exact D4_6_7_2.holds
#print axioms holds
end D4_6_7
