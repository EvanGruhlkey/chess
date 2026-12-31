import Join
import D4_5_0
import D4_5_1
import D4_5_2
import D4_5_3
import D4_5_4
import D4_5_5
namespace D4_5
def b := (child (rootB 4) 386 5)
def r := answer b 500
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D4_5_0.b,D4_5_1.b,D4_5_2.b,D4_5_3.b,D4_5_4.b,D4_5_5.b] := by native_decide
theorem holds : SafeAt 14 b := by
 apply joinChildren (k := 13) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e
 · rw [e]; exact D4_5_0.holds
 · rw [e]; exact D4_5_1.holds
 · rw [e]; exact D4_5_2.holds
 · rw [e]; exact D4_5_3.holds
 · rw [e]; exact D4_5_4.holds
 · rw [e]; exact D4_5_5.holds
#print axioms holds
end D4_5
