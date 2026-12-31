import Join
import D1_0
import D1_1
import D1_2
import D1_3
import D1_4
import D1_5
import D1_6
import D1_7
import D1_8
namespace D1
def b := (rootB 1)
def r := answer b 462
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D1_0.b,D1_1.b,D1_2.b,D1_3.b,D1_4.b,D1_5.b,D1_6.b,D1_7.b,D1_8.b] := by native_decide
theorem holds : SafeAt 15 b := by
 apply joinChildren (k := 14) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e
 · rw [e]; exact D1_0.holds
 · rw [e]; exact D1_1.holds
 · rw [e]; exact D1_2.holds
 · rw [e]; exact D1_3.holds
 · rw [e]; exact D1_4.holds
 · rw [e]; exact D1_5.holds
 · rw [e]; exact D1_6.holds
 · rw [e]; exact D1_7.holds
 · rw [e]; exact D1_8.holds
#print axioms holds
end D1
