import Join
import D7_0
import D7_1
import D7_2
import D7_3
import D7_4
import D7_5
import D7_6
import D7_7
import D7_8
namespace D7
def b := (rootB 7)
def r := answer b 464
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D7_0.b,D7_1.b,D7_2.b,D7_3.b,D7_4.b,D7_5.b,D7_6.b,D7_7.b,D7_8.b] := by native_decide
theorem holds : SafeAt 15 b := by
 apply joinChildren (k := 14) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e
 · rw [e]; exact D7_0.holds
 · rw [e]; exact D7_1.holds
 · rw [e]; exact D7_2.holds
 · rw [e]; exact D7_3.holds
 · rw [e]; exact D7_4.holds
 · rw [e]; exact D7_5.holds
 · rw [e]; exact D7_6.holds
 · rw [e]; exact D7_7.holds
 · rw [e]; exact D7_8.holds
#print axioms holds
end D7
