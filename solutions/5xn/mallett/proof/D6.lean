import Fast
import Join
import D6_0
import D6_1
import D6_2
import D6_3
import D6_4
import D6_5
import D6_6
import D6_7
import D6_8
namespace D6
def b := (rootB 6)
def r := answer b 437
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D6_0.b,D6_1.b,D6_2.b,D6_3.b,D6_4.b,D6_5.b,D6_6.b,D6_7.b,D6_8.b] := by native_decide
theorem holds : SafeAt 15 b := by
 apply joinChildren (k := 14) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e
 · rw [e]; exact D6_0.holds
 · rw [e]; exact D6_1.holds
 · rw [e]; exact D6_2.holds
 · rw [e]; exact D6_3.holds
 · rw [e]; exact D6_4.holds
 · rw [e]; exact D6_5.holds
 · rw [e]; exact D6_6.holds
 · rw [e]; exact D6_7.holds
 · rw [e]; exact D6_8.holds
#print axioms holds
end D6
