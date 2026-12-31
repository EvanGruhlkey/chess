import Fast
import Join
import D6_2_4_0
import D6_2_4_1
import D6_2_4_2
import D6_2_4_3
import D6_2_4_4
import D6_2_4_5
import D6_2_4_6
import D6_2_4_7
namespace D6_2_4
def b := (child (child (rootB 6) 437 2) 412 4)
def r := answer b 386
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D6_2_4_0.b,D6_2_4_1.b,D6_2_4_2.b,D6_2_4_3.b,D6_2_4_4.b,D6_2_4_5.b,D6_2_4_6.b,D6_2_4_7.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e
 · rw [e]; exact D6_2_4_0.holds
 · rw [e]; exact D6_2_4_1.holds
 · rw [e]; exact D6_2_4_2.holds
 · rw [e]; exact D6_2_4_3.holds
 · rw [e]; exact D6_2_4_4.holds
 · rw [e]; exact D6_2_4_5.holds
 · rw [e]; exact D6_2_4_6.holds
 · rw [e]; exact D6_2_4_7.holds
#print axioms holds
end D6_2_4
