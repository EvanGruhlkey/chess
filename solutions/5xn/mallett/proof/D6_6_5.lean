import Fast
import Join
import D6_6_5_0
import D6_6_5_1
import D6_6_5_2
import D6_6_5_3
import D6_6_5_4
import D6_6_5_5
import D6_6_5_6
import D6_6_5_7
namespace D6_6_5
def b := (child (child (rootB 6) 437 6) 412 5)
def r := answer b 464
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D6_6_5_0.b,D6_6_5_1.b,D6_6_5_2.b,D6_6_5_3.b,D6_6_5_4.b,D6_6_5_5.b,D6_6_5_6.b,D6_6_5_7.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e
 · rw [e]; exact D6_6_5_0.holds
 · rw [e]; exact D6_6_5_1.holds
 · rw [e]; exact D6_6_5_2.holds
 · rw [e]; exact D6_6_5_3.holds
 · rw [e]; exact D6_6_5_4.holds
 · rw [e]; exact D6_6_5_5.holds
 · rw [e]; exact D6_6_5_6.holds
 · rw [e]; exact D6_6_5_7.holds
#print axioms holds
end D6_6_5
