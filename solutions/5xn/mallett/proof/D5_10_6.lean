import Fast
import Join
import D5_10_6_0
import D5_10_6_1
import D5_10_6_2
import D5_10_6_3
import D5_10_6_4
import D5_10_6_5
import D5_10_6_6
import D5_10_6_7
namespace D5_10_6
def b := (child (child (rootB 5) 462 10) 411 6)
def r := answer b 489
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D5_10_6_0.b,D5_10_6_1.b,D5_10_6_2.b,D5_10_6_3.b,D5_10_6_4.b,D5_10_6_5.b,D5_10_6_6.b,D5_10_6_7.b] := by native_decide
theorem holds : SafeAt 13 b := by
 apply joinChildren (k := 12) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e
 · rw [e]; exact D5_10_6_0.holds
 · rw [e]; exact D5_10_6_1.holds
 · rw [e]; exact D5_10_6_2.holds
 · rw [e]; exact D5_10_6_3.holds
 · rw [e]; exact D5_10_6_4.holds
 · rw [e]; exact D5_10_6_5.holds
 · rw [e]; exact D5_10_6_6.holds
 · rw [e]; exact D5_10_6_7.holds
#print axioms holds
end D5_10_6
