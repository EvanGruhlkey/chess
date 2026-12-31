import Join
import D4_0
import D4_1
import D4_2
import D4_3
import D4_4
import D4_5
import D4_6
import D4_7
import D4_8
import D4_9
namespace D4
def b := (rootB 4)
def r := answer b 386
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D4_0.b,D4_1.b,D4_2.b,D4_3.b,D4_4.b,D4_5.b,D4_6.b,D4_7.b,D4_8.b,D4_9.b] := by native_decide
theorem holds : SafeAt 15 b := by
 apply joinChildren (k := 14) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e|e|e
 · rw [e]; exact D4_0.holds
 · rw [e]; exact D4_1.holds
 · rw [e]; exact D4_2.holds
 · rw [e]; exact D4_3.holds
 · rw [e]; exact D4_4.holds
 · rw [e]; exact D4_5.holds
 · rw [e]; exact D4_6.holds
 · rw [e]; exact D4_7.holds
 · rw [e]; exact D4_8.holds
 · rw [e]; exact D4_9.holds
#print axioms holds
end D4
