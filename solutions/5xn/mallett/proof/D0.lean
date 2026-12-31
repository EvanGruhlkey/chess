import Fast
import Join
import D0_0
import D0_1
import D0_2
import D0_3
import D0_4
import D0_5
import D0_6
import D0_7
namespace D0
def b := (rootB 0)
def r := answer b 410
theorem legal : ∃ u ∈ moves b false, u.2 = r := by native_decide
theorem children : (moves r true).map Prod.snd = [D0_0.b,D0_1.b,D0_2.b,D0_3.b,D0_4.b,D0_5.b,D0_6.b,D0_7.b] := by native_decide
theorem holds : SafeAt 15 b := by
 apply joinChildren (k := 14) legal
 intro t ht
 have mem : t.2 ∈ (moves r true).map Prod.snd := List.mem_map.mpr ⟨t,ht,rfl⟩
 rw [children] at mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
 rcases mem with e|e|e|e|e|e|e|e
 · rw [e]; exact D0_0.holds
 · rw [e]; exact D0_1.holds
 · rw [e]; exact D0_2.holds
 · rw [e]; exact D0_3.holds
 · rw [e]; exact D0_4.holds
 · rw [e]; exact D0_5.holds
 · rw [e]; exact D0_6.holds
 · rw [e]; exact D0_7.holds
#print axioms holds
end D0
