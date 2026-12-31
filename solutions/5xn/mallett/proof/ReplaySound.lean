import Join
import Replay
namespace Replay
theorem sound {st : State} {b : B} {k : Nat} (hk : 1 < k)
    (h : verify st b k = true) : SafeAt k b := by
 simp only [verify,Bool.and_eq_true] at h
 obtain ⟨rows,root⟩ := h
 exact useTable hk (Fast.finalSound rows) b root
#print axioms sound
end Replay
