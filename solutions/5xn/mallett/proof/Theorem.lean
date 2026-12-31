import Ranking
import Final

theorem depth_eq : depth = 16 := by native_decide
theorem mallett_forced_mate : StrictWins (potential (height rows idx)) white 16 0 start := by
 rw [← depth_eq]
 exact strict (rankedSound allRows depth 0 start rootPresent initialClock)
#print axioms mallett_forced_mate

-- Least-mate claims are about all strategies, not one chosen policy.
def CanMateWithin (n : Nat) : Prop :=
  ∃ p : B → Nat, Wins p code n 0 start

def Shortest (n : Nat) : Prop :=
  CanMateWithin n ∧ ∀ k : Nat, k < n → ¬ CanMateWithin k

theorem mate_within_16 : CanMateWithin 16 := by
  rw [← depth_eq]
  exact ⟨white, mallett⟩

theorem not_shortest_17 : ¬ Shortest 17 := by
  intro h
  exact h.2 16 (by decide) mate_within_16

#print axioms not_shortest_17
