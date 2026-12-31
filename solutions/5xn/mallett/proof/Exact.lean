import Theorem
import Remaining15

theorem mallett_exact : Shortest 16 ∧ Forced 16 start ∧
    (∀ k < 16, ¬ Forced k start) := by
  have lower : ∀ k < 16, ¬ Forced k start := by
    intro k hk
    exact noShorter k (by omega)
  obtain ⟨p,h⟩ := mate_within_16
  refine ⟨⟨mate_within_16,?_⟩,fromWins h,lower⟩
  rintro k hk ⟨q,hq⟩
  exact lower k hk (fromWins hq)

theorem mallett_minimum (n : Nat) : Shortest n ↔ n = 16 := by
  constructor
  · intro h
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun lt => h.2 16 lt mallett_exact.1.1)
    · exact Nat.le_of_not_gt (fun lt => mallett_exact.1.2 n lt h.1)
  · rintro rfl
    exact mallett_exact.1
#print axioms mallett_exact
#print axioms mallett_minimum
