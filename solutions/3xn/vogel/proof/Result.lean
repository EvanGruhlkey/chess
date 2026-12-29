import White
import Black
namespace Vogel

theorem white_safe : ¬ Force true start := by
  intro h
  cases h with
  | mate _ hm _ => exact (List.ne_nil_of_mem d4_legal) hm
  | choose ht _ _ => cases ht
  | all _ _ replies => exact d4_safe (replies afterD4 d4_legal)

theorem vogel_draw : Draw start := ⟨black_safe, white_safe⟩

theorem opening_count : (moves start).length = 8 := by decide +kernel

-- The defender can actually select a safe continuation at every
-- nonterminal defender node in the verified region.
def options (a : Table) (s : Board) : List Board :=
  (moves s).filter (inside a)

theorem playable {d : Bool} {a : Table} {s : Board}
    (cert : verify d a start = true) (mem : inside a s = true)
    (turn : s.turn = d) (live : moves s ≠ []) :
    options a s ≠ [] ∧ ∀ t ∈ options a s, t ∈ moves s ∧ ¬ Force (!d) t := by
  have all := (Bool.and_eq_true_iff.mp cert).2
  have hs := transfer (p := safeAt d a) all mem
  constructor
  · cases hm : moves s with
    | nil => exact (live hm).elim
    | cons c cs =>
      simp only [safeAt, if_pos turn,hm,List.any_eq_true] at hs
      obtain ⟨t, h₁, h₂⟩ := hs
      apply List.ne_nil_of_mem (a := t)
      exact List.mem_filter.mpr ⟨by rwa [hm], h₂⟩
  · intro t ht
    obtain ⟨legal, hit⟩ := List.mem_filter.mp ht
    exact ⟨legal, sound (a := a) (Bool.and_eq_true_iff.mpr ⟨hit,all⟩)⟩

#print axioms vogel_draw
end Vogel
