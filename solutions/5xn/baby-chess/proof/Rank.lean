import Game
namespace FB
inductive ForcesMate (a : Bool) : State → Prop where
  | mate {s} : s.black ≠ a → checked s s.black = true → moves s = [] → ForcesMate a s
  | choose {s m} : s.black = a → m ∈ moves s → ForcesMate a (play s m) → ForcesMate a s
  | allReplies {s} : s.black ≠ a → moves s ≠ [] →
      (∀ m ∈ moves s, ForcesMate a (play s m)) → ForcesMate a s

theorem win_mono {a s n} (w : Win a n s) : ∀ k ≥ n, Win a k s := by
  induction w with
  | mate hx hy hz => intro k _; exact Win.mate hx hy hz
  | choose hx hy w ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => exact Win.choose hx hy (ih k (by omega))
  | allReplies hx hy w ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k => exact Win.allReplies hx hy (fun m hm => ih m hm k (by omega))

theorem finite_bound {α : Type} (P : α → Nat → Prop)
    (mono : ∀ x n k, P x n → n ≤ k → P x k)
    (xs : List α) (h : ∀ x ∈ xs, ∃ n, P x n) : ∃ n, ∀ x ∈ xs, P x n := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, hn⟩ := h x (by simp)
    obtain ⟨k, hk⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨max n k, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact mono _ _ _ hn (Nat.le_max_left ..)
    · exact mono _ _ _ (hk y hy) (Nat.le_max_right ..)

theorem forces_iff_rank {a s} : ForcesMate a s ↔ ∃ n, Win a n s := by
  constructor
  · intro w
    induction w with
    | mate hx hy hz => exact ⟨0, Win.mate hx hy hz⟩
    | choose hx hy w ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n+1, Win.choose hx hy hn⟩
    | @allReplies s hx hy w ih =>
      obtain ⟨n, hn⟩ := finite_bound (fun m n => Win a n (play s m)) (fun m n k hw hk => win_mono hw k hk) (moves s) ih
      exact ⟨n+1, Win.allReplies hx hy hn⟩
  · rintro ⟨n,w⟩
    induction w with
    | mate hx hy hz => exact ForcesMate.mate hx hy hz
    | choose hx hy w ih => exact ForcesMate.choose hx hy ih
    | allReplies hx hy w ih => exact ForcesMate.allReplies hx hy ih

theorem draw_iff_no_forced_mate {s} : Draw s ↔ ¬ ForcesMate false s ∧ ¬ ForcesMate true s := by
  constructor
  · intro h
    constructor <;> intro w <;> obtain ⟨n,hw⟩ := forces_iff_rank.mp w <;> exact h _ n hw
  · intro ⟨h0,h1⟩ a n w
    have hw := forces_iff_rank.mpr ⟨n,w⟩
    cases a
    · exact h0 hw
    · exact h1 hw
#print axioms draw_iff_no_forced_mate
end FB
