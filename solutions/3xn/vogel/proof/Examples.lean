import Play
open Vogel
namespace Vogel
def answers := [("e1d1","d7d5"), ("e1f1","f7f5"), ("d2d3","d7d5"), ("d2d4","d7d5"),
                ("e2e3","f7f5"), ("e2e4","e7e5"), ("f2f3","d7d5"), ("f2f4","d7d5")]

theorem responses_checked :
  ((moves start).map (coord start) = answers.map Prod.fst) ∧
  ((moves start).zip answers).all (fun (s, _, reply) =>
    (options blackTable s).any (fun t => coord s t == reply)) = true := by native_decide

def afterD5 : Board := ⟨⟨1,[4,5,9]⟩,⟨22,[12,19,20]⟩,15,false⟩
theorem d5_legal : afterD5 ∈ moves afterD4 := by native_decide

theorem d4_d5_draw : Draw afterD5 := by
  have h : inside blackTable afterD5 = true ∧ inside whiteTable afterD5 = true := by native_decide
  exact ⟨sound (d := true) (a := blackTable)
          (Bool.and_eq_true_iff.mpr ⟨h.1,(Bool.and_eq_true_iff.mp black_verified).2⟩),
         sound (d := false) (a := whiteTable)
          (Bool.and_eq_true_iff.mpr ⟨h.2,(Bool.and_eq_true_iff.mp white_verified).2⟩)⟩

def follow : Board → List String → Option Board
  | s, [] => some s
  | s, m::ms => do
    let t ← (moves s).find? (fun t => coord s t == m)
    if inside whiteTable t && inside blackTable t then follow t ms else none

def line := "d2d4 d7d5 e2e3 e8d7 e1e2 d7d6 e2d3 e7e5 e3e4 d5e4 d3e4 e5d4 e4d4 d6e6 d4d3 e6e5 d3e3 e5d5".splitOn " "
def loopMoves := ["e3f4","d5e6","f4e3","e6d5"]

theorem cycle_checked :
    (match follow start line with
    | none => false
    | some s => decide (follow s loopMoves = some s)) = true := by native_decide
end Vogel
