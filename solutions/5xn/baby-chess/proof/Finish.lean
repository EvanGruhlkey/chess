import King
import Rank
import CertWhite
import CertSix
import CertParent
import CertBc
import CertQc
import CertCase7
import CertKnight
import CertA3
import CertNc
import CertCycle
import CertPush
import CertStrategy
import CertBishop
import CertPawn
import CertQueen
import CertCapture
namespace FB
set_option maxHeartbeats 0
theorem finish
    (whiteCert : safe true whiteHoles → safe true whiteRoots)
    (sixCert : safe false sixHoles → safe false sixRoots)
    (parentCert : safe false parentHoles → safe false parentRoots)
    (bcCert : safe false bcHoles → safe false bcRoots)
    (qcCert : safe false qcHoles → safe false qcRoots)
    (case7Cert : safe false case7Holes → safe false case7Roots)
    (knightCert : safe false knightHoles → safe false knightRoots)
    (a3Cert : safe false a3Holes → safe false a3Roots)
    (ncCert : safe false ncHoles → safe false ncRoots)
    (cycleCert : safe false cycleHoles → safe false cycleRoots)
    (pushCert : safe false pushHoles → safe false pushRoots)
    (strategyCert : safe false strategyHoles → safe false strategyRoots)
    (bishopCert : safe false bishopHoles → safe false bishopRoots)
    (pawnCert : safe false pawnHoles → safe false pawnRoots)
    (queenCert : safe false queenHoles → safe false queenRoots)
    (captureCert : safe false captureHoles → safe false captureRoots)
    : Draw start := by
  have whiteDone : safe true whiteRoots := by
    apply whiteCert
    simp [safe,whiteHoles]
  have sixDone : safe false sixRoots := by
    apply sixCert
    simp [safe,sixHoles]
  have bcDone : safe false bcRoots := by
    apply bcCert
    simp [safe,bcHoles]
  have qcDone : safe false qcRoots := by
    apply qcCert
    simp [safe,qcHoles]
  have case7Done : safe false case7Roots := by
    apply case7Cert
    simp [safe,case7Holes]
  have cycleDone : safe false cycleRoots := by
    apply cycleCert
    simp [safe,cycleHoles]
  have bishopDone : safe false bishopRoots := by
    apply bishopCert
    simp [safe,bishopHoles]
  have pawnDone : safe false pawnRoots := by
    apply pawnCert
    simp [safe,pawnHoles]
  have queenDone : safe false queenRoots := by
    apply queenCert
    simp [safe,queenHoles]
  have captureDone : safe false captureRoots := by
    apply captureCert
    simp [safe,captureHoles]
  have ncDone : safe false ncRoots := by
    apply ncCert
    intro s hs n
    simp only [ncHoles, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    subst s
    exact cycleDone (parse "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3") (by simp [cycleRoots]) n
  have strategyDone : safe false strategyRoots := by
    apply strategyCert
    intro s hs n
    simp only [strategyHoles, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact bishopDone (parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 a3b4 b5b4 b1c3") (by simp [bishopRoots]) n
    · exact pawnDone (parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 d2d3") (by simp [pawnRoots]) n
    · exact queenDone (parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 e1d1 c5d4 d2d3 c4d3 e2d3 b5d3 c2d3") (by simp [queenRoots]) n
    · exact captureDone (parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 e1d1 c5d4 d2d3 c4d3 c2d3") (by simp [captureRoots]) n
  have a3Done : safe false a3Roots := by
    apply a3Cert
    intro s hs n
    simp only [a3Holes, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    subst s
    exact ncDone (parse "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3") (by simp [ncRoots]) n
  have pushDone : safe false pushRoots := by
    apply pushCert
    intro s hs n
    simp only [pushHoles, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    subst s
    exact strategyDone (parse "e2e3 d4e3 a2a3 e3e2 d1e2") (by simp [strategyRoots]) n
  have knightDone : safe false knightRoots := by
    apply knightCert
    intro s hs n
    simp only [knightHoles, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    subst s
    exact a3Done (parse "e2e3 d4e3 d2e3 d5e3 c1e3") (by simp [a3Roots]) n
  have parentDone : safe false parentRoots := by
    apply parentCert
    intro s hs n
    simp only [parentHoles, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact knightDone (parse "e2e3 d4e3 d2e3") (by simp [knightRoots]) n
    · exact qcDone (parse "e2e3 d4e3 c2c3 e3d2 d1d2 e4e3 d2c2") (by simp [qcRoots]) n
    · exact bcDone (parse "e2e3 d4e3 d1e2 e3d2 e1d2 e4e3 d2d1 d5c3 b2c3") (by simp [bcRoots]) n
    · exact case7Done (parse "e2e3 d4e3 d1e2 e3d2 b1d2") (by simp [case7Roots]) n
    · exact pushDone (parse "e2e3 d4e3 a2a3") (by simp [pushRoots]) n
  intro a n w
  cases a
  · cases w with
    | mate h _ _ => exact h rfl
    | allReplies h _ _ => exact h rfl
    | @choose _ m _ _ h wm =>
      have all : ((moves start).map (play start)).all (fun t => (sixRoots ++ parentRoots).contains t) = true := by native_decide
      have ht : play start m ∈ sixRoots ++ parentRoots := by
        have := List.all_eq_true.mp all (play start m) (List.mem_map.mpr ⟨m,h,rfl⟩)
        simpa using this
      rcases List.mem_append.mp ht with hs|hp
      · exact sixDone _ hs _ wm
      · exact parentDone _ hp _ wm
  · exact whiteDone start (by simp [whiteRoots]) n w
#print axioms finish
end FB
namespace FB
theorem BabyChessDraw : Draw start := finish whiteSafe sixSafe parentSafe bcSafe qcSafe case7Safe knightSafe a3Safe ncSafe cycleSafe pushSafe strategySafe bishopSafe pawnSafe queenSafe captureSafe
#print axioms BabyChessDraw
end FB
namespace FB
theorem BabyChessNoForcedMate : ¬ ForcesMate false start ∧ ¬ ForcesMate true start :=
  draw_iff_no_forced_mate.mp BabyChessDraw
#print axioms BabyChessNoForcedMate
end FB
namespace FB
theorem BabyChessOrdinaryDraw : ¬ OrdinaryMate false start ∧ ¬ OrdinaryMate true start := by
  constructor
  · intro w
    exact BabyChessNoForcedMate.1 (ordinary_mate_sound start_valid w)
  · intro w
    exact BabyChessNoForcedMate.2 (ordinary_mate_sound start_valid w)
#print axioms BabyChessOrdinaryDraw
end FB
