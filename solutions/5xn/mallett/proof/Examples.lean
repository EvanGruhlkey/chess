import Theorem
import Base

-- A list of (White move, Black reply) pairs ends with a zero sentinel
-- in place of Black's reply at checkmate.
def follows (p : B → Nat) : List (Nat × Nat) → B → Bool
  | [], _ => false
  | (m,a) :: ms, b =>
    p b == m && (moves b true).any fun t =>
      code t.1 == m &&
       if ms.isEmpty then a == 0 && check t.2 false && (moves t.2 false).isEmpty
       else (moves t.2 false).any fun u => code u.1 == a && follows p ms u.2

def line385 : List (Nat × Nat) := [(213, 385), (161, 489), (342, 542), (113, 571), (292, 542), (187, 446), (349, 411), (136, 515), (88, 392), (342, 592), (35, 547), (292, 462), (613, 568), (3572, 469), (566, 498), (417, 0)]
def line411 : List (Nat × Nat) := [(213, 411), (136, 385), (160, 510), (35, 437), (344, 463), (291, 568), (271, 596), (88, 538), (188, 464), (107, 359), (3546, 618), (3624, 474), (549, 238), (179, 342), (15, 436), (621, 0)]
def line437 : List (Nat × Nat) := [(213, 437), (161, 489), (135, 410), (291, 566), (35, 422), (51, 542), (342, 592), (113, 573), (267, 385), (445, 594), (10, 498), (27, 594), (347, 498), (262, 463), (88, 618), (344, 0)]
def line438 : List (Nat × Nat) := [(213, 438), (188, 411), (83, 280), (35, 586), (220, 291), (516, 566), (107, 411), (271, 385), (543, 618), (193, 290), (161, 391), (344, 412), (3624, 316), (457, 411), (621, 287), (538, 0)]
def line488 : List (Nat × Nat) := [(213, 488), (113, 438), (188, 411), (135, 538), (238, 594), (344, 567), (33, 438), (211, 339), (83, 369), (209, 498), (295, 463), (238, 618), (51, 599), (517, 623), (433, 597), (342, 0)]
def line489 : List (Nat × Nat) := [(213, 489), (161, 385), (342, 542), (113, 571), (292, 542), (187, 446), (349, 411), (136, 515), (88, 392), (342, 592), (35, 547), (292, 462), (613, 568), (3572, 469), (566, 498), (417, 0)]
def examples := [line385,line411,line437,line438,line488,line489]
theorem examplesVerified : examples.all (fun xs => xs.length == 16 && follows white xs start) = true := by native_decide
theorem blackReplies : (moves (rootB 6) false).map (fun t => code t.1) =
    [385,411,437,438,488,489] := by native_decide
#print axioms examplesVerified
#print axioms blackReplies
