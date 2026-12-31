import ReplaySound
namespace D6_1_1_2_7
def b := (child (child (child (child (rootB 6) 437 1) 306 1) 410 2) 542 7)
def data := include_str "moves/D6_1_1_2_7.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D6_1_1_2_7
