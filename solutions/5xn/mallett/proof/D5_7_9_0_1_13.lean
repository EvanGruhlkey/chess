import ReplaySound
namespace D5_7_9_0_1_13
def b := (child (child (child (child (child (rootB 5) 462 7) 438 9) 333 0) 583 1) 542 13)
def data := include_str "moves/D5_7_9_0_1_13.dat"
theorem holds : SafeAt 10 b :=
 Replay.sound (st := Replay.rebuild data b 10) (by decide) (by native_decide)
#print axioms holds
end D5_7_9_0_1_13
