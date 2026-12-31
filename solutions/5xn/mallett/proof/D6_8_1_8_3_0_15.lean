import ReplaySound
namespace D6_8_1_8_3_0_15
def b := (child (child (child (child (child (child (rootB 6) 437 8) 306 1) 3275 11) 573 3) 1 0) 542 15)
def data := include_str "moves/D6_8_1_8_3_0_15.dat"
theorem holds : SafeAt 9 b :=
 Replay.sound (st := Replay.rebuild data b 9) (by decide) (by native_decide)
#print axioms holds
end D6_8_1_8_3_0_15
