import ReplaySound
namespace D6_8_0_1_2
def b := (child (child (child (child (rootB 6) 437 8) 306 0) 385 1) 594 2)
def data := include_str "moves/D6_8_0_1_2.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D6_8_0_1_2
