import ReplaySound
namespace D6_8_1_11
def b := (child (child (child (rootB 6) 437 8) 306 1) 3275 8)
def data := include_str "moves/D6_8_1_11.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D6_8_1_11
