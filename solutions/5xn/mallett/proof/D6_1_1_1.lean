import ReplaySound
namespace D6_1_1_1
def b := (child (child (child (rootB 6) 437 1) 306 1) 410 1)
def data := include_str "moves/D6_1_1_1.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D6_1_1_1
