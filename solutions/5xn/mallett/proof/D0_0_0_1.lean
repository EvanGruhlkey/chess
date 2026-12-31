import ReplaySound
namespace D0_0_0_1
def b := (child (child (child (rootB 0) 410 0) 256 0) 385 1)
def data := include_str "moves/D0_0_0_1.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D0_0_0_1
