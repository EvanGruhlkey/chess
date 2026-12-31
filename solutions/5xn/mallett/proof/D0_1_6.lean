import ReplaySound
namespace D0_1_6
def b := (child (child (rootB 0) 410 1) 256 6)
def data := include_str "moves/D0_1_6.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D0_1_6
