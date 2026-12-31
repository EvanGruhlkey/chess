import ReplaySound
namespace D2_0
def b := (child (rootB 2) 438 0)
def data := include_str "moves/D2_0.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D2_0
