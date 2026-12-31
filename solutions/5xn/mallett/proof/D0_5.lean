import ReplaySound
namespace D0_5
def b := (child (rootB 0) 410 5)
def data := include_str "moves/D0_5.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D0_5
