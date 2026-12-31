import ReplaySound
namespace D7_7
def b := (child (rootB 7) 464 7)
def data := include_str "moves/D7_7.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D7_7
