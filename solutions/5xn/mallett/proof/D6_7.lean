import ReplaySound
namespace D6_7
def b := (child (rootB 6) 437 7)
def data := include_str "moves/D6_7.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D6_7
