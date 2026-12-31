import ReplaySound
namespace D6_0_0
def b := (child (child (rootB 6) 437 0) 308 0)
def data := include_str "moves/D6_0_0.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D6_0_0
