import ReplaySound
namespace D2_2_5_0
def b := (child (child (child (rootB 2) 438 2) 332 5) 3301 0)
def data := include_str "moves/D2_2_5_0.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D2_2_5_0
