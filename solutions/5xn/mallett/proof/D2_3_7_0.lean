import ReplaySound
namespace D2_3_7_0
def b := (child (child (child (rootB 2) 438 3) 334 7) 566 0)
def data := include_str "moves/D2_3_7_0.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D2_3_7_0
