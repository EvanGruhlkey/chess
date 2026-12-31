import ReplaySound
namespace D2_3_6
def b := (child (child (rootB 2) 438 3) 334 6)
def data := include_str "moves/D2_3_6.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D2_3_6
