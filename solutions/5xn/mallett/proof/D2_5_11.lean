import ReplaySound
namespace D2_5_11
def b := (child (child (rootB 2) 438 5) 334 11)
def data := include_str "moves/D2_5_11.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D2_5_11
