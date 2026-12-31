import ReplaySound
namespace D2_4_5
def b := (child (child (rootB 2) 438 4) 334 5)
def data := include_str "moves/D2_4_5.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D2_4_5
