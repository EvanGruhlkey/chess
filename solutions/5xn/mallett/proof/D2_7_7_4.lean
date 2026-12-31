import ReplaySound
namespace D2_7_7_4
def b := (child (child (child (rootB 2) 438 7) 488 7) 411 4)
def data := include_str "moves/D2_7_7_4.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D2_7_7_4
