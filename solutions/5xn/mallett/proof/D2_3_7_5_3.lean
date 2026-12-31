import ReplaySound
namespace D2_3_7_5_3
def b := (child (child (child (child (rootB 2) 438 3) 334 7) 566 5) 422 3)
def data := include_str "moves/D2_3_7_5_3.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D2_3_7_5_3
