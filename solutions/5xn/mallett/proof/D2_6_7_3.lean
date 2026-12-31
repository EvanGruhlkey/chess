import ReplaySound
namespace D2_6_7_3
def b := (child (child (child (rootB 2) 438 6) 538 7) 326 3)
def data := include_str "moves/D2_6_7_3.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D2_6_7_3
