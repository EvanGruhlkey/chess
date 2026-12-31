import ReplaySound
namespace D7_3_4
def b := (child (child (rootB 7) 464 3) 438 4)
def data := include_str "moves/D7_3_4.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D7_3_4
