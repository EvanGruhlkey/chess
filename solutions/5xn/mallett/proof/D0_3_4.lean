import ReplaySound
namespace D0_3_4
def b := (child (child (rootB 0) 410 3) 437 4)
def data := include_str "moves/D0_3_4.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D0_3_4
