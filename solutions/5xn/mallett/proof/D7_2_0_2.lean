import ReplaySound
namespace D7_2_0_2
def b := (child (child (child (rootB 7) 464 2) 583 0) 358 2)
def data := include_str "moves/D7_2_0_2.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D7_2_0_2
