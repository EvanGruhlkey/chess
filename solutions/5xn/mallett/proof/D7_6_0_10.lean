import ReplaySound
namespace D7_6_0_10
def b := (child (child (child (rootB 7) 464 6) 358 0) 412 10)
def data := include_str "moves/D7_6_0_10.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D7_6_0_10
