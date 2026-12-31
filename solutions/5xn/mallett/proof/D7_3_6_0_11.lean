import ReplaySound
namespace D7_3_6_0_11
def b := (child (child (child (child (rootB 7) 464 3) 438 6) 358 0) 411 11)
def data := include_str "moves/D7_3_6_0_11.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D7_3_6_0_11
