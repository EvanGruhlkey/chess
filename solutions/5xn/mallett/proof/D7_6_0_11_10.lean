import ReplaySound
namespace D7_6_0_11_10
def b := (child (child (child (child (rootB 7) 464 6) 358 0) 412 11) 385 10)
def data := include_str "moves/D7_6_0_11_10.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D7_6_0_11_10
