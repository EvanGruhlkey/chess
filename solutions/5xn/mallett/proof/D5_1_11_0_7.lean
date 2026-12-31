import ReplaySound
namespace D5_1_11_0_7
def b := (child (child (child (child (rootB 5) 462 1) 412 11) 578 0) 573 7)
def data := include_str "moves/D5_1_11_0_7.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D5_1_11_0_7
