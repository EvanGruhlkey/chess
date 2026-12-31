import ReplaySound
namespace D5_11_0_4
def b := (child (child (child (rootB 5) 462 11) 578 0) 411 4)
def data := include_str "moves/D5_11_0_4.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D5_11_0_4
