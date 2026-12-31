import ReplaySound
namespace D5_1_10_6
def b := (child (child (child (rootB 5) 462 1) 412 10) 385 6)
def data := include_str "moves/D5_1_10_6.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D5_1_10_6
