import ReplaySound
namespace D5_1_12
def b := (child (child (rootB 5) 462 1) 412 12)
def data := include_str "moves/D5_1_12.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D5_1_12
