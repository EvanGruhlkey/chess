import ReplaySound
namespace D1_5_1
def b := (child (child (rootB 1) 462 5) 412 1)
def data := include_str "moves/D1_5_1.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D1_5_1
