import ReplaySound
namespace D5_1_1_4_10
def b := (child (child (child (child (rootB 5) 462 1) 412 1) 588 4) 306 10)
def data := include_str "moves/D5_1_1_4_10.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D5_1_1_4_10
