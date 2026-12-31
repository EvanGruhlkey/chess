import ReplaySound
namespace D5_9_1_1
def b := (child (child (child (rootB 5) 462 9) 436 1) 281 1)
def data := include_str "moves/D5_9_1_1.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D5_9_1_1
