import ReplaySound
namespace D5_9_7_0_0
def b := (child (child (child (child (rootB 5) 462 9) 436 7) 308 0) 606 0)
def data := include_str "moves/D5_9_7_0_0.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D5_9_7_0_0
