import ReplaySound
namespace D5_10_7_7
def b := (child (child (child (rootB 5) 462 10) 411 7) 436 7)
def data := include_str "moves/D5_10_7_7.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D5_10_7_7
