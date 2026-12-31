import ReplaySound
namespace D5_5
def b := (child (rootB 5) 462 5)
def data := include_str "moves/D5_5.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D5_5
