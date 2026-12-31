import ReplaySound
namespace D5_13
def b := (child (rootB 5) 462 13)
def data := include_str "moves/D5_13.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D5_13
