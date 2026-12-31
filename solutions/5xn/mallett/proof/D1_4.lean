import ReplaySound
namespace D1_4
def b := (child (rootB 1) 462 4)
def data := include_str "moves/D1_4.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D1_4
