import ReplaySound
namespace D4_1
def b := (child (rootB 4) 386 1)
def data := include_str "moves/D4_1.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D4_1
