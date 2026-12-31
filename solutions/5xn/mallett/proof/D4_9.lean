import ReplaySound
namespace D4_9
def b := (child (rootB 4) 386 9)
def data := include_str "moves/D4_9.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D4_9
