import ReplaySound
namespace D6_3_1
def b := (child (child (rootB 6) 437 3) 308 1)
def data := include_str "moves/D6_3_1.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D6_3_1
