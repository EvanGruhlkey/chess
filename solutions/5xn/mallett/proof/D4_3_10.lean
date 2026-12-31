import ReplaySound
namespace D4_3_10
def b := (child (child (rootB 4) 386 3) 438 10)
def data := include_str "moves/D4_3_10.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D4_3_10
