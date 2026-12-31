import ReplaySound
namespace D4_7_0_0
def b := (child (child (child (rootB 4) 386 7) 281 0) 412 0)
def data := include_str "moves/D4_7_0_0.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D4_7_0_0
