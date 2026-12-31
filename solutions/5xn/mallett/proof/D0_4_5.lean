import ReplaySound
namespace D0_4_5
def b := (child (child (rootB 0) 410 4) 386 5)
def data := include_str "moves/D0_4_5.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D0_4_5
