import ReplaySound
namespace D4_5_5
def b := (child (child (rootB 4) 386 5) 500 5)
def data := include_str "moves/D4_5_5.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D4_5_5
