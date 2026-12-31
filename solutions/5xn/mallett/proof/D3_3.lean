import ReplaySound
namespace D3_3
def b := (child (rootB 3) 410 3)
def data := include_str "moves/D3_3.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D3_3
