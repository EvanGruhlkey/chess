import ReplaySound
namespace D3_8
def b := (child (rootB 3) 410 8)
def data := include_str "moves/D3_8.dat"
theorem holds : SafeAt 14 b :=
 Replay.sound (st := Replay.rebuild data b 14) (by decide) (by native_decide)
#print axioms holds
end D3_8
