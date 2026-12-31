import ReplaySound
namespace D3_7_1
def b := (child (child (rootB 3) 410 7) 256 1)
def data := include_str "moves/D3_7_1.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D3_7_1
