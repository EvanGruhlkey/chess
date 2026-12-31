import ReplaySound
namespace D3_2_2_7
def b := (child (child (child (rootB 3) 410 2) 437 2) 306 7)
def data := include_str "moves/D3_2_2_7.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D3_2_2_7
