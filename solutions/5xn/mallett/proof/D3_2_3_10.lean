import ReplaySound
namespace D3_2_3_10
def b := (child (child (child (rootB 3) 410 2) 437 3) 488 10)
def data := include_str "moves/D3_2_3_10.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D3_2_3_10
