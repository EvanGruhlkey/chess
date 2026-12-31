import ReplaySound
namespace D3_2_7_2_0_10
def b := (child (child (child (child (child (rootB 3) 410 2) 437 7) 566 2) 422 0) 566 10)
def data := include_str "moves/D3_2_7_2_0_10.dat"
theorem holds : SafeAt 10 b :=
 Replay.sound (st := Replay.rebuild data b 10) (by decide) (by native_decide)
#print axioms holds
end D3_2_7_2_0_10
