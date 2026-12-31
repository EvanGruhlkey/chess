import ReplaySound
namespace D3_1_2_9_1_10
def b := (child (child (child (child (child (rootB 3) 410 1) 437 2) 534 9) 566 1) 422 10)
def data := include_str "moves/D3_1_2_9_1_10.dat"
theorem holds : SafeAt 10 b :=
 Replay.sound (st := Replay.rebuild data b 10) (by decide) (by native_decide)
#print axioms holds
end D3_1_2_9_1_10
