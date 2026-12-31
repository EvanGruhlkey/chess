import ReplaySound
namespace D3_2_1_2_10
def b := (child (child (child (child (rootB 3) 410 2) 437 1) 306 2) 534 10)
def data := include_str "moves/D3_2_1_2_10.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D3_2_1_2_10
