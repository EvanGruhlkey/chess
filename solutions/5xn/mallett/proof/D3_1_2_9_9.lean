import ReplaySound
namespace D3_1_2_9_9
def b := (child (child (child (child (rootB 3) 410 1) 437 2) 534 9) 566 9)
def data := include_str "moves/D3_1_2_9_9.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D3_1_2_9_9
