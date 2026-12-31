import ReplaySound
namespace D3_1_5_0_11
def b := (child (child (child (child (rootB 3) 410 1) 437 5) 306 0) 542 11)
def data := include_str "moves/D3_1_5_0_11.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D3_1_5_0_11
