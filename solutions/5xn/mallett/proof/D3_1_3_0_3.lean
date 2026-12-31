import ReplaySound
namespace D3_1_3_0_3
def b := (child (child (child (child (rootB 3) 410 1) 437 3) 462 0) 612 3)
def data := include_str "moves/D3_1_3_0_3.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D3_1_3_0_3
