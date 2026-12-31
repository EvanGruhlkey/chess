import ReplaySound
namespace D3_1_8_1_5
def b := (child (child (child (child (rootB 3) 410 1) 437 8) 306 1) 534 5)
def data := include_str "moves/D3_1_8_1_5.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D3_1_8_1_5
