import ReplaySound
namespace D3_2_7_5_0
def b := (child (child (child (child (rootB 3) 410 2) 437 7) 566 5) 462 0)
def data := include_str "moves/D3_2_7_5_0.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D3_2_7_5_0
