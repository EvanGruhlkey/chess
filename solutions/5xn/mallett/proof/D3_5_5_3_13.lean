import ReplaySound
namespace D3_5_5_3_13
def b := (child (child (child (child (rootB 3) 410 5) 437 5) 308 3) 592 13)
def data := include_str "moves/D3_5_5_3_13.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D3_5_5_3_13
