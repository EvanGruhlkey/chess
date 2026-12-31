import ReplaySound
namespace D3_1_2_6_3_18
def b := (child (child (child (child (child (rootB 3) 410 1) 437 2) 534 6) 308 3) 521 18)
def data := include_str "moves/D3_1_2_6_3_18.dat"
theorem holds : SafeAt 10 b :=
 Replay.sound (st := Replay.rebuild data b 10) (by decide) (by native_decide)
#print axioms holds
end D3_1_2_6_3_18
