import ReplaySound
namespace D3_2_6_6_4
def b := (child (child (child (child (rootB 3) 410 2) 437 6) 462 6) 573 4)
def data := include_str "moves/D3_2_6_6_4.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D3_2_6_6_4
