import ReplaySound
namespace D3_7_0_4_2
def b := (child (child (child (child (rootB 3) 410 7) 256 0) 462 4) 307 2)
def data := include_str "moves/D3_7_0_4_2.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D3_7_0_4_2
