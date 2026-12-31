import ReplaySound
namespace D3_4_1_11
def b := (child (child (child (rootB 3) 410 4) 438 1) 334 11)
def data := include_str "moves/D3_4_1_11.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D3_4_1_11
