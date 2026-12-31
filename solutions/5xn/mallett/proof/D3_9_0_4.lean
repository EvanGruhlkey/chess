import ReplaySound
namespace D3_9_0_4
def b := (child (child (child (rootB 3) 410 9) 256 0) 464 4)
def data := include_str "moves/D3_9_0_4.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D3_9_0_4
