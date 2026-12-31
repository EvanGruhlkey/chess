import ReplaySound
namespace D3_2_9
def b := (child (child (rootB 3) 410 2) 437 9)
def data := include_str "moves/D3_2_9.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D3_2_9
