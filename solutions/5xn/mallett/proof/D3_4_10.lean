import ReplaySound
namespace D3_4_10
def b := (child (child (rootB 3) 410 4) 438 10)
def data := include_str "moves/D3_4_10.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D3_4_10
