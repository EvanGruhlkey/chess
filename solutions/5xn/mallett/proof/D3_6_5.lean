import ReplaySound
namespace D3_6_5
def b := (child (child (rootB 3) 410 6) 386 5)
def data := include_str "moves/D3_6_5.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D3_6_5
