import ReplaySound
namespace D3_6_4
def b := (child (child (rootB 3) 410 6) 386 4)
def data := include_str "moves/D3_6_4.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D3_6_4
