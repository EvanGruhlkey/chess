import ReplaySound
namespace D6_2_4_4
def b := (child (child (child (rootB 6) 437 2) 412 4) 386 4)
def data := include_str "moves/D6_2_4_4.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D6_2_4_4
