import ReplaySound
namespace D6_6_5_2
def b := (child (child (child (rootB 6) 437 6) 412 5) 464 2)
def data := include_str "moves/D6_6_5_2.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D6_6_5_2
