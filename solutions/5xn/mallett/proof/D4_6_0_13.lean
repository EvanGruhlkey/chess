import ReplaySound
namespace D4_6_0_13
def b := (child (child (child (rootB 4) 386 6) 505 0) 436 13)
def data := include_str "moves/D4_6_0_13.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D4_6_0_13
