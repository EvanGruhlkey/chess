import ReplaySound
namespace D6_0_1_0_4
def b := (child (child (child (child (rootB 6) 437 0) 308 1) 489 0) 542 4)
def data := include_str "moves/D6_0_1_0_4.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D6_0_1_0_4
