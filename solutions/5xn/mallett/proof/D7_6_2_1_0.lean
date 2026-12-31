import ReplaySound
namespace D7_6_2_1_0
def b := (child (child (child (child (rootB 7) 464 6) 358 2) 583 1) 489 0)
def data := include_str "moves/D7_6_2_1_0.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D7_6_2_1_0
