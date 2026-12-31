import ReplaySound
namespace D5_10_0_1_10_11
def b := (child (child (child (child (child (rootB 5) 462 10) 411 0) 281 1) 489 10) 594 11)
def data := include_str "moves/D5_10_0_1_10_11.dat"
theorem holds : SafeAt 10 b :=
 Replay.sound (st := Replay.rebuild data b 10) (by decide) (by native_decide)
#print axioms holds
end D5_10_0_1_10_11
