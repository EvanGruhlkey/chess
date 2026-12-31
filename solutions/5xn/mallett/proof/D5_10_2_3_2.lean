import ReplaySound
namespace D5_10_2_3_2
def b := (child (child (child (child (rootB 5) 462 10) 411 2) 282 3) 583 2)
def data := include_str "moves/D5_10_2_3_2.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D5_10_2_3_2
