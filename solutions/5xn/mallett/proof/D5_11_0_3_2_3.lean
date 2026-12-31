import ReplaySound
namespace D5_11_0_3_2_3
def b := (child (child (child (child (child (rootB 5) 462 11) 578 0) 411 3) 489 2) 612 3)
def data := include_str "moves/D5_11_0_3_2_3.dat"
theorem holds : SafeAt 10 b :=
 Replay.sound (st := Replay.rebuild data b 10) (by decide) (by native_decide)
#print axioms holds
end D5_11_0_3_2_3
