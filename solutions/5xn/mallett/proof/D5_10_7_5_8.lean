import ReplaySound
namespace D5_10_7_5_8
def b := (child (child (child (child (rootB 5) 462 10) 411 7) 436 5) 282 8)
def data := include_str "moves/D5_10_7_5_8.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D5_10_7_5_8
