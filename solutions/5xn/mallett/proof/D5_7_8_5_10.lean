import ReplaySound
namespace D5_7_8_5_10
def b := (child (child (child (child (rootB 5) 462 7) 438 8) 586 5) 334 10)
def data := include_str "moves/D5_7_8_5_10.dat"
theorem holds : SafeAt 11 b :=
 Replay.sound (st := Replay.rebuild data b 11) (by decide) (by native_decide)
#print axioms holds
end D5_7_8_5_10
