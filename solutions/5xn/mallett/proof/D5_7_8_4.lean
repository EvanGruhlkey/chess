import ReplaySound
namespace D5_7_8_4
def b := (child (child (child (rootB 5) 462 7) 438 8) 586 4)
def data := include_str "moves/D5_7_8_4.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D5_7_8_4
