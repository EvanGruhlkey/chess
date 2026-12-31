import ReplaySound
namespace D6_4_6_6
def b := (child (child (child (rootB 6) 437 4) 489 6) 566 6)
def data := include_str "moves/D6_4_6_6.dat"
theorem holds : SafeAt 12 b :=
 Replay.sound (st := Replay.rebuild data b 12) (by decide) (by native_decide)
#print axioms holds
end D6_4_6_6
