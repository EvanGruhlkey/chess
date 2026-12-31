import ReplaySound
namespace D6_5_4
def b := (child (child (rootB 6) 437 5) 489 4)
def data := include_str "moves/D6_5_4.dat"
theorem holds : SafeAt 13 b :=
 Replay.sound (st := Replay.rebuild data b 13) (by decide) (by native_decide)
#print axioms holds
end D6_5_4
