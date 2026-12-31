import ReplaySound
namespace D4_4_0_1_3_14
def b := (child (child (child (child (child (rootB 4) 386 4) 281 0) 437 1) 308 3) 410 14)
def data := include_str "moves/D4_4_0_1_3_14.dat"
theorem holds : SafeAt 10 b :=
 Replay.sound (st := Replay.rebuild data b 10) (by decide) (by native_decide)
#print axioms holds
end D4_4_0_1_3_14
