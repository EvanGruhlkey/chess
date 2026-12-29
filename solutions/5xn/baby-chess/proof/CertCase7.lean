import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def case7Roots : List State := [parse "e2e3 d4e3 d1e2 e3d2 b1d2"]
def case7Holes : List State := []
def case7Bytes : ByteArray := (include_str "case7.hex").toUTF8
theorem case7Checked : verify false case7Holes case7Roots case7Bytes = true := by native_decide
theorem case7Safe (h : safe false case7Holes) : safe false case7Roots := verify_sound h case7Checked
#print axioms case7Safe
end FB
