import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def a3Roots : List State := [parse "e2e3 d4e3 d2e3 d5e3 c1e3"]
def a3Holes : List State := [parse "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3"]
def a3Bytes : ByteArray := (include_str "a3.hex").toUTF8
theorem a3Checked : verify false a3Holes a3Roots a3Bytes = true := by native_decide
theorem a3Safe (h : safe false a3Holes) : safe false a3Roots := verify_sound h a3Checked
#print axioms a3Safe
end FB
