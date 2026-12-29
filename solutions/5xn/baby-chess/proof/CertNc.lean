import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ncRoots : List State := [parse "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3"]
def ncHoles : List State := [parse "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3"]
def ncBytes : ByteArray := (include_str "nc.hex").toUTF8
theorem ncChecked : verify false ncHoles ncRoots ncBytes = true := by native_decide
theorem ncSafe (h : safe false ncHoles) : safe false ncRoots := verify_sound h ncChecked
#print axioms ncSafe
end FB
