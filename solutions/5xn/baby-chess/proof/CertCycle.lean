import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def cycleRoots : List State := [parse "e2e3 d4e3 d2e3 d5e3 c1e3 c5e3 a2a3 b4b3 b1c3"]
def cycleHoles : List State := []
def cycleBytes : ByteArray := (include_str "cycle.hex").toUTF8
theorem cycleChecked : verify false cycleHoles cycleRoots cycleBytes = true := by native_decide
theorem cycleSafe (h : safe false cycleHoles) : safe false cycleRoots := verify_sound h cycleChecked
#print axioms cycleSafe
end FB
