import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def pushRoots : List State := [parse "e2e3 d4e3 a2a3"]
def pushHoles : List State := [parse "e2e3 d4e3 a2a3 e3e2 d1e2"]
def pushBytes : ByteArray := (include_str "push.hex").toUTF8
theorem pushChecked : verify false pushHoles pushRoots pushBytes = true := by native_decide
theorem pushSafe (h : safe false pushHoles) : safe false pushRoots := verify_sound h pushChecked
#print axioms pushSafe
end FB
