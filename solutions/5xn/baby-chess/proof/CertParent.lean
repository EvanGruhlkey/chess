import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def parentRoots : List State := [parse "e2e3"]
def parentHoles : List State := [parse "e2e3 d4e3 d2e3", parse "e2e3 d4e3 c2c3 e3d2 d1d2 e4e3 d2c2", parse "e2e3 d4e3 d1e2 e3d2 e1d2 e4e3 d2d1 d5c3 b2c3", parse "e2e3 d4e3 d1e2 e3d2 b1d2", parse "e2e3 d4e3 a2a3"]
def parentBytes : ByteArray := (include_str "parent.hex").toUTF8
theorem parentChecked : verify false parentHoles parentRoots parentBytes = true := by native_decide
theorem parentSafe (h : safe false parentHoles) : safe false parentRoots := verify_sound h parentChecked
#print axioms parentSafe
end FB
