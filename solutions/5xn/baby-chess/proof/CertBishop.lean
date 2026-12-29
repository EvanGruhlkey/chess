import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bishopRoots : List State := [parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 a3b4 b5b4 b1c3"]
def bishopHoles : List State := []
def bishopBytes : ByteArray := (include_str "bishop.hex").toUTF8
theorem bishopChecked : verify false bishopHoles bishopRoots bishopBytes = true := by native_decide
theorem bishopSafe (h : safe false bishopHoles) : safe false bishopRoots := verify_sound h bishopChecked
#print axioms bishopSafe
end FB
