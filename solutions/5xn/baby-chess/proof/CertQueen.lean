import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def queenRoots : List State := [parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 e1d1 c5d4 d2d3 c4d3 e2d3 b5d3 c2d3"]
def queenHoles : List State := []
def queenBytes : ByteArray := (include_str "queen.hex").toUTF8
theorem queenChecked : verify false queenHoles queenRoots queenBytes = true := by native_decide
theorem queenSafe (h : safe false queenHoles) : safe false queenRoots := verify_sound h queenChecked
#print axioms queenSafe
end FB
