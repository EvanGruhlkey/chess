import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def pawnRoots : List State := [parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 d2d3"]
def pawnHoles : List State := []
def pawnBytes : ByteArray := (include_str "pawn.hex").toUTF8
theorem pawnChecked : verify false pawnHoles pawnRoots pawnBytes = true := by native_decide
theorem pawnSafe (h : safe false pawnHoles) : safe false pawnRoots := verify_sound h pawnChecked
#print axioms pawnSafe
end FB
