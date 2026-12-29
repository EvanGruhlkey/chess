import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def knightRoots : List State := [parse "e2e3 d4e3 d2e3"]
def knightHoles : List State := [parse "e2e3 d4e3 d2e3 d5e3 c1e3"]
def knightBytes : ByteArray := (include_str "knight.hex").toUTF8
theorem knightChecked : verify false knightHoles knightRoots knightBytes = true := by native_decide
theorem knightSafe (h : safe false knightHoles) : safe false knightRoots := verify_sound h knightChecked
#print axioms knightSafe
end FB
