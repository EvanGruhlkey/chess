import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bcRoots : List State := [parse "e2e3 d4e3 d1e2 e3d2 e1d2 e4e3 d2d1 d5c3 b2c3"]
def bcHoles : List State := []
def bcBytes : ByteArray := (include_str "bc.hex").toUTF8
theorem bcChecked : verify false bcHoles bcRoots bcBytes = true := by native_decide
theorem bcSafe (h : safe false bcHoles) : safe false bcRoots := verify_sound h bcChecked
#print axioms bcSafe
end FB
