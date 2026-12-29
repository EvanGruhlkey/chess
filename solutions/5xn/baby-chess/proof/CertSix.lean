import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def sixRoots : List State := [parse "d2d3", parse "c2c3", parse "b2b3", parse "a2a3", parse "b1c3", parse "b1a3"]
def sixHoles : List State := []
def sixBytes : ByteArray := (include_str "six.hex").toUTF8
theorem sixChecked : verify false sixHoles sixRoots sixBytes = true := by native_decide
theorem sixSafe (h : safe false sixHoles) : safe false sixRoots := verify_sound h sixChecked
#print axioms sixSafe
end FB
