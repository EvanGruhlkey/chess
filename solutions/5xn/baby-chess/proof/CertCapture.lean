import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def captureRoots : List State := [parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 e1d1 c5d4 d2d3 c4d3 c2d3"]
def captureHoles : List State := []
def captureBytes : ByteArray := (include_str "capture.hex").toUTF8
theorem captureChecked : verify false captureHoles captureRoots captureBytes = true := by native_decide
theorem captureSafe (h : safe false captureHoles) : safe false captureRoots := verify_sound h captureChecked
#print axioms captureSafe
end FB
