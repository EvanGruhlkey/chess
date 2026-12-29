import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def qcRoots : List State := [parse "e2e3 d4e3 c2c3 e3d2 d1d2 e4e3 d2c2"]
def qcHoles : List State := []
def qcBytes : ByteArray := (include_str "qc.hex").toUTF8
theorem qcChecked : verify false qcHoles qcRoots qcBytes = true := by native_decide
theorem qcSafe (h : safe false qcHoles) : safe false qcRoots := verify_sound h qcChecked
#print axioms qcSafe
end FB
