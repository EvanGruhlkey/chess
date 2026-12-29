import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def whiteRoots : List State := [start]
def whiteHoles : List State := []
def whiteBytes : ByteArray := (include_str "white.hex").toUTF8
theorem whiteChecked : verify true whiteHoles whiteRoots whiteBytes = true := by native_decide
theorem whiteSafe (h : safe true whiteHoles) : safe true whiteRoots := verify_sound h whiteChecked
#print axioms whiteSafe
end FB
