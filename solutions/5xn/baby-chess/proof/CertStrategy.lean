import Data
namespace FB
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def strategyRoots : List State := [parse "e2e3 d4e3 a2a3 e3e2 d1e2"]
def strategyHoles : List State := [parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 a3b4 b5b4 b1c3", parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 d2d3", parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 e1d1 c5d4 d2d3 c4d3 e2d3 b5d3 c2d3", parse "e2e3 d4e3 a2a3 e3e2 d1e2 e4e3 e1d1 c5d4 d2d3 c4d3 c2d3"]
def strategyBytes : ByteArray := (include_str "strategy.hex").toUTF8
theorem strategyChecked : verify false strategyHoles strategyRoots strategyBytes = true := by native_decide
theorem strategySafe (h : safe false strategyHoles) : safe false strategyRoots := verify_sound h strategyChecked
#print axioms strategySafe
end FB
