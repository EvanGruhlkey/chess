import Check
namespace Vogel
def blackTable := readTable (include_str "B.hex")
theorem black_verified : verify true blackTable start = true := by native_decide
theorem black_safe : ¬ Force false start := sound (d := true) black_verified
end Vogel
