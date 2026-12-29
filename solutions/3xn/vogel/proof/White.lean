import Check
namespace Vogel
def whiteTable := readTable (include_str "W.hex")
def afterD4 : Board := ⟨⟨1,[4,5,9]⟩,⟨22,[18,19,20]⟩,6,true⟩
theorem d4_legal : afterD4 ∈ moves start := by
  have h : (moves start)[3]? = some afterD4 := by decide +kernel
  exact List.mem_of_getElem? h
theorem white_verified : verify false whiteTable start = true := by native_decide
theorem d4_member : inside whiteTable afterD4 = true := by native_decide
theorem d4_safe : ¬ Force true afterD4 := by
  apply sound (d := false) (a := whiteTable)
  exact Bool.and_eq_true_iff.mpr ⟨d4_member, (Bool.and_eq_true_iff.mp white_verified).2⟩
end Vogel
