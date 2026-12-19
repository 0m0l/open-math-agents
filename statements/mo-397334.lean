import Mathlib
/-! # Elliptic operators with the same index but non-homotopic symbols
https://mathoverflow.net/questions/397334 -/
namespace OMA.S_mo_397334
noncomputable section
abbrev Sec := C(Circle, ℂ)
def op (a : Sec) : Sec →ₗ[ℂ] Sec where
  toFun u := a * u
  map_add' _ _ := mul_add ..
  map_smul' c u := by ext; simp [mul_left_comm]
def idx (a : Sec) : ℤ := (Module.finrank ℂ (op a).ker : ℤ) - Module.finrank ℂ (Sec ⧸ (op a).range)
def coord : Sec := ⟨fun z => z.val, continuous_subtype_val⟩
theorem main : Function.Bijective (op 1) ∧ Function.Bijective (op coord) ∧ idx 1 = idx coord ∧
  ¬ ∃ H : C(unitInterval × (Circle × Bool), ℂ),
    (∀ p, H p ≠ 0) ∧ (∀ p, H (0,p) = 1) ∧ (∀ p, H (1,p) = (p.1 : ℂ)) := by sorry
end
end OMA.S_mo_397334
