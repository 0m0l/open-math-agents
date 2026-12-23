import OMAStatements.S_mo_262061
import Mathlib

open scoped Padic

namespace OMA.X_mo_262061

theorem notSquareFive : ∀ a : ZMod 7, a ^ 2 ≠ 5 := by decide

end OMA.X_mo_262061

theorem OMA.solution : type_of% @OMA.S_mo_262061.main := by
  intro _
  have hroot (x : ℚ_[7]) : x ^ 2 - 3 * x + 1 ≠ 0 := by
    intro hx
    let t := 2 * x - 3
    have ht : t ^ 2 = 5 := by dsimp [t]; linear_combination 4 * hx
    have hn : ‖t‖ ≤ 1 := by
      apply (sq_le_one_iff₀ (norm_nonneg _)).mp
      rw [← norm_pow, ht]
      have h₅ : ‖((5 : ℕ) : ℚ_[7])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr (by decide)
      exact h₅.le
    let u : ℤ_[7] := ⟨t, hn⟩
    have hu : u ^ 2 = 5 := by
      apply Subtype.ext
      exact ht
    have hr := congrArg (PadicInt.toZMod (p := 7)) hu
    simp only [map_pow, map_ofNat] at hr
    exact OMA.X_mo_262061.notSquareFive _ hr
  refine ⟨hroot, ?_⟩
  rintro ⟨x, v, hv, he⟩
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
  have hv₀ : v 0 = 0 := by
    have hh : (x ^ 2 - 3 * x + 1) * v 0 = 0 := by
      linear_combination (1 - x) * h₀ - h₁
    exact (mul_eq_zero.mp hh).resolve_left (hroot x)
  have hv₁ : v 1 = 0 := by simpa [hv₀] using h₀
  apply hv
  funext i
  fin_cases i
  · exact hv₀
  · exact hv₁
