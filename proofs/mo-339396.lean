import OMAStatements.S_mo_339396
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_339396.main := by
  intro H _ _ T hsym hpos
  have hcoerc : ∀ x : H, ‖x‖ ≤ ‖T x + x‖ := fun x => by
    have hsq : ‖T x + x‖ ^ 2 = ‖T x‖ ^ 2 + 2 * RCLike.re (inner ℂ (T x) x) + ‖x‖ ^ 2 :=
      norm_add_sq (𝕜 := ℂ) (T x) x
    have hre : RCLike.re (inner ℂ (T x) x) = (inner ℂ x (T x)).re := by
      rw [hsym x x]
      rfl
    have hle : ‖x‖ ^ 2 ≤ ‖T x + x‖ ^ 2 := by
      have h0 : 0 ≤ ‖T x‖ ^ 2 := sq_nonneg ‖T x‖
      have h1 : 0 ≤ (inner ℂ x (T x)).re := hpos x
      linarith
    exact (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (T x + x))).mp hle
  refine ⟨hcoerc, fun x y hxy => ?_⟩
  have hdiff : T (x - y) + (x - y) = 0 := by
    calc T (x - y) + (x - y) = (T x + x) - (T y + y) := by rw [map_sub]; abel
      _ = 0 := sub_eq_zero.mpr hxy
  have h0 : ‖x - y‖ ≤ 0 := by
    have h := hcoerc (x - y)
    rwa [hdiff, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg (x - y))))
