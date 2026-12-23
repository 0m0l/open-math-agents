import OMAStatements.S_mo_429481

-- Problem: Sections of the sum of two copies of the tangent bundle of the 2-sphere
-- Upstream: formal-conjectures statements/mo-429481.lean:0 (declaration OMA.S_mo_429481.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The entries of `F = frame x` are polynomials, hence analytic. On the unit sphere
(`a² + b² + c² = 1`) one checks by `linear_combination`:
* each column of `F` is a tangent pair, so `F v` is one;
* `Fᵀ F = (1 + c²) I₄`, so `F v = w` forces `v = (1 + c²)⁻¹ Fᵀ w`;
* `F Fᵀ w = (1 + c²) w` for every tangent pair `w`, so that `v` solves `F v = w`.
-/

namespace OMA.MO429481
open Matrix OMA.S_mo_429481

theorem part_smooth : ∀ i j, ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => frame x i j) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop

theorem part_tangent (x : Fin 3 → ℝ) (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (v : Fin 4 → ℝ) :
    tangentPair x (frame x *ᵥ v) := by
  simp [tangentPair, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  constructor
  · linear_combination (-(x 0) * v 0 + x 1 * v 1) * hs
  · linear_combination (-(x 0) * v 1 - x 1 * v 0) * hs

theorem FFt (x : Fin 3 → ℝ) (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (w : Fin 6 → ℝ)
    (hw : tangentPair x w) : frame x *ᵥ ((frame x)ᵀ *ᵥ w) = (1 + x 2 ^ 2) • w := by
  obtain ⟨h1, h2⟩ := hw
  ext k
  fin_cases k <;>
    simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_succ]
  · linear_combination (-(1 + x 2 ^ 2) * x 0) * h1 +
      (x 0 ^ 2 * w 0 + x 0 * x 1 * w 1 + x 0 * x 2 * w 2 - w 4) * hs
  · linear_combination (-(1 + x 2 ^ 2) * x 1) * h1 +
      (x 0 * x 1 * w 0 + x 1 ^ 2 * w 1 + x 1 * x 2 * w 2 + w 3) * hs
  · linear_combination (-(1 + x 2 ^ 2) * x 2) * h1 +
      (x 0 * x 2 * w 0 + x 1 * x 2 * w 1 + x 2 ^ 2 * w 2 + w 2) * hs
  · linear_combination (-(1 + x 2 ^ 2) * x 0) * h2 +
      (x 0 ^ 2 * w 3 + x 0 * x 1 * w 4 + x 0 * x 2 * w 5 + w 1) * hs
  · linear_combination (-(1 + x 2 ^ 2) * x 1) * h2 +
      (x 0 * x 1 * w 3 + x 1 ^ 2 * w 4 + x 1 * x 2 * w 5 - w 0) * hs
  · linear_combination (-(1 + x 2 ^ 2) * x 2) * h2 +
      (x 0 * x 2 * w 3 + x 1 * x 2 * w 4 + x 2 ^ 2 * w 5 + w 5) * hs

theorem FtF (x : Fin 3 → ℝ) (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (v : Fin 4 → ℝ) :
    (frame x)ᵀ *ᵥ (frame x *ᵥ v) = (1 + x 2 ^ 2) • v := by
  ext i
  fin_cases i <;>
    simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_succ]
  · linear_combination (x 0 ^ 2 + x 1 ^ 2 - 1) * v 0 * hs
  · linear_combination (x 0 ^ 2 + x 1 ^ 2 - 1) * v 1 * hs
  · linear_combination v 2 * hs
  · linear_combination v 3 * hs

theorem solution_main' : type_of% @OMA.S_mo_429481.main := by
  refine ⟨part_smooth, fun x hs => ⟨part_tangent x hs, fun w hw => ?_⟩⟩
  have hpos : (1 + x 2 ^ 2) ≠ 0 := by positivity
  refine ⟨(1 + x 2 ^ 2)⁻¹ • ((frame x)ᵀ *ᵥ w), ?_, ?_⟩
  · simp only
    rw [Matrix.mulVec_smul, FFt x hs w hw, smul_smul, inv_mul_cancel₀ hpos, one_smul]
  · intro v hv
    have h := FtF x hs v
    rw [hv] at h
    rw [h, smul_smul, inv_mul_cancel₀ hpos, one_smul]

end OMA.MO429481

theorem OMA.solution : type_of% @OMA.S_mo_429481.main := OMA.MO429481.solution_main'
