import OMAStatements.S_mo_428756
import Mathlib

/-! Take `k = g * σ`: it fixes `y` by hypothesis, and since `σ` is central, conjugation by `g * σ` is
conjugation by `g`. -/

theorem OMA.solution : type_of% @OMA.S_mo_428756.main := by
  intro G A _ _ σ hσ y g hg
  have hk : g * σ ∈ MulAction.stabilizer G y := by
    rw [MulAction.mem_stabilizer_iff, mul_smul]
    exact hg
  refine ⟨⟨g * σ, hk⟩, fun h => ?_⟩
  have e : (g * σ) * (h : G) * (g * σ)⁻¹ = g * (h : G) * g⁻¹ := by
    rw [mul_inv_rev, mul_assoc g σ (h : G), hσ (h : G)]
    group
  exact e.symm
