import OMAStatements.S_mo_371247
import Mathlib

-- Disproof of mo-371247 (as formalized)
-- Credit: @shingokmg
-- Method: the first conjunct forces (γ x y).2 = 0 on the whole fiber, so applyKernel γ u y = 0 for
-- every u. But f = sin with eigenvalue 1 satisfies the hypotheses (laplace cos = cos), and the
-- conclusion at y = 0 would give 0 = 1⁻¹ * cos 0 = 1.

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371247.main) := by
  rintro ⟨γ, hb, hγ⟩
  have hd : deriv Real.sin = Real.cos := Real.deriv_sin
  have hlap : ∀ x, OMA.S_mo_371247.laplace (deriv Real.sin) x = 1 * deriv Real.sin x := by
    intro x
    simp only [OMA.S_mo_371247.laplace, hd, Real.deriv_cos']
    simp
  have h := hγ Real.sin 1 Real.contDiff_sin Real.sin_periodic one_pos hlap 0
  have h0 : OMA.S_mo_371247.applyKernel γ (deriv Real.sin) 0 = 0 := by
    unfold OMA.S_mo_371247.applyKernel OMA.S_mo_371247.fiber
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      simp [hb 0 x (by simpa [OMA.S_mo_371247.fiber] using hx)]
  rw [h0, hd] at h
  simp at h
