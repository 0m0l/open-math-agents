import OMAStatements.S_mo_324638

open OMA.S_mo_324638 NormedSpace
open scoped Matrix.Norms.L2Operator

namespace GaugeHelpers

variable {n : ℕ}

noncomputable def curve (a : FiberLie n) : GaugeCurve a where
  matrix t := exp (t • (a : FiberMatrix n))
  isUnitary t := by
    letI : NormedAlgebra ℚ (FiberMatrix n) := .restrictScalars ℚ ℝ _
    exact exp_mem_unitary_of_mem_skewAdjoint (show t • (a : FiberMatrix n) ∈ skewAdjoint (FiberMatrix n) from
      (FiberLie n).smul_mem t a.property)
  atZero := by simp
  velocity := by
    simpa using hasDerivAt_exp_smul_const (a : FiberMatrix n) (0 : ℝ)

lemma derivatives (a s : FiberLie n) (g : GaugeCurve a) :
    HasDerivAt (orbitValue g s) (fiberBracket a s) 0 ∧
      HasDerivAt (quotientValue g s) 0 0 := by
  constructor
  · have ha : star (a : FiberMatrix n) = -(a : FiberMatrix n) := a.property
    simpa only [orbitValue, fiberBracket, g.atZero, star_one, one_mul, mul_one,
      ha, mul_neg, sub_eq_add_neg] using!
      (g.velocity.mul_const (s : FiberMatrix n)).mul g.velocity.star
  · have h : quotientValue g s = fun _ => (s : FiberMatrix n) := by
      funext t
      have hu : star (g.matrix t) * g.matrix t = 1 := (g.isUnitary t).1
      unfold quotientValue orbitValue
      rw [← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
    rw [h]
    exact hasDerivAt_const _ _

end GaugeHelpers

theorem OMA.solution : type_of% @OMA.S_mo_324638.main := by
  intro n hn
  refine ⟨GaugeHelpers.derivatives, ?_⟩
  intro T L _ _ _ _ C evaluate _ θ fundamental hθ B hker hB
  refine ⟨B.comp fundamental, ⟨?_, ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro v
    have h := hker (v - fundamental (θ v)) (by rw [map_sub, hθ, sub_self])
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  · intro ξ s
    let g := GaugeHelpers.curve (evaluate ξ)
    obtain ⟨ho, hq⟩ := GaugeHelpers.derivatives (evaluate ξ) s g
    simpa only [LinearMap.comp_apply, ho.deriv, hq.deriv, sub_zero] using hB ξ s g
  · rintro Φ ⟨hΦ, _⟩
    apply LinearMap.ext
    intro η
    rw [LinearMap.comp_apply, hΦ, LinearMap.comp_apply, hθ]
