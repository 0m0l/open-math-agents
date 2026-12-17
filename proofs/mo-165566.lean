import OMAStatements.S_mo_165566
import Mathlib

/-!
The cusp `y^2 = x^3` is parametrised by `t ↦ (t^2, t^3)`, with inverse `(x, y) ↦ y / x`
(and `0 ↦ 0`, using `y / 0 = 0`). The inverse is continuous: away from `x = 0` it is a
quotient of continuous maps, and near `x = 0` its norm equals `sqrt ‖x‖`. Composing with
`ℂ ≃ₜ ℝ × ℝ` gives the homeomorphism. At the origin both partial derivatives vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_165566.main := by
  refine ⟨?_, ⟨⟨(0, 0), by norm_num⟩, ?_, ?_⟩⟩
  · let φ : ℂ → OMA.S_mo_165566.Cusp := fun t => ⟨(t ^ 2, t ^ 3),
      (show (t ^ 3) ^ 2 = (t ^ 2) ^ 3 by ring)⟩
    let ψ : OMA.S_mo_165566.Cusp → ℂ := fun p => p.1.2 / p.1.1
    have h1 : ∀ t, ψ (φ t) = t := by
      intro t
      show t ^ 3 / t ^ 2 = t
      by_cases ht : t = 0
      · simp [ht]
      · rw [div_eq_iff (pow_ne_zero 2 ht)]
        ring
    have h2 : ∀ p, φ (ψ p) = p := by
      rintro ⟨⟨x, y⟩, hxy⟩
      have hxy' : y ^ 2 = x ^ 3 := hxy
      apply Subtype.ext
      show ((y / x) ^ 2, (y / x) ^ 3) = (x, y)
      by_cases hx : x = 0
      · subst hx
        have hy : y = 0 := (pow_eq_zero_iff two_ne_zero).mp (by rw [hxy']; norm_num)
        subst hy
        simp
      · refine Prod.ext ?_ ?_
        · show (y / x) ^ 2 = x
          rw [div_pow, div_eq_iff (pow_ne_zero 2 hx), hxy']
          ring
        · show (y / x) ^ 3 = y
          rw [div_pow, div_eq_iff (pow_ne_zero 3 hx), ← hxy']
          ring
    have hφ : Continuous φ :=
      Continuous.subtype_mk ((continuous_pow 2).prodMk (continuous_pow 3)) _
    have key2 : ∀ q : OMA.S_mo_165566.Cusp, ‖ψ q‖ ^ 2 = ‖q.1.1‖ := by
      rintro ⟨⟨x, y⟩, hxy⟩
      have hxy' : y ^ 2 = x ^ 3 := hxy
      show ‖y / x‖ ^ 2 = ‖x‖
      by_cases hx : x = 0
      · simp [hx]
      · have hn : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by rw [← norm_pow, ← norm_pow, hxy']
        rw [norm_div, div_pow, hn, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
        ring
    have key : ∀ q : OMA.S_mo_165566.Cusp, ‖ψ q‖ = Real.sqrt ‖q.1.1‖ := by
      intro q
      rw [← key2 q, Real.sqrt_sq (norm_nonneg _)]
    have hψ : Continuous ψ := by
      refine continuous_iff_continuousAt.mpr fun p => ?_
      by_cases hp : p.1.1 = 0
      · have hψp : ψ p = 0 := by
          show p.1.2 / p.1.1 = 0
          rw [hp, div_zero]
        show Filter.Tendsto ψ (nhds p) (nhds (ψ p))
        rw [hψp, tendsto_zero_iff_norm_tendsto_zero]
        have hc : Continuous fun q : OMA.S_mo_165566.Cusp => Real.sqrt ‖q.1.1‖ :=
          Real.continuous_sqrt.comp (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
        have h0 : Real.sqrt ‖p.1.1‖ = 0 := by rw [hp, norm_zero, Real.sqrt_zero]
        have := hc.tendsto p
        rw [h0] at this
        exact Filter.Tendsto.congr (fun q => (key q).symm) this
      · exact ((continuous_snd.comp continuous_subtype_val).continuousAt).div
          ((continuous_fst.comp continuous_subtype_val).continuousAt) hp
    exact ⟨(Homeomorph.mk ⟨φ, ψ, h1, h2⟩ hφ hψ).symm.trans
      Complex.equivRealProdCLM.toHomeomorph⟩
  · show deriv (fun x : ℂ => (0 : ℂ) ^ 2 - x ^ 3) 0 = 0
    rw [((hasDerivAt_pow 3 (0 : ℂ)).const_sub ((0 : ℂ) ^ 2)).deriv]
    norm_num
  · show deriv (fun y : ℂ => y ^ 2 - (0 : ℂ) ^ 3) 0 = 0
    rw [((hasDerivAt_pow 2 (0 : ℂ)).sub_const ((0 : ℂ) ^ 3)).deriv]
    norm_num
