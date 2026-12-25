import OMAStatements.S_mo_278660
import Mathlib

open OMA.S_mo_278660

theorem OMA.solution : type_of% @OMA.S_mo_278660.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Great circles as minimal geodesics on S²
    intro e₁ e₂ h1 h2 h12
    have hd1 : ∀ (i : Fin 3) (θ : ℝ), deriv (fun s => greatCirc e₁ e₂ s i) θ =
        -Real.sin θ * e₁ i + Real.cos θ * e₂ i := fun i θ => by
      unfold greatCirc
      have h := ((Real.hasDerivAt_cos θ).mul_const (e₁ i)).add ((Real.hasDerivAt_sin θ).mul_const (e₂ i))
      exact h.deriv
    have hspeed : ∀ θ : ℝ,
        dot3 (fun i => deriv (fun s => greatCirc e₁ e₂ s i) θ)
          (fun i => deriv (fun s => greatCirc e₁ e₂ s i) θ) = 1 := fun θ => by
      simp_rw [hd1]; unfold dot3 at h1 h2 h12 ⊢
      linear_combination (Real.sin θ) ^ 2 * h1 + (Real.cos θ) ^ 2 * h2 -
        2 * Real.sin θ * Real.cos θ * h12 + Real.sin_sq_add_cos_sq θ
    refine ⟨?_, hspeed, ?_, ?_, ?_, ?_⟩
    · intro θ; unfold greatCirc; unfold dot3 at h1 h2 h12 ⊢
      linear_combination (Real.cos θ) ^ 2 * h1 + (Real.sin θ) ^ 2 * h2 +
        2 * Real.cos θ * Real.sin θ * h12 + Real.sin_sq_add_cos_sq θ
    · simp_rw [hspeed, Real.sqrt_one]; simp
    · intro θ i
      have hfn : (fun s => deriv (fun t => greatCirc e₁ e₂ t i) s) =
          fun s => -Real.sin s * e₁ i + Real.cos s * e₂ i := funext (hd1 i)
      rw [hfn]
      have h := ((Real.hasDerivAt_sin θ).fun_neg.mul_const (e₁ i)).fun_add
        ((Real.hasDerivAt_cos θ).mul_const (e₂ i))
      rw [h.deriv]; unfold greatCirc; ring
    · unfold cross3; unfold dot3 at h1 h2 h12 ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hlag : (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) ^ 2 + (e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2) ^ 2 +
          (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 =
          (e₁ 0 * e₁ 0 + e₁ 1 * e₁ 1 + e₁ 2 * e₁ 2) * (e₂ 0 * e₂ 0 + e₂ 1 * e₂ 1 + e₂ 2 * e₂ 2) -
          (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 + e₁ 2 * e₂ 2) ^ 2 := by ring
      rw [show (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) * (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) = (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) ^ 2 by ring,
        show (e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2) * (e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2) = (e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2) ^ 2 by ring,
        show (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) = (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 by ring,
        hlag, h1, h2, h12]; norm_num
    · intro θ; unfold dot3 cross3 greatCirc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · -- (2) Exact Harvey-Lawson Wirtinger identity in ℂ²
    intro u v
    unfold herm2 holVol2
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · -- (3) SLAG calibration comass bound and equality rigidity
    intro u v hu hv
    have hid : (herm2 u v).re ^ 2 + (herm2 u v).im ^ 2 +
        (holVol2 u v).re ^ 2 + (holVol2 u v).im ^ 2 = 1 := by
      have h : Complex.normSq (herm2 u v) + Complex.normSq (holVol2 u v) =
          (Complex.normSq (u 0) + Complex.normSq (u 1)) * (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
        unfold herm2 holVol2
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [hu, hv, mul_one] at h
      simp only [Complex.normSq_apply] at h
      linarith
    refine ⟨by nlinarith [sq_nonneg (herm2 u v).re, sq_nonneg (herm2 u v).im,
      sq_nonneg (holVol2 u v).im, sq_nonneg ((holVol2 u v).re - 1)], ?_⟩
    constructor
    · intro hre
      exact ⟨by nlinarith [sq_nonneg (herm2 u v).re, sq_nonneg (herm2 u v).im, sq_nonneg (holVol2 u v).im],
             by nlinarith [sq_nonneg (herm2 u v).re, sq_nonneg (herm2 u v).im, sq_nonneg (holVol2 u v).im],
             by nlinarith [sq_nonneg (herm2 u v).re, sq_nonneg (herm2 u v).im, sq_nonneg (holVol2 u v).im],
             hre⟩
    · rintro ⟨_, _, _, hre⟩; exact hre
  · -- (4) Concrete SLAG plane ℝ² vs complex line ℂ × {0}
    dsimp only
    unfold holVol2 herm2
    simp
