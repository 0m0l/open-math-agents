import OMAStatements.S_mo_110405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_110405.main := by
  intro H _ _ _ A hA
  have h1 : ∀ z : ℂ, z.im ≠ 0 → z ∈ resolventSet ℂ A := by
    intro z hz
    by_contra h
    exact hz (hA.im_eq_zero_of_mem_spectrum h)
  have h2 : ∀ z : ℂ, z.im ≠ 0 → ∀ x : H,
      |z.im| * ‖x‖ ≤ ‖(algebraMap ℂ (H →L[ℂ] H) z - A) x‖ := by
    intro z _ x
    have hsym : (inner ℂ x (A x)).im = 0 := by
      have h := hA.isSymmetric x x
      have h' : (starRingEnd ℂ) (inner ℂ x (A x)) = inner ℂ x (A x) := by
        rw [inner_conj_symm]; exact h
      exact Complex.conj_eq_iff_im.mp h'
    have e : (algebraMap ℂ (H →L[ℂ] H) z - A) x = z • x - A x := by
      simp [Algebra.algebraMap_eq_smul_one]
    have him : (inner ℂ x ((algebraMap ℂ (H →L[ℂ] H) z - A) x)).im = z.im * ‖x‖ ^ 2 := by
      rw [e, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im, hsym]
      simp [← Complex.ofReal_pow, Complex.mul_im]
    have hb : |z.im| * ‖x‖ ^ 2 ≤ ‖x‖ * ‖(algebraMap ℂ (H →L[ℂ] H) z - A) x‖ := by
      have := (Complex.abs_im_le_norm (inner ℂ x ((algebraMap ℂ (H →L[ℂ] H) z - A) x))).trans
        (norm_inner_le_norm _ _)
      rwa [him, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)] at this
    rcases eq_or_lt_of_le (norm_nonneg x) with h0 | h0
    · rw [← h0]; simp
    · nlinarith
  have hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ y : H,
      (algebraMap ℂ (H →L[ℂ] H) z - A) (resolvent A z y) = y := by
    intro z hz y
    have h := Ring.mul_inverse_cancel _ (h1 z hz)
    have := congrArg (fun T : H →L[ℂ] H => T y) h
    simpa [resolvent] using this
  have h3 : ∀ z : ℂ, z.im ≠ 0 → ‖resolvent A z‖ ≤ |z.im|⁻¹ := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
    have := h2 z hz (resolvent A z y)
    rw [hinv z hz] at this
    rw [inv_mul_eq_div, le_div_iff₀ (abs_pos.mpr hz), mul_comm]
    exact this
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · intro z hz
    have := spectrum.hasDerivAt_resolvent (a := A) (h1 z hz)
    simpa using this
  · intro z w hz hw
    have a : (algebraMap ℂ (H →L[ℂ] H) z - A) * resolvent A z = 1 :=
      Ring.mul_inverse_cancel _ (h1 z hz)
    have b : resolvent A w * (algebraMap ℂ (H →L[ℂ] H) w - A) = 1 :=
      Ring.inverse_mul_cancel _ (h1 w hw)
    have c : resolvent A z * (algebraMap ℂ (H →L[ℂ] H) z - A) = 1 :=
      Ring.inverse_mul_cancel _ (h1 z hz)
    have d : (algebraMap ℂ (H →L[ℂ] H) w - A) * resolvent A w = 1 :=
      Ring.mul_inverse_cancel _ (h1 w hw)
    have e : (w - z) • (1 : H →L[ℂ] H) =
        (algebraMap ℂ (H →L[ℂ] H) w - A) - (algebraMap ℂ (H →L[ℂ] H) z - A) := by
      simp only [Algebra.algebraMap_eq_smul_one, sub_smul]; abel
    calc resolvent A z - resolvent A w
        = resolvent A z * ((algebraMap ℂ (H →L[ℂ] H) w - A) * resolvent A w)
          - (resolvent A z * (algebraMap ℂ (H →L[ℂ] H) z - A)) * resolvent A w := by
          rw [c, d, mul_one, one_mul]
      _ = resolvent A z * ((w - z) • (1 : H →L[ℂ] H)) * resolvent A w := by
          rw [e]; noncomm_ring
      _ = (w - z) • (resolvent A z * resolvent A w) := by
          rw [mul_smul_comm, mul_one, smul_mul_assoc]
  · intro x₀ hx0 hA0
    have key : ∀ z : ℂ, z.im ≠ 0 → ‖z‖⁻¹ ≤ ‖resolvent A z‖ := by
      intro z hz
      have hz0 : z ≠ 0 := fun h => hz (by simp [h])
      have c : resolvent A z * (algebraMap ℂ (H →L[ℂ] H) z - A) = 1 :=
        Ring.inverse_mul_cancel _ (h1 z hz)
      have e : (algebraMap ℂ (H →L[ℂ] H) z - A) x₀ = z • x₀ := by
        simp [Algebra.algebraMap_eq_smul_one, hA0]
      have f := congrArg (fun T : H →L[ℂ] H => T x₀) c
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, e] at f
      have g := (resolvent A z).le_opNorm (z • x₀)
      rw [f, norm_smul, ← mul_assoc] at g
      have hx : 0 < ‖x₀‖ := norm_pos_iff.mpr hx0
      have : 1 ≤ ‖resolvent A z‖ * ‖z‖ := by
        by_contra hc
        push Not at hc
        nlinarith
      rw [inv_eq_one_div, div_le_iff₀ (norm_pos_iff.mpr hz0)]
      exact this
    refine ⟨key, fun y hy => ?_⟩
    have hz : ((y : ℂ) * Complex.I).im ≠ 0 := by simpa using hy
    refine le_antisymm ?_ ?_
    · simpa using h3 _ hz
    · simpa using key _ hz
