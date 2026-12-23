import OMAStatements.S_mo_328708
import Mathlib
-- Credit: @pankajarm

theorem OMA.x217w3_pyth328708 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : H →ₗ[ℂ] H) (hD : ∀ x y : H, inner ℂ (D x) y = inner ℂ x (D y)) (x : H) :
    ‖D x + Complex.I • x‖ ^ 2 = ‖D x‖ ^ 2 + ‖x‖ ^ 2 := by
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_I, one_mul]
  have hc : inner ℂ (D x) x = (starRingEnd ℂ) (inner ℂ (D x) x) := by
    rw [inner_conj_symm, hD]
  have him : (inner ℂ (D x) x).im = 0 := by
    have := congrArg Complex.im hc
    rw [Complex.conj_im] at this
    linarith
  have hre : RCLike.re (Complex.I * inner ℂ (D x) x) = 0 := by
    change (Complex.I * inner ℂ (D x) x).re = 0
    simp [Complex.mul_re, him]
  rw [hre]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_328708.main := by
  intro H _ _ D hD
  have h1 := OMA.x217w3_pyth328708 D hD
  have h2 : ∀ x : H, ‖x‖ ≤ ‖D x + Complex.I • x‖ := by
    intro x
    have := h1 x
    nlinarith [norm_nonneg x, norm_nonneg (D x + Complex.I • x), sq_nonneg ‖D x‖]
  refine ⟨h1, h2, ?_⟩
  intro x y hxy
  simp only at hxy
  have h0 : D (x - y) + Complex.I • (x - y) = 0 := by
    rw [map_sub, smul_sub, sub_add_sub_comm, hxy, sub_self]
  have := h2 (x - y)
  rw [h0, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
