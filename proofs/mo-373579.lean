import OMAStatements.S_mo_373579

open MeasureTheory Set
open scoped ContDiff Topology

namespace OMA.S_mo_373579

private theorem swap_sq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    swap ι * swap ι = 1 := by
  unfold swap
  rw [← Matrix.permMatrix_mul]
  have h : (Equiv.prodComm ι ι : Equiv.Perm (ι × ι)) * Equiv.prodComm ι ι = 1 := by
    apply Equiv.ext
    intro p
    rfl
  rw [h, Matrix.permMatrix_one]

private theorem twist_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (TensorMatrix ι)ˣ) :
    twist F * swap ι * (↑(F⁻¹) : TensorMatrix ι) = swap ι := by
  unfold twist
  rw [mul_assoc (swap ι * (F : TensorMatrix ι)), swap_sq, mul_one, mul_assoc,
    Units.mul_inv, mul_one]

private theorem swapPower_jump {ι : Type*} [DecidableEq ι] (q : ℂ) :
    (swapPower q⁻¹ - swapPower q : TensorMatrix ι) = (-(q - q⁻¹)) • swap ι := by
  unfold swapPower
  rw [inv_inv, add_comm q⁻¹ q, add_sub_add_left_eq_sub, ← sub_smul]
  congr 1
  ring

private theorem inverseR_jump {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℂ) (F : (TensorMatrix ι)ˣ) :
    twist F * swapPower q⁻¹ * (↑(F⁻¹) : TensorMatrix ι) -
      twist F * swapPower q * (↑(F⁻¹) : TensorMatrix ι) =
        (-(q - q⁻¹)) • swap ι := by
  rw [← sub_mul, ← mul_sub, swapPower_jump,
    Matrix.mul_smul, Matrix.smul_mul, twist_swap]

-- The null singleton can be assigned any value in the locally integrable representative.
private theorem derivative_of_step {g : ℝ → ℂ} {l r : ℂ} {y : ℝ}
    (hl : ∀ x < y, g x = l) (hr : ∀ x > y, g x = r)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    -(∫ x : ℝ, deriv φ x • g x) = φ y • (r - l) := by
  have hi : Integrable (deriv φ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  let left : ℝ → ℂ := (Iic y).indicator (fun x => deriv φ x • l)
  let right : ℝ → ℂ := (Ioi y).indicator (fun x => deriv φ x • r)
  have hleft : Integrable left := (hi.smul_const l).indicator measurableSet_Iic
  have hright : Integrable right := (hi.smul_const r).indicator measurableSet_Ioi
  have hne : ∀ᵐ x : ℝ, x ≠ y := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      (measure_singleton y : volume ({y} : Set ℝ) = 0)
  have heq : (fun x => deriv φ x • g x) =ᵐ[volume] fun x => left x + right x := by
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [left, right, hl x h, h.le, not_lt_of_ge h.le]
    · simp [left, right, hr x h, h, not_le_of_gt h]
  rw [integral_congr_ae heq, integral_add hleft hright]
  change -( (∫ x, left x) + ∫ x, right x) = _
  simp only [left, right, integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
    integral_smul_const, hc.integral_Iic_deriv_eq hφ, hc.integral_Ioi_deriv_eq hφ]
  rw [smul_sub, neg_smul]
  abel

private theorem exact_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℂ) (F : (TensorMatrix ι)ˣ) (y : ℝ) (i j : ι × ι)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    derivativePairing q F y i j φ = φ y • ((-(q - q⁻¹)) * swap ι i j) := by
  let left : TensorMatrix ι := twist F * swapPower q * (↑(F⁻¹) : TensorMatrix ι)
  let right : TensorMatrix ι := twist F * swapPower q⁻¹ * (↑(F⁻¹) : TensorMatrix ι)
  have hstep : derivativePairing q F y i j φ = φ y • (right i j - left i j) :=
    derivative_of_step (g := fun x => inverseR q F (x - y) i j) (y := y)
      (fun x hx => by simp [left, inverseR, sub_neg.mpr hx])
      (fun x hx => by simp [right, inverseR, not_lt.mpr (sub_nonneg.mpr hx.le), sub_pos.mpr hx])
      (hφ.of_le (by simp)) hc
  rw [hstep]
  exact congrArg (fun c : ℂ => φ y • c)
    (congrArg (fun M : TensorMatrix ι => M i j) (inverseR_jump q F))

private theorem unit_phase_coefficients_ne {θ : ℝ}
    (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi) (hne : θ ≠ 0) :
    let q := Complex.exp ((θ : ℂ) * Complex.I);
    -(q - q⁻¹) ≠ -2 * Complex.log q := by
  dsimp only
  have hzre : ((θ : ℂ) * Complex.I).re = 0 := by simp
  have hzim : ((θ : ℂ) * Complex.I).im = θ := by simp
  have hlog : Complex.log (Complex.exp ((θ : ℂ) * Complex.I)) = (θ : ℂ) * Complex.I :=
    Complex.log_exp (by simpa only [hzim] using hlo) (by simpa only [hzim] using hhi)
  intro heq
  rw [hlog, ← Complex.exp_neg] at heq
  have him := congrArg Complex.im heq
  simp [Complex.exp_im, hzre, hzim, Complex.mul_im, Real.sin_neg] at him
  have hsin : Real.sin θ = θ := by linarith
  rcases lt_or_gt_of_ne hne with h | h
  · have hneg := Real.sin_lt (neg_pos.mpr h)
    rw [Real.sin_neg, hsin] at hneg
    exact (lt_irrefl _ hneg)
  · exact (ne_of_lt (Real.sin_lt h)) hsin

private theorem derivative_fails_at_unit_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi) (hne : θ ≠ 0)
    (F : (TensorMatrix ι)ˣ) (y : ℝ) (a b : ι) :
    let q := Complex.exp ((θ : ℂ) * Complex.I)
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      derivativePairing q F y (a, b) (b, a) φ ≠
        φ y • ((-2 * Complex.log q) * swap ι (a, b) (b, a)) := by
  obtain ⟨φ, _, hc, hφ, _, hvalue⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Filter.univ_mem : (univ : Set ℝ) ∈ 𝓝 y)
  refine ⟨φ, hφ, hc, ?_⟩
  rw [exact_derivative _ _ _ _ _ hφ hc, hvalue, one_smul, one_smul]
  have hswap : swap ι (a, b) (b, a) = 1 := by
    simp [swap, Equiv.Perm.permMatrix, PEquiv.toMatrix]
  simpa only [hswap, mul_one] using unit_phase_coefficients_ne hlo hhi hne

-- In the logarithmic parameter the exact coefficient has derivative −2 at zero.
end OMA.S_mo_373579

open OMA.S_mo_373579 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373579.main) := by
  intro h
  let θ : ℝ := Real.pi / 3
  let q := Complex.exp ((θ : ℂ) * Complex.I)
  have hpos : 0 < θ := div_pos Real.pi_pos (by norm_num)
  have hlo : -Real.pi < θ := lt_trans (neg_lt_zero.mpr Real.pi_pos) hpos
  have hhi : θ ≤ Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
  obtain ⟨φ, hφ, hc, hfail⟩ := derivative_fails_at_unit_phase
    hlo hhi (ne_of_gt hpos) (1 : (TensorMatrix (Fin 2))ˣ) 0 0 1
  exact hfail (h (Fin 2) q (Complex.exp_ne_zero _) 1 0 (0, 1) (1, 0) φ hφ hc)
