import OMAStatements.S_arxiv_2606_09096

open OMA.S_arxiv_2606_09096 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  set w : ℂ := z + (Real.pi : ℂ) * n / a with hw
  have hint : ∀ x : ℝ, intervalMode a n x * Complex.exp (Complex.I * z * x) =
      Complex.exp ((Complex.I * w) * x) := by
    intro x
    unfold intervalMode
    rw [← Complex.exp_add]
    congr 1
    rw [hw]; ring
  simp only [hint]
  split_ifs with h0
  · rw [h0]
    simp only [mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    rw [Complex.real_smul]
    push_cast
    ring
  · have hc : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero h0
    rw [integral_exp_mul_complex hc]
    have hy : (a : ℂ) * z + n * (Real.pi : ℂ) = a * w := by
      rw [hw]; field_simp
    rw [hy, Complex.two_sin]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring_nf
