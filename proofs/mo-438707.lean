import OMAStatements.S_mo_438707

-- Problem: Trace inner product on Hermitian matrices and PSD cone (MathOverflow 438707)
-- Upstream: statements/mo-438707.lean (declaration OMA.S_mo_438707.main)
-- Credit: @yhay81

open scoped ComplexOrder in
open OMA.S_mo_438707 in
theorem OMA.solution : type_of% @OMA.S_mo_438707.main := by
  intro N A B C c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.trace_mul_comm]
  · rw [add_mul, Matrix.trace_add, Complex.add_re]
  · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · intro hA
    have htr : (A * A).trace.re =
        ∑ i : Fin N, ∑ j : Fin N, ((A i j).re ^ 2 + (A i j).im ^ 2) := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : A j i = star (A i j) := by
        have h := congrFun (congrFun hA j) i
        simpa [Matrix.conjTranspose_apply] using h.symm
      rw [hij, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [htr]
    constructor
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    · constructor
      · intro h0
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          Finset.sum_nonneg fun j _ => by positivity)] at h0
        ext i j
        have hi := h0 i (Finset.mem_univ i)
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)] at hi
        have hij := hi j (Finset.mem_univ j)
        have hre : (A i j).re = 0 := by nlinarith [sq_nonneg (A i j).re, sq_nonneg (A i j).im]
        have him : (A i j).im = 0 := by nlinarith [sq_nonneg (A i j).re, sq_nonneg (A i j).im]
        exact Complex.ext hre him
      · rintro rfl
        simp
  · intro hA hB
    exact hA.add hB
  · intro hA hc
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, hA.1]
    · have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * ((c : ℂ) • A) i j * xj) =
          (c : ℂ) * (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) := by
        simp only [Finsupp.mul_sum, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      exact mul_nonneg (by rw [Complex.le_def]; simp [hc]) (hA.2 x)
