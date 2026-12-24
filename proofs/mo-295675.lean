import OMAStatements.S_mo_295675

open OMA.S_mo_295675 Matrix
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_295675.main := by
  intro m n _ _ _ _ A B X Y
  have htrace : Matrix.trace (Xᴴ * X) =
      Complex.ofRealHom (∑ i : m × n, ∑ j : m × n, Complex.normSq (X j i)) := by
    rw [map_sum]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact Complex.normSq_eq_conj_mul_self.symm
  have hnonneg (i : m × n) : 0 ≤ ∑ j : m × n, Complex.normSq (X j i) :=
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg (X j i)
  have hre : (Matrix.trace (Xᴴ * X)).re =
      ∑ i : m × n, ∑ j : m × n, Complex.normSq (X j i) := by
    rw [htrace]
    exact Complex.ofReal_re _
  refine ⟨Matrix.trace_kronecker A B, Matrix.conjTranspose_kronecker A B,
    Matrix.trace_mul_comm X Y, ?_, ?_, ?_⟩
  · rw [hre]
    exact Finset.sum_nonneg fun i _ ↦ hnonneg i
  · rw [htrace]
    exact Complex.ofReal_im _
  · constructor
    · intro hz
      have hs := hre.symm.trans (congrArg Complex.re hz)
      rw [Complex.zero_re] at hs
      have hcol := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hnonneg i)).mp hs
      ext j i
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Complex.normSq_nonneg (X k i))).mp
          (hcol i (Finset.mem_univ i)) j (Finset.mem_univ j))
    · rintro rfl
      simp
