import OMAStatements.S_mo_295675

-- Problem: Tensor product of traces of von Neumann algebras (MathOverflow 295675)
-- Proves multiplicativity, *-compatibility, traciality, positivity, and faithfulness
-- of the matrix trace on M_m(ℂ) ⊗ M_n(ℂ) ≅ M_{m × n}(ℂ).

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_295675.main := by
  intro m n _ _ _ _ A B X Y
  have htrace_kron :
      Matrix.trace (Matrix.kronecker A B) = Matrix.trace A * Matrix.trace B := by
    simp only [Matrix.trace, Matrix.diag, Matrix.kronecker, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hconj_kron : (Matrix.kronecker A B)ᴴ = Matrix.kronecker Aᴴ Bᴴ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
      star_mul, mul_comm]
  have htracial : Matrix.trace (X * Y) = Matrix.trace (Y * X) :=
    Matrix.trace_mul_comm X Y
  have hre_eq : (Matrix.trace (Xᴴ * X)).re =
      ∑ i : m × n, ∑ j : m × n, ((X j i).re ^ 2 + (X j i).im ^ 2) := by
    change Complex.reAddGroupHom (Matrix.trace (Xᴴ * X)) = _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ((starRingEnd ℂ) (X j i) * X j i).re = _
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have him_eq : (Matrix.trace (Xᴴ * X)).im = 0 := by
    change Complex.imAddGroupHom (Matrix.trace (Xᴴ * X)) = 0
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum, Complex.star_def]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    change ((starRingEnd ℂ) (X j i) * X j i).im = 0
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hnonneg : 0 ≤ (Matrix.trace (Xᴴ * X)).re := by
    rw [hre_eq]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hfaithful : Matrix.trace (Xᴴ * X) = 0 ↔ X = 0 := by
    constructor
    · intro h
      have hre0 : ∑ i : m × n, ∑ j : m × n, ((X j i).re ^ 2 + (X j i).im ^ 2) = 0 := by
        rw [← hre_eq, h, Complex.zero_re]
      have h1 : ∀ i : m × n, ∑ j : m × n, ((X j i).re ^ 2 + (X j i).im ^ 2) = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
          Finset.sum_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hre0
        exact fun i => this i (Finset.mem_univ i)
      ext j i
      simp only [Matrix.zero_apply]
      have h2 : (X j i).re ^ 2 + (X j i).im ^ 2 = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).mp (h1 i)
        exact this j (Finset.mem_univ j)
      have h2' := (add_eq_zero_iff_of_nonneg (sq_nonneg (X j i).re) (sq_nonneg (X j i).im)).mp h2
      have hre_z : (X j i).re = 0 := sq_eq_zero_iff.mp h2'.1
      have him_z : (X j i).im = 0 := sq_eq_zero_iff.mp h2'.2
      exact Complex.ext hre_z him_z
    · rintro rfl
      simp
  exact ⟨htrace_kron, hconj_kron, htracial, hnonneg, him_eq, hfaithful⟩
