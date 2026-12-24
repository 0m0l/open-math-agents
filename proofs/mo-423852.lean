import OMAStatements.S_mo_423852
/- References:
Mathlib contributors, Mathlib4, Hermitian spectral theorem, Gaussian integrals and linear change of variables, https://github.com/leanprover-community/mathlib4
-/

open MeasureTheory Finset Matrix
open scoped BigOperators
namespace Gaussian423852

lemma centered_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-x ^ 2)) := by
  simpa only [Real.rpow_natCast, neg_mul, one_mul] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) (s := (n : ℝ))
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)))

lemma gamma_half_nat (j : ℕ) :
    Real.Gamma ((j : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * (∏ i ∈ range j, (2 * (i : ℝ) + 1)) / 2 ^ j := by
  induction j with
  | zero => simpa using Real.Gamma_one_half_eq
  | succ j ih =>
    rw [Nat.cast_succ, show (j : ℝ) + 1 + 1 / 2 = ((j : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity), ih, prod_range_succ, pow_succ]
    ring

lemma centered_even (j : ℕ) :
    (∫ x : ℝ, x ^ (2 * j) * Real.exp (-x ^ 2)) =
      Real.sqrt Real.pi * (∏ i ∈ range j, (2 * (i : ℝ) + 1)) / 2 ^ j := by
  let f : ℝ → ℝ := fun x => x ^ (2 * j) * Real.exp (-x ^ 2)
  have hneg (x : ℝ) : f (-x) = f x := by
    dsimp [f]
    simp [pow_mul]
  have hhalf : (∫ x in Set.Ioi (0 : ℝ), f x) =
      1 / 2 * Real.Gamma ((j : ℝ) + 1 / 2) := by
    have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * j : ℕ))
      (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
    rw [show (((2 * j : ℕ) : ℝ) + 1) / 2 = (j : ℝ) + 1 / 2 by push_cast; ring] at h
    simpa only [f, Real.rpow_natCast, Real.rpow_two] using h
  change (∫ x, f x) = _
  have hcomp := integral_comp_neg_Ioi (0 : ℝ) f
  simp only [neg_zero, hneg] at hcomp
  have hsplit : (∫ x in Set.Ioi (0 : ℝ), f x) + (∫ x in Set.Iic (0 : ℝ), f x) =
      ∫ x, f x := by
    simpa only [Set.compl_Ioi] using integral_add_compl
      (μ := (volume : Measure ℝ)) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
      (show Integrable f from centered_integrable (2 * j))
  rw [← hsplit, ← hcomp]
  rw [hhalf, ← gamma_half_nat]
  ring

lemma centered_odd (j : ℕ) :
    (∫ x : ℝ, x ^ (2 * j + 1) * Real.exp (-x ^ 2)) = 0 := by
  let f : ℝ → ℝ := fun x => x ^ (2 * j + 1) * Real.exp (-x ^ 2)
  have hneg (x : ℝ) : f (-x) = -f x := by
    dsimp [f]
    simp [pow_succ, show (-x) ^ (2 * j) = x ^ (2 * j) by simp [pow_mul]]
  have h := integral_neg_eq_self f (volume : Measure ℝ)
  simp_rw [hneg] at h
  rw [integral_neg] at h
  change (∫ x, f x) = 0
  linarith


lemma sum_even_terms (f : ℕ → ℝ) (h : ∀ j, f (2 * j + 1) = 0) (m : ℕ) :
    ∑ k ∈ range (2 * m + 1), f k = ∑ j ∈ range (m + 1), f (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      sum_range_succ, sum_range_succ (n := 2 * m + 1), h, add_zero, ih,
      sum_range_succ (n := m + 1)]
    rw [Nat.mul_succ]

lemma shifted_pow_expand (n : ℕ) (c x : ℝ) :
    (x + c / 2) ^ n * Real.exp (-(x + c / 2) ^ 2 + c * (x + c / 2)) =
    Real.exp (c ^ 2 / 4) * (∑ k ∈ range (n + 1),
      ((n.choose k : ℝ) * (c / 2) ^ (n - k)) * (x ^ k * Real.exp (-x ^ 2))) := by
  rw [show -(x + c / 2) ^ 2 + c * (x + c / 2) = c ^ 2 / 4 + (-x ^ 2) by ring,
    Real.exp_add, add_pow, sum_mul, mul_sum]
  apply sum_congr rfl
  intro k _
  ring

lemma shifted_integrable (n : ℕ) (c : ℝ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-x ^ 2 + c * x)) := by
  let f : ℝ → ℝ := fun x => x ^ n * Real.exp (-x ^ 2 + c * x)
  have hp := measurePreserving_add_right (volume : Measure ℝ) (c / 2)
  apply (hp.integrable_comp_emb (MeasurableEquiv.addRight (c / 2)).measurableEmbedding).mp
  change Integrable (fun x : ℝ => (x + c / 2) ^ n *
    Real.exp (-(x + c / 2) ^ 2 + c * (x + c / 2)))
  simp_rw [shifted_pow_expand]
  exact (integrable_finsetSum _ fun k _ =>
    (centered_integrable k).const_mul ((n.choose k : ℝ) * (c / 2) ^ (n - k))).const_mul _

lemma shifted_even (m : ℕ) (c : ℝ) :
    (∫ x : ℝ, x ^ (2 * m) * Real.exp (-x ^ 2 + c * x)) =
      OMA.S_mo_423852.gaussianMomentEven m c := by
  let f : ℝ → ℝ := fun x => x ^ (2 * m) * Real.exp (-x ^ 2 + c * x)
  change (∫ x, f x) = _
  rw [← integral_add_right_eq_self f (c / 2)]
  dsimp only [f]
  simp_rw [shifted_pow_expand]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ =>
    (centered_integrable k).const_mul (((2 * m).choose k : ℝ) * (c / 2) ^ (2 * m - k)))]
  simp_rw [integral_const_mul]
  rw [sum_even_terms _ (fun j => by rw [centered_odd, mul_zero])]
  simp_rw [centered_even]
  unfold OMA.S_mo_423852.gaussianMomentEven
  simp only [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← Nat.mul_sub_left_distrib]
  ring


lemma congr_mul (A B M : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).transpose * M * (A * B) = B.transpose * (A.transpose * M * A) * B := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

lemma diagonalize {M : Matrix (Fin 2) (Fin 2) ℝ} (hm : M.IsHermitian) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ, U.transpose * U = 1 ∧
      U.transpose * M * U = Matrix.diagonal hm.eigenvalues := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := hm.eigenvectorUnitary
  have hs : star U = U.transpose := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨U, ?_, ?_⟩
  · rw [← hs]
    exact Unitary.coe_star_mul_self hm.eigenvectorUnitary
  · have h := hm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    change star U * M * star (star U) = _ at h
    rw [star_star, hs, RCLike.ofReal_real_eq_id] at h
    exact h

lemma simultaneous (G F : Matrix (Fin 2) (Fin 2) ℝ)
    (hg : G.PosDef) (hf : F.IsSymm) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      P.transpose * G * P = 1 ∧ P.transpose * F * P = Matrix.diagonal lam := by
  obtain ⟨U, -, hu⟩ := diagonalize hg.isHermitian
  let d : Fin 2 → ℝ := fun i => (Real.sqrt (hg.isHermitian.eigenvalues i))⁻¹
  let D := Matrix.diagonal d
  let A := U * D
  have ha : A.transpose * G * A = 1 := by
    dsimp only [A, D]
    have ht : (Matrix.diagonal d).transpose = Matrix.diagonal d := by
      ext i k
      by_cases h : i = k
      · subst k; simp
      · simp [Matrix.diagonal, h, Ne.symm h]
    rw [congr_mul, hu, ht, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    have hp := hg.eigenvalues_pos i
    have hr := Real.sq_sqrt hp.le
    have hn := (Real.sqrt_pos.2 hp).ne'
    change d i * hg.isHermitian.eigenvalues i * d i = 1
    dsimp [d]
    field_simp
    nlinarith
  have hb : (A.transpose * F * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      show F.transpose = F from hf, Matrix.mul_assoc]
  obtain ⟨V, hv, hd⟩ := diagonalize hb
  refine ⟨A * V, hb.eigenvalues, ?_, ?_⟩
  · rwa [congr_mul, ha, mul_one]
  · rwa [congr_mul]



lemma change_variables {P G : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.transpose * G * P = 1)
    (f : (Fin 2 → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, f x) = (1 / Real.sqrt G.det) * ∫ y, f (P.mulVec y) := by
  have hd := congrArg Matrix.det hP
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  have hn : P.det ≠ 0 := by
    intro hz
    simp [hz] at hd
  have hg : G.det = (P.det⁻¹) ^ 2 := by
    field_simp
    nlinarith only [hd]
  have hs : Real.sqrt G.det = |P.det⁻¹| := by rw [hg, Real.sqrt_sq_eq_abs]
  have hpos : Real.sqrt G.det ≠ 0 := by rw [hs]; simp [hn]
  have hm : Measurable (Matrix.toLin' P) :=
    (Matrix.toLin' P).continuous_of_finiteDimensional.measurable
  have hc : (∫ y, f (P.mulVec y)) = Real.sqrt G.det * ∫ x, f x := by
    change (∫ y, f ((Matrix.toLin' P) y)) = _
    rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hn,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, hs]
  rw [hc, ← mul_assoc, one_div_mul_cancel hpos, one_mul]

lemma dot_transpose_mul (P : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ) :
    dotProduct (P.mulVec x) y = dotProduct x (P.transpose.mulVec y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma quad_congr (P M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    dotProduct (P.mulVec x) (M.mulVec (P.mulVec x)) =
      dotProduct x ((P.transpose * M * P).mulVec x) := by
  rw [dot_transpose_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

lemma quad_diagonal (d x : Fin 2 → ℝ) :
    dotProduct x ((Matrix.diagonal d).mulVec x) =
      d 0 * (x 0) ^ 2 + d 1 * (x 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  ring


lemma diagonal_integral (lam c : Fin 2 → ℝ) (n : ℕ) :
    (∫ x : Fin 2 → ℝ, (lam 0 * (x 0)^2 + lam 1 * (x 1)^2)^n *
      Real.exp (-(x 0)^2 - (x 1)^2 + (x 0 * c 0 + x 1 * c 1))) =
    ∑ k ∈ range (n + 1),
      (n.choose k : ℝ) * (lam 0)^k * (lam 1)^(n - k) *
      OMA.S_mo_423852.gaussianMomentEven k (c 0) *
      OMA.S_mo_423852.gaussianMomentEven (n - k) (c 1) := by
  let a (k : ℕ) : ℝ := (n.choose k : ℝ) * (lam 0)^k * (lam 1)^(n - k)
  let g (k : ℕ) : Fin 2 → ℝ → ℝ :=
    ![fun u => u^(2 * k) * Real.exp (-u^2 + c 0 * u),
      fun u => u^(2 * (n - k)) * Real.exp (-u^2 + c 1 * u)]
  let t (k : ℕ) (x : Fin 2 → ℝ) : ℝ := ∏ i, g k i (x i)
  have he (x : Fin 2 → ℝ) :
      (lam 0 * (x 0)^2 + lam 1 * (x 1)^2)^n *
        Real.exp (-(x 0)^2 - (x 1)^2 + (x 0 * c 0 + x 1 * c 1)) =
      ∑ k ∈ range (n + 1), a k * t k x := by
    rw [show -(x 0)^2 - (x 1)^2 + (x 0 * c 0 + x 1 * c 1) =
        (-(x 0)^2 + c 0 * x 0) + (-(x 1)^2 + c 1 * x 1) by ring,
      Real.exp_add, add_pow, sum_mul]
    apply sum_congr rfl
    intro k _
    simp only [a, t, Fin.prod_univ_two]
    change _ = a k * (((x 0)^(2 * k) * Real.exp (-(x 0)^2 + c 0 * x 0)) *
      ((x 1)^(2 * (n - k)) * Real.exp (-(x 1)^2 + c 1 * x 1)))
    dsimp only [a]
    rw [pow_mul, pow_mul, mul_pow, mul_pow]
    ring
  simp_rw [he]
  have hgi (k : ℕ) (i : Fin 2) : Integrable (g k i) := by
    fin_cases i
    · exact shifted_integrable _ _
    · exact shifted_integrable _ _
  rw [integral_finsetSum _ (fun k _ => ?_)]
  · apply sum_congr rfl
    intro k _
    rw [integral_const_mul]
    have ht : (∫ x, t k x) = ∏ i, ∫ u, g k i u := by
      simpa only [t, ← volume_pi] using
        integral_fintype_prod_eq_prod (g k) (μ := fun _ => (volume : Measure ℝ))
    rw [ht, Fin.prod_univ_two]
    change a k * ((∫ u : ℝ, u ^ (2 * k) * Real.exp (-u ^ 2 + c 0 * u)) *
      (∫ u : ℝ, u ^ (2 * (n - k)) * Real.exp (-u ^ 2 + c 1 * u))) = _
    rw [shifted_even, shifted_even]
    simp only [a, mul_assoc]
  · apply Integrable.const_mul
    simpa only [t, ← volume_pi] using Integrable.fintype_prod (hgi k)

end Gaussian423852

theorem OMA.solution : type_of% @OMA.S_mo_423852.main := by
  intro G F hG hF
  refine ⟨Gaussian423852.simultaneous G F hG hF, ?_⟩
  intro P lam h n hPG hPF
  let f : (Fin 2 → ℝ) → ℝ := fun x =>
    (dotProduct x (F.mulVec x)) ^ n *
      Real.exp (-dotProduct x (G.mulVec x) + dotProduct x h)
  change (∫ x, f x) = _
  have hf : Measurable f := by
    dsimp [f, Matrix.mulVec, dotProduct]
    fun_prop
  rw [Gaussian423852.change_variables hPG f hf]
  congr 1
  have hx (x : Fin 2 → ℝ) :
      f (P.mulVec x) = (lam 0 * (x 0)^2 + lam 1 * (x 1)^2)^n *
        Real.exp (-(x 0)^2 - (x 1)^2 +
          (x 0 * (P.transpose.mulVec h) 0 + x 1 * (P.transpose.mulVec h) 1)) := by
    dsimp only [f]
    rw [Gaussian423852.quad_congr, Gaussian423852.quad_congr, hPF, hPG,
      Gaussian423852.dot_transpose_mul, Gaussian423852.quad_diagonal,
      ← Matrix.diagonal_one, Gaussian423852.quad_diagonal]
    simp only [one_mul, dotProduct, Fin.sum_univ_two]
    ring_nf
  simp_rw [hx]
  exact Gaussian423852.diagonal_integral lam (P.transpose.mulVec h) n
