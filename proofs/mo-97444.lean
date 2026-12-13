import OMAStatements.S_mo_97444

open MeasureTheory
open scoped BigOperators

namespace OMA.P_mo_97444

open OMA.S_mo_97444

noncomputable instance instMeasurableSpaceSquare (n : ℕ) : MeasurableSpace (Square n) :=
  OMA.S_mo_97444.matrixMeasurable n

instance instBorelSpaceSquare (n : ℕ) :
    @BorelSpace (Square n) _ (OMA.S_mo_97444.matrixMeasurable n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))

instance instBorelSpaceSquareProd (n : ℕ) :
    @BorelSpace (Square n × Square n) _
      (@Prod.instMeasurableSpace _ _ (OMA.S_mo_97444.matrixMeasurable n)
        (OMA.S_mo_97444.matrixMeasurable n)) :=
  inferInstanceAs (BorelSpace ((Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ)))

/-! Section 1: Unitary matrices, Frobenius norm, and bilinear bound -/

lemma isUnitary_one (n : ℕ) : IsUnitary (1 : Square n) := by
  unfold IsUnitary
  simp

lemma isUnitary_mul_conjTranspose {n : ℕ} {U : Square n} (hU : IsUnitary U) :
    U * U.conjTranspose = 1 :=
  mul_eq_one_comm.mp hU

lemma isUnitary_conjTranspose {n : ℕ} {U : Square n} (hU : IsUnitary U) :
    IsUnitary U.conjTranspose := by
  unfold IsUnitary
  rw [Matrix.conjTranspose_conjTranspose]
  exact isUnitary_mul_conjTranspose hU

lemma isUnitary_transpose {n : ℕ} {U : Square n} (hU : IsUnitary U) :
    IsUnitary U.transpose := by
  unfold IsUnitary
  have h1 : U.transpose.conjTranspose * U.transpose = (U * U.conjTranspose).transpose := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, mul_comm]
  rw [h1, isUnitary_mul_conjTranspose hU, Matrix.transpose_one]

lemma isUnitary_mul {n : ℕ} {U V : Square n} (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (U * V) := by
  unfold IsUnitary at *
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose, hU,
    Matrix.one_mul, hV]

lemma isUnitary_neg_one (n : ℕ) : IsUnitary (-1 : Square n) := by
  unfold IsUnitary
  simp

lemma isUnitary_I_smul_one (n : ℕ) : IsUnitary (Complex.I • (1 : Square n)) := by
  unfold IsUnitary
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · simp

lemma frobenius_nonneg {n : ℕ} (X : Square n) : 0 ≤ frobenius X :=
  Real.sqrt_nonneg _

lemma frobenius_sq {n : ℕ} (X : Square n) :
    frobenius X ^ 2 = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  unfold S_mo_97444.frobenius
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

lemma frobenius_transpose {n : ℕ} (X : Square n) :
    frobenius X.transpose = frobenius X := by
  unfold S_mo_97444.frobenius
  congr 1
  rw [Finset.sum_comm]
  rfl

lemma frobenius_sq_eq_trace {n : ℕ} (X : Square n) :
    ((frobenius X ^ 2 : ℝ) : ℂ) = (X.conjTranspose * X).trace := by
  rw [frobenius_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

lemma frobenius_mul_left_unitary {n : ℕ} {U X : Square n} (hU : IsUnitary U) :
    frobenius (U * X) = frobenius X := by
  have hsq : frobenius (U * X) ^ 2 = frobenius X ^ 2 := by
    apply Complex.ofReal_injective
    rw [frobenius_sq_eq_trace, frobenius_sq_eq_trace]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose, hU,
      Matrix.one_mul]
  nlinarith [frobenius_nonneg (U * X), frobenius_nonneg X]

lemma frobenius_mul_right_unitary {n : ℕ} {X V : Square n} (hV : IsUnitary V) :
    frobenius (X * V) = frobenius X := by
  rw [← frobenius_transpose, Matrix.transpose_mul,
    frobenius_mul_left_unitary (isUnitary_transpose hV), frobenius_transpose]

lemma frobenius_mul_le {n : ℕ} (X Y : Square n) :
    frobenius (X * Y) ≤ frobenius X * frobenius Y := by
  have hsq : frobenius (X * Y) ^ 2 ≤ (frobenius X * frobenius Y) ^ 2 := by
    rw [mul_pow, frobenius_sq, frobenius_sq, frobenius_sq]
    have h1 : ∀ i j : Fin n, ‖(X * Y) i j‖ ^ 2 ≤
        (∑ k, ‖X i k‖ ^ 2) * (∑ k, ‖Y k j‖ ^ 2) := by
      intro i j
      calc ‖(X * Y) i j‖ ^ 2
          = ‖∑ k, X i k * Y k j‖ ^ 2 := by rfl
        _ ≤ (∑ k, ‖X i k * Y k j‖) ^ 2 := by
            gcongr
            exact norm_sum_le _ _
        _ = (∑ k, ‖X i k‖ * ‖Y k j‖) ^ 2 := by simp_rw [norm_mul]
        _ ≤ (∑ k, ‖X i k‖ ^ 2) * (∑ k, ‖Y k j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    calc ∑ i, ∑ j, ‖(X * Y) i j‖ ^ 2
        ≤ ∑ i, ∑ j, (∑ k, ‖X i k‖ ^ 2) * (∑ k, ‖Y k j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = (∑ i, ∑ k, ‖X i k‖ ^ 2) * (∑ j, ∑ k, ‖Y k j‖ ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i, ∑ k, ‖X i k‖ ^ 2) * (∑ k, ∑ j, ‖Y k j‖ ^ 2) := by
          congr 1; exact Finset.sum_comm
  nlinarith [frobenius_nonneg (X * Y), mul_nonneg (frobenius_nonneg X) (frobenius_nonneg Y)]

lemma frobenius_add_le {n : ℕ} (X Y : Square n) :
    frobenius (X + Y) ≤ frobenius X + frobenius Y := by
  have hsq : frobenius (X + Y) ^ 2 ≤ (frobenius X + frobenius Y) ^ 2 := by
    have h1 : ∑ i, ∑ j, ‖(X + Y) i j‖ ^ 2 ≤
        ∑ i, ∑ j, (‖X i j‖ ^ 2 + 2 * (‖X i j‖ * ‖Y i j‖) + ‖Y i j‖ ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have htri : ‖(X + Y) i j‖ ≤ ‖X i j‖ + ‖Y i j‖ := norm_add_le (X i j) (Y i j)
      nlinarith [norm_nonneg ((X + Y) i j), norm_nonneg (X i j), norm_nonneg (Y i j)]
    have hcs : (∑ i, ∑ j, ‖X i j‖ * ‖Y i j‖) ≤ frobenius X * frobenius Y := by
      have hcs2 : (∑ p : Fin n × Fin n, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖) ^ 2 ≤
          (∑ p : Fin n × Fin n, ‖X p.1 p.2‖ ^ 2) * (∑ p : Fin n × Fin n, ‖Y p.1 p.2‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin n × Fin n => ‖X p.1 p.2‖)
          (fun p : Fin n × Fin n => ‖Y p.1 p.2‖)
      simp only [Fintype.sum_prod_type] at hcs2
      rw [← frobenius_sq, ← frobenius_sq] at hcs2
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ =>
          Finset.sum_nonneg (s := Finset.univ) fun j _ =>
          mul_nonneg (norm_nonneg (X i j)) (norm_nonneg (Y i j)),
        mul_nonneg (frobenius_nonneg X) (frobenius_nonneg Y)]
    simp only [Finset.sum_add_distrib] at h1
    have h2 : (∑ i : Fin n, ∑ j : Fin n, 2 * (‖X i j‖ * ‖Y i j‖)) =
        2 * ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ * ‖Y i j‖ := by
      simp_rw [← Finset.mul_sum]
    rw [h2, ← frobenius_sq (X + Y), ← frobenius_sq X, ← frobenius_sq Y] at h1
    nlinarith [h1, hcs]
  nlinarith [frobenius_nonneg (X + Y), frobenius_nonneg X, frobenius_nonneg Y]

lemma frobenius_smul {n : ℕ} (c : ℂ) (X : Square n) :
    frobenius (c • X) = ‖c‖ * frobenius X := by
  have hsq : frobenius (c • X) ^ 2 = (‖c‖ * frobenius X) ^ 2 := by
    rw [mul_pow, frobenius_sq, frobenius_sq]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  nlinarith [frobenius_nonneg (c • X), mul_nonneg (norm_nonneg c) (frobenius_nonneg X)]

lemma frobenius_neg {n : ℕ} (X : Square n) : frobenius (-X) = frobenius X := by
  unfold S_mo_97444.frobenius
  simp

lemma bilinear_eq_sum {n : ℕ} (X Y U V : Square n) :
    bilinear X Y U V = ∑ j, ∑ l, (U.transpose * X * V) j l * Y j l := by
  unfold bilinear
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma bilinear_eq_trace {n : ℕ} (X Y U V : Square n) :
    bilinear X Y U V = (U.transpose * X * V * Y.transpose).trace := by
  rw [bilinear_eq_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

lemma norm_bilinear_le {n : ℕ} (X Y U V : Square n) (hU : IsUnitary U) (hV : IsUnitary V) :
    ‖bilinear X Y U V‖ ≤ frobenius X * frobenius Y := by
  rw [bilinear_eq_sum]
  set M := U.transpose * X * V
  have hM : frobenius M = frobenius X := by
    dsimp [M]
    rw [frobenius_mul_right_unitary hV, frobenius_mul_left_unitary (isUnitary_transpose hU)]
  have hcs : (∑ j, ∑ l, ‖M j l‖ * ‖Y j l‖) ≤ frobenius M * frobenius Y := by
    have h2 : (∑ p : Fin n × Fin n, ‖M p.1 p.2‖ * ‖Y p.1 p.2‖) ^ 2 ≤
        (∑ p : Fin n × Fin n, ‖M p.1 p.2‖ ^ 2) * (∑ p : Fin n × Fin n, ‖Y p.1 p.2‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : Fin n × Fin n => ‖M p.1 p.2‖)
        (fun p : Fin n × Fin n => ‖Y p.1 p.2‖)
    simp only [Fintype.sum_prod_type] at h2
    rw [← frobenius_sq, ← frobenius_sq] at h2
    nlinarith [Finset.sum_nonneg (s := Finset.univ) fun j _ =>
        Finset.sum_nonneg (s := Finset.univ) fun l _ =>
        mul_nonneg (norm_nonneg (M j l)) (norm_nonneg (Y j l)),
      mul_nonneg (frobenius_nonneg M) (frobenius_nonneg Y)]
  calc ‖∑ j, ∑ l, M j l * Y j l‖
      ≤ ∑ j, ‖∑ l, M j l * Y j l‖ := norm_sum_le _ _
    _ ≤ ∑ j, ∑ l, ‖M j l * Y j l‖ := Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ = ∑ j, ∑ l, ‖M j l‖ * ‖Y j l‖ := by simp_rw [norm_mul]
    _ ≤ frobenius M * frobenius Y := hcs
    _ = frobenius X * frobenius Y := by rw [hM]

lemma norm_trace_le_frobenius_mul {n : ℕ} (A B : Square n) :
    ‖(A * B).trace‖ ≤ frobenius A * frobenius B := by
  have h := norm_bilinear_le A B.transpose 1 1 (isUnitary_one n) (isUnitary_one n)
  rw [bilinear_eq_trace, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_transpose, frobenius_transpose] at h
  exact h

/-! Section 2: Mean zero of bilinear form -/

lemma continuous_bilinear_left {n : ℕ} (X Y V : Square n) :
    Continuous (fun U : Square n => bilinear X Y U V) := by
  unfold bilinear
  fun_prop

lemma continuous_bilinear_diag {n : ℕ} (X Y : Square n) :
    Continuous (fun U : Square n => bilinear X Y U U) := by
  unfold bilinear
  fun_prop

lemma continuous_bilinear_pair {n : ℕ} (X Y : Square n) :
    Continuous (fun p : Square n × Square n => bilinear X Y p.1 p.2) := by
  unfold bilinear
  fun_prop

lemma integral_bilinear_left_eq_zero {n : ℕ} (μ : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (X Y V : Square n) :
    ∫ U, bilinear X Y U V ∂μ = 0 := by
  have hmeas : Measurable (fun U : Square n => (-1 : Square n) * U) :=
    (continuous_const.mul continuous_id).measurable
  have hmap : μ.map (fun U : Square n => (-1 : Square n) * U) = μ :=
    hμ.2 (-1) (isUnitary_neg_one n)
  have h1 : ∫ U, bilinear X Y U V ∂μ = ∫ U, bilinear X Y ((-1 : Square n) * U) V ∂μ := by
    conv_lhs => rw [← hmap]
    exact integral_map hmeas.aemeasurable (continuous_bilinear_left X Y V).aestronglyMeasurable
  have h2 : ∀ U : Square n, bilinear X Y ((-1 : Square n) * U) V = -bilinear X Y U V := by
    intro U
    rw [bilinear_eq_trace, bilinear_eq_trace]
    simp [Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg]
  simp_rw [h2, integral_neg] at h1
  have h3 : (2 : ℂ) * ∫ U, bilinear X Y U V ∂μ = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

lemma integral_bilinear_diag_eq_zero {n : ℕ} (μ : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (X Y : Square n) :
    ∫ U, bilinear X Y U U ∂μ = 0 := by
  let W : Square n := Complex.I • (1 : Square n)
  have hmeas : Measurable (fun U : Square n => W * U) :=
    (continuous_const.mul continuous_id).measurable
  have hmap : μ.map (fun U : Square n => W * U) = μ :=
    hμ.2 W (isUnitary_I_smul_one n)
  have h1 : ∫ U, bilinear X Y U U ∂μ = ∫ U, bilinear X Y (W * U) (W * U) ∂μ := by
    conv_lhs => rw [← hmap]
    exact integral_map hmeas.aemeasurable (continuous_bilinear_diag X Y).aestronglyMeasurable
  have h2 : ∀ U : Square n, bilinear X Y (W * U) (W * U) = -bilinear X Y U U := by
    intro U
    rw [bilinear_eq_trace, bilinear_eq_trace]
    have hWU : W * U = Complex.I • U := by
      dsimp [W]; rw [Matrix.smul_mul, Matrix.one_mul]
    simp only [hWU, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.I_mul_I, Matrix.trace_smul, smul_eq_mul, neg_one_mul]
  simp_rw [h2, integral_neg] at h1
  have h3 : (2 : ℂ) * ∫ U, bilinear X Y U U ∂μ = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

lemma measurableSet_unitary_pair (n : ℕ) :
    MeasurableSet {p : Square n × Square n | IsUnitary p.1 ∧ IsUnitary p.2} := by
  have hc1 : Continuous (fun p : Square n × Square n => p.1.conjTranspose * p.1) := by
    unfold Matrix.conjTranspose
    fun_prop
  have hc2 : Continuous (fun p : Square n × Square n => p.2.conjTranspose * p.2) := by
    unfold Matrix.conjTranspose
    fun_prop
  exact (isClosed_eq hc1 continuous_const).measurableSet.inter
    (isClosed_eq hc2 continuous_const).measurableSet

lemma ae_unitary_prod {n : ℕ} (μ ν : Measure (Square n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHaar μ) (hν : IsHaar ν) :
    ∀ᵐ p : Square n × Square n ∂(μ.prod ν), IsUnitary p.1 ∧ IsUnitary p.2 := by
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_unitary_pair n)).mpr
    (hμ.1.mono fun U hU => hν.1.mono fun V hV => ⟨hU, hV⟩)

lemma ae_unitary_couple {n : ℕ} (μ ν : Measure (Square n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHaar μ) (hν : IsHaar ν) (same : Bool) :
    ∀ᵐ p : Square n × Square n ∂(couple μ ν same), IsUnitary p.1 ∧ IsUnitary p.2 := by
  cases same
  · exact ae_unitary_prod μ ν hμ hν
  · dsimp [couple]
    have hmeas : Measurable (fun U : Square n => (U, U)) :=
      (continuous_id.prodMk continuous_id).measurable
    exact (ae_map_iff hmeas.aemeasurable (measurableSet_unitary_pair n)).mpr
      (hμ.1.mono fun U hU => ⟨hU, hU⟩)

lemma isProbabilityMeasure_couple {n : ℕ} (μ ν : Measure (Square n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (same : Bool) :
    IsProbabilityMeasure (couple μ ν same) := by
  cases same
  · dsimp [couple]; infer_instance
  · dsimp [couple]
    have hmeas : Measurable (fun U : Square n => (U, U)) :=
      (continuous_id.prodMk continuous_id).measurable
    exact Measure.isProbabilityMeasure_map hmeas.aemeasurable

lemma integrable_bilinear_pair {n : ℕ} (μ ν : Measure (Square n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHaar μ) (hν : IsHaar ν) (X Y : Square n) :
    Integrable (fun p : Square n × Square n => bilinear X Y p.1 p.2) (μ.prod ν) := by
  refine Integrable.of_bound (continuous_bilinear_pair X Y).aestronglyMeasurable
    (frobenius X * frobenius Y) ?_
  exact (ae_unitary_prod μ ν hμ hν).mono fun p hp => norm_bilinear_le X Y p.1 p.2 hp.1 hp.2

lemma integral_bilinear_couple_eq_zero {n : ℕ} (μ ν : Measure (Square n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHaar μ) (hν : IsHaar ν) (X Y : Square n) (same : Bool) :
    ∫ p, bilinear X Y p.1 p.2 ∂(couple μ ν same) = 0 := by
  cases same
  · dsimp [couple]
    rw [integral_prod_symm _ (integrable_bilinear_pair μ ν hμ hν X Y)]
    simp_rw [integral_bilinear_left_eq_zero μ hμ X Y]
    simp
  · dsimp [couple]
    have hmeas : Measurable (fun U : Square n => (U, U)) :=
      (continuous_id.prodMk continuous_id).measurable
    rw [integral_map hmeas.aemeasurable (continuous_bilinear_pair X Y).aestronglyMeasurable]
    exact integral_bilinear_diag_eq_zero μ hμ X Y

/-! Section 3: Explicit unitary rotations and integration by parts -/

noncomputable def rotMat {n : ℕ} (r : ℝ) (P Q : Square n) (ε : ℝ) : Square n :=
  1 + ((Real.cos (r * ε) - 1 : ℝ) : ℂ) • P + ((Real.sin (r * ε) : ℝ) : ℂ) • Q

structure RotGen (n : ℕ) where
  r : ℝ
  P : Square n
  Q : Square n
  hP_adj : P.conjTranspose = P
  hQ_adj : Q.conjTranspose = -Q
  hPP : P * P = P
  hPQ : P * Q = Q
  hQP : Q * P = Q
  hQQ : Q * Q = -P

lemma rotMat_conjTranspose {n : ℕ} (g : RotGen n) (ε : ℝ) :
    (rotMat g.r g.P g.Q ε).conjTranspose = rotMat g.r g.P g.Q (-ε) := by
  unfold rotMat
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, g.hP_adj, g.hQ_adj]
  simp only [star_trivial, Complex.star_def, Complex.conj_ofReal, mul_neg,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, smul_neg, neg_smul]

lemma isUnitary_rotMat {n : ℕ} (g : RotGen n) (ε : ℝ) :
    IsUnitary (rotMat g.r g.P g.Q ε) := by
  unfold IsUnitary
  rw [rotMat_conjTranspose]
  unfold rotMat
  set c : ℂ := ((Real.cos (g.r * ε) - 1 : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (g.r * ε) : ℝ) : ℂ)
  have hc : ((Real.cos (g.r * -ε) - 1 : ℝ) : ℂ) = c := by simp [c, mul_neg, Real.cos_neg]
  have hs : ((Real.sin (g.r * -ε) : ℝ) : ℂ) = -s := by simp [s, mul_neg, Real.sin_neg]
  rw [hc, hs, neg_smul]
  have hexp :
      (1 + c • g.P + -(s • g.Q)) * (1 + c • g.P + s • g.Q) =
        1 + (2 * c + c * c + s * s) • g.P := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, g.hPP, g.hPQ, g.hQP, g.hQQ, smul_neg]
    module
  rw [hexp]
  have htrig : 2 * c + c * c + s * s = 0 := by
    dsimp [c, s]
    norm_cast
    have hcs := Real.cos_sq_add_sin_sq (g.r * ε)
    nlinarith
  rw [htrig, zero_smul, add_zero]

lemma rotMat_neg_mul {n : ℕ} (g : RotGen n) (ε : ℝ) :
    rotMat g.r g.P g.Q (-ε) * rotMat g.r g.P g.Q ε = 1 := by
  rw [← rotMat_conjTranspose]
  exact isUnitary_rotMat g ε

lemma ibp_rotMat_eps {n : ℕ} (μ : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (g : RotGen n) (f : Square n → ℝ)
    (hf_cont : Continuous f) (B : ℝ) (hf_bound : ∀ U, IsUnitary U → |f U| ≤ B)
    (θ ε : ℝ) (hε : ε ≠ 0) :
    ∫ U, ((f U - f (rotMat g.r g.P g.Q ε * U)) / ε) *
        ((Real.exp (θ * f U) - Real.exp (θ * f (rotMat g.r g.P g.Q ε * U))) / ε) ∂μ =
      ∫ U, ((2 * f U - f (rotMat g.r g.P g.Q ε * U) - f (rotMat g.r g.P g.Q (-ε) * U)) / ε ^ 2) *
        Real.exp (θ * f U) ∂μ := by
  let W := rotMat g.r g.P g.Q ε
  let W' := rotMat g.r g.P g.Q (-ε)
  have hW : IsUnitary W := isUnitary_rotMat g ε
  have hW' : IsUnitary W' := isUnitary_rotMat g (-ε)
  have hWW' : W' * W = 1 := rotMat_neg_mul g ε
  have hcont_mul : ∀ M : Square n, Continuous (fun U : Square n => M * U) :=
    fun M => continuous_const.mul continuous_id
  have hint_prod : ∀ (M₁ M₂ : Square n), IsUnitary M₁ → IsUnitary M₂ →
      Integrable (fun U : Square n => f (M₁ * U) * Real.exp (θ * f (M₂ * U))) μ := by
    intro M₁ M₂ hM₁ hM₂
    have hcont : Continuous (fun U : Square n => f (M₁ * U) * Real.exp (θ * f (M₂ * U))) :=
      (hf_cont.comp (hcont_mul M₁)).mul
        (Real.continuous_exp.comp (continuous_const.mul (hf_cont.comp (hcont_mul M₂))))
    refine Integrable.of_bound hcont.aestronglyMeasurable (B * Real.exp (|θ| * B)) ?_
    refine hμ.1.mono fun U hU => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |f (M₁ * U)| ≤ B := hf_bound _ (isUnitary_mul hM₁ hU)
    have h2 : |f (M₂ * U)| ≤ B := hf_bound _ (isUnitary_mul hM₂ hU)
    have h3 : θ * f (M₂ * U) ≤ |θ| * B := by
      calc θ * f (M₂ * U) ≤ |θ * f (M₂ * U)| := le_abs_self _
        _ = |θ| * |f (M₂ * U)| := abs_mul _ _
        _ ≤ |θ| * B := mul_le_mul_of_nonneg_left h2 (abs_nonneg θ)
    exact mul_le_mul h1 (Real.exp_le_exp.mpr h3) (le_of_lt (Real.exp_pos _))
      (le_trans (abs_nonneg _) h1)
  have h1 : Integrable (fun U => f (1 * U) * Real.exp (θ * f (1 * U))) μ :=
    hint_prod 1 1 (isUnitary_one n) (isUnitary_one n)
  have h2 : Integrable (fun U => f (W * U) * Real.exp (θ * f (W * U))) μ :=
    hint_prod W W hW hW
  have h3 : Integrable (fun U => f (1 * U) * Real.exp (θ * f (W * U))) μ :=
    hint_prod 1 W (isUnitary_one n) hW
  have h4 : Integrable (fun U => f (W * U) * Real.exp (θ * f (1 * U))) μ :=
    hint_prod W 1 hW (isUnitary_one n)
  have h5 : Integrable (fun U => f (W' * U) * Real.exp (θ * f (1 * U))) μ :=
    hint_prod W' 1 hW' (isUnitary_one n)
  simp only [Matrix.one_mul] at h1 h3 h4 h5
  have hshift1 : ∫ U, f (W * U) * Real.exp (θ * f (W * U)) ∂μ =
      ∫ U, f U * Real.exp (θ * f U) ∂μ := by
    have hcont : Continuous (fun U : Square n => f U * Real.exp (θ * f U)) :=
      hf_cont.mul (Real.continuous_exp.comp (continuous_const.mul hf_cont))
    have hmeas : Measurable (fun U : Square n => W * U) := (hcont_mul W).measurable
    conv_rhs => rw [← hμ.2 W hW]
    exact (integral_map hmeas.aemeasurable hcont.aestronglyMeasurable).symm
  have hshift2 : ∫ U, f U * Real.exp (θ * f (W * U)) ∂μ =
      ∫ U, f (W' * U) * Real.exp (θ * f U) ∂μ := by
    have hcont : Continuous (fun U : Square n => f (W' * U) * Real.exp (θ * f U)) :=
      (hf_cont.comp (hcont_mul W')).mul (Real.continuous_exp.comp (continuous_const.mul hf_cont))
    have hmeas : Measurable (fun U : Square n => W * U) := (hcont_mul W).measurable
    have hm := integral_map (μ := μ) (f := fun U : Square n => f (W' * U) * Real.exp (θ * f U))
      hmeas.aemeasurable hcont.aestronglyMeasurable
    rw [hμ.2 W hW] at hm
    rw [hm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [← Matrix.mul_assoc, hWW', Matrix.one_mul]
  have hLHS :
      (fun U : Square n =>
        ((f U - f (W * U)) / ε) * ((Real.exp (θ * f U) - Real.exp (θ * f (W * U))) / ε)) =
      fun U : Square n =>
        (ε ^ 2)⁻¹ * (f U * Real.exp (θ * f U) + f (W * U) * Real.exp (θ * f (W * U)) -
          f U * Real.exp (θ * f (W * U)) - f (W * U) * Real.exp (θ * f U)) := by
    ext U; field_simp [hε]; ring
  have hRHS :
      (fun U : Square n =>
        ((2 * f U - f (W * U) - f (W' * U)) / ε ^ 2) * Real.exp (θ * f U)) =
      fun U : Square n =>
        (ε ^ 2)⁻¹ * (f U * Real.exp (θ * f U) + f U * Real.exp (θ * f U) -
          f (W' * U) * Real.exp (θ * f U) - f (W * U) * Real.exp (θ * f U)) := by
    ext U; field_simp [hε]; ring
  change ∫ U, ((f U - f (W * U)) / ε) * ((Real.exp (θ * f U) - Real.exp (θ * f (W * U))) / ε) ∂μ =
      ∫ U, ((2 * f U - f (W * U) - f (W' * U)) / ε ^ 2) * Real.exp (θ * f U) ∂μ
  rw [hLHS, hRHS, integral_const_mul, integral_const_mul]
  congr 1
  have h12 : Integrable (fun U => f U * Real.exp (θ * f U) + f (W * U) * Real.exp (θ * f (W * U))) μ :=
    h1.add h2
  have h123 : Integrable (fun U => f U * Real.exp (θ * f U) + f (W * U) * Real.exp (θ * f (W * U)) -
      f U * Real.exp (θ * f (W * U))) μ := h12.sub h3
  have h11 : Integrable (fun U => f U * Real.exp (θ * f U) + f U * Real.exp (θ * f U)) μ :=
    h1.add h1
  have h115 : Integrable (fun U => f U * Real.exp (θ * f U) + f U * Real.exp (θ * f U) -
      f (W' * U) * Real.exp (θ * f U)) μ := h11.sub h5
  rw [integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2]
  rw [integral_sub h115 h4, integral_sub h11 h5, integral_add h1 h1]
  rw [hshift1, hshift2]

lemma one_sub_cos_le_sq {x : ℝ} : 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have hc := Real.cos_two_mul' (x / 2)
    have hs := Real.cos_sq_add_sin_sq (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at hc
    nlinarith
  rw [h1]
  refine ⟨by positivity, ?_⟩
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith

lemma abs_exp_sub_exp_le {θ B u v : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |Real.exp (θ * u) - Real.exp (θ * v)| ≤ |θ| * Real.exp (|θ| * B) * |u - v| := by
  have hB : 0 ≤ B := le_trans (abs_nonneg u) hu
  have hconv : Convex ℝ (Set.Icc (-B) B) := convex_Icc (-B) B
  have hderiv : ∀ x ∈ Set.Icc (-B) B,
      HasDerivAt (fun t => Real.exp (θ * t)) (θ * Real.exp (θ * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => θ * t) θ x := by
      simpa using (hasDerivAt_id x).const_mul θ
    simpa [mul_comm] using h1.exp
  have hbound : ∀ x ∈ Set.Icc (-B) B, ‖θ * Real.exp (θ * x)‖ ≤ |θ| * Real.exp (|θ| * B) := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hxB : |x| ≤ B := abs_le.mpr hx
    have hθx : θ * x ≤ |θ| * B := by
      calc θ * x ≤ |θ * x| := le_abs_self _
        _ = |θ| * |x| := abs_mul _ _
        _ ≤ |θ| * B := mul_le_mul_of_nonneg_left hxB (abs_nonneg θ)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hθx) (abs_nonneg θ)
  have hlip := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hderiv x hx).hasDerivWithinAt) hbound
    (abs_le.mp hv) (abs_le.mp hu)
  simpa [Real.norm_eq_abs, mul_comm, mul_left_comm, mul_assoc] using hlip

lemma tendsto_one_sub_cos_div_sq (r : ℝ) :
    Filter.Tendsto (fun m : ℕ => (1 - Real.cos (r * ((m : ℝ) + 1)⁻¹)) / ((m : ℝ) + 1)⁻¹ ^ 2)
      Filter.atTop (nhds (r ^ 2 / 2)) := by
  by_cases hr : r = 0
  · subst hr; simp
  have hε : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have harg : Filter.Tendsto (fun m : ℕ => r * ((m : ℝ) + 1)⁻¹ / 2) Filter.atTop
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun m => ?_⟩
    · have h0 : r * 0 / 2 = 0 := by ring
      rw [← h0]
      exact ((hε.const_mul r).div_const 2)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
      exact div_ne_zero (mul_ne_zero hr (inv_ne_zero hm)) (by norm_num)
  have hsin_slope : Filter.Tendsto (fun t : ℝ => Real.sin t / t) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [Real.sin_zero, sub_zero, div_eq_inv_mul] using h
  have hsin_m : Filter.Tendsto
      (fun m : ℕ => Real.sin (r * ((m : ℝ) + 1)⁻¹ / 2) / (r * ((m : ℝ) + 1)⁻¹ / 2))
      Filter.atTop (nhds 1) := hsin_slope.comp harg
  have hsq : Filter.Tendsto
      (fun m : ℕ => (r ^ 2 / 2) *
        (Real.sin (r * ((m : ℝ) + 1)⁻¹ / 2) / (r * ((m : ℝ) + 1)⁻¹ / 2)) ^ 2)
      Filter.atTop (nhds (r ^ 2 / 2)) := by
    simpa using (hsin_m.pow 2).const_mul (r ^ 2 / 2)
  refine hsq.congr fun m => ?_
  have hm : ((m : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hc : 1 - Real.cos (r * ((m : ℝ) + 1)⁻¹) = 2 * Real.sin (r * ((m : ℝ) + 1)⁻¹ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (r * ((m : ℝ) + 1)⁻¹ / 2)
    have h2 := Real.cos_sq_add_sin_sq (r * ((m : ℝ) + 1)⁻¹ / 2)
    have h3 : 2 * (r * ((m : ℝ) + 1)⁻¹ / 2) = r * ((m : ℝ) + 1)⁻¹ := by ring
    rw [h3] at h1
    nlinarith
  rw [hc]
  field_simp [hr, hm]

lemma tendsto_sin_div (r : ℝ) :
    Filter.Tendsto (fun m : ℕ => Real.sin (r * ((m : ℝ) + 1)⁻¹) / ((m : ℝ) + 1)⁻¹)
      Filter.atTop (nhds r) := by
  have hε : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Filter.Eventually.of_forall fun m => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact inv_ne_zero (by positivity)⟩
  have hd : HasDerivAt (fun t : ℝ => Real.sin (r * t)) r 0 := by
    have h1 : HasDerivAt (fun t : ℝ => r * t) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
    simpa [mul_zero, Real.cos_zero, mul_one] using h1.sin
  have hslope := hd.tendsto_slope_zero
  simpa [Function.comp_def, zero_add, mul_zero, Real.sin_zero, sub_zero, div_eq_inv_mul] using
    hslope.comp hε

lemma ibp_rotMat_limit {n : ℕ} (μ : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (g : RotGen n)
    (f a₁ a₂ a₃ a₄ a₅ : Square n → ℝ)
    (hf_cont : Continuous f)
    (ha₁_cont : Continuous a₁) (ha₂_cont : Continuous a₂) (ha₃_cont : Continuous a₃)
    (ha₄_cont : Continuous a₄) (ha₅_cont : Continuous a₅)
    (B C : ℝ) (hC : 0 ≤ C)
    (hf_bound : ∀ U, IsUnitary U → |f U| ≤ B)
    (ha₁_bound : ∀ U, IsUnitary U → |a₁ U| ≤ C)
    (ha₂_bound : ∀ U, IsUnitary U → |a₂ U| ≤ C)
    (ha₃_bound : ∀ U, IsUnitary U → |a₃ U| ≤ C)
    (ha₄_bound : ∀ U, IsUnitary U → |a₄ U| ≤ C)
    (ha₅_bound : ∀ U, IsUnitary U → |a₅ U| ≤ C)
    (hexpand : ∀ (U : Square n) (ε : ℝ),
      f (rotMat g.r g.P g.Q ε * U) =
        f U + (Real.cos (g.r * ε) - 1) * a₁ U + Real.sin (g.r * ε) * a₂ U +
          (Real.cos (g.r * ε) - 1) ^ 2 * a₃ U +
          (Real.cos (g.r * ε) - 1) * Real.sin (g.r * ε) * a₄ U +
          Real.sin (g.r * ε) ^ 2 * a₅ U)
    (θ : ℝ) :
    ∫ U, (g.r ^ 2 * (a₁ U - 2 * a₅ U)) * Real.exp (θ * f U) ∂μ =
      θ * ∫ U, (g.r * a₂ U) ^ 2 * Real.exp (θ * f U) ∂μ := by
  let ε : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  have hε_pos : ∀ m, 0 < ε m := fun m => inv_pos.mpr (by positivity)
  have hε_ne : ∀ m, ε m ≠ 0 := fun m => ne_of_gt (hε_pos m)
  have hε_le_one : ∀ m, ε m ≤ 1 := fun m => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hε_tendsto : Filter.Tendsto ε Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let F_L : ℕ → Square n → ℝ := fun m U =>
    ((f U - f (rotMat g.r g.P g.Q (ε m) * U)) / ε m) *
      ((Real.exp (θ * f U) - Real.exp (θ * f (rotMat g.r g.P g.Q (ε m) * U))) / ε m)
  let F_R : ℕ → Square n → ℝ := fun m U =>
    ((2 * f U - f (rotMat g.r g.P g.Q (ε m) * U) - f (rotMat g.r g.P g.Q (-(ε m)) * U)) /
      ε m ^ 2) * Real.exp (θ * f U)
  have heq_m : ∀ m, ∫ U, F_L m U ∂μ = ∫ U, F_R m U ∂μ := fun m =>
    ibp_rotMat_eps μ hμ g f hf_cont B hf_bound θ (ε m) (hε_ne m)
  have hB : 0 ≤ B := by
    have h1 := hf_bound 1 (isUnitary_one n)
    exact le_trans (abs_nonneg _) h1
  -- Pointwise formula for F_R
  have hFR_eq : ∀ m U, F_R m U =
      (2 * ((1 - Real.cos (g.r * ε m)) / ε m ^ 2) * a₁ U -
        2 * (((1 - Real.cos (g.r * ε m)) / ε m) ^ 2) * a₃ U -
        2 * ((Real.sin (g.r * ε m) / ε m) ^ 2) * a₅ U) * Real.exp (θ * f U) := by
    intro m U
    dsimp [F_R]
    rw [hexpand U (ε m), hexpand U (-(ε m))]
    simp only [mul_neg, Real.cos_neg, Real.sin_neg]
    have hm := hε_ne m
    field_simp [hm]
    ring
  -- Dominated convergence for F_R
  let boundR : Square n → ℝ := fun _ =>
    (g.r ^ 2 * C + g.r ^ 4 * C + 2 * g.r ^ 2 * C) * Real.exp (|θ| * B)
  have hFR_tendsto : Filter.Tendsto (fun m => ∫ U, F_R m U ∂μ) Filter.atTop
      (nhds (∫ U, (g.r ^ 2 * (a₁ U - 2 * a₅ U)) * Real.exp (θ * f U) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence boundR ?_ (integrable_const _) ?_ ?_
    · intro m
      have hcont : Continuous (F_R m) := by
        dsimp [F_R]
        have hm1 : Continuous (fun U : Square n => rotMat g.r g.P g.Q (ε m) * U) :=
          continuous_const.mul continuous_id
        have hm2 : Continuous (fun U : Square n => rotMat g.r g.P g.Q (-(ε m)) * U) :=
          continuous_const.mul continuous_id
        exact ((((continuous_const.mul hf_cont).sub (hf_cont.comp hm1)).sub
          (hf_cont.comp hm2)).div_const _).mul
          (Real.continuous_exp.comp (continuous_const.mul hf_cont))
      exact hcont.aestronglyMeasurable
    · intro m
      refine hμ.1.mono fun U hU => ?_
      rw [hFR_eq m U, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcos := one_sub_cos_le_sq (x := g.r * ε m)
      have hsin : |Real.sin (g.r * ε m)| ≤ |g.r * ε m| := Real.abs_sin_le_abs
      have hm_pos := hε_pos m
      have hm_le := hε_le_one m
      have hc1 : |(1 - Real.cos (g.r * ε m)) / ε m ^ 2| ≤ g.r ^ 2 / 2 := by
        rw [abs_of_nonneg (div_nonneg hcos.1 (sq_nonneg _))]
        rw [div_le_iff₀ (sq_pos_of_pos hm_pos)]
        have : (g.r * ε m) ^ 2 / 2 = g.r ^ 2 / 2 * ε m ^ 2 := by ring
        linarith [hcos.2]
      have hc2 : |((1 - Real.cos (g.r * ε m)) / ε m) ^ 2| ≤ g.r ^ 4 / 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        have hstep : (1 - Real.cos (g.r * ε m)) / ε m ≤ g.r ^ 2 / 2 * ε m := by
          rw [div_le_iff₀ hm_pos]
          have : (g.r * ε m) ^ 2 / 2 = g.r ^ 2 / 2 * ε m * ε m := by ring
          linarith [hcos.2]
        have hstep2 : (1 - Real.cos (g.r * ε m)) / ε m ≤ g.r ^ 2 / 2 := by
          calc (1 - Real.cos (g.r * ε m)) / ε m ≤ g.r ^ 2 / 2 * ε m := hstep
            _ ≤ g.r ^ 2 / 2 * 1 := mul_le_mul_of_nonneg_left hm_le (by positivity)
            _ = g.r ^ 2 / 2 := mul_one _
        have hsq : ((1 - Real.cos (g.r * ε m)) / ε m) ^ 2 ≤ (g.r ^ 2 / 2) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hcos.1 (le_of_lt hm_pos)) hstep2 2
        nlinarith [sq_nonneg g.r]
      have hs1 : |(Real.sin (g.r * ε m) / ε m) ^ 2| ≤ g.r ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_div, abs_of_pos hm_pos]
        have hstep : |Real.sin (g.r * ε m)| / ε m ≤ |g.r| := by
          rw [div_le_iff₀ hm_pos]
          simpa [abs_mul, abs_of_pos hm_pos] using hsin
        have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (le_of_lt hm_pos)) hstep 2
        simpa [sq_abs] using hsq
      have hA1 : |2 * ((1 - Real.cos (g.r * ε m)) / ε m ^ 2) * a₁ U| ≤ g.r ^ 2 * C := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have := mul_le_mul hc1 (ha₁_bound U hU) (abs_nonneg _) (by positivity)
        linarith
      have hA3 : |2 * ((1 - Real.cos (g.r * ε m)) / ε m) ^ 2 * a₃ U| ≤ g.r ^ 4 * C := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have := mul_le_mul hc2 (ha₃_bound U hU) (abs_nonneg _) (by positivity)
        linarith
      have hA5 : |2 * (Real.sin (g.r * ε m) / ε m) ^ 2 * a₅ U| ≤ 2 * g.r ^ 2 * C := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have := mul_le_mul hs1 (ha₅_bound U hU) (abs_nonneg _) (by positivity)
        linarith
      have htri : |2 * ((1 - Real.cos (g.r * ε m)) / ε m ^ 2) * a₁ U -
          2 * ((1 - Real.cos (g.r * ε m)) / ε m) ^ 2 * a₃ U -
          2 * (Real.sin (g.r * ε m) / ε m) ^ 2 * a₅ U| ≤
          g.r ^ 2 * C + g.r ^ 4 * C + 2 * g.r ^ 2 * C := by
        calc |2 * ((1 - Real.cos (g.r * ε m)) / ε m ^ 2) * a₁ U -
              2 * ((1 - Real.cos (g.r * ε m)) / ε m) ^ 2 * a₃ U -
              2 * (Real.sin (g.r * ε m) / ε m) ^ 2 * a₅ U|
            ≤ |2 * ((1 - Real.cos (g.r * ε m)) / ε m ^ 2) * a₁ U -
              2 * ((1 - Real.cos (g.r * ε m)) / ε m) ^ 2 * a₃ U| +
              |2 * (Real.sin (g.r * ε m) / ε m) ^ 2 * a₅ U| := abs_sub _ _
          _ ≤ |2 * ((1 - Real.cos (g.r * ε m)) / ε m ^ 2) * a₁ U| +
              |2 * ((1 - Real.cos (g.r * ε m)) / ε m) ^ 2 * a₃ U| +
              |2 * (Real.sin (g.r * ε m) / ε m) ^ 2 * a₅ U| := by
                gcongr; exact abs_sub _ _
          _ ≤ g.r ^ 2 * C + g.r ^ 4 * C + 2 * g.r ^ 2 * C := by linarith
      have hexp : Real.exp (θ * f U) ≤ Real.exp (|θ| * B) := by
        apply Real.exp_le_exp.mpr
        calc θ * f U ≤ |θ * f U| := le_abs_self _
          _ = |θ| * |f U| := abs_mul _ _
          _ ≤ |θ| * B := mul_le_mul_of_nonneg_left (hf_bound U hU) (abs_nonneg θ)
      exact mul_le_mul htri hexp (le_of_lt (Real.exp_pos _)) (by positivity)
    · refine Filter.Eventually.of_forall fun U => ?_
      have h1 : Filter.Tendsto (fun m => (1 - Real.cos (g.r * ε m)) / ε m ^ 2)
          Filter.atTop (nhds (g.r ^ 2 / 2)) := tendsto_one_sub_cos_div_sq g.r
      have h2 : Filter.Tendsto (fun m => (1 - Real.cos (g.r * ε m)) / ε m)
          Filter.atTop (nhds 0) := by
        have hmul := h1.mul hε_tendsto
        rw [mul_zero] at hmul
        refine hmul.congr fun m => ?_
        have hm := hε_ne m
        field_simp [hm]
      have h3 : Filter.Tendsto (fun m => Real.sin (g.r * ε m) / ε m)
          Filter.atTop (nhds g.r) := tendsto_sin_div g.r
      have hlim : Filter.Tendsto (fun m => F_R m U) Filter.atTop
          (nhds ((2 * (g.r ^ 2 / 2) * a₁ U - 2 * 0 ^ 2 * a₃ U - 2 * g.r ^ 2 * a₅ U) *
            Real.exp (θ * f U))) := by
        simp_rw [hFR_eq]
        exact ((((h1.const_mul 2).mul_const (a₁ U)).sub
          (((h2.pow 2).const_mul 2).mul_const (a₃ U))).sub
          (((h3.pow 2).const_mul 2).mul_const (a₅ U))).mul_const _
      have hring : (2 * (g.r ^ 2 / 2) * a₁ U - 2 * 0 ^ 2 * a₃ U - 2 * g.r ^ 2 * a₅ U) *
          Real.exp (θ * f U) = (g.r ^ 2 * (a₁ U - 2 * a₅ U)) * Real.exp (θ * f U) := by ring
      rwa [hring] at hlim
  -- Dominated convergence for F_L
  let K : ℝ := (g.r ^ 2 / 2 + |g.r| + g.r ^ 4 / 4 + g.r ^ 2 / 2 * |g.r| + g.r ^ 2) * C
  let boundL : Square n → ℝ := fun _ => |θ| * Real.exp (|θ| * B) * K ^ 2
  have hFL_tendsto : Filter.Tendsto (fun m => ∫ U, F_L m U ∂μ) Filter.atTop
      (nhds (∫ U, (θ * (g.r * a₂ U) ^ 2 * Real.exp (θ * f U)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence boundL ?_ (integrable_const _) ?_ ?_
    · intro m
      have hcont : Continuous (F_L m) := by
        dsimp [F_L]
        have hm1 : Continuous (fun U : Square n => rotMat g.r g.P g.Q (ε m) * U) :=
          continuous_const.mul continuous_id
        exact ((hf_cont.sub (hf_cont.comp hm1)).div_const _).mul
          (((Real.continuous_exp.comp (continuous_const.mul hf_cont)).sub
            (Real.continuous_exp.comp (continuous_const.mul (hf_cont.comp hm1)))).div_const _)
      exact hcont.aestronglyMeasurable
    · intro m
      refine hμ.1.mono fun U hU => ?_
      dsimp [F_L]
      have hm_pos := hε_pos m
      have hm_le := hε_le_one m
      have hWU : IsUnitary (rotMat g.r g.P g.Q (ε m) * U) :=
        isUnitary_mul (isUnitary_rotMat g (ε m)) hU
      have hdiff_le : |(f U - f (rotMat g.r g.P g.Q (ε m) * U)) / ε m| ≤ K := by
        rw [hexpand U (ε m)]
        have hcos := one_sub_cos_le_sq (x := g.r * ε m)
        have hcos_abs : |Real.cos (g.r * ε m) - 1| ≤ g.r ^ 2 / 2 * ε m ^ 2 := by
          rw [abs_sub_comm, abs_of_nonneg hcos.1]
          have : (g.r * ε m) ^ 2 / 2 = g.r ^ 2 / 2 * ε m ^ 2 := by ring
          linarith [hcos.2]
        have hsin_abs : |Real.sin (g.r * ε m)| ≤ |g.r| * ε m := by
          simpa [abs_mul, abs_of_pos hm_pos] using Real.abs_sin_le_abs (x := g.r * ε m)
        have hrew : f U - (f U + (Real.cos (g.r * ε m) - 1) * a₁ U +
            Real.sin (g.r * ε m) * a₂ U + (Real.cos (g.r * ε m) - 1) ^ 2 * a₃ U +
            (Real.cos (g.r * ε m) - 1) * Real.sin (g.r * ε m) * a₄ U +
            Real.sin (g.r * ε m) ^ 2 * a₅ U) =
          -((Real.cos (g.r * ε m) - 1) * a₁ U + Real.sin (g.r * ε m) * a₂ U +
            (Real.cos (g.r * ε m) - 1) ^ 2 * a₃ U +
            (Real.cos (g.r * ε m) - 1) * Real.sin (g.r * ε m) * a₄ U +
            Real.sin (g.r * ε m) ^ 2 * a₅ U) := by ring
        rw [hrew, abs_div, abs_neg, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
        have h1 : |(Real.cos (g.r * ε m) - 1) * a₁ U| ≤ (g.r ^ 2 / 2 * C) * ε m := by
          rw [abs_mul]
          have hε2 : ε m ^ 2 ≤ ε m := by nlinarith
          calc |Real.cos (g.r * ε m) - 1| * |a₁ U|
              ≤ (g.r ^ 2 / 2 * ε m ^ 2) * C :=
                mul_le_mul hcos_abs (ha₁_bound U hU) (abs_nonneg _) (by positivity)
            _ ≤ (g.r ^ 2 / 2 * ε m) * C := by gcongr
            _ = (g.r ^ 2 / 2 * C) * ε m := by ring
        have h2 : |Real.sin (g.r * ε m) * a₂ U| ≤ (|g.r| * C) * ε m := by
          rw [abs_mul]
          calc |Real.sin (g.r * ε m)| * |a₂ U|
              ≤ (|g.r| * ε m) * C :=
                mul_le_mul hsin_abs (ha₂_bound U hU) (abs_nonneg _) (by positivity)
            _ = (|g.r| * C) * ε m := by ring
        have h3 : |(Real.cos (g.r * ε m) - 1) ^ 2 * a₃ U| ≤ (g.r ^ 4 / 4 * C) * ε m := by
          rw [abs_mul, abs_pow]
          have hsq : |Real.cos (g.r * ε m) - 1| ^ 2 ≤ (g.r ^ 2 / 2 * ε m ^ 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcos_abs 2
          have hε4 : ε m ^ 4 ≤ ε m := by
            have hε2 : ε m ^ 2 ≤ ε m := by nlinarith
            nlinarith [sq_nonneg (ε m)]
          calc |Real.cos (g.r * ε m) - 1| ^ 2 * |a₃ U|
              ≤ (g.r ^ 2 / 2 * ε m ^ 2) ^ 2 * C :=
                mul_le_mul hsq (ha₃_bound U hU) (abs_nonneg _) (by positivity)
            _ = (g.r ^ 4 / 4 * C) * ε m ^ 4 := by ring
            _ ≤ (g.r ^ 4 / 4 * C) * ε m := by gcongr
        have h4 : |(Real.cos (g.r * ε m) - 1) * Real.sin (g.r * ε m) * a₄ U| ≤
            (g.r ^ 2 / 2 * |g.r| * C) * ε m := by
          rw [abs_mul, abs_mul]
          have hε3 : ε m ^ 3 ≤ ε m := by
            have hε2 : ε m ^ 2 ≤ ε m := by nlinarith
            nlinarith [sq_nonneg (ε m)]
          have hprod : |Real.cos (g.r * ε m) - 1| * |Real.sin (g.r * ε m)| ≤
              (g.r ^ 2 / 2 * ε m ^ 2) * (|g.r| * ε m) :=
            mul_le_mul hcos_abs hsin_abs (abs_nonneg _) (by positivity)
          calc |Real.cos (g.r * ε m) - 1| * |Real.sin (g.r * ε m)| * |a₄ U|
              ≤ ((g.r ^ 2 / 2 * ε m ^ 2) * (|g.r| * ε m)) * C :=
                mul_le_mul hprod (ha₄_bound U hU) (abs_nonneg _) (by positivity)
            _ = (g.r ^ 2 / 2 * |g.r| * C) * ε m ^ 3 := by ring
            _ ≤ (g.r ^ 2 / 2 * |g.r| * C) * ε m := by gcongr
        have h5 : |Real.sin (g.r * ε m) ^ 2 * a₅ U| ≤ (g.r ^ 2 * C) * ε m := by
          rw [abs_mul, abs_pow]
          have hsq : |Real.sin (g.r * ε m)| ^ 2 ≤ (|g.r| * ε m) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2
          have hε2 : ε m ^ 2 ≤ ε m := by nlinarith
          calc |Real.sin (g.r * ε m)| ^ 2 * |a₅ U|
              ≤ (|g.r| * ε m) ^ 2 * C :=
                mul_le_mul hsq (ha₅_bound U hU) (abs_nonneg _) (by positivity)
            _ = (g.r ^ 2 * C) * ε m ^ 2 := by rw [mul_pow, sq_abs]; ring
            _ ≤ (g.r ^ 2 * C) * ε m := by gcongr
        have hsum : |(Real.cos (g.r * ε m) - 1) * a₁ U + Real.sin (g.r * ε m) * a₂ U +
            (Real.cos (g.r * ε m) - 1) ^ 2 * a₃ U +
            (Real.cos (g.r * ε m) - 1) * Real.sin (g.r * ε m) * a₄ U +
            Real.sin (g.r * ε m) ^ 2 * a₅ U| ≤ K * ε m := by
          have htri1 := abs_add_le
            ((Real.cos (g.r * ε m) - 1) * a₁ U + Real.sin (g.r * ε m) * a₂ U +
              (Real.cos (g.r * ε m) - 1) ^ 2 * a₃ U +
              (Real.cos (g.r * ε m) - 1) * Real.sin (g.r * ε m) * a₄ U)
            (Real.sin (g.r * ε m) ^ 2 * a₅ U)
          have htri2 := abs_add_le
            ((Real.cos (g.r * ε m) - 1) * a₁ U + Real.sin (g.r * ε m) * a₂ U +
              (Real.cos (g.r * ε m) - 1) ^ 2 * a₃ U)
            ((Real.cos (g.r * ε m) - 1) * Real.sin (g.r * ε m) * a₄ U)
          have htri3 := abs_add_le
            ((Real.cos (g.r * ε m) - 1) * a₁ U + Real.sin (g.r * ε m) * a₂ U)
            ((Real.cos (g.r * ε m) - 1) ^ 2 * a₃ U)
          have htri4 := abs_add_le
            ((Real.cos (g.r * ε m) - 1) * a₁ U) (Real.sin (g.r * ε m) * a₂ U)
          dsimp [K]
          linarith
        exact hsum
      have hexp_diff :
          |(Real.exp (θ * f U) - Real.exp (θ * f (rotMat g.r g.P g.Q (ε m) * U))) / ε m| ≤
            |θ| * Real.exp (|θ| * B) * K := by
        rw [abs_div, abs_of_pos hm_pos]
        have hl := abs_exp_sub_exp_le (θ := θ) (B := B) (hf_bound U hU) (hf_bound _ hWU)
        calc |Real.exp (θ * f U) - Real.exp (θ * f (rotMat g.r g.P g.Q (ε m) * U))| / ε m
            ≤ (|θ| * Real.exp (|θ| * B) * |f U - f (rotMat g.r g.P g.Q (ε m) * U)|) / ε m :=
              div_le_div_of_nonneg_right hl (le_of_lt hm_pos)
          _ = |θ| * Real.exp (|θ| * B) * (|f U - f (rotMat g.r g.P g.Q (ε m) * U)| / ε m) := by ring
          _ = |θ| * Real.exp (|θ| * B) * |(f U - f (rotMat g.r g.P g.Q (ε m) * U)) / ε m| := by
              rw [abs_div, abs_of_pos hm_pos]
          _ ≤ |θ| * Real.exp (|θ| * B) * K :=
              mul_le_mul_of_nonneg_left hdiff_le (by positivity)
      dsimp [boundL]
      rw [abs_mul]
      calc |(f U - f (rotMat g.r g.P g.Q (ε m) * U)) / ε m| *
            |(Real.exp (θ * f U) - Real.exp (θ * f (rotMat g.r g.P g.Q (ε m) * U))) / ε m|
          ≤ K * (|θ| * Real.exp (|θ| * B) * K) :=
            mul_le_mul hdiff_le hexp_diff (abs_nonneg _) (by positivity)
        _ = |θ| * Real.exp (|θ| * B) * K ^ 2 := by ring
    · refine Filter.Eventually.of_forall fun U => ?_
      let φ : ℝ → ℝ := fun t =>
        f U + (Real.cos (g.r * t) - 1) * a₁ U + Real.sin (g.r * t) * a₂ U +
          (Real.cos (g.r * t) - 1) ^ 2 * a₃ U +
          (Real.cos (g.r * t) - 1) * Real.sin (g.r * t) * a₄ U +
          Real.sin (g.r * t) ^ 2 * a₅ U
      have hφ0 : φ 0 = f U := by simp [φ]
      have hφ_eq : ∀ t, f (rotMat g.r g.P g.Q t * U) = φ t := fun t => hexpand U t
      have hderiv_cos : HasDerivAt (fun t => Real.cos (g.r * t) - 1) 0 0 := by
        have h1 : HasDerivAt (fun t => g.r * t) g.r 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul g.r
        simpa [mul_zero, Real.sin_zero] using (h1.cos).sub_const 1
      have hderiv_sin : HasDerivAt (fun t => Real.sin (g.r * t)) g.r 0 := by
        have h1 : HasDerivAt (fun t => g.r * t) g.r 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul g.r
        simpa [mul_zero, Real.cos_zero] using h1.sin
      have hderiv_φ : HasDerivAt φ (g.r * a₂ U) 0 := by
        have ht1 := hderiv_cos.mul_const (a₁ U)
        have ht2 := hderiv_sin.mul_const (a₂ U)
        have ht3 := (hderiv_cos.pow 2).mul_const (a₃ U)
        have ht4 := (hderiv_cos.mul hderiv_sin).mul_const (a₄ U)
        have ht5 := (hderiv_sin.pow 2).mul_const (a₅ U)
        have hsum := (((((hasDerivAt_const (0 : ℝ) (f U)).add ht1).add ht2).add ht3).add ht4).add ht5
        exact hsum.congr_deriv (by simp [mul_zero, Real.cos_zero, Real.sin_zero])
      have hderiv_exp : HasDerivAt (fun t => Real.exp (θ * φ t))
          (θ * (g.r * a₂ U) * Real.exp (θ * f U)) 0 := by
        have h1 := hderiv_φ.const_mul θ
        have h2 := h1.exp
        simpa [hφ0, mul_comm, mul_left_comm, mul_assoc] using h2
      have hε_within : Filter.Tendsto ε Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hε_tendsto, Filter.Eventually.of_forall fun m => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact hε_ne m⟩
      have hlim1 : Filter.Tendsto (fun m => (φ (ε m) - φ 0) / ε m)
          Filter.atTop (nhds (g.r * a₂ U)) := by
        simpa [Function.comp_def, zero_add, div_eq_inv_mul] using
          hderiv_φ.tendsto_slope_zero.comp hε_within
      have hlim2 : Filter.Tendsto (fun m => (Real.exp (θ * φ (ε m)) - Real.exp (θ * φ 0)) / ε m)
          Filter.atTop (nhds (θ * (g.r * a₂ U) * Real.exp (θ * f U))) := by
        simpa [Function.comp_def, zero_add, div_eq_inv_mul] using
          hderiv_exp.tendsto_slope_zero.comp hε_within
      have hprod := hlim1.mul hlim2
      have hlim_eq : (g.r * a₂ U) * (θ * (g.r * a₂ U) * Real.exp (θ * f U)) =
          θ * (g.r * a₂ U) ^ 2 * Real.exp (θ * f U) := by ring
      rw [hlim_eq] at hprod
      refine hprod.congr fun m => ?_
      dsimp [F_L]
      rw [hφ_eq (ε m), hφ0]
      ring
  have hFL_eq_FR : (fun m => ∫ U, F_L m U ∂μ) = (fun m => ∫ U, F_R m U ∂μ) := funext heq_m
  rw [hFL_eq_FR] at hFL_tendsto
  have hfinal := tendsto_nhds_unique hFR_tendsto hFL_tendsto
  rw [hfinal]
  simp_rw [mul_assoc]
  rw [integral_const_mul]

/-! Section 4: The explicit basis of u(n) and algebraic sum identities -/

lemma single_conjTranspose {n : ℕ} (i j : Fin n) (a : ℂ) :
    (Matrix.single i j a).conjTranspose = Matrix.single j i (star a) := by
  ext r c
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases h1 : i = c <;> by_cases h2 : j = r <;> simp [h1, h2]

lemma single_mul_single_eq {n : ℕ} (i j k l : Fin n) (a b : ℂ) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.single_apply]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single j]
    · by_cases hr : i = r <;> by_cases hc : l = c <;> simp [hr, hc]
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxj : j = x
    · subst hxj; simp [Ne.symm hjk]
    · simp [hxj]

def diagGen {n : ℕ} (k : Fin n) : RotGen n where
  r := 1
  P := Matrix.single k k 1
  Q := Matrix.single k k Complex.I
  hP_adj := by rw [single_conjTranspose]; simp
  hQ_adj := by rw [single_conjTranspose]; ext i j; simp [Matrix.single_apply]; split_ifs <;> simp
  hPP := by rw [single_mul_single_eq]; simp
  hPQ := by rw [single_mul_single_eq]; simp
  hQP := by rw [single_mul_single_eq]; simp
  hQQ := by rw [single_mul_single_eq]; ext i j; simp [Matrix.single_apply]; split_ifs <;> simp

noncomputable def realGivensGen {n : ℕ} (j k : Fin n) (hjk : j ≠ k) : RotGen n where
  r := 1 / 2
  P := Matrix.single j j 1 + Matrix.single k k 1
  Q := Matrix.single j k 1 - Matrix.single k j 1
  hP_adj := by rw [Matrix.conjTranspose_add, single_conjTranspose, single_conjTranspose]; simp
  hQ_adj := by
    rw [Matrix.conjTranspose_sub, single_conjTranspose, single_conjTranspose]
    simp [neg_sub]
  hPP := by
    simp only [Matrix.add_mul, Matrix.mul_add, single_mul_single_eq, hjk, hjk.symm,
      ite_true, ite_false, mul_one, add_zero, zero_add]
  hPQ := by
    simp only [Matrix.add_mul, Matrix.mul_sub, single_mul_single_eq, hjk, hjk.symm,
      ite_true, ite_false, mul_one]
    abel
  hQP := by
    simp only [Matrix.sub_mul, Matrix.mul_add, single_mul_single_eq, hjk, hjk.symm,
      ite_true, ite_false, mul_one]
    abel
  hQQ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, single_mul_single_eq, hjk, hjk.symm,
      ite_true, ite_false, mul_one, sub_zero, zero_sub, neg_add_rev]
    abel

noncomputable def imagGivensGen {n : ℕ} (j k : Fin n) (hjk : j ≠ k) : RotGen n where
  r := 1 / 2
  P := Matrix.single j j 1 + Matrix.single k k 1
  Q := Matrix.single j k Complex.I + Matrix.single k j Complex.I
  hP_adj := by rw [Matrix.conjTranspose_add, single_conjTranspose, single_conjTranspose]; simp
  hQ_adj := by
    rw [Matrix.conjTranspose_add, single_conjTranspose, single_conjTranspose]
    ext a b
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.single_apply, Complex.star_def,
      Complex.conj_I]
    split_ifs <;> ring
  hPP := by
    simp only [Matrix.add_mul, Matrix.mul_add, single_mul_single_eq, hjk, hjk.symm,
      ite_true, ite_false, mul_one, add_zero, zero_add]
  hPQ := by
    simp only [Matrix.add_mul, Matrix.mul_add, single_mul_single_eq, hjk, hjk.symm,
      ite_true, ite_false, one_mul, add_zero, zero_add]
  hQP := by
    simp only [Matrix.add_mul, Matrix.mul_add, single_mul_single_eq, hjk, hjk.symm,
      ite_true, ite_false, mul_one, add_zero, zero_add]
    abel
  hQQ := by
    simp only [Matrix.add_mul, Matrix.mul_add, single_mul_single_eq, hjk, hjk.symm,
      ite_true, ite_false, Complex.I_mul_I, add_zero, zero_add]
    ext a b
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.single_apply]
    by_cases h1 : j = a ∧ j = b <;> by_cases h2 : k = a ∧ k = b <;> simp [h1, h2]
    · exact absurd (h1.1.trans h2.1.symm) hjk
    · split_ifs <;> ring
    · split_ifs <;> ring

lemma sum_P_basis (n : ℕ) :
    (∑ k : Fin n, ((diagGen k).r ^ 2 : ℂ) • (diagGen k).P) +
      (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
        ((1 / 2 : ℂ) ^ 2 • (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)) +
          (1 / 2 : ℂ) ^ 2 • (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)))) =
      (n : ℂ) • (1 : Square n) := by
  ext a b
  simp only [diagGen, Complex.ofReal_one, one_pow, one_smul, Matrix.sum_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul, one_mul]
  by_cases hab : a = b
  · subst hab
    have h1 : (∑ k : Fin n, if k = a ∧ k = a then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ a) h
    have h2 : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
        ((1 / 2 : ℂ) ^ 2 * ((if j = a ∧ j = a then (1 : ℂ) else 0) +
          (if k = a ∧ k = a then (1 : ℂ) else 0)) +
          (1 / 2 : ℂ) ^ 2 * ((if j = a ∧ j = a then (1 : ℂ) else 0) +
          (if k = a ∧ k = a then (1 : ℂ) else 0)))) = (n : ℂ) - 1 := by
      have hsimp : ∀ j k : Fin n,
          ((1 / 2 : ℂ) ^ 2 * ((if j = a ∧ j = a then (1 : ℂ) else 0) +
            (if k = a ∧ k = a then (1 : ℂ) else 0)) +
            (1 / 2 : ℂ) ^ 2 * ((if j = a ∧ j = a then (1 : ℂ) else 0) +
            (if k = a ∧ k = a then (1 : ℂ) else 0))) =
          (1 / 2 : ℂ) * (if j = a then 1 else 0) + (1 / 2 : ℂ) * (if k = a then 1 else 0) := by
        intro j k
        by_cases hj : j = a <;> by_cases hk : k = a <;> simp [hj, hk] <;> ring
      simp_rw [hsimp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hA : (∑ j : Fin n, ∑ _k ∈ Finset.univ.filter (· ≠ j), if j = a then (1 : ℂ) else 0) =
          (n : ℂ) - 1 := by
        rw [Finset.sum_eq_single a]
        · simp only [ite_true, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter (· ≠ a)).card = n - 1 := by
            have h1 : Finset.univ.filter (· ≠ a) = Finset.univ.erase a := by
              ext x; simp [and_comm]
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
          rw [hcard]
          have hn : 1 ≤ n := Fin.pos a
          rw [Nat.cast_sub hn, Nat.cast_one]
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hB : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j), if k = a then (1 : ℂ) else 0) =
          (n : ℂ) - 1 := by
        have hinner : ∀ j : Fin n,
            (∑ k ∈ Finset.univ.filter (· ≠ j), if k = a then (1 : ℂ) else 0) =
              if j = a then 0 else 1 := by
          intro j
          by_cases hj : j = a
          · subst hj
            simp only [ite_true]
            refine Finset.sum_eq_zero fun k hk => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [hk]
          · simp only [hj, ite_false]
            rw [Finset.sum_eq_single a]
            · simp
            · intro k _ hk; simp [hk]
            · intro h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
              exact absurd (Ne.symm hj) h
        simp_rw [hinner]
        have hcount : (∑ j : Fin n, if j = a then (0 : ℂ) else 1) =
            (∑ j : Fin n, (1 : ℂ)) - (∑ j : Fin n, if j = a then (1 : ℂ) else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hcount]
        simp [Finset.sum_const, Finset.card_fin]
      rw [hA, hB]
      ring
    rw [h1, h2]
    simp
  · have h1 : (∑ k : Fin n, if k = a ∧ k = b then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hab
      · rfl
    have h2 : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
        ((1 / 2 : ℂ) ^ 2 * ((if j = a ∧ j = b then (1 : ℂ) else 0) +
          (if k = a ∧ k = b then (1 : ℂ) else 0)) +
          (1 / 2 : ℂ) ^ 2 * ((if j = a ∧ j = b then (1 : ℂ) else 0) +
          (if k = a ∧ k = b then (1 : ℂ) else 0)))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      have haj : ¬ (j = a ∧ j = b) := fun h => hab (h.1.symm.trans h.2)
      have hak : ¬ (k = a ∧ k = b) := fun h => hab (h.1.symm.trans h.2)
      simp [haj, hak]
    rw [h1, h2]
    simp [hab]

lemma sum_Q_transpose_mul_Q_basis {n : ℕ} (X : Square n) :
    (∑ k : Fin n, ((diagGen k).r ^ 2 : ℂ) •
        (-2 : ℂ) • ((diagGen k).Q.transpose * X * (diagGen k).Q)) +
      (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
        ((1 / 2 : ℂ) ^ 2 • (-2 : ℂ) •
            ((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose * X *
              (Matrix.single j k 1 - Matrix.single k j 1)) +
          (1 / 2 : ℂ) ^ 2 • (-2 : ℂ) •
            ((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose * X *
              (Matrix.single j k Complex.I + Matrix.single k j Complex.I)))) =
      (2 : ℂ) • X.transpose := by
  ext a b
  have hsingle_entry : ∀ (p q r s : Fin n) (u v : ℂ),
      (Matrix.single p q u * X * Matrix.single r s v) a b =
        if a = p ∧ b = s then u * v * X q r else 0 := by
    intro p q r s u v
    simp only [Matrix.mul_apply, Matrix.single_apply]
    by_cases hap : a = p <;> by_cases hbs : b = s
    · subst hap; subst hbs
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single q]
        · simp; ring
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ q) h
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ r) h
    · simp only [hap, hbs, and_false, ite_false]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [Ne.symm hbs]
    · simp only [hap, hbs, false_and, ite_false]
      refine Finset.sum_eq_zero fun y _ => ?_
      have : (∑ x : Fin n, (if p = a ∧ q = x then u else 0) * X x y) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [Ne.symm hap]
      rw [this, zero_mul]
    · simp only [hap, hbs, and_false, ite_false]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [Ne.symm hbs]
  have hsingle_tr : ∀ (p q : Fin n) (u : ℂ),
      (Matrix.single p q u).transpose = Matrix.single q p u := by
    intro p q u; ext r c; simp only [Matrix.transpose_apply, Matrix.single_apply]
    by_cases h1 : p = c <;> by_cases h2 : q = r <;> simp [h1, h2]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.transpose_apply, diagGen, Complex.ofReal_one, one_pow, one_mul]
  have hdiag : (∑ k : Fin n, (-2 : ℂ) * ((Matrix.single k k Complex.I).transpose * X *
      Matrix.single k k Complex.I) a b) = if a = b then 2 * X b a else 0 := by
    simp_rw [hsingle_tr, hsingle_entry]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · simp only [hab, ite_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬ (a = k ∧ b = k) := fun h => hab (h.1.trans h.2.symm)
      simp [this]
  have hoff : ∀ j k : Fin n,
      (1 / 2 : ℂ) ^ 2 * ((-2 : ℂ) *
        (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1 : Square n).transpose * X *
          (Matrix.single j k (1 : ℂ) - Matrix.single k j 1) : Square n) a b)) +
      (1 / 2 : ℂ) ^ 2 * ((-2 : ℂ) *
        (((Matrix.single j k Complex.I + Matrix.single k j Complex.I : Square n).transpose * X *
          (Matrix.single j k Complex.I + Matrix.single k j Complex.I) : Square n) a b)) =
      (if a = k ∧ b = j then X j k else 0) + (if a = j ∧ b = k then X k j else 0) := by
    intro j k
    simp only [Matrix.transpose_sub, Matrix.transpose_add, hsingle_tr,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_apply, Matrix.add_apply, hsingle_entry, Complex.I_mul_I, one_mul,
      neg_one_mul]
    have hneg : ∀ (P : Prop) [Decidable P] (z : ℂ),
        (if P then -z else (0 : ℂ)) = -(if P then z else 0) := fun P _ z => by split_ifs <;> ring
    simp_rw [hneg]
    ring
  rw [hdiag]
  simp_rw [hoff, Finset.sum_add_distrib]
  by_cases hab : a = b
  · subst hab
    have hZ1 : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
        if a = k ∧ a = j then X j k else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hk
      · rfl
    have hZ2 : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
        if a = j ∧ a = k then X k j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      split_ifs with h
      · exact absurd (h.2.symm.trans h.1) hk
      · rfl
    rw [hZ1, hZ2]
    simp
  · have hS1 : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
        if a = k ∧ b = j then X j k else 0) = X b a := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact absurd hab h
      · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hS2 : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
        if a = j ∧ b = k then X k j else 0) = X b a := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact absurd (Ne.symm hab) h
      · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hS1, hS2]
    simp [hab]
    ring

lemma trace_single_transpose_mul {n : ℕ} (B : Square n) (p q : Fin n) (u : ℂ) :
    ((Matrix.single p q u).transpose * B).trace = u * B p q := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single q]
  · rw [Finset.sum_eq_single p]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ p) h
  · intro y _ hy
    exact Finset.sum_eq_zero fun x _ => by simp [hy.symm]
  · intro h; exact absurd (Finset.mem_univ q) h

lemma grad_sq_off_le {n : ℕ} (B : Square n) (j k : Fin n) :
    ((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose * B).trace.re)) ^ 2 +
    ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose * B).trace.re)) ^ 2 ≤
    (1 / 2 : ℝ) * (‖B j k‖ ^ 2 + ‖B k j‖ ^ 2) := by
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub,
    trace_single_transpose_mul, trace_single_transpose_mul,
    Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add,
    trace_single_transpose_mul, trace_single_transpose_mul]
  simp only [one_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, zero_sub]
  have h1 : ‖B j k‖ ^ 2 = (B j k).re ^ 2 + (B j k).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h2 : ‖B k j‖ ^ 2 = (B k j).re ^ 2 + (B k j).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, h2]
  nlinarith [sq_nonneg ((B j k).re + (B k j).re), sq_nonneg ((B j k).im - (B k j).im)]

lemma sum_grad_sq_le_frobenius_sq {n : ℕ} (B : Square n) :
    (∑ k : Fin n, ((diagGen k).r * ((diagGen k).Q.transpose * B).trace.re) ^ 2) +
      (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
        (((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose * B).trace.re)) ^ 2 +
          ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose * B).trace.re)) ^ 2)) ≤
      frobenius B ^ 2 := by
  have hdiag : ∀ k : Fin n,
      ((diagGen k).r * ((diagGen k).Q.transpose * B).trace.re) ^ 2 ≤ ‖B k k‖ ^ 2 := by
    intro k
    dsimp [diagGen]
    rw [one_mul, trace_single_transpose_mul]
    simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub, neg_sq]
    have hnorm : ‖B k k‖ ^ 2 = (B k k).re ^ 2 + (B k k).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    nlinarith [sq_nonneg (B k k).re]
  have hstep1 :
      (∑ k : Fin n, ((diagGen k).r * ((diagGen k).Q.transpose * B).trace.re) ^ 2) +
        (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
          (((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose * B).trace.re)) ^ 2 +
            ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose * B).trace.re)) ^ 2)) ≤
      (∑ k : Fin n, ‖B k k‖ ^ 2) +
        (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j), (1 / 2 : ℝ) * (‖B j k‖ ^ 2 + ‖B k j‖ ^ 2)) :=
    add_le_add (Finset.sum_le_sum fun k _ => hdiag k)
      (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => grad_sq_off_le B j k)
  refine le_trans hstep1 (le_of_eq ?_)
  rw [frobenius_sq]
  have hswap : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j), ‖B k j‖ ^ 2) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j), ‖B j k‖ ^ 2 := by
    have h1 : ∀ f : Fin n → Fin n → ℝ,
        (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j), f j k) =
        ∑ j : Fin n, ∑ k : Fin n, if k ≠ j then f j k else 0 := by
      intro f
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter]
    rw [h1 (fun j k => ‖B k j‖ ^ 2), h1 (fun j k => ‖B j k‖ ^ 2), Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : j = k <;> simp [h, ne_comm]
  have hsplit : (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
      (1 / 2 : ℝ) * (‖B j k‖ ^ 2 + ‖B k j‖ ^ 2)) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j), ‖B j k‖ ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hswap]
    ring
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_filter]
  have hjj : ‖B j j‖ ^ 2 = ∑ k : Fin n, if k = j then ‖B j k‖ ^ 2 else 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hjj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by by_cases h : k = j <;> simp [h]

/-! Section 5: MGF bounds via differential inequality -/

lemma mgf_le_of_deriv_le {n : ℕ} (μ : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (f : Square n → ℝ) (hf_cont : Continuous f)
    (B K : ℝ) (hK : 0 ≤ K) (hf_bound : ∀ U, IsUnitary U → |f U| ≤ B)
    (hdiff : ∀ θ : ℝ, 0 ≤ θ →
      ∫ U, f U * Real.exp (θ * f U) ∂μ ≤ K * θ * ∫ U, Real.exp (θ * f U) ∂μ) :
    ∀ θ : ℝ, 0 ≤ θ → ∫ U, Real.exp (θ * f U) ∂μ ≤ Real.exp (K * θ ^ 2 / 2) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hf_bound 1 (isUnitary_one n))
  let m : ℝ → ℝ := fun θ => ∫ U, Real.exp (θ * f U) ∂μ
  have hm_deriv : ∀ θ₀ : ℝ, HasDerivAt m (∫ U, f U * Real.exp (θ₀ * f U) ∂μ) θ₀ := by
    intro θ₀
    let bound : Square n → ℝ := fun _ => B * Real.exp ((|θ₀| + 1) * B)
    have hF_meas : ∀ᶠ θ in nhds θ₀,
        AEStronglyMeasurable (fun U => Real.exp (θ * f U)) μ :=
      Filter.Eventually.of_forall fun θ =>
        (Real.continuous_exp.comp (continuous_const.mul hf_cont)).aestronglyMeasurable
    have hF_int : Integrable (fun U => Real.exp (θ₀ * f U)) μ := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul hf_cont)).aestronglyMeasurable
        (Real.exp (|θ₀| * B)) ?_
      refine hμ.1.mono fun U hU => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc θ₀ * f U ≤ |θ₀ * f U| := le_abs_self _
        _ = |θ₀| * |f U| := abs_mul _ _
        _ ≤ |θ₀| * B := mul_le_mul_of_nonneg_left (hf_bound U hU) (abs_nonneg _)
    have hF'_meas : AEStronglyMeasurable (fun U => f U * Real.exp (θ₀ * f U)) μ :=
      (hf_cont.mul (Real.continuous_exp.comp (continuous_const.mul hf_cont))).aestronglyMeasurable
    have h_bound : ∀ᵐ U ∂μ, ∀ θ ∈ Metric.ball θ₀ 1,
        ‖f U * Real.exp (θ * f U)‖ ≤ bound U := by
      refine hμ.1.mono fun U hU θ hθ => ?_
      rw [Metric.mem_ball, Real.dist_eq] at hθ
      have hθ_abs : |θ| ≤ |θ₀| + 1 := by
        have := abs_sub_abs_le_abs_sub θ θ₀
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : θ * f U ≤ (|θ₀| + 1) * B := by
        calc θ * f U ≤ |θ * f U| := le_abs_self _
          _ = |θ| * |f U| := abs_mul _ _
          _ ≤ (|θ₀| + 1) * B := mul_le_mul hθ_abs (hf_bound U hU) (abs_nonneg _) (by positivity)
      exact mul_le_mul (hf_bound U hU) (Real.exp_le_exp.mpr h1) (le_of_lt (Real.exp_pos _)) hB
    have h_diff : ∀ᵐ U ∂μ, ∀ θ ∈ Metric.ball θ₀ 1,
        HasDerivAt (fun t => Real.exp (t * f U)) (f U * Real.exp (θ * f U)) θ := by
      refine Filter.Eventually.of_forall fun U θ _ => ?_
      have h1 : HasDerivAt (fun t => t * f U) (f U) θ := by
        simpa using (hasDerivAt_id θ).mul_const (f U)
      simpa [mul_comm] using h1.exp
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds θ₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
      (integrable_const _) h_diff).2
  let h : ℝ → ℝ := fun θ => Real.exp (-(K * θ ^ 2 / 2)) * m θ
  have hh_deriv : ∀ θ : ℝ, HasDerivAt h
      (Real.exp (-(K * θ ^ 2 / 2)) * ((∫ U, f U * Real.exp (θ * f U) ∂μ) - K * θ * m θ)) θ := by
    intro θ
    have h1 : HasDerivAt (fun t => -(K * t ^ 2 / 2)) (-(K * θ)) θ := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * θ) θ := by
        simpa using hasDerivAt_pow 2 θ
      have h2 := ((hp.const_mul K).div_const 2).neg
      exact h2.congr_deriv (by ring)
    have h2 := h1.exp.mul (hm_deriv θ)
    exact h2.congr_deriv (by ring)
  have hanti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun θ => Real.exp (-(K * θ ^ 2 / 2)) *
        ((∫ U, f U * Real.exp (θ * f U) ∂μ) - K * θ * m θ))
      (convex_Ici 0) ?_ ?_ ?_
    · exact Continuous.continuousOn (by
        exact (Real.continuous_exp.comp (by fun_prop)).mul
          (continuous_iff_continuousAt.mpr fun x => (hm_deriv x).continuousAt))
    · intro θ _
      exact (hh_deriv θ).hasDerivWithinAt
    · intro θ hθ
      rw [interior_Ici] at hθ
      have hle := hdiff θ (le_of_lt hθ)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr hle)
  intro θ hθ
  have hle : h θ ≤ h 0 := hanti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hθ) hθ
  have h0 : h 0 = 1 := by
    simp [h, m]
  rw [h0] at hle
  dsimp [h, m] at hle
  calc ∫ U, Real.exp (θ * f U) ∂μ
      = Real.exp (K * θ ^ 2 / 2) * (Real.exp (-(K * θ ^ 2 / 2)) * ∫ U, Real.exp (θ * f U) ∂μ) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (K * θ ^ 2 / 2) * 1 :=
        mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))
    _ = Real.exp (K * θ ^ 2 / 2) := mul_one _

/-! Section 6: Linear and quadratic MGF bounds on U(n) -/

lemma frobenius_unitary_eq {n : ℕ} {U : Square n} (hU : IsUnitary U) :
    frobenius U = Real.sqrt (n : ℝ) := by
  have h1 : frobenius U = frobenius (1 : Square n) := by
    rw [← Matrix.mul_one U, frobenius_mul_left_unitary hU]
  rw [h1]
  unfold S_mo_97444.frobenius
  congr 1
  have h2 : ∀ i : Fin n, (∑ j : Fin n, ‖(1 : Square n) i j‖ ^ 2) = 1 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply]
    · intro j _ hj; simp [Matrix.one_apply, hj.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [h2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

lemma mgf_linear_le {n : ℕ} (hn : 0 < n) (μ : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (M : Square n) :
    ∀ θ : ℝ, 0 ≤ θ →
      ∫ U, Real.exp (θ * (U.transpose * M).trace.re) ∂μ ≤
        Real.exp ((frobenius M ^ 2 / (n : ℝ)) * θ ^ 2 / 2) := by
  let f : Square n → ℝ := fun U => (U.transpose * M).trace.re
  have hf_cont : Continuous f := by
    dsimp [f, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  let B : ℝ := Real.sqrt (n : ℝ) * frobenius M
  have hf_bound : ∀ U, IsUnitary U → |f U| ≤ B := by
    intro U hU
    dsimp [f, B]
    calc |(U.transpose * M).trace.re|
        ≤ ‖(U.transpose * M).trace‖ := Complex.abs_re_le_norm _
      _ ≤ frobenius U.transpose * frobenius M := norm_trace_le_frobenius_mul _ _
      _ = Real.sqrt (n : ℝ) * frobenius M := by
          rw [frobenius_transpose, frobenius_unitary_eq hU]
  refine mgf_le_of_deriv_le μ hμ f hf_cont B (frobenius M ^ 2 / (n : ℝ))
    (by positivity) hf_bound ?_
  intro θ hθ
  have hgen : ∀ g : RotGen n,
      ∫ U, (g.r ^ 2 * (U.transpose * g.P.transpose * M).trace.re) * Real.exp (θ * f U) ∂μ =
        θ * ∫ U, (g.r * (g.Q.transpose * (M * U.transpose)).trace.re) ^ 2 *
          Real.exp (θ * f U) ∂μ := by
    intro g
    let a₁ : Square n → ℝ := fun U => (U.transpose * g.P.transpose * M).trace.re
    let a₂ : Square n → ℝ := fun U => (U.transpose * g.Q.transpose * M).trace.re
    have ha₁_cont : Continuous a₁ := by
      dsimp [a₁, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    have ha₂_cont : Continuous a₂ := by
      dsimp [a₂, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    let C : ℝ := Real.sqrt (n : ℝ) * (frobenius g.P + frobenius g.Q) * frobenius M
    have hC : 0 ≤ C := by
      dsimp [C]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg (frobenius_nonneg _) (frobenius_nonneg _))) (frobenius_nonneg _)
    have ha₁_bound : ∀ U, IsUnitary U → |a₁ U| ≤ C := by
      intro U hU
      dsimp [a₁, C]
      calc |(U.transpose * g.P.transpose * M).trace.re|
          ≤ ‖(U.transpose * g.P.transpose * M).trace‖ := Complex.abs_re_le_norm _
        _ ≤ frobenius (U.transpose * g.P.transpose) * frobenius M :=
            norm_trace_le_frobenius_mul _ _
        _ = frobenius g.P * frobenius M := by
            rw [frobenius_mul_left_unitary (isUnitary_transpose hU), frobenius_transpose]
        _ ≤ 1 * (frobenius g.P + frobenius g.Q) * frobenius M := by
            nlinarith [frobenius_nonneg g.P, frobenius_nonneg g.Q, frobenius_nonneg M]
        _ ≤ Real.sqrt (n : ℝ) * (frobenius g.P + frobenius g.Q) * frobenius M := by
            have h1n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
            nlinarith [frobenius_nonneg g.P, frobenius_nonneg g.Q, frobenius_nonneg M]
    have ha₂_bound : ∀ U, IsUnitary U → |a₂ U| ≤ C := by
      intro U hU
      dsimp [a₂, C]
      calc |(U.transpose * g.Q.transpose * M).trace.re|
          ≤ ‖(U.transpose * g.Q.transpose * M).trace‖ := Complex.abs_re_le_norm _
        _ ≤ frobenius (U.transpose * g.Q.transpose) * frobenius M :=
            norm_trace_le_frobenius_mul _ _
        _ = frobenius g.Q * frobenius M := by
            rw [frobenius_mul_left_unitary (isUnitary_transpose hU), frobenius_transpose]
        _ ≤ 1 * (frobenius g.P + frobenius g.Q) * frobenius M := by
            nlinarith [frobenius_nonneg g.P, frobenius_nonneg g.Q, frobenius_nonneg M]
        _ ≤ Real.sqrt (n : ℝ) * (frobenius g.P + frobenius g.Q) * frobenius M := by
            have h1n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
            nlinarith [frobenius_nonneg g.P, frobenius_nonneg g.Q, frobenius_nonneg M]
    have hexpand : ∀ (U : Square n) (ε : ℝ),
        f (rotMat g.r g.P g.Q ε * U) =
          f U + (Real.cos (g.r * ε) - 1) * a₁ U + Real.sin (g.r * ε) * a₂ U +
            (Real.cos (g.r * ε) - 1) ^ 2 * 0 +
            (Real.cos (g.r * ε) - 1) * Real.sin (g.r * ε) * 0 +
            Real.sin (g.r * ε) ^ 2 * 0 := by
      intro U ε
      dsimp [f, a₁, a₂, rotMat]
      rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
      simp only [Complex.real_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hibp := ibp_rotMat_limit μ hμ g f a₁ a₂ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      hf_cont ha₁_cont ha₂_cont continuous_const continuous_const continuous_const
      B C hC hf_bound ha₁_bound ha₂_bound
      (fun _ _ => by simp [hC]) (fun _ _ => by simp [hC]) (fun _ _ => by simp [hC])
      hexpand θ
    have htr_cyc : ∀ U : Square n, a₂ U = (g.Q.transpose * (M * U.transpose)).trace.re := by
      intro U
      dsimp [a₂]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp_rw [htr_cyc] at hibp
    simpa [a₁] using hibp
  -- Sum hgen over diagGen, realGivensGen, imagGivensGen
  have hint_exp : Integrable (fun U : Square n => Real.exp (θ * f U)) μ := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul hf_cont)).aestronglyMeasurable
      (Real.exp (|θ| * B)) ?_
    refine hμ.1.mono fun U hU => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc θ * f U ≤ |θ * f U| := le_abs_self _
      _ = |θ| * |f U| := abs_mul _ _
      _ ≤ |θ| * B := mul_le_mul_of_nonneg_left (hf_bound U hU) (abs_nonneg _)
  have hint_gen_L : ∀ g : RotGen n,
      Integrable (fun U : Square n =>
        (g.r ^ 2 * (U.transpose * g.P.transpose * M).trace.re) * Real.exp (θ * f U)) μ := by
    intro g
    have hcont : Continuous (fun U : Square n =>
        (g.r ^ 2 * (U.transpose * g.P.transpose * M).trace.re) * Real.exp (θ * f U)) := by
      have h1 : Continuous (fun U : Square n => (U.transpose * g.P.transpose * M).trace.re) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        fun_prop
      exact (continuous_const.mul h1).mul (Real.continuous_exp.comp (continuous_const.mul hf_cont))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (g.r ^ 2 * (frobenius g.P * frobenius M) * Real.exp (|θ| * B)) ?_
    refine hμ.1.mono fun U hU => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg g.r),
      abs_of_pos (Real.exp_pos _)]
    have h1 : |(U.transpose * g.P.transpose * M).trace.re| ≤ frobenius g.P * frobenius M := by
      calc |(U.transpose * g.P.transpose * M).trace.re|
          ≤ ‖(U.transpose * g.P.transpose * M).trace‖ := Complex.abs_re_le_norm _
        _ ≤ frobenius (U.transpose * g.P.transpose) * frobenius M := norm_trace_le_frobenius_mul _ _
        _ = frobenius g.P * frobenius M := by
            rw [frobenius_mul_left_unitary (isUnitary_transpose hU), frobenius_transpose]
    have h2 : Real.exp (θ * f U) ≤ Real.exp (|θ| * B) := by
      apply Real.exp_le_exp.mpr
      calc θ * f U ≤ |θ * f U| := le_abs_self _
        _ = |θ| * |f U| := abs_mul _ _
        _ ≤ |θ| * B := mul_le_mul_of_nonneg_left (hf_bound U hU) (abs_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg g.r)) h2
      (le_of_lt (Real.exp_pos _))
      (mul_nonneg (sq_nonneg g.r) (mul_nonneg (frobenius_nonneg _) (frobenius_nonneg _)))
  have hint_gen_R : ∀ g : RotGen n,
      Integrable (fun U : Square n =>
        (g.r * (g.Q.transpose * (M * U.transpose)).trace.re) ^ 2 * Real.exp (θ * f U)) μ := by
    intro g
    have hcont : Continuous (fun U : Square n =>
        (g.r * (g.Q.transpose * (M * U.transpose)).trace.re) ^ 2 * Real.exp (θ * f U)) := by
      have h1 : Continuous (fun U : Square n => (g.Q.transpose * (M * U.transpose)).trace.re) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        fun_prop
      exact ((continuous_const.mul h1).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul hf_cont))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((|g.r| * (frobenius g.Q * frobenius M)) ^ 2 * Real.exp (|θ| * B)) ?_
    refine hμ.1.mono fun U hU => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have h1 : |(g.Q.transpose * (M * U.transpose)).trace.re| ≤ frobenius g.Q * frobenius M := by
      calc |(g.Q.transpose * (M * U.transpose)).trace.re|
          ≤ ‖(g.Q.transpose * (M * U.transpose)).trace‖ := Complex.abs_re_le_norm _
        _ ≤ frobenius g.Q.transpose * frobenius (M * U.transpose) := norm_trace_le_frobenius_mul _ _
        _ = frobenius g.Q * frobenius M := by
            rw [frobenius_transpose, frobenius_mul_right_unitary (isUnitary_transpose hU)]
    have hsq : (g.r * (g.Q.transpose * (M * U.transpose)).trace.re) ^ 2 ≤
        (|g.r| * (frobenius g.Q * frobenius M)) ^ 2 := by
      rw [← sq_abs (g.r * _), abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg g.r)) 2
    have h2 : Real.exp (θ * f U) ≤ Real.exp (|θ| * B) := by
      apply Real.exp_le_exp.mpr
      calc θ * f U ≤ |θ * f U| := le_abs_self _
        _ = |θ| * |f U| := abs_mul _ _
        _ ≤ |θ| * B := mul_le_mul_of_nonneg_left (hf_bound U hU) (abs_nonneg _)
    exact mul_le_mul hsq h2 (le_of_lt (Real.exp_pos _)) (by positivity)
  have hsum_eq :
      ∫ U, ((n : ℝ) * f U) * Real.exp (θ * f U) ∂μ =
        θ * ∫ U,
          ((∑ k : Fin n, ((diagGen k).r * ((diagGen k).Q.transpose * (M * U.transpose)).trace.re) ^ 2) +
            ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
              (((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose *
                  (M * U.transpose)).trace.re)) ^ 2 +
               ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose *
                  (M * U.transpose)).trace.re)) ^ 2)) *
          Real.exp (θ * f U) ∂μ := by
    have hL_pt : ∀ U : Square n,
        ((n : ℝ) * f U) * Real.exp (θ * f U) =
          (∑ k : Fin n, ((diagGen k).r ^ 2 * (U.transpose * (diagGen k).P.transpose * M).trace.re) *
            Real.exp (θ * f U)) +
          (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (((1 / 2 : ℝ) ^ 2 * (U.transpose * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * M).trace.re) *
              Real.exp (θ * f U) +
             ((1 / 2 : ℝ) ^ 2 * (U.transpose * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * M).trace.re) *
              Real.exp (θ * f U))) := by
      intro U
      simp_rw [← add_mul, ← Finset.sum_mul, ← add_mul]
      congr 1
      have hP := congrArg (fun S => (U.transpose * S.transpose * M).trace.re) (sum_P_basis n)
      simp only [Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_one,
        Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul,
        Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul,
        Complex.add_re, Complex.re_sum, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero] at hP
      have hhalf : ((1 / 2 : ℂ) ^ 2) = (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) := by norm_num
      simp only [hhalf, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hP
      rw [← hP]
      simp only [diagGen, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
        Matrix.trace_add, Complex.add_re, one_pow, one_mul, Complex.ofReal_one,
        Complex.one_re, Complex.one_im, zero_mul, sub_zero]
      ring_nf
    have hsum_diag :
        (∑ k : Fin n, ∫ U, ((diagGen k).r ^ 2 * (U.transpose * (diagGen k).P.transpose * M).trace.re) *
          Real.exp (θ * f U) ∂μ) =
        θ * (∑ k : Fin n, ∫ U, ((diagGen k).r * ((diagGen k).Q.transpose * (M * U.transpose)).trace.re) ^ 2 *
          Real.exp (θ * f U) ∂μ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hgen (diagGen k)
    have hsum_off :
        (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
          (∫ U, ((1 / 2 : ℝ) ^ 2 * (U.transpose * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * M).trace.re) *
            Real.exp (θ * f U) ∂μ +
           ∫ U, ((1 / 2 : ℝ) ^ 2 * (U.transpose * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * M).trace.re) *
            Real.exp (θ * f U) ∂μ)) =
        θ * (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
          (∫ U, ((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose *
              (M * U.transpose)).trace.re)) ^ 2 * Real.exp (θ * f U) ∂μ +
           ∫ U, ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose *
              (M * U.transpose)).trace.re)) ^ 2 * Real.exp (θ * f U) ∂μ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [mul_add]
      have h1 := hgen (realGivensGen j k (Ne.symm hk))
      have h2 := hgen (imagGivensGen j k (Ne.symm hk))
      dsimp [realGivensGen, imagGivensGen] at h1 h2
      exact congrArg₂ (· + ·) h1 h2
    have hL_int :
        ∫ U, ((n : ℝ) * f U) * Real.exp (θ * f U) ∂μ =
          (∑ k : Fin n, ∫ U, ((diagGen k).r ^ 2 * (U.transpose * (diagGen k).P.transpose * M).trace.re) *
            Real.exp (θ * f U) ∂μ) +
          (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (∫ U, ((1 / 2 : ℝ) ^ 2 * (U.transpose * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * M).trace.re) *
              Real.exp (θ * f U) ∂μ +
             ∫ U, ((1 / 2 : ℝ) ^ 2 * (U.transpose * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * M).trace.re) *
              Real.exp (θ * f U) ∂μ)) := by
      simp_rw [hL_pt]
      rw [integral_add]
      · congr 1
        · rw [integral_finset_sum _ fun k _ => hint_gen_L (diagGen k)]
        · rw [integral_finset_sum]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [integral_finset_sum]
            · refine Finset.sum_congr rfl fun k hk => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact integral_add (hint_gen_L (realGivensGen j k (Ne.symm hk)))
                (hint_gen_L (imagGivensGen j k (Ne.symm hk)))
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact (hint_gen_L (realGivensGen j k (Ne.symm hk))).add
                (hint_gen_L (imagGivensGen j k (Ne.symm hk)))
          · intro j _
            exact integrable_finset_sum _ fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact (hint_gen_L (realGivensGen j k (Ne.symm hk))).add
                (hint_gen_L (imagGivensGen j k (Ne.symm hk)))
      · exact integrable_finset_sum _ fun k _ => hint_gen_L (diagGen k)
      · exact integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (hint_gen_L (realGivensGen j k (Ne.symm hk))).add
            (hint_gen_L (imagGivensGen j k (Ne.symm hk)))
    have hR_int :
        (∑ k : Fin n, ∫ U, ((diagGen k).r * ((diagGen k).Q.transpose * (M * U.transpose)).trace.re) ^ 2 *
          Real.exp (θ * f U) ∂μ) +
        (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
          (∫ U, ((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose *
              (M * U.transpose)).trace.re)) ^ 2 * Real.exp (θ * f U) ∂μ +
           ∫ U, ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose *
              (M * U.transpose)).trace.re)) ^ 2 * Real.exp (θ * f U) ∂μ)) =
        ∫ U,
          ((∑ k : Fin n, ((diagGen k).r * ((diagGen k).Q.transpose * (M * U.transpose)).trace.re) ^ 2) +
            ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
              (((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose *
                  (M * U.transpose)).trace.re)) ^ 2 +
               ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose *
                  (M * U.transpose)).trace.re)) ^ 2)) *
          Real.exp (θ * f U) ∂μ := by
      simp_rw [add_mul, Finset.sum_mul, add_mul]
      rw [integral_add]
      · congr 1
        · rw [integral_finset_sum _ fun k _ => hint_gen_R (diagGen k)]
        · rw [integral_finset_sum]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [integral_finset_sum]
            · refine Finset.sum_congr rfl fun k hk => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact (integral_add (hint_gen_R (realGivensGen j k (Ne.symm hk)))
                (hint_gen_R (imagGivensGen j k (Ne.symm hk)))).symm
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact (hint_gen_R (realGivensGen j k (Ne.symm hk))).add
                (hint_gen_R (imagGivensGen j k (Ne.symm hk)))
          · intro j _
            exact integrable_finset_sum _ fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact (hint_gen_R (realGivensGen j k (Ne.symm hk))).add
                (hint_gen_R (imagGivensGen j k (Ne.symm hk)))
      · exact integrable_finset_sum _ fun k _ => hint_gen_R (diagGen k)
      · exact integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (hint_gen_R (realGivensGen j k (Ne.symm hk))).add
            (hint_gen_R (imagGivensGen j k (Ne.symm hk)))
    rw [hL_int, hsum_diag, hsum_off, ← mul_add, hR_int]
  have hbound_int :
      ∫ U,
        ((∑ k : Fin n, ((diagGen k).r * ((diagGen k).Q.transpose * (M * U.transpose)).trace.re) ^ 2) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose *
                (M * U.transpose)).trace.re)) ^ 2 +
             ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose *
                (M * U.transpose)).trace.re)) ^ 2)) *
        Real.exp (θ * f U) ∂μ ≤
      ∫ U, frobenius M ^ 2 * Real.exp (θ * f U) ∂μ := by
    refine integral_mono_ae ?_ (hint_exp.const_mul _) ?_
    · simp_rw [add_mul, Finset.sum_mul, add_mul]
      exact (integrable_finset_sum _ fun k _ => hint_gen_R (diagGen k)).add
        (integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (hint_gen_R (realGivensGen j k (Ne.symm hk))).add
            (hint_gen_R (imagGivensGen j k (Ne.symm hk))))
    · refine hμ.1.mono fun U hU => ?_
      have hg := sum_grad_sq_le_frobenius_sq (M * U.transpose)
      rw [frobenius_mul_right_unitary (isUnitary_transpose hU)] at hg
      exact mul_le_mul_of_nonneg_right hg (le_of_lt (Real.exp_pos _))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (n : ℝ) * ∫ U, f U * Real.exp (θ * f U) ∂μ ≤
      θ * (frobenius M ^ 2 * ∫ U, Real.exp (θ * f U) ∂μ) := by
    calc (n : ℝ) * ∫ U, f U * Real.exp (θ * f U) ∂μ
        = ∫ U, ((n : ℝ) * f U) * Real.exp (θ * f U) ∂μ := by
          simp_rw [mul_assoc]; rw [integral_const_mul]
      _ ≤ θ * ∫ U, frobenius M ^ 2 * Real.exp (θ * f U) ∂μ := by
          rw [hsum_eq]; exact mul_le_mul_of_nonneg_left hbound_int hθ
      _ = θ * (frobenius M ^ 2 * ∫ U, Real.exp (θ * f U) ∂μ) := by
          rw [integral_const_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  linarith

set_option maxHeartbeats 1600000 in
lemma mgf_quad_eigen_le {n : ℕ} (hn : 0 < n) (μ : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (X Y : Square n) (s : ℝ) (hs : X.transpose = (s : ℂ) • X)
    (hlam : 0 < 2 * ((n : ℝ) + s)) :
    ∀ θ : ℝ, 0 ≤ θ →
      ∫ U, Real.exp (θ * (bilinear X Y U U).re) ∂μ ≤
        Real.exp ((4 * (frobenius X * frobenius Y) ^ 2 / (2 * ((n : ℝ) + s))) * θ ^ 2 / 2) := by
  let f : Square n → ℝ := fun U => (bilinear X Y U U).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp (continuous_bilinear_diag X Y)
  let A : ℝ := frobenius X * frobenius Y
  have hA : 0 ≤ A := mul_nonneg (frobenius_nonneg X) (frobenius_nonneg Y)
  have hf_bound : ∀ U, IsUnitary U → |f U| ≤ A := by
    intro U hU
    exact le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le X Y U U hU hU)
  refine mgf_le_of_deriv_le μ hμ f hf_cont A (4 * A ^ 2 / (2 * ((n : ℝ) + s)))
    (div_nonneg (by positivity) (le_of_lt hlam)) hf_bound ?_
  intro θ hθ
  have hgen : ∀ g : RotGen n,
      ∫ U, (g.r ^ 2 * (U.transpose * (g.P.transpose * X + X * g.P - 2 • (g.Q.transpose * X * g.Q)) * U * Y.transpose).trace.re) *
          Real.exp (θ * f U) ∂μ =
        θ * ∫ U, (g.r * (g.Q.transpose * (X * U * Y.transpose * U.transpose +
            (U * Y.transpose * U.transpose * X).transpose)).trace.re) ^ 2 *
          Real.exp (θ * f U) ∂μ := by
    intro g
    let a₁ : Square n → ℝ := fun U => (U.transpose * (g.P.transpose * X + X * g.P) * U * Y.transpose).trace.re
    let a₂ : Square n → ℝ := fun U => (U.transpose * (g.Q.transpose * X + X * g.Q) * U * Y.transpose).trace.re
    let a₃ : Square n → ℝ := fun U => (U.transpose * (g.P.transpose * X * g.P) * U * Y.transpose).trace.re
    let a₄ : Square n → ℝ := fun U => (U.transpose * (g.P.transpose * X * g.Q + g.Q.transpose * X * g.P) * U * Y.transpose).trace.re
    let a₅ : Square n → ℝ := fun U => (U.transpose * (g.Q.transpose * X * g.Q) * U * Y.transpose).trace.re
    have hcont_bil : ∀ Z : Square n, Continuous (fun U : Square n => (U.transpose * Z * U * Y.transpose).trace.re) := by
      intro Z
      have : (fun U : Square n => (U.transpose * Z * U * Y.transpose).trace.re) =
          fun U => (bilinear Z Y U U).re := by ext U; rw [bilinear_eq_trace]
      rw [this]
      exact Complex.continuous_re.comp (continuous_bilinear_diag Z Y)
    let C : ℝ := (frobenius (g.P.transpose * X + X * g.P) +
        frobenius (g.Q.transpose * X + X * g.Q) +
        frobenius (g.P.transpose * X * g.P) +
        frobenius (g.P.transpose * X * g.Q + g.Q.transpose * X * g.P) +
        frobenius (g.Q.transpose * X * g.Q)) * frobenius Y
    have hC : 0 ≤ C := by
      dsimp [C]
      have hC1 : 0 ≤ frobenius (g.P.transpose * X + X * g.P) +
          frobenius (g.Q.transpose * X + X * g.Q) +
          frobenius (g.P.transpose * X * g.P) +
          frobenius (g.P.transpose * X * g.Q + g.Q.transpose * X * g.P) +
          frobenius (g.Q.transpose * X * g.Q) := by
        linarith [frobenius_nonneg (g.P.transpose * X + X * g.P),
          frobenius_nonneg (g.Q.transpose * X + X * g.Q),
          frobenius_nonneg (g.P.transpose * X * g.P),
          frobenius_nonneg (g.P.transpose * X * g.Q + g.Q.transpose * X * g.P),
          frobenius_nonneg (g.Q.transpose * X * g.Q)]
      exact mul_nonneg hC1 (frobenius_nonneg Y)
    have hbound_bil : ∀ Z : Square n, frobenius Z * frobenius Y ≤ C →
        ∀ U, IsUnitary U → |(U.transpose * Z * U * Y.transpose).trace.re| ≤ C := by
      intro Z hZ U hU
      calc |(U.transpose * Z * U * Y.transpose).trace.re|
          = |(bilinear Z Y U U).re| := by rw [bilinear_eq_trace]
        _ ≤ ‖bilinear Z Y U U‖ := Complex.abs_re_le_norm _
        _ ≤ frobenius Z * frobenius Y := norm_bilinear_le Z Y U U hU hU
        _ ≤ C := hZ
    have ha₁_b : ∀ U, IsUnitary U → |a₁ U| ≤ C := by
      refine hbound_bil _ (mul_le_mul_of_nonneg_right ?_ (frobenius_nonneg Y))
      linarith [frobenius_nonneg (g.Q.transpose * X + X * g.Q),
        frobenius_nonneg (g.P.transpose * X * g.P),
        frobenius_nonneg (g.P.transpose * X * g.Q + g.Q.transpose * X * g.P),
        frobenius_nonneg (g.Q.transpose * X * g.Q)]
    have ha₂_b : ∀ U, IsUnitary U → |a₂ U| ≤ C := by
      refine hbound_bil _ (mul_le_mul_of_nonneg_right ?_ (frobenius_nonneg Y))
      linarith [frobenius_nonneg (g.P.transpose * X + X * g.P),
        frobenius_nonneg (g.P.transpose * X * g.P),
        frobenius_nonneg (g.P.transpose * X * g.Q + g.Q.transpose * X * g.P),
        frobenius_nonneg (g.Q.transpose * X * g.Q)]
    have ha₃_b : ∀ U, IsUnitary U → |a₃ U| ≤ C := by
      refine hbound_bil _ (mul_le_mul_of_nonneg_right ?_ (frobenius_nonneg Y))
      linarith [frobenius_nonneg (g.P.transpose * X + X * g.P),
        frobenius_nonneg (g.Q.transpose * X + X * g.Q),
        frobenius_nonneg (g.P.transpose * X * g.Q + g.Q.transpose * X * g.P),
        frobenius_nonneg (g.Q.transpose * X * g.Q)]
    have ha₄_b : ∀ U, IsUnitary U → |a₄ U| ≤ C := by
      refine hbound_bil _ (mul_le_mul_of_nonneg_right ?_ (frobenius_nonneg Y))
      linarith [frobenius_nonneg (g.P.transpose * X + X * g.P),
        frobenius_nonneg (g.Q.transpose * X + X * g.Q),
        frobenius_nonneg (g.P.transpose * X * g.P),
        frobenius_nonneg (g.Q.transpose * X * g.Q)]
    have ha₅_b : ∀ U, IsUnitary U → |a₅ U| ≤ C := by
      refine hbound_bil _ (mul_le_mul_of_nonneg_right ?_ (frobenius_nonneg Y))
      linarith [frobenius_nonneg (g.P.transpose * X + X * g.P),
        frobenius_nonneg (g.Q.transpose * X + X * g.Q),
        frobenius_nonneg (g.P.transpose * X * g.P),
        frobenius_nonneg (g.P.transpose * X * g.Q + g.Q.transpose * X * g.P)]
    have hexpand : ∀ (U : Square n) (ε : ℝ),
        f (rotMat g.r g.P g.Q ε * U) =
          f U + (Real.cos (g.r * ε) - 1) * a₁ U + Real.sin (g.r * ε) * a₂ U +
            (Real.cos (g.r * ε) - 1) ^ 2 * a₃ U +
            (Real.cos (g.r * ε) - 1) * Real.sin (g.r * ε) * a₄ U +
            Real.sin (g.r * ε) ^ 2 * a₅ U := by
      intro U ε
      dsimp [f, a₁, a₂, a₃, a₄, a₅]
      rw [bilinear_eq_trace, bilinear_eq_trace]
      set c : ℂ := ((Real.cos (g.r * ε) - 1 : ℝ) : ℂ)
      set s' : ℂ := ((Real.sin (g.r * ε) : ℝ) : ℂ)
      have hrot : rotMat g.r g.P g.Q ε = 1 + c • g.P + s' • g.Q := rfl
      have hW : (rotMat g.r g.P g.Q ε * U).transpose * X * (rotMat g.r g.P g.Q ε * U) * Y.transpose =
          U.transpose * X * U * Y.transpose +
          c • (U.transpose * (g.P.transpose * X + X * g.P) * U * Y.transpose) +
          s' • (U.transpose * (g.Q.transpose * X + X * g.Q) * U * Y.transpose) +
          (c * c) • (U.transpose * (g.P.transpose * X * g.P) * U * Y.transpose) +
          (c * s') • (U.transpose * (g.P.transpose * X * g.Q + g.Q.transpose * X * g.P) * U * Y.transpose) +
          (s' * s') • (U.transpose * (g.Q.transpose * X * g.Q) * U * Y.transpose) := by
        rw [hrot]
        simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one,
          Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
        module
      rw [hW]
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re]
      have hre_ofReal : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := by
        intro r z; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hre_c : ∀ z : ℂ, (c * z).re = (Real.cos (g.r * ε) - 1) * z.re :=
        fun z => hre_ofReal (Real.cos (g.r * ε) - 1) z
      have hre_s : ∀ z : ℂ, (s' * z).re = Real.sin (g.r * ε) * z.re :=
        fun z => hre_ofReal (Real.sin (g.r * ε)) z
      have hre_cc : ∀ z : ℂ, (c * c * z).re = (Real.cos (g.r * ε) - 1) ^ 2 * z.re := by
        intro z
        rw [show c * c = (((Real.cos (g.r * ε) - 1) ^ 2 : ℝ) : ℂ) by dsimp [c]; push_cast; ring]
        exact hre_ofReal _ z
      have hre_cs : ∀ z : ℂ, (c * s' * z).re = (Real.cos (g.r * ε) - 1) * Real.sin (g.r * ε) * z.re := by
        intro z
        rw [show c * s' = (((Real.cos (g.r * ε) - 1) * Real.sin (g.r * ε) : ℝ) : ℂ) by
          dsimp [c, s']; push_cast; ring]
        exact hre_ofReal _ z
      have hre_ss : ∀ z : ℂ, (s' * s' * z).re = Real.sin (g.r * ε) ^ 2 * z.re := by
        intro z
        rw [show s' * s' = ((Real.sin (g.r * ε) ^ 2 : ℝ) : ℂ) by dsimp [s']; push_cast; ring]
        exact hre_ofReal _ z
      rw [hre_c, hre_s, hre_cc, hre_cs, hre_ss]
    have hibp := ibp_rotMat_limit μ hμ g f a₁ a₂ a₃ a₄ a₅
      hf_cont (hcont_bil _) (hcont_bil _) (hcont_bil _) (hcont_bil _) (hcont_bil _)
      A C hC hf_bound ha₁_b ha₂_b ha₃_b ha₄_b ha₅_b hexpand θ
    have ha15 : ∀ U : Square n,
        a₁ U - 2 * a₅ U =
          (U.transpose * (g.P.transpose * X + X * g.P - 2 • (g.Q.transpose * X * g.Q)) * U * Y.transpose).trace.re := by
      intro U
      dsimp [a₁, a₅]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul]
      simp only [nsmul_eq_mul, Nat.cast_ofNat, Complex.sub_re, Complex.mul_re,
        Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    have ha2_eq : ∀ U : Square n,
        a₂ U = (g.Q.transpose * (X * U * Y.transpose * U.transpose +
          (U * Y.transpose * U.transpose * X).transpose)).trace.re := by
      intro U
      dsimp [a₂]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add,
        Matrix.mul_add, Matrix.trace_add, Complex.add_re, Complex.add_re]
      congr 1
      · congr 1
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      · congr 1
        have htr : (U.transpose * (X * g.Q) * U * Y.transpose).trace =
            (g.Q * (U * Y.transpose * U.transpose * X)).trace := by
          calc (U.transpose * (X * g.Q) * U * Y.transpose).trace
              = ((U.transpose * X) * (g.Q * U * Y.transpose)).trace := by
                simp only [Matrix.mul_assoc]
            _ = ((g.Q * U * Y.transpose) * (U.transpose * X)).trace := Matrix.trace_mul_comm _ _
            _ = (g.Q * (U * Y.transpose * U.transpose * X)).trace := by
                simp only [Matrix.mul_assoc]
        rw [htr, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.trace_mul_comm]
    simp_rw [ha15, ha2_eq] at hibp
    exact hibp
  have hint_exp : Integrable (fun U : Square n => Real.exp (θ * f U)) μ := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul hf_cont)).aestronglyMeasurable
      (Real.exp (|θ| * A)) ?_
    refine hμ.1.mono fun U hU => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc θ * f U ≤ |θ * f U| := le_abs_self _
      _ = |θ| * |f U| := abs_mul _ _
      _ ≤ |θ| * A := mul_le_mul_of_nonneg_left (hf_bound U hU) (abs_nonneg _)
  have hint_gen_L : ∀ g : RotGen n,
      Integrable (fun U : Square n =>
        (g.r ^ 2 * (U.transpose * (g.P.transpose * X + X * g.P - 2 • (g.Q.transpose * X * g.Q)) *
          U * Y.transpose).trace.re) * Real.exp (θ * f U)) μ := by
    intro g
    set Z := g.P.transpose * X + X * g.P - 2 • (g.Q.transpose * X * g.Q)
    have hcont : Continuous (fun U : Square n =>
        (g.r ^ 2 * (U.transpose * Z * U * Y.transpose).trace.re) * Real.exp (θ * f U)) := by
      have h1 : Continuous (fun U : Square n => (U.transpose * Z * U * Y.transpose).trace.re) := by
        have : (fun U : Square n => (U.transpose * Z * U * Y.transpose).trace.re) =
            fun U => (bilinear Z Y U U).re := by ext U; rw [bilinear_eq_trace]
        rw [this]; exact Complex.continuous_re.comp (continuous_bilinear_diag Z Y)
      exact (continuous_const.mul h1).mul (Real.continuous_exp.comp (continuous_const.mul hf_cont))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (g.r ^ 2 * (frobenius Z * frobenius Y) * Real.exp (|θ| * A)) ?_
    refine hμ.1.mono fun U hU => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg g.r),
      abs_of_pos (Real.exp_pos _)]
    have h1 : |(U.transpose * Z * U * Y.transpose).trace.re| ≤ frobenius Z * frobenius Y := by
      rw [← bilinear_eq_trace]
      exact le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le Z Y U U hU hU)
    have h2 : Real.exp (θ * f U) ≤ Real.exp (|θ| * A) := by
      apply Real.exp_le_exp.mpr
      calc θ * f U ≤ |θ * f U| := le_abs_self _
        _ = |θ| * |f U| := abs_mul _ _
        _ ≤ |θ| * A := mul_le_mul_of_nonneg_left (hf_bound U hU) (abs_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg g.r)) h2
      (le_of_lt (Real.exp_pos _))
      (mul_nonneg (sq_nonneg g.r) (mul_nonneg (frobenius_nonneg _) (frobenius_nonneg _)))
  let Bmat : Square n → Square n := fun U =>
    X * U * Y.transpose * U.transpose + (U * Y.transpose * U.transpose * X).transpose
  have hBmat_frob : ∀ U, IsUnitary U → frobenius (Bmat U) ≤ 2 * A := by
    intro U hU
    dsimp [Bmat, A]
    have h1 : frobenius (X * U * Y.transpose * U.transpose) ≤ frobenius X * frobenius Y := by
      calc frobenius (X * U * Y.transpose * U.transpose)
          = frobenius (X * U * Y.transpose) := frobenius_mul_right_unitary (isUnitary_transpose hU)
        _ ≤ frobenius (X * U) * frobenius Y.transpose := frobenius_mul_le _ _
        _ = frobenius X * frobenius Y := by
            rw [frobenius_mul_right_unitary hU, frobenius_transpose]
    have h2 : frobenius ((U * Y.transpose * U.transpose * X).transpose) ≤ frobenius X * frobenius Y := by
      calc frobenius ((U * Y.transpose * U.transpose * X).transpose)
          = frobenius (U * Y.transpose * U.transpose * X) := frobenius_transpose _
        _ ≤ frobenius (U * Y.transpose * U.transpose) * frobenius X := frobenius_mul_le _ _
        _ = frobenius Y * frobenius X := by
            rw [frobenius_mul_right_unitary (isUnitary_transpose hU),
              frobenius_mul_left_unitary hU, frobenius_transpose]
        _ = frobenius X * frobenius Y := mul_comm _ _
    linarith [frobenius_add_le (X * U * Y.transpose * U.transpose)
      ((U * Y.transpose * U.transpose * X).transpose)]
  have hint_gen_R : ∀ g : RotGen n,
      Integrable (fun U : Square n =>
        (g.r * (g.Q.transpose * Bmat U).trace.re) ^ 2 * Real.exp (θ * f U)) μ := by
    intro g
    have hcont : Continuous (fun U : Square n =>
        (g.r * (g.Q.transpose * Bmat U).trace.re) ^ 2 * Real.exp (θ * f U)) := by
      have h1 : Continuous (fun U : Square n => (g.Q.transpose * Bmat U).trace.re) := by
        dsimp [Bmat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
        fun_prop
      exact ((continuous_const.mul h1).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul hf_cont))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      ((|g.r| * (frobenius g.Q * (2 * A))) ^ 2 * Real.exp (|θ| * A)) ?_
    refine hμ.1.mono fun U hU => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have h1 : |(g.Q.transpose * Bmat U).trace.re| ≤ frobenius g.Q * (2 * A) := by
      calc |(g.Q.transpose * Bmat U).trace.re|
          ≤ ‖(g.Q.transpose * Bmat U).trace‖ := Complex.abs_re_le_norm _
        _ ≤ frobenius g.Q.transpose * frobenius (Bmat U) := norm_trace_le_frobenius_mul _ _
        _ = frobenius g.Q * frobenius (Bmat U) := by rw [frobenius_transpose]
        _ ≤ frobenius g.Q * (2 * A) :=
            mul_le_mul_of_nonneg_left (hBmat_frob U hU) (frobenius_nonneg _)
    have hsq : (g.r * (g.Q.transpose * Bmat U).trace.re) ^ 2 ≤
        (|g.r| * (frobenius g.Q * (2 * A))) ^ 2 := by
      rw [← sq_abs (g.r * _), abs_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg g.r)) 2
    have h2 : Real.exp (θ * f U) ≤ Real.exp (|θ| * A) := by
      apply Real.exp_le_exp.mpr
      calc θ * f U ≤ |θ * f U| := le_abs_self _
        _ = |θ| * |f U| := abs_mul _ _
        _ ≤ |θ| * A := mul_le_mul_of_nonneg_left (hf_bound U hU) (abs_nonneg _)
    exact mul_le_mul hsq h2 (le_of_lt (Real.exp_pos _)) (by positivity)
  have hsum_mat :
      (∑ k : Fin n, ((diagGen k).r ^ 2 : ℂ) •
          ((diagGen k).P.transpose * X + X * (diagGen k).P -
            2 • ((diagGen k).Q.transpose * X * (diagGen k).Q))) +
      (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
        ((1 / 2 : ℂ) ^ 2 •
            ((Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * X +
              X * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)) -
              2 • ((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose * X *
                (Matrix.single j k 1 - Matrix.single k j 1))) +
          (1 / 2 : ℂ) ^ 2 •
            ((Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * X +
              X * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)) -
              2 • ((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose * X *
                (Matrix.single j k Complex.I + Matrix.single k j Complex.I))))) =
      ((2 * ((n : ℝ) + s) : ℝ) : ℂ) • X := by
    have hP := sum_P_basis n
    have hQ := sum_Q_transpose_mul_Q_basis X
    have hP_left : (∑ k : Fin n, ((diagGen k).r ^ 2 : ℂ) • ((diagGen k).P.transpose * X)) +
        (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
          ((1 / 2 : ℂ) ^ 2 • ((Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * X) +
           (1 / 2 : ℂ) ^ 2 • ((Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * X))) =
        (n : ℂ) • X := by
      have h1 := congrArg (fun S => S.transpose * X) hP
      simpa only [Matrix.transpose_add, Matrix.transpose_sum, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul,
        Matrix.one_mul] using h1
    have hP_right : (∑ k : Fin n, ((diagGen k).r ^ 2 : ℂ) • (X * (diagGen k).P)) +
        (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
          ((1 / 2 : ℂ) ^ 2 • (X * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ))) +
           (1 / 2 : ℂ) ^ 2 • (X * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ))))) =
        (n : ℂ) • X := by
      have h1 := congrArg (fun S => X * S) hP
      simpa only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_one] using h1
    have hsub : ∀ (c : ℂ) (A₁ A₂ A₃ : Square n),
        c • (A₁ + A₂ - (2 : ℕ) • A₃) = c • A₁ + c • A₂ + c • (-2 : ℂ) • A₃ := by
      intro c A₁ A₂ A₃
      rw [two_smul]
      ext i j
      simp
      ring
    simp_rw [hsub, Finset.sum_add_distrib]
    have hrearr :
        (((∑ k : Fin n, ((diagGen k).r ^ 2 : ℂ) • ((diagGen k).P.transpose * X)) +
          ∑ k : Fin n, ((diagGen k).r ^ 2 : ℂ) • (X * (diagGen k).P)) +
          ∑ k : Fin n, ((diagGen k).r ^ 2 : ℂ) • (-2 : ℂ) • ((diagGen k).Q.transpose * X * (diagGen k).Q)) +
        (((∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (1 / 2 : ℂ) ^ 2 • ((Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * X)) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (1 / 2 : ℂ) ^ 2 • (X * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ))) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (1 / 2 : ℂ) ^ 2 • (-2 : ℂ) •
              ((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose * X *
                (Matrix.single j k 1 - Matrix.single k j 1))) +
         ((∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (1 / 2 : ℂ) ^ 2 • ((Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ)).transpose * X)) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (1 / 2 : ℂ) ^ 2 • (X * (Matrix.single j j (1 : ℂ) + Matrix.single k k (1 : ℂ))) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (1 / 2 : ℂ) ^ 2 • (-2 : ℂ) •
              ((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose * X *
                (Matrix.single j k Complex.I + Matrix.single k j Complex.I)))) =
        ((n : ℂ) • X) + ((n : ℂ) • X) + ((2 : ℂ) • X.transpose) := by
      simp_rw [Finset.sum_add_distrib] at hP_left hP_right hQ
      have hcomb := congrArg₂ (· + ·) (congrArg₂ (· + ·) hP_left.symm hP_right.symm) hQ.symm
      rw [hcomb]
      abel
    rw [hrearr, hs, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    ring
  have hsum_eq :
      ∫ U, ((2 * ((n : ℝ) + s)) * f U) * Real.exp (θ * f U) ∂μ =
        θ * ∫ U,
          ((∑ k : Fin n, ((diagGen k).r * ((diagGen k).Q.transpose * Bmat U).trace.re) ^ 2) +
            ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
              (((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose *
                  Bmat U).trace.re)) ^ 2 +
               ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose *
                  Bmat U).trace.re)) ^ 2)) *
          Real.exp (θ * f U) ∂μ := by
    let Lterm : RotGen n → Square n → ℝ := fun g U =>
      (g.r ^ 2 * (U.transpose * (g.P.transpose * X + X * g.P -
        2 • (g.Q.transpose * X * g.Q)) * U * Y.transpose).trace.re) * Real.exp (θ * f U)
    let Rterm : RotGen n → Square n → ℝ := fun g U =>
      (g.r * (g.Q.transpose * Bmat U).trace.re) ^ 2 * Real.exp (θ * f U)
    have hgen' : ∀ g : RotGen n, ∫ U, Lterm g U ∂μ = θ * ∫ U, Rterm g U ∂μ := hgen
    have hint_L : ∀ g : RotGen n, Integrable (Lterm g) μ := hint_gen_L
    have hint_R : ∀ g : RotGen n, Integrable (Rterm g) μ := hint_gen_R
    have hL_pt : ∀ U : Square n,
        ((2 * ((n : ℝ) + s)) * f U) * Real.exp (θ * f U) =
          (∑ k : Fin n, Lterm (diagGen k) U) +
          (∑ j : Fin n, ∑ k ∈ (Finset.univ.filter (· ≠ j)).attach,
            (Lterm (realGivensGen j k.1 (Ne.symm (Finset.mem_filter.mp k.2).2)) U +
             Lterm (imagGivensGen j k.1 (Ne.symm (Finset.mem_filter.mp k.2).2)) U)) := by
      intro U
      dsimp [Lterm]
      simp_rw [← add_mul, ← Finset.sum_mul, ← add_mul]
      congr 1
      let φ : Square n → ℝ := fun S => (U.transpose * S * U * Y.transpose).trace.re
      have hφ_add : ∀ S₁ S₂, φ (S₁ + S₂) = φ S₁ + φ S₂ := fun S₁ S₂ => by
        dsimp [φ]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have hφ_sum : ∀ (t : Finset (Fin n)) (g : Fin n → Square n),
          φ (∑ i ∈ t, g i) = ∑ i ∈ t, φ (g i) := by
        intro t g
        dsimp [φ]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
      have hφ_smul : ∀ (r : ℝ) (S : Square n), φ ((r : ℂ) • S) = r * φ S := fun r S => by
        dsimp [φ]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul]
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      have hM := congrArg φ hsum_mat
      have hhalf : ((1 / 2 : ℂ) ^ 2) = (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) := by norm_num
      have hr2 : ∀ k : Fin n, (((diagGen k).r : ℂ) ^ 2) = ((((diagGen k).r ^ 2 : ℝ) : ℂ)) := by
        intro k; norm_cast
      rw [hφ_add, hφ_smul, hφ_sum, hφ_sum] at hM
      simp_rw [hr2, hφ_smul] at hM
      simp_rw [hφ_sum, hφ_add, hhalf, hφ_smul] at hM
      have hfU : f U = φ X := by dsimp [f, φ]; rw [bilinear_eq_trace]
      rw [hfU, ← hM]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_attach (Finset.univ.filter (· ≠ j))]
      rfl
    have hR_pt : ∀ U : Square n,
        ((∑ k : Fin n, ((diagGen k).r * ((diagGen k).Q.transpose * Bmat U).trace.re) ^ 2) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose *
                Bmat U).trace.re)) ^ 2 +
             ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose *
                Bmat U).trace.re)) ^ 2)) *
        Real.exp (θ * f U) =
          (∑ k : Fin n, Rterm (diagGen k) U) +
          (∑ j : Fin n, ∑ k ∈ (Finset.univ.filter (· ≠ j)).attach,
            (Rterm (realGivensGen j k.1 (Ne.symm (Finset.mem_filter.mp k.2).2)) U +
             Rterm (imagGivensGen j k.1 (Ne.symm (Finset.mem_filter.mp k.2).2)) U)) := by
      intro U
      dsimp [Rterm]
      simp_rw [add_mul, Finset.sum_mul, add_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_attach (Finset.univ.filter (· ≠ j))]
      rfl
    have hint_L2 : ∀ g₁ g₂ : RotGen n, Integrable (fun U => Lterm g₁ U + Lterm g₂ U) μ :=
      fun g₁ g₂ => (hint_L g₁).add (hint_L g₂)
    have hint_R2 : ∀ g₁ g₂ : RotGen n, Integrable (fun U => Rterm g₁ U + Rterm g₂ U) μ :=
      fun g₁ g₂ => (hint_R g₁).add (hint_R g₂)
    simp_rw [hL_pt, hR_pt]
    rw [integral_add
      (integrable_finset_sum _ fun k _ => hint_L (diagGen k))
      (integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => hint_L2 _ _)]
    rw [integral_add
      (integrable_finset_sum _ fun k _ => hint_R (diagGen k))
      (integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => hint_R2 _ _)]
    rw [mul_add]
    congr 1
    · rw [integral_finset_sum _ fun k _ => hint_L (diagGen k),
        integral_finset_sum _ fun k _ => hint_R (diagGen k), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hgen' (diagGen k)
    · rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => hint_L2 _ _,
        integral_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => hint_R2 _ _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum _ fun k _ => hint_L2 _ _,
        integral_finset_sum _ fun k _ => hint_R2 _ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_add (hint_L _) (hint_L _),
        integral_add (hint_R _) (hint_R _), mul_add, hgen', hgen']
  have hbound_int :
      ∫ U,
        ((∑ k : Fin n, ((diagGen k).r * ((diagGen k).Q.transpose * Bmat U).trace.re) ^ 2) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (· ≠ j),
            (((1 / 2 : ℝ) * (((Matrix.single j k (1 : ℂ) - Matrix.single k j 1).transpose *
                Bmat U).trace.re)) ^ 2 +
             ((1 / 2 : ℝ) * (((Matrix.single j k Complex.I + Matrix.single k j Complex.I).transpose *
                Bmat U).trace.re)) ^ 2)) *
        Real.exp (θ * f U) ∂μ ≤
      ∫ U, (4 * A ^ 2) * Real.exp (θ * f U) ∂μ := by
    refine integral_mono_ae ?_ (hint_exp.const_mul _) ?_
    · simp_rw [add_mul, Finset.sum_mul, add_mul]
      exact (integrable_finset_sum _ fun k _ => hint_gen_R (diagGen k)).add
        (integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k hk => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact (hint_gen_R (realGivensGen j k (Ne.symm hk))).add
            (hint_gen_R (imagGivensGen j k (Ne.symm hk))))
    · refine hμ.1.mono fun U hU => ?_
      have hg := sum_grad_sq_le_frobenius_sq (Bmat U)
      have hb := hBmat_frob U hU
      have hsq : frobenius (Bmat U) ^ 2 ≤ 4 * A ^ 2 := by
        have h2 := pow_le_pow_left₀ (frobenius_nonneg _) hb 2
        linarith
      exact mul_le_mul_of_nonneg_right (le_trans hg hsq) (le_of_lt (Real.exp_pos _))
  have h1 : (2 * ((n : ℝ) + s)) * ∫ U, f U * Real.exp (θ * f U) ∂μ ≤
      θ * ((4 * A ^ 2) * ∫ U, Real.exp (θ * f U) ∂μ) := by
    calc (2 * ((n : ℝ) + s)) * ∫ U, f U * Real.exp (θ * f U) ∂μ
        = ∫ U, ((2 * ((n : ℝ) + s)) * f U) * Real.exp (θ * f U) ∂μ := by
          have heq : (fun U : Square n => ((2 * ((n : ℝ) + s)) * f U) * Real.exp (θ * f U)) =
              fun U => (2 * ((n : ℝ) + s)) * (f U * Real.exp (θ * f U)) := by ext U; ring
          rw [heq, integral_const_mul]
      _ ≤ θ * ∫ U, (4 * A ^ 2) * Real.exp (θ * f U) ∂μ := by
          rw [hsum_eq]; exact mul_le_mul_of_nonneg_left hbound_int hθ
      _ = θ * ((4 * A ^ 2) * ∫ U, Real.exp (θ * f U) ∂μ) := by
          rw [integral_const_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlam]
  linarith

lemma mgf_quad_le {n : ℕ} (hn : 0 < n) (μ : Measure (Square n)) [IsProbabilityMeasure μ]
    (hμ : IsHaar μ) (X Y : Square n) :
    ∀ θ : ℝ, 0 ≤ θ →
      ∫ U, Real.exp (θ * (bilinear X Y U U).re) ∂μ ≤
        Real.exp ((12 * (frobenius X * frobenius Y) ^ 2 / (n : ℝ)) * θ ^ 2 / 2) := by
  let Xsym : Square n := ((1 / 2 : ℂ) • (X + X.transpose))
  let Xskew : Square n := ((1 / 2 : ℂ) • (X - X.transpose))
  have hsplit : X = Xsym + Xskew := by
    ext i j; simp [Xsym, Xskew]; ring
  have hsym : Xsym.transpose = ((1 : ℝ) : ℂ) • Xsym := by
    ext i j; simp [Xsym]; ring
  have hskew : Xskew.transpose = ((-1 : ℝ) : ℂ) • Xskew := by
    ext i j; simp [Xskew]; ring
  have hnorm_sym : frobenius Xsym ≤ frobenius X := by
    dsimp [Xsym]
    rw [frobenius_smul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hadd := frobenius_add_le X X.transpose
    rw [frobenius_transpose] at hadd
    linarith
  have hnorm_skew : frobenius Xskew ≤ frobenius X := by
    dsimp [Xskew]
    rw [frobenius_smul, sub_eq_add_neg]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hadd := frobenius_add_le X (-X.transpose)
    rw [frobenius_neg, frobenius_transpose] at hadd
    linarith
  intro θ hθ
  let A : ℝ := frobenius X * frobenius Y
  have hA : 0 ≤ A := mul_nonneg (frobenius_nonneg X) (frobenius_nonneg Y)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbil_add : ∀ U : Square n,
      (bilinear X Y U U).re = (bilinear Xsym Y U U).re + (bilinear Xskew Y U U).re := by
    intro U
    conv_lhs => rw [hsplit]
    simp only [bilinear_eq_trace, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  have hmgf_sym : ∫ U, Real.exp ((2 * θ) * (bilinear Xsym Y U U).re) ∂μ ≤
      Real.exp ((2 * A ^ 2 / (n : ℝ)) * (2 * θ) ^ 2 / 2) := by
    have hlam : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by linarith
    have h1 := mgf_quad_eigen_le hn μ hμ Xsym Y 1 hsym hlam (2 * θ) (by linarith)
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have hA_sym : frobenius Xsym * frobenius Y ≤ A :=
      mul_le_mul_of_nonneg_right hnorm_sym (frobenius_nonneg Y)
    have hA_sq : (frobenius Xsym * frobenius Y) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (frobenius_nonneg _) (frobenius_nonneg _)) hA_sym 2
    have hdenom : 2 * (n : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith
    have hfrac : 4 * (frobenius Xsym * frobenius Y) ^ 2 / (2 * ((n : ℝ) + 1)) ≤ 2 * A ^ 2 / (n : ℝ) := by
      calc 4 * (frobenius Xsym * frobenius Y) ^ 2 / (2 * ((n : ℝ) + 1))
          ≤ 4 * A ^ 2 / (2 * ((n : ℝ) + 1)) := by gcongr
        _ ≤ 4 * A ^ 2 / (2 * (n : ℝ)) := by gcongr
        _ = 2 * A ^ 2 / (n : ℝ) := by ring
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)) (by norm_num)
  have hmgf_skew : ∫ U, Real.exp ((2 * θ) * (bilinear Xskew Y U U).re) ∂μ ≤
      Real.exp ((4 * A ^ 2 / (n : ℝ)) * (2 * θ) ^ 2 / 2) := by
    by_cases hn1 : n = 1
    · subst hn1
      have hzero : Xskew = 0 := by
        ext i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj
        dsimp [Xskew]
        simp
      have hbil0 : ∀ U : Square 1, (bilinear Xskew Y U U).re = 0 := by
        intro U; rw [hzero, bilinear_eq_trace]; simp
      simp_rw [hbil0, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
      exact Real.one_le_exp (by positivity)
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
        have : 2 ≤ n := by omega
        exact_mod_cast this
      have hlam : (0 : ℝ) < 2 * ((n : ℝ) + (-1)) := by linarith
      have h1 := mgf_quad_eigen_le hn μ hμ Xskew Y (-1) hskew hlam (2 * θ) (by linarith)
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have hA_skew : frobenius Xskew * frobenius Y ≤ A :=
        mul_le_mul_of_nonneg_right hnorm_skew (frobenius_nonneg Y)
      have hA_sq : (frobenius Xskew * frobenius Y) ^ 2 ≤ A ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (frobenius_nonneg _) (frobenius_nonneg _)) hA_skew 2
      have hdenom : (n : ℝ) ≤ 2 * ((n : ℝ) + (-1)) := by linarith
      have hfrac : 4 * (frobenius Xskew * frobenius Y) ^ 2 / (2 * ((n : ℝ) + (-1))) ≤
          4 * A ^ 2 / (n : ℝ) := by
        calc 4 * (frobenius Xskew * frobenius Y) ^ 2 / (2 * ((n : ℝ) + (-1)))
            ≤ 4 * A ^ 2 / (2 * ((n : ℝ) + (-1))) := by gcongr
          _ ≤ 4 * A ^ 2 / (n : ℝ) := by gcongr
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)) (by norm_num)
  -- Cauchy-Schwarz: ∫ e^{θ(u+v)} ≤ (∫ e^{2θu})^{1/2} (∫ e^{2θv})^{1/2}
  -- Even simpler: by AM-GM, for any s > 0, e^{a + b} = (s e^a)(s^{-1} e^b) ≤ (s^2 e^{2a} + s^{-2} e^{2b}) / 2!
  -- Choose s = exp((B2 - B1) / 4) where B1 = 4 A^2 θ^2 / n and B2 = 8 A^2 θ^2 / n!
  let B1 : ℝ := (2 * A ^ 2 / (n : ℝ)) * (2 * θ) ^ 2 / 2
  let B2 : ℝ := (4 * A ^ 2 / (n : ℝ)) * (2 * θ) ^ 2 / 2
  let s : ℝ := Real.exp ((B2 - B1) / 4)
  have hs_pos : 0 < s := Real.exp_pos _
  have hint_sym : Integrable (fun U : Square n => Real.exp ((2 * θ) * (bilinear Xsym Y U U).re)) μ := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_re.comp (continuous_bilinear_diag Xsym Y)))).aestronglyMeasurable
      (Real.exp (|2 * θ| * (frobenius Xsym * frobenius Y))) ?_
    refine hμ.1.mono fun U hU => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hb : |(bilinear Xsym Y U U).re| ≤ frobenius Xsym * frobenius Y :=
      le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le Xsym Y U U hU hU)
    calc (2 * θ) * (bilinear Xsym Y U U).re
        ≤ |(2 * θ) * (bilinear Xsym Y U U).re| := le_abs_self _
      _ = |2 * θ| * |(bilinear Xsym Y U U).re| := abs_mul _ _
      _ ≤ |2 * θ| * (frobenius Xsym * frobenius Y) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hint_skew : Integrable (fun U : Square n => Real.exp ((2 * θ) * (bilinear Xskew Y U U).re)) μ := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_re.comp (continuous_bilinear_diag Xskew Y)))).aestronglyMeasurable
      (Real.exp (|2 * θ| * (frobenius Xskew * frobenius Y))) ?_
    refine hμ.1.mono fun U hU => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hb : |(bilinear Xskew Y U U).re| ≤ frobenius Xskew * frobenius Y :=
      le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le Xskew Y U U hU hU)
    calc (2 * θ) * (bilinear Xskew Y U U).re
        ≤ |(2 * θ) * (bilinear Xskew Y U U).re| := le_abs_self _
      _ = |2 * θ| * |(bilinear Xskew Y U U).re| := abs_mul _ _
      _ ≤ |2 * θ| * (frobenius Xskew * frobenius Y) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hint_main : Integrable (fun U : Square n => Real.exp (θ * (bilinear X Y U U).re)) μ := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_re.comp (continuous_bilinear_diag X Y)))).aestronglyMeasurable
      (Real.exp (|θ| * A)) ?_
    refine hμ.1.mono fun U hU => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hb : |(bilinear X Y U U).re| ≤ A :=
      le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le X Y U U hU hU)
    calc θ * (bilinear X Y U U).re
        ≤ |θ * (bilinear X Y U U).re| := le_abs_self _
      _ = |θ| * |(bilinear X Y U U).re| := abs_mul _ _
      _ ≤ |θ| * A := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hamgm : ∀ U : Square n,
      Real.exp (θ * (bilinear X Y U U).re) ≤
        (s ^ 2 / 2) * Real.exp ((2 * θ) * (bilinear Xsym Y U U).re) +
        (s⁻¹ ^ 2 / 2) * Real.exp ((2 * θ) * (bilinear Xskew Y U U).re) := by
    intro U
    rw [hbil_add U, mul_add, Real.exp_add]
    set u := Real.exp (θ * (bilinear Xsym Y U U).re)
    set v := Real.exp (θ * (bilinear Xskew Y U U).re)
    have hu2 : Real.exp ((2 * θ) * (bilinear Xsym Y U U).re) = u ^ 2 := by
      dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; ring
    have hv2 : Real.exp ((2 * θ) * (bilinear Xskew Y U U).re) = v ^ 2 := by
      dsimp [v]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hu2, hv2]
    have hsq : 0 ≤ (s * u - s⁻¹ * v) ^ 2 := sq_nonneg _
    have hs1 : s * s⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hs_pos)
    have hprod : (s * u) * (s⁻¹ * v) = u * v := by
      calc (s * u) * (s⁻¹ * v) = (s * s⁻¹) * (u * v) := by ring
        _ = u * v := by rw [hs1, one_mul]
    nlinarith [hsq, hprod]
  have hint_le : ∫ U, Real.exp (θ * (bilinear X Y U U).re) ∂μ ≤
      (s ^ 2 / 2) * Real.exp B1 + (s⁻¹ ^ 2 / 2) * Real.exp B2 := by
    calc ∫ U, Real.exp (θ * (bilinear X Y U U).re) ∂μ
        ≤ ∫ U, ((s ^ 2 / 2) * Real.exp ((2 * θ) * (bilinear Xsym Y U U).re) +
            (s⁻¹ ^ 2 / 2) * Real.exp ((2 * θ) * (bilinear Xskew Y U U).re)) ∂μ :=
          integral_mono hint_main ((hint_sym.const_mul _).add (hint_skew.const_mul _)) hamgm
      _ = (s ^ 2 / 2) * ∫ U, Real.exp ((2 * θ) * (bilinear Xsym Y U U).re) ∂μ +
          (s⁻¹ ^ 2 / 2) * ∫ U, Real.exp ((2 * θ) * (bilinear Xskew Y U U).re) ∂μ := by
          rw [integral_add (hint_sym.const_mul _) (hint_skew.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (s ^ 2 / 2) * Real.exp B1 + (s⁻¹ ^ 2 / 2) * Real.exp B2 := by
          gcongr
  have hcomb : (s ^ 2 / 2) * Real.exp B1 + (s⁻¹ ^ 2 / 2) * Real.exp B2 =
      Real.exp ((B1 + B2) / 2) := by
    dsimp [s]
    have h1 : Real.exp ((B2 - B1) / 4) ^ 2 * Real.exp B1 = Real.exp ((B1 + B2) / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h2 : (Real.exp ((B2 - B1) / 4))⁻¹ ^ 2 * Real.exp B2 = Real.exp ((B1 + B2) / 2) := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    linarith
  have hB12 : (B1 + B2) / 2 = (12 * A ^ 2 / (n : ℝ)) * θ ^ 2 / 2 := by
    dsimp [B1, B2]; ring
  rw [hcomb, hB12] at hint_le
  exact hint_le

lemma mgf_couple_re_le {n : ℕ} (hn : 0 < n) (μ ν : Measure (Square n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHaar μ) (hν : IsHaar ν) (X Y : Square n) (same : Bool) :
    ∀ θ : ℝ, 0 ≤ θ →
      ∫ p, Real.exp (θ * (bilinear X Y p.1 p.2).re) ∂(couple μ ν same) ≤
        Real.exp ((12 * (frobenius X * frobenius Y) ^ 2 / (n : ℝ)) * θ ^ 2 / 2) := by
  intro θ hθ
  let A : ℝ := frobenius X * frobenius Y
  cases same
  · dsimp [couple]
    have hint : Integrable (fun p : Square n × Square n => Real.exp (θ * (bilinear X Y p.1 p.2).re))
        (μ.prod ν) := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_re.comp (continuous_bilinear_pair X Y)))).aestronglyMeasurable
        (Real.exp (|θ| * A)) ?_
      refine (ae_unitary_prod μ ν hμ hν).mono fun p hp => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have hb : |(bilinear X Y p.1 p.2).re| ≤ A :=
        le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le X Y p.1 p.2 hp.1 hp.2)
      calc θ * (bilinear X Y p.1 p.2).re
          ≤ |θ * (bilinear X Y p.1 p.2).re| := le_abs_self _
        _ = |θ| * |(bilinear X Y p.1 p.2).re| := abs_mul _ _
        _ ≤ |θ| * A := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    rw [integral_prod_symm _ hint]
    have hinner : ∀ V : Square n, IsUnitary V →
        ∫ U, Real.exp (θ * (bilinear X Y U V).re) ∂μ ≤
          Real.exp ((12 * A ^ 2 / (n : ℝ)) * θ ^ 2 / 2) := by
      intro V hV
      have heq : (fun U : Square n => Real.exp (θ * (bilinear X Y U V).re)) =
          fun U => Real.exp (θ * (U.transpose * (X * V * Y.transpose)).trace.re) := by
        ext U; rw [bilinear_eq_trace, Matrix.mul_assoc U.transpose, Matrix.mul_assoc U.transpose]
      rw [heq]
      have h1 := mgf_linear_le hn μ hμ (X * V * Y.transpose) θ hθ
      refine le_trans h1 (Real.exp_le_exp.mpr ?_)
      have hM : frobenius (X * V * Y.transpose) ≤ A := by
        calc frobenius (X * V * Y.transpose)
            ≤ frobenius (X * V) * frobenius Y.transpose := frobenius_mul_le _ _
          _ = frobenius X * frobenius Y := by
              rw [frobenius_mul_right_unitary hV, frobenius_transpose]
      have hM2 : frobenius (X * V * Y.transpose) ^ 2 ≤ 12 * A ^ 2 := by
        have hsq := pow_le_pow_left₀ (frobenius_nonneg _) hM 2
        nlinarith [sq_nonneg A]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM2 (le_of_lt hn_pos)) (sq_nonneg θ))
        (by norm_num)
    have hconst_int : ∫ _V : Square n, Real.exp ((12 * A ^ 2 / (n : ℝ)) * θ ^ 2 / 2) ∂ν =
        Real.exp ((12 * A ^ 2 / (n : ℝ)) * θ ^ 2 / 2) := by
      simp [integral_const]
    rw [← hconst_int]
    refine integral_mono_ae (hint.integral_prod_right) (integrable_const _) ?_
    exact hν.1.mono fun V hV => hinner V hV
  · dsimp [couple]
    have hmeas : Measurable (fun U : Square n => (U, U)) :=
      (continuous_id.prodMk continuous_id).measurable
    have hcont_exp : Continuous (fun p : Square n × Square n =>
        Real.exp (θ * (bilinear X Y p.1 p.2).re)) :=
      Real.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_re.comp (continuous_bilinear_pair X Y)))
    rw [integral_map (f := fun p : Square n × Square n => Real.exp (θ * (bilinear X Y p.1 p.2).re))
      hmeas.aemeasurable hcont_exp.aestronglyMeasurable]
    exact mgf_quad_le hn μ hμ X Y θ hθ

/-! Section 7: Tail bounds for norm and squared norm -/

lemma tail_re_le {n : ℕ} (hn : 0 < n) (μ ν : Measure (Square n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHaar μ) (hν : IsHaar ν) (X Y : Square n) (same : Bool)
    (hA : 0 < frobenius X * frobenius Y) (t : ℝ) (ht : 0 < t) :
    ((couple μ ν same) {p | t < (bilinear X Y p.1 p.2).re}).toReal ≤
      Real.exp (-(n : ℝ) * t ^ 2 / (24 * (frobenius X * frobenius Y) ^ 2)) := by
  haveI := isProbabilityMeasure_couple μ ν same
  set law := couple μ ν same
  set A := frobenius X * frobenius Y
  set σ2 := 12 * A ^ 2 / (n : ℝ)
  have hσ2 : 0 < σ2 := div_pos (by positivity) (Nat.cast_pos.mpr hn)
  set θ := t / σ2
  have hθ : 0 < θ := div_pos ht hσ2
  have hint : Integrable (fun p : Square n × Square n =>
      Real.exp (θ * (bilinear X Y p.1 p.2).re)) law := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_re.comp (continuous_bilinear_pair X Y)))).aestronglyMeasurable
      (Real.exp (|θ| * A)) ?_
    refine (ae_unitary_couple μ ν hμ hν same).mono fun p hp => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hb : |(bilinear X Y p.1 p.2).re| ≤ A :=
      le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le X Y p.1 p.2 hp.1 hp.2)
    calc θ * (bilinear X Y p.1 p.2).re
        ≤ |θ * (bilinear X Y p.1 p.2).re| := le_abs_self _
      _ = |θ| * |(bilinear X Y p.1 p.2).re| := abs_mul _ _
      _ ≤ |θ| * A := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hmarkov : Real.exp (θ * t) * (law {p | Real.exp (θ * t) ≤
      Real.exp (θ * (bilinear X Y p.1 p.2).re)}).toReal ≤
      ∫ p, Real.exp (θ * (bilinear X Y p.1 p.2).re) ∂law :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
      hint (Real.exp (θ * t))
  have hsub : {p : Square n × Square n | t < (bilinear X Y p.1 p.2).re} ⊆
      {p | Real.exp (θ * t) ≤ Real.exp (θ * (bilinear X Y p.1 p.2).re)} := by
    intro p hp
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hp) (le_of_lt hθ))
  have hmeas_le : (law {p | t < (bilinear X Y p.1 p.2).re}).toReal ≤
      (law {p | Real.exp (θ * t) ≤ Real.exp (θ * (bilinear X Y p.1 p.2).re)}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hmgf := mgf_couple_re_le hn μ ν hμ hν X Y same θ (le_of_lt hθ)
  have h1 : Real.exp (θ * t) * (law {p | t < (bilinear X Y p.1 p.2).re}).toReal ≤
      Real.exp (σ2 * θ ^ 2 / 2) :=
    le_trans (mul_le_mul_of_nonneg_left hmeas_le (le_of_lt (Real.exp_pos _)))
      (le_trans hmarkov hmgf)
  calc (law {p | t < (bilinear X Y p.1 p.2).re}).toReal
      ≤ Real.exp (-(θ * t)) * Real.exp (σ2 * θ ^ 2 / 2) := by
        rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact h1
    _ = Real.exp (σ2 * θ ^ 2 / 2 - θ * t) := by rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp (-(n : ℝ) * t ^ 2 / (24 * A ^ 2)) := by
        congr 1
        dsimp [θ, σ2]
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
        have hA_ne : A ≠ 0 := ne_of_gt hA
        field_simp [hn_ne, hA_ne]
        ring

lemma tail_norm_le {n : ℕ} (hn : 0 < n) (μ ν : Measure (Square n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHaar μ) (hν : IsHaar ν) (X Y : Square n) (same : Bool)
    (hA : 0 < frobenius X * frobenius Y) (t : ℝ) (ht : 0 < t) :
    ((couple μ ν same) {p | t < ‖bilinear X Y p.1 p.2‖}).toReal ≤
      4 * Real.exp (-(n : ℝ) * t ^ 2 / (48 * (frobenius X * frobenius Y) ^ 2)) := by
  haveI := isProbabilityMeasure_couple μ ν same
  set law := couple μ ν same
  set A := frobenius X * frobenius Y
  set s := t / Real.sqrt 2
  have hs : 0 < s := div_pos ht (Real.sqrt_pos.mpr (by norm_num))
  have hsub : {p : Square n × Square n | t < ‖bilinear X Y p.1 p.2‖} ⊆
      {p | s < (bilinear X Y p.1 p.2).re} ∪
      {p | s < (bilinear (-X) Y p.1 p.2).re} ∪
      {p | s < (bilinear ((-Complex.I) • X) Y p.1 p.2).re} ∪
      {p | s < (bilinear (Complex.I • X) Y p.1 p.2).re} := by
    intro p hp
    set z := bilinear X Y p.1 p.2
    have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq : t ^ 2 < z.re ^ 2 + z.im ^ 2 := by
      rw [← hnorm]; exact pow_lt_pow_left₀ hp (le_of_lt ht) (by norm_num)
    have hs2 : s ^ 2 = t ^ 2 / 2 := by
      dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]
    have hre_neg : (bilinear (-X) Y p.1 p.2).re = -z.re := by
      dsimp [z]; rw [bilinear_eq_trace, bilinear_eq_trace]
      simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
    have him_pos : (bilinear ((-Complex.I) • X) Y p.1 p.2).re = z.im := by
      dsimp [z]; rw [bilinear_eq_trace, bilinear_eq_trace]
      simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    have him_neg : (bilinear (Complex.I • X) Y p.1 p.2).re = -z.im := by
      dsimp [z]; rw [bilinear_eq_trace, bilinear_eq_trace]
      simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, hre_neg, him_pos, him_neg] at hnot
    rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hre_sq : z.re ^ 2 ≤ s ^ 2 := by nlinarith
    have him_sq : z.im ^ 2 ≤ s ^ 2 := by nlinarith
    linarith
  have hm_union : (law {p | t < ‖bilinear X Y p.1 p.2‖}).toReal ≤
      (law {p | s < (bilinear X Y p.1 p.2).re}).toReal +
      (law {p | s < (bilinear (-X) Y p.1 p.2).re}).toReal +
      (law {p | s < (bilinear ((-Complex.I) • X) Y p.1 p.2).re}).toReal +
      (law {p | s < (bilinear (Complex.I • X) Y p.1 p.2).re}).toReal := by
    have h1 := measure_mono (μ := law) hsub
    have h2 : law ({p | s < (bilinear X Y p.1 p.2).re} ∪
        {p | s < (bilinear (-X) Y p.1 p.2).re} ∪
        {p | s < (bilinear ((-Complex.I) • X) Y p.1 p.2).re} ∪
        {p | s < (bilinear (Complex.I • X) Y p.1 p.2).re}) ≤
      law {p | s < (bilinear X Y p.1 p.2).re} +
      law {p | s < (bilinear (-X) Y p.1 p.2).re} +
      law {p | s < (bilinear ((-Complex.I) • X) Y p.1 p.2).re} +
      law {p | s < (bilinear (Complex.I • X) Y p.1 p.2).re} := by
      calc _ ≤ law ({p | s < (bilinear X Y p.1 p.2).re} ∪
                {p | s < (bilinear (-X) Y p.1 p.2).re} ∪
                {p | s < (bilinear ((-Complex.I) • X) Y p.1 p.2).re}) +
              law {p | s < (bilinear (Complex.I • X) Y p.1 p.2).re} := measure_union_le (μ := law) _ _
        _ ≤ (law ({p | s < (bilinear X Y p.1 p.2).re} ∪
                {p | s < (bilinear (-X) Y p.1 p.2).re}) +
              law {p | s < (bilinear ((-Complex.I) • X) Y p.1 p.2).re}) +
              law {p | s < (bilinear (Complex.I • X) Y p.1 p.2).re} := by
              gcongr; exact measure_union_le (μ := law) _ _
        _ ≤ _ := by gcongr; exact measure_union_le (μ := law) _ _
    have h3 := ENNReal.toReal_mono (by finiteness) (le_trans h1 h2)
    rw [ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
      ENNReal.toReal_add (by finiteness) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h3
    exact h3
  have hA1 : frobenius (-X) * frobenius Y = A := by rw [frobenius_neg]
  have hA2 : frobenius ((-Complex.I) • X) * frobenius Y = A := by
    rw [frobenius_smul]; simp [A]
  have hA3 : frobenius (Complex.I • X) * frobenius Y = A := by
    rw [frobenius_smul]; simp [A]
  have ht1 := tail_re_le hn μ ν hμ hν X Y same hA s hs
  have ht2 := tail_re_le hn μ ν hμ hν (-X) Y same (by rwa [hA1]) s hs
  have ht3 := tail_re_le hn μ ν hμ hν ((-Complex.I) • X) Y same (by rwa [hA2]) s hs
  have ht4 := tail_re_le hn μ ν hμ hν (Complex.I • X) Y same (by rwa [hA3]) s hs
  rw [hA1] at ht2; rw [hA2] at ht3; rw [hA3] at ht4
  have hexp_eq : -(n : ℝ) * s ^ 2 / (24 * A ^ 2) = -(n : ℝ) * t ^ 2 / (48 * A ^ 2) := by
    dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hexp_eq] at ht1 ht2 ht3 ht4
  linarith

lemma two_add_sq_le_exp_add_exp_neg (x : ℝ) :
    2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  have hpos : ∀ y : ℝ, 0 ≤ y → 2 + y ^ 2 ≤ Real.exp y + Real.exp (-y) := by
    intro y hy
    let g : ℝ → ℝ := fun t => Real.exp t + Real.exp (-t) - 2 - t ^ 2
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact Continuous.continuousOn (by dsimp [g]; fun_prop)
      · exact Differentiable.differentiableOn (by dsimp [g]; fun_prop)
      · intro t ht
        rw [interior_Ici] at ht
        have hd : HasDerivAt g (Real.exp t - Real.exp (-t) - 2 * t) t := by
          have h1 : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-t)) t := by
            simpa using (hasDerivAt_id t).neg.exp
          have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          have h3 := (((Real.hasDerivAt_exp t).add h1).sub_const 2).sub h2
          exact h3.congr_deriv (by ring)
        rw [hd.deriv]
        have hmono2 : MonotoneOn (fun u => Real.exp u - Real.exp (-u) - 2 * u) (Set.Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
          · exact Continuous.continuousOn (by fun_prop)
          · exact Differentiable.differentiableOn (by fun_prop)
          · intro u hu
            have hd2 : HasDerivAt (fun v => Real.exp v - Real.exp (-v) - 2 * v)
                (Real.exp u + Real.exp (-u) - 2) u := by
              have h1 : HasDerivAt (fun v => Real.exp (-v)) (-Real.exp (-u)) u := by
                simpa using (hasDerivAt_id u).neg.exp
              have h2 : HasDerivAt (fun v => 2 * v) 2 u := by
                simpa using (hasDerivAt_id u).const_mul 2
              have h3 := ((Real.hasDerivAt_exp u).sub h1).sub h2
              exact h3.congr_deriv (by ring)
            rw [hd2.deriv]
            have h1 : Real.exp u + Real.exp (-u) ≥ 2 := by
              have hmul : Real.exp u * Real.exp (-u) = 1 := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
              have hp : 0 < Real.exp u := Real.exp_pos u
              nlinarith
            linarith
        have h0 := hmono2 (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (le_of_lt ht)) (le_of_lt ht)
        simpa using h0
    have h0 := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hy) hy
    dsimp [g] at h0
    simp only [Real.exp_zero, neg_zero, sq, mul_zero, sub_zero] at h0
    linarith
  rcases le_total 0 x with hx | hx
  · exact hpos x hx
  · have h := hpos (-x) (by linarith)
    simpa [neg_neg, add_comm] using h

lemma integral_norm_sq_le {n : ℕ} (hn : 0 < n) (μ ν : Measure (Square n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHaar μ) (hν : IsHaar ν) (X Y : Square n) (same : Bool)
    (hA : 0 < frobenius X * frobenius Y) :
    ∫ p, ‖bilinear X Y p.1 p.2‖ ^ 2 ∂(couple μ ν same) ≤
      48 * (frobenius X * frobenius Y) ^ 2 / (n : ℝ) := by
  haveI := isProbabilityMeasure_couple μ ν same
  set law := couple μ ν same
  set A := frobenius X * frobenius Y
  set σ2 := 12 * A ^ 2 / (n : ℝ)
  have hσ2 : 0 < σ2 := div_pos (by positivity) (Nat.cast_pos.mpr hn)
  have hre_sq : ∀ (Z : Square n), frobenius Z * frobenius Y = A →
      ∫ p, (bilinear Z Y p.1 p.2).re ^ 2 ∂law ≤ 2 * σ2 := by
    intro Z hZ
    set θ := (Real.sqrt σ2)⁻¹
    have hθ : 0 < θ := inv_pos.mpr (Real.sqrt_pos.mpr hσ2)
    have hθ2 : θ ^ 2 * σ2 = 1 := by
      dsimp [θ]; rw [inv_pow, Real.sq_sqrt (le_of_lt hσ2), inv_mul_cancel₀ (ne_of_gt hσ2)]
    have hmgf1 := mgf_couple_re_le hn μ ν hμ hν Z Y same θ (le_of_lt hθ)
    have hmgf2 := mgf_couple_re_le hn μ ν hμ hν (-Z) Y same θ (le_of_lt hθ)
    rw [hZ] at hmgf1
    have hZneg : frobenius (-Z) * frobenius Y = A := by rw [frobenius_neg, hZ]
    rw [hZneg] at hmgf2
    have hneg_eq : ∀ p : Square n × Square n,
        (bilinear (-Z) Y p.1 p.2).re = -(bilinear Z Y p.1 p.2).re := by
      intro p; rw [bilinear_eq_trace, bilinear_eq_trace]
      simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg]
    simp_rw [hneg_eq, mul_neg] at hmgf2
    have hint_sq : Integrable (fun p : Square n × Square n => (bilinear Z Y p.1 p.2).re ^ 2) law := by
      refine Integrable.of_bound
        ((Complex.continuous_re.comp (continuous_bilinear_pair Z Y)).pow 2).aestronglyMeasurable
        (A ^ 2) ?_
      refine (ae_unitary_couple μ ν hμ hν same).mono fun p hp => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hb : |(bilinear Z Y p.1 p.2).re| ≤ A := by
        rw [← hZ]; exact le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le Z Y p.1 p.2 hp.1 hp.2)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hint_e1 : Integrable (fun p : Square n × Square n =>
        Real.exp (θ * (bilinear Z Y p.1 p.2).re)) law := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_re.comp (continuous_bilinear_pair Z Y)))).aestronglyMeasurable
        (Real.exp (|θ| * A)) ?_
      refine (ae_unitary_couple μ ν hμ hν same).mono fun p hp => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have hb : |(bilinear Z Y p.1 p.2).re| ≤ A := by
        rw [← hZ]; exact le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le Z Y p.1 p.2 hp.1 hp.2)
      calc θ * (bilinear Z Y p.1 p.2).re ≤ |θ * (bilinear Z Y p.1 p.2).re| := le_abs_self _
        _ = |θ| * |(bilinear Z Y p.1 p.2).re| := abs_mul _ _
        _ ≤ |θ| * A := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    have hint_e2 : Integrable (fun p : Square n × Square n =>
        Real.exp (-(θ * (bilinear Z Y p.1 p.2).re))) law := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_re.comp (continuous_bilinear_pair Z Y))).neg).aestronglyMeasurable
        (Real.exp (|θ| * A)) ?_
      refine (ae_unitary_couple μ ν hμ hν same).mono fun p hp => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have hb : |(bilinear Z Y p.1 p.2).re| ≤ A := by
        rw [← hZ]; exact le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le Z Y p.1 p.2 hp.1 hp.2)
      calc -(θ * (bilinear Z Y p.1 p.2).re) ≤ |-(θ * (bilinear Z Y p.1 p.2).re)| := le_abs_self _
        _ = |θ| * |(bilinear Z Y p.1 p.2).re| := by rw [abs_neg, abs_mul]
        _ ≤ |θ| * A := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    have hpt : ∀ p : Square n × Square n,
        2 + θ ^ 2 * (bilinear Z Y p.1 p.2).re ^ 2 ≤
          Real.exp (θ * (bilinear Z Y p.1 p.2).re) + Real.exp (-(θ * (bilinear Z Y p.1 p.2).re)) := by
      intro p
      have h := two_add_sq_le_exp_add_exp_neg (θ * (bilinear Z Y p.1 p.2).re)
      rwa [mul_pow] at h
    have hint_le : 2 + θ ^ 2 * ∫ p, (bilinear Z Y p.1 p.2).re ^ 2 ∂law ≤
        2 * Real.exp (σ2 * θ ^ 2 / 2) := by
      calc 2 + θ ^ 2 * ∫ p, (bilinear Z Y p.1 p.2).re ^ 2 ∂law
          = ∫ p, (2 + θ ^ 2 * (bilinear Z Y p.1 p.2).re ^ 2) ∂law := by
            rw [integral_add (integrable_const _) (hint_sq.const_mul _),
              integral_const, probReal_univ, one_smul, integral_const_mul]
        _ ≤ ∫ p, (Real.exp (θ * (bilinear Z Y p.1 p.2).re) +
              Real.exp (-(θ * (bilinear Z Y p.1 p.2).re))) ∂law :=
            integral_mono ((integrable_const _).add (hint_sq.const_mul _)) (hint_e1.add hint_e2) hpt
        _ = (∫ p, Real.exp (θ * (bilinear Z Y p.1 p.2).re) ∂law) +
              (∫ p, Real.exp (-(θ * (bilinear Z Y p.1 p.2).re)) ∂law) :=
            integral_add hint_e1 hint_e2
        _ ≤ 2 * Real.exp (σ2 * θ ^ 2 / 2) := by linarith
    have hexp_half : Real.exp (σ2 * θ ^ 2 / 2) ≤ 2 := by
      have h1 : σ2 * θ ^ 2 / 2 = 1 / 2 := by
        rw [mul_comm, hθ2]
      rw [h1]
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ))
        linarith
      have h3 : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hbound : θ ^ 2 * ∫ p, (bilinear Z Y p.1 p.2).re ^ 2 ∂law ≤ 2 := by linarith
    calc ∫ p, (bilinear Z Y p.1 p.2).re ^ 2 ∂law
        = σ2 * (θ ^ 2 * ∫ p, (bilinear Z Y p.1 p.2).re ^ 2 ∂law) := by
          rw [← mul_assoc, mul_comm σ2, hθ2, one_mul]
      _ ≤ σ2 * 2 := mul_le_mul_of_nonneg_left hbound (le_of_lt hσ2)
      _ = 2 * σ2 := mul_comm _ _
  have h1 := hre_sq X rfl
  have h2 := hre_sq ((-Complex.I) • X) (by rw [frobenius_smul]; simp [A])
  have him_eq : ∀ p : Square n × Square n,
      (bilinear ((-Complex.I) • X) Y p.1 p.2).re = (bilinear X Y p.1 p.2).im := by
    intro p; rw [bilinear_eq_trace, bilinear_eq_trace]
    simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
  simp_rw [him_eq] at h2
  have hnorm_eq : ∀ p : Square n × Square n,
      ‖bilinear X Y p.1 p.2‖ ^ 2 = (bilinear X Y p.1 p.2).re ^ 2 + (bilinear X Y p.1 p.2).im ^ 2 := by
    intro p; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hint_re : Integrable (fun p : Square n × Square n => (bilinear X Y p.1 p.2).re ^ 2) law := by
    refine Integrable.of_bound
      ((Complex.continuous_re.comp (continuous_bilinear_pair X Y)).pow 2).aestronglyMeasurable
      (A ^ 2) ?_
    refine (ae_unitary_couple μ ν hμ hν same).mono fun p hp => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (le_trans (Complex.abs_re_le_norm _) (norm_bilinear_le X Y p.1 p.2 hp.1 hp.2)) 2
  have hint_im : Integrable (fun p : Square n × Square n => (bilinear X Y p.1 p.2).im ^ 2) law := by
    refine Integrable.of_bound
      ((Complex.continuous_im.comp (continuous_bilinear_pair X Y)).pow 2).aestronglyMeasurable
      (A ^ 2) ?_
    refine (ae_unitary_couple μ ν hμ hν same).mono fun p hp => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (le_trans (Complex.abs_im_le_norm _) (norm_bilinear_le X Y p.1 p.2 hp.1 hp.2)) 2
  simp_rw [hnorm_eq]
  rw [integral_add hint_re hint_im]
  have h48 : 48 * A ^ 2 / (n : ℝ) = 2 * σ2 + 2 * σ2 := by dsimp [σ2]; ring
  linarith

lemma tail_norm_sq_le {n : ℕ} (hn : 0 < n) (μ ν : Measure (Square n))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsHaar μ) (hν : IsHaar ν) (X Y : Square n) (same : Bool)
    (hA : 0 < frobenius X * frobenius Y) (t : ℝ) (ht : 0 < t) :
    ((couple μ ν same) {p | t < |‖bilinear X Y p.1 p.2‖ ^ 2 -
        ∫ q, ‖bilinear X Y q.1 q.2‖ ^ 2 ∂(couple μ ν same)|}).toReal ≤
      2 * Real.exp (-(1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / (frobenius X * frobenius Y) ^ 4) := by
  haveI := isProbabilityMeasure_couple μ ν same
  set law := couple μ ν same
  set A := frobenius X * frobenius Y
  set μ2 := ∫ q, ‖bilinear X Y q.1 q.2‖ ^ 2 ∂law
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hμ2_nonneg : 0 ≤ μ2 := integral_nonneg fun _ => sq_nonneg _
  have hμ2_le_A2 : μ2 ≤ A ^ 2 := by
    have hconst : ∫ _q : Square n × Square n, A ^ 2 ∂law = A ^ 2 := by simp [integral_const]
    rw [← hconst]
    refine integral_mono_ae ?_ (integrable_const _) ?_
    · refine Integrable.of_bound
        (((continuous_bilinear_pair X Y).norm).pow 2).aestronglyMeasurable (A ^ 2) ?_
      refine (ae_unitary_couple μ ν hμ hν same).mono fun p hp => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_bilinear_le X Y p.1 p.2 hp.1 hp.2) 2
    · refine (ae_unitary_couple μ ν hμ hν same).mono fun p hp => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_bilinear_le X Y p.1 p.2 hp.1 hp.2) 2
  have hμ2_le : μ2 ≤ 48 * A ^ 2 / (n : ℝ) := integral_norm_sq_le hn μ ν hμ hν X Y same hA
  by_cases ht_ge : A ^ 2 ≤ t
  · have hzero : law {p | t < |‖bilinear X Y p.1 p.2‖ ^ 2 - μ2|} = 0 := by
      refine measure_mono_null (t := {p | ¬ (IsUnitary p.1 ∧ IsUnitary p.2)}) ?_ ?_
      · intro p hp hunit
        simp only [Set.mem_setOf_eq] at hp
        have hle : ‖bilinear X Y p.1 p.2‖ ^ 2 ≤ A ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_bilinear_le X Y p.1 p.2 hunit.1 hunit.2) 2
        have habs : |‖bilinear X Y p.1 p.2‖ ^ 2 - μ2| ≤ A ^ 2 := by
          rw [abs_le]; constructor <;> linarith [sq_nonneg ‖bilinear X Y p.1 p.2‖]
        linarith
      · exact ae_unitary_couple μ ν hμ hν same
    rw [hzero, ENNReal.toReal_zero]
    positivity
  · push_neg at ht_ge
    by_cases ht_small : t ≤ 96 * A ^ 2 / (n : ℝ)
    · have hprob : (law {p | t < |‖bilinear X Y p.1 p.2‖ ^ 2 - μ2|}).toReal ≤ 1 := by
        have h1 : law {p | t < |‖bilinear X Y p.1 p.2‖ ^ 2 - μ2|} ≤ law Set.univ :=
          measure_mono (Set.subset_univ _)
        have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
        simpa [probReal_univ] using h2
      have harg : (1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4 ≤ 1 / 2 := by
        have htsq : t ^ 2 ≤ (96 * A ^ 2 / (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt ht) ht_small 2
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hA4 : 0 < A ^ 4 := by positivity
        rw [div_le_iff₀ hA4]
        have hstep : (n : ℝ) * t ^ 2 ≤ 96 ^ 2 * A ^ 4 / (n : ℝ) := by
          calc (n : ℝ) * t ^ 2 ≤ (n : ℝ) * (96 * A ^ 2 / (n : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left htsq (le_of_lt hn_pos)
            _ = 96 ^ 2 * A ^ 4 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
        have hstep2 : 96 ^ 2 * A ^ 4 / (n : ℝ) ≤ 96 ^ 2 * A ^ 4 :=
          div_le_self (by positivity) hn1
        linarith
      have hrhs : 1 ≤ 2 * Real.exp (-(1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4) := by
        have h1 : Real.exp (-(1 / 2 : ℝ)) ≤
            Real.exp (-(1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4) := by
          apply Real.exp_le_exp.mpr
          have hrew : -(1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4 =
              -((1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4) := by ring
          linarith
        have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ))
          linarith
        linarith
      linarith
    · push_neg at ht_small
      have hsub : {p : Square n × Square n | t < |‖bilinear X Y p.1 p.2‖ ^ 2 - μ2|} ⊆
          {p | Real.sqrt t < ‖bilinear X Y p.1 p.2‖} := by
        intro p hp
        simp only [Set.mem_setOf_eq] at hp ⊢
        have hlt_neg : ¬ (‖bilinear X Y p.1 p.2‖ ^ 2 - μ2 < -t) := by
          have h48 : 0 ≤ 48 * A ^ 2 / (n : ℝ) := by positivity
          have h96 : 96 * A ^ 2 / (n : ℝ) = 2 * (48 * A ^ 2 / (n : ℝ)) := by ring
          linarith [sq_nonneg ‖bilinear X Y p.1 p.2‖, hμ2_le, ht_small, h48, h96]
        have hpos : t < ‖bilinear X Y p.1 p.2‖ ^ 2 - μ2 := by
          rcases lt_or_ge (‖bilinear X Y p.1 p.2‖ ^ 2 - μ2) 0 with hneg | hnn
          · rw [abs_of_neg hneg] at hp; exfalso; exact hlt_neg (by linarith)
          · rwa [abs_of_nonneg hnn] at hp
        have hgt : t < ‖bilinear X Y p.1 p.2‖ ^ 2 := by linarith
        have hsqrt : Real.sqrt t < Real.sqrt (‖bilinear X Y p.1 p.2‖ ^ 2) :=
          Real.sqrt_lt_sqrt (le_of_lt ht) hgt
        rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
      have hmeas_le : (law {p | t < |‖bilinear X Y p.1 p.2‖ ^ 2 - μ2|}).toReal ≤
          (law {p | Real.sqrt t < ‖bilinear X Y p.1 p.2‖}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      have htail := tail_norm_le hn μ ν hμ hν X Y same hA (Real.sqrt t) (Real.sqrt_pos.mpr ht)
      rw [Real.sq_sqrt (le_of_lt ht)] at htail
      have hexp_cmp : 4 * Real.exp (-(n : ℝ) * t / (48 * A ^ 2)) ≤
          2 * Real.exp (-(1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4) := by
        have hdiff : (1 : ℝ) ≤ (n : ℝ) * t / (48 * A ^ 2) -
            (1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4 := by
          have ht_div : t ^ 2 / A ^ 4 ≤ t / A ^ 2 := by
            have hA4 : 0 < A ^ 4 := by positivity
            have hA2 : 0 < A ^ 2 := by positivity
            rw [div_le_div_iff₀ hA4 hA2]
            have hlt := mul_lt_mul_of_pos_left ht_ge (mul_pos ht hA2)
            nlinarith
          have hterm : (1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4 ≤
              (1 / 20000 : ℝ) * ((n : ℝ) * t / A ^ 2) := by
            have hrew1 : (1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4 =
                (1 / 20000 : ℝ) * (n : ℝ) * (t ^ 2 / A ^ 4) := by ring
            have hrew2 : (1 / 20000 : ℝ) * ((n : ℝ) * t / A ^ 2) =
                (1 / 20000 : ℝ) * (n : ℝ) * (t / A ^ 2) := by ring
            rw [hrew1, hrew2]
            exact mul_le_mul_of_nonneg_left ht_div (by positivity)
          have hbig : 96 < (n : ℝ) * t / A ^ 2 := by
            rw [lt_div_iff₀ (by positivity : (0 : ℝ) < A ^ 2)]
            have h1 := (div_lt_iff₀ hn_pos).mp ht_small
            linarith
          have hrew3 : (n : ℝ) * t / (48 * A ^ 2) = (1 / 48 : ℝ) * ((n : ℝ) * t / A ^ 2) := by ring
          linarith
        have h2e : (2 : ℝ) ≤ Real.exp ((n : ℝ) * t / (48 * A ^ 2) -
            (1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4) := by
          have h1 := Real.add_one_le_exp ((n : ℝ) * t / (48 * A ^ 2) -
            (1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4)
          linarith
        have hmul := mul_le_mul_of_nonneg_left h2e
          (le_of_lt (Real.exp_pos (-(n : ℝ) * t / (48 * A ^ 2))))
        rw [← Real.exp_add] at hmul
        have harg : -(n : ℝ) * t / (48 * A ^ 2) +
            ((n : ℝ) * t / (48 * A ^ 2) - (1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4) =
            -(1 / 20000 : ℝ) * (n : ℝ) * t ^ 2 / A ^ 4 := by ring
        rw [harg] at hmul
        linarith
      exact le_trans (le_trans hmeas_le htail) hexp_cmp

end OMA.P_mo_97444

open OMA.S_mo_97444 OMA.P_mo_97444

theorem OMA.solution : type_of% @OMA.S_mo_97444.main := by
  refine ⟨1 / 20000, by norm_num, ?_⟩
  intro n μ ν hμ_prob hν_prob hn hμ hν X Y same
  dsimp only
  refine ⟨fun U V hU hV => norm_bilinear_le X Y U V hU hV, ?_⟩
  intro hA t ht
  have hmean : ∫ W, bilinear X Y W.1 W.2 ∂(couple μ ν same) = 0 :=
    integral_bilinear_couple_eq_zero μ ν hμ hν X Y same
  refine ⟨?_, ?_⟩
  · simp_rw [hmean, sub_zero]
    have h1 := tail_norm_le hn μ ν hμ hν X Y same hA t ht
    refine le_trans h1 ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hA2 : (0 : ℝ) < (frobenius X * frobenius Y) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by positivity) hA2]
    nlinarith [sq_nonneg t, mul_pos hn_pos hA2]
  · exact tail_norm_sq_le hn μ ν hμ hν X Y same hA t ht

