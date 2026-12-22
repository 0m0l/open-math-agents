import OMAStatements.S_mo_38698

open scoped BigOperators Matrix.Norms.Frobenius InnerProductSpace

namespace OMA.Mo38698Proof

open OMA.S_mo_38698 InnerProductSpace

/-- Hadamard's inequality for complex matrices, using Gram–Schmidt on the columns. -/
private lemma norm_det_le_columns {r : ℕ} (M : Mat r) :
    ‖M.det‖ ≤ ∏ j, Real.sqrt (∑ i, ‖M i j‖ ^ 2) := by
  let v (j : Fin r) : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun i => M i j)
  let e := EuclideanSpace.basisFun (Fin r) ℂ
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin r)) = Fintype.card (Fin r) :=
    finrank_euclideanSpace
  let b := gramSchmidtOrthonormalBasis hdim v
  have hmatrix : e.toBasis.toMatrix v = M := by
    apply Matrix.ext
    intro i j
    rfl
  have hchange : e.toBasis.det v = e.toBasis.det (b.toBasis) * b.toBasis.det v := by
    simp only [Module.Basis.det_apply, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix]
  have htriangular : b.toBasis.det v = ∏ j, ⟪b j, v j⟫_ℂ :=
    gramSchmidtOrthonormalBasis_det hdim v
  calc
    ‖M.det‖ = ‖e.toBasis.det v‖ := by rw [Module.Basis.det_apply, hmatrix]
    _ = ‖b.toBasis.det v‖ := by
      rw [hchange, norm_mul]
      change ‖e.toBasis.det b‖ * ‖b.toBasis.det v‖ = ‖b.toBasis.det v‖
      rw [e.det_to_matrix_orthonormalBasis b, one_mul]
    _ = ∏ j, ‖⟪b j, v j⟫_ℂ‖ := by rw [htriangular, norm_prod]
    _ ≤ ∏ j, Real.sqrt (∑ i, ‖M i j‖ ^ 2) := by
      apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
      intro j _
      have h := norm_inner_le_norm (𝕜 := ℂ) (b j) (v j)
      rw [b.norm_eq_one, one_mul, EuclideanSpace.norm_eq] at h
      exact h

/-- A product of `k + 1` matrices expands over the `k` interior vertices of a path. -/
private lemma listProduct_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {k : ℕ} (X : Fin (k + 1) → Matrix ι ι R) (a b : ι) :
    (List.ofFn X).prod a b =
      ∑ p : Fin k → ι, ∏ j : Fin (k + 1),
        X j (Fin.cons (α := fun _ => ι) a p j) (Fin.snoc (α := fun _ => ι) p b j) := by
  induction k generalizing a b with
  | zero =>
    simp [List.ofFn_succ, Fin.snoc_zero]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ι)
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, ← e.sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    have hpath : e (c, q) = Fin.cons (α := fun _ => ι) c q := rfl
    rw [hpath, ← Fin.cons_snoc_eq_snoc_cons c q b]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

private noncomputable def signedStandard {r n : ℕ} (A : Fin r → Mat n) : Mat n :=
  ∑ σ : Equiv.Perm (Fin r),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • (List.ofFn (fun j => A (σ j))).prod

/-- The columns of the path matrix record the entries available on successive edges. -/
private def pathMatrix {k n : ℕ} (A : Fin (k + 1) → Mat n) (a b : Fin n)
    (p : Fin k → Fin n) : Mat (k + 1) :=
  Matrix.of fun i j =>
    A i (Fin.cons (α := fun _ => Fin n) a p j) (Fin.snoc (α := fun _ => Fin n) p b j)

private lemma signedStandard_apply {k n : ℕ} (A : Fin (k + 1) → Mat n) (a b : Fin n) :
    signedStandard A a b = ∑ p : Fin k → Fin n, (pathMatrix A a b p).det := by
  simp only [signedStandard, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    listProduct_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.det_apply', pathMatrix, Matrix.of_apply]

private noncomputable def envelope {r n : ℕ} (A : Fin r → Mat n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => Real.sqrt (∑ i, ‖A i a b‖ ^ 2)

private lemma norm_signedStandard_apply_le {k n : ℕ} (A : Fin (k + 1) → Mat n) (a b : Fin n) :
    ‖signedStandard A a b‖ ≤ (envelope A ^ (k + 1)) a b := by
  rw [signedStandard_apply]
  calc
    ‖∑ p : Fin k → Fin n, (pathMatrix A a b p).det‖ ≤
        ∑ p : Fin k → Fin n, ‖(pathMatrix A a b p).det‖ := norm_sum_le _ _
    _ ≤ ∑ p : Fin k → Fin n, ∏ j : Fin (k + 1),
          envelope A (Fin.cons (α := fun _ => Fin n) a p j)
            (Fin.snoc (α := fun _ => Fin n) p b j) := by
      apply Finset.sum_le_sum
      intro p _
      exact norm_det_le_columns (pathMatrix A a b p)
    _ = (envelope A ^ (k + 1)) a b := by
      simpa only [List.ofFn_const, List.prod_replicate] using
        (listProduct_apply (fun _ : Fin (k + 1) => envelope A) a b).symm

private lemma frobenius_eq_sqrt {n : ℕ} {R : Type*} [SeminormedAddCommGroup R]
    (M : Matrix (Fin n) (Fin n) R) : ‖M‖ = Real.sqrt (∑ a, ∑ b, ‖M a b‖ ^ 2) := by
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, Real.sqrt_eq_rpow]

private lemma frobenius_sq {n : ℕ} {R : Type*} [SeminormedAddCommGroup R]
    (M : Matrix (Fin n) (Fin n) R) : ‖M‖ ^ 2 = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
  rw [frobenius_eq_sqrt, Real.sq_sqrt (by positivity)]

private lemma envelope_norm_le {r n : ℕ} (A : Fin r → Mat n) (hA : ∀ i, ‖A i‖ ≤ 1) :
    ‖envelope A‖ ≤ Real.sqrt r := by
  rw [frobenius_eq_sqrt]
  apply Real.sqrt_le_sqrt
  simp only [envelope, Matrix.of_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc
    (∑ a, ∑ b, ∑ i, ‖A i a b‖ ^ 2) = ∑ a, ∑ i, ∑ b, ‖A i a b‖ ^ 2 := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ‖A i a b‖ ^ 2 := Finset.sum_comm
    _ = ∑ i, ‖A i‖ ^ 2 := by simp only [frobenius_sq]
    _ ≤ ∑ _ : Fin r, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hA i) 2
    _ = r := by simp

private lemma signedStandard_norm_le {k n : ℕ} (A : Fin (k + 1) → Mat n) :
    ‖signedStandard A‖ ≤ ‖envelope A ^ (k + 1)‖ := by
  rw [frobenius_eq_sqrt, frobenius_eq_sqrt]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (norm_signedStandard_apply_le A a b).trans (Real.le_norm_self _)

private lemma normalizedStandard_norm_le {r n : ℕ} (hr : 0 < r) (A : Fin r → Mat n)
    (hA : ∀ i, ‖A i‖ ≤ 1) :
    ‖normalizedStandard A‖ ≤ (Real.sqrt r) ^ r / (r.factorial : ℝ) := by
  cases r with
  | zero => omega
  | succ k =>
    change ‖(Nat.factorial (k + 1) : ℂ)⁻¹ • signedStandard A‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact (signedStandard_norm_le A).trans <|
      (norm_pow_le' (envelope A) hr).trans <|
      pow_le_pow_left₀ (norm_nonneg _) (envelope_norm_le A hA) _

/-- The degree `r` term in the exponential series at `r` controls the factorial. -/
private lemma sqrt_pow_div_factorial_le {r : ℕ} (hr : 0 < r) :
    (Real.sqrt r) ^ r / (r.factorial : ℝ) ≤ (Real.exp 1 / Real.sqrt r) ^ r := by
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  rw [div_pow, le_div_iff₀ (pow_pos hs _), div_mul_eq_mul_div, ← mul_pow,
    Real.mul_self_sqrt (Nat.cast_nonneg r), ← Real.exp_nat_mul, mul_one]
  exact Real.pow_div_factorial_le_exp r (Nat.cast_nonneg r) r

end OMA.Mo38698Proof

open OMA.Mo38698Proof in
theorem OMA.solution : type_of% @OMA.S_mo_38698.main := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge ((Real.exp 1 / ε) ^ 2)
  refine ⟨N + 1, ?_⟩
  intro r hr n A hA
  have hrpos : 0 < r := by omega
  have hNle : (N : ℝ) ≤ r := by exact_mod_cast (show N ≤ r by omega)
  have hs : Real.exp 1 / ε ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (hN.trans hNle)
  have hrate : Real.exp 1 / Real.sqrt r ≤ ε := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hrpos))).mpr
    simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hs
  exact (normalizedStandard_norm_le hrpos A hA).trans <|
    (sqrt_pow_div_factorial_le hrpos).trans <|
    pow_le_pow_left₀ (by positivity) hrate r
