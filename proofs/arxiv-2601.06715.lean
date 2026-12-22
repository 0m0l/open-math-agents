import OMAStatements.S_arxiv_2601_06715

/-!
Gaussian kernel density estimation, following Yu and Yu, Proposition 12.
The product law makes the variance of the empirical average equal to the
single-sample variance divided by the sample size. The kernel lies between
zero and the reciprocal of its normalizer.
Credit: @Oceanswave
-/

open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2601_06715

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main := by
  intro d n hn t ht μ _ x
  let E := EuclideanSpace ℝ (Fin d)
  let K : E → ℝ := fun y => gaussianKernel d t (y - x)
  let M := gaussianNormalizer d t
  let P := Measure.pi (fun _ : Fin n => μ)
  let X (i : Fin n) (s : Fin n → E) := K (s i)
  let A (s : Fin n → E) := (n : ℝ)⁻¹ * ∑ i, X i s
  let p := ∫ y, K y ∂μ
  change (∫ s, (A s - p)^2 ∂P) ≤ p / ((n:ℝ)*M)
  have hM : 0 < M := by dsimp [M, gaussianNormalizer]; positivity
  have hK : Measurable K := by dsimp [K, gaussianKernel]; fun_prop
  have bounds : ∀ᵐ y ∂μ, K y ∈ Set.Icc 0 (1 / M) := by
    apply Eventually.of_forall
    intro y
    change 0 ≤ Real.exp _ / M ∧ Real.exp _ / M ≤ 1 / M
    exact ⟨div_nonneg (Real.exp_pos _).le hM.le,
      div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) hM.le⟩
  have hL := memLp_of_bounded bounds hK.aestronglyMeasurable 2
  have hInt (i : Fin n) : Integrable (X i) P :=
    (hL.comp_measurePreserving (measurePreserving_eval _ i)).integrable (by norm_num)
  have single (i : Fin n) : (∫ s, X i s ∂P) = p :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).hasLaw.integral_comp hK.aestronglyMeasurable
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have mean : (∫ s, A s ∂P) = p := by
    dsimp only [A]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hInt i)]
    have eqsum : (∑ i : Fin n, ∫ s : Fin n → E, X i s ∂P) = ∑ _i : Fin n, p :=
      Finset.sum_congr rfl (fun i _ => single i)
    rw [eqsum]
    simp only [ Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hA : Measurable A := by
    dsimp [A,X]
    fun_prop
  have centered := variance_eq_integral (μ := P) hA.aemeasurable
  rw [mean] at centered
  rw [← centered, variance_const_mul]
  have sumVar := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => K) (fun _ => hL)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at sumVar
  change (n:ℝ)⁻¹ ^ 2 * variance (fun s => ∑ i, K (s i)) P ≤ _
  have eqF : (fun s : Fin n → E => ∑ i, K (s i)) = ∑ i : Fin n, (fun s : Fin n → E => K (s i)) := by ext s; simp
  rw [eqF, sumVar]
  have bound := variance_le_sub_mul_sub bounds hK.aemeasurable
  change variance K μ ≤ (1/M-p)*(p-0) at bound
  have hv : variance K μ ≤ p/M  := by
    rw [sub_zero] at bound
    calc
      _ ≤ _ := bound
      _ = p / M - p^2 := by ring
      _ ≤ _ := sub_le_self _ (sq_nonneg _)
  calc
    _ = variance K μ / n := by field_simp
    _ ≤ (p / M) / n := div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)
    _ = _ := by rw [div_div, mul_comm M]
