import OMAStatements.S_mo_405619

theorem OMA.solution : type_of% @OMA.S_mo_405619.main := by
  intro d a b hab u v hu hv
  let dv : Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ := fun i x => fderiv ℝ v x (Pi.single i 1)
  let f : Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ := fun i x => u x * dv i x
  have hdv_cd : ∀ i, ContDiff ℝ 1 (dv i) := by
    intro i
    have hv1 : ContDiff ℝ 1 (fderiv ℝ v) :=
      (contDiff_succ_iff_fderiv.mp hv).2.2
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp hv1
  have hf_cd : ∀ i, ContDiff ℝ 1 (f i) := fun i => hu.mul (hdv_cd i)
  let f' : Fin (d + 1) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    fun i x => fderiv ℝ (f i) x
  have hf_diff : ∀ i x, HasFDerivAt (f i) (f' i x) x := fun i x =>
    ((hf_cd i).differentiable (by norm_num) x).hasFDerivAt
  let F : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ := fun x i => f i x
  let F' : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
    fun x => ContinuousLinearMap.pi (fun i => f' i x)
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable
    a b hab F F' ∅ Set.countable_empty
    (continuousOn_pi.mpr fun i => (hf_cd i).continuous.continuousOn)
    (fun x _ => hasFDerivAt_pi.mpr fun i => hf_diff i x)
    (by
      have hcont : Continuous (fun x => ∑ i : Fin (d + 1), F' x (Pi.single i 1) i) :=
        continuous_finsetSum _ fun i _ => by
          change Continuous (fun x => (fderiv ℝ (f i) x) (Pi.single i (1 : ℝ)))
          exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
            ((hf_cd i).continuous_fderiv (by norm_num))
      exact hcont.integrableOn_Icc)
  have hderiv_eq : ∀ x,
      (u x * ∑ i : Fin (d + 1), fderiv ℝ (dv i) x (Pi.single i 1) +
        ∑ i : Fin (d + 1), fderiv ℝ u x (Pi.single i 1) * dv i x) =
      ∑ i : Fin (d + 1), F' x (Pi.single i 1) i := by
    intro x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hu' := (hu.differentiable (by norm_num) x).hasFDerivAt
    have hdv' := ((hdv_cd i).differentiable (by norm_num) x).hasFDerivAt
    have h1 : HasFDerivAt (f i) (u x • fderiv ℝ (dv i) x + dv i x • fderiv ℝ u x) x :=
      hu'.mul hdv'
    have h2 : f' i x = u x • fderiv ℝ (dv i) x + dv i x • fderiv ℝ u x :=
      (hf_diff i x).unique h1
    change u x * fderiv ℝ (dv i) x (Pi.single i 1) + fderiv ℝ u x (Pi.single i 1) * dv i x =
      f' i x (Pi.single i 1)
    rw [h2]
    simp [mul_comm]
  exact (MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x _ => hderiv_eq x)).trans hdiv
