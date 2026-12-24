import OMAStatements.S_mo_76857
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_76857.main := by
  intro V _ G x y p hp N hN ε hε
  classical
  set μ := OMA.S_mo_76857.deletionLaw p hp with hμ
  set P := Measure.pi (fun _ : Fin N => μ) with hP
  set f : (Sym2 V → Bool) → ℝ := fun a => OMA.S_mo_76857.hit (OMA.S_mo_76857.retained G a) x y with hf
  have f01 : ∀ a, f a ∈ Set.Icc (0:ℝ) 1 := by
    intro a
    simp only [hf, OMA.S_mo_76857.hit]
    split_ifs <;> norm_num
  set X : Fin N → (Fin N → Sym2 V → Bool) → ℝ := fun i ω => f (ω i) with hX
  set Y : (Fin N → Sym2 V → Bool) → ℝ := fun ω => (∑ i, X i ω) * (1 / (N:ℝ)) with hY
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hYm : ∫ ω, Y ω ∂P = ∫ a, f a ∂μ := by
    simp only [hY]
    rw [integral_mul_const, integral_finsetSum _ (fun i _ => (MemLp.of_discrete).integrable le_rfl)]
    have : ∀ i : Fin N, ∫ ω, X i ω ∂P = ∫ a, f a ∂μ := by
      intro i
      have := integral_map (μ := P) (φ := fun ω => ω i) (f := f) (measurable_pi_apply i).aemeasurable
        (Measurable.of_discrete).aestronglyMeasurable
      rw [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq] at this
      exact this.symm
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hset : {ω | ε ≤ |(∑ i, OMA.S_mo_76857.hit (OMA.S_mo_76857.retained G (ω i)) x y) / (N : ℝ) -
      (∫ a, OMA.S_mo_76857.hit (OMA.S_mo_76857.retained G a) x y ∂μ)|}
      = {ω | ε ≤ |Y ω - ∫ ω, Y ω ∂P|} := by
    rw [hYm]
    ext ω
    simp only [hY, hX, hf, div_eq_mul_inv, one_mul, Set.mem_setOf_eq]
  rw [hset]
  refine (meas_ge_le_variance_div_sq MemLp.of_discrete hε).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hvar : Var[Y; P] ≤ 1 / (4 * (N:ℝ)) := by
    have h1 : Var[Y; P] = Var[∑ i, X i; P] * (1 / (N:ℝ)) ^ 2 := by
      rw [← variance_mul_const]
      congr 1
      ext ω
      simp [hY, Finset.sum_apply]
    have hind : iIndepFun X P := iIndepFun_pi (X := fun _ => f) (fun _ => (Measurable.of_discrete).aemeasurable)
    have h2 : Var[∑ i, X i; P] = ∑ i, Var[X i; P] :=
      IndepFun.variance_sum (fun i _ => MemLp.of_discrete) (fun i _ j _ hij => hind.indepFun hij)
    have h3 : ∀ i, Var[X i; P] ≤ ((1 - 0) / 2) ^ 2 := fun i =>
      variance_le_sq_of_bounded (Filter.Eventually.of_forall (fun ω => f01 _)) (Measurable.of_discrete).aemeasurable
    rw [h1, h2]
    calc (∑ i, Var[X i; P]) * (1 / (N:ℝ)) ^ 2 ≤ (∑ _i : Fin N, ((1 - 0) / 2 : ℝ) ^ 2) * (1 / (N:ℝ)) ^ 2 := by
          gcongr with i; exact h3 i
      _ = 1 / (4 * (N:ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          ring
  have hε2 : 0 < ε ^ 2 := by positivity
  calc Var[Y; P] / ε ^ 2 ≤ (1 / (4 * (N:ℝ))) / ε ^ 2 := by gcongr
    _ = 1 / (4 * N * ε ^ 2) := by field_simp
