import OMAStatements.S_mo_383125

open OMA.S_mo_383125 MeasureTheory

lemma int_rad (g : ℝ → ℝ) : ∫ y, g y ∂rad = (g 1 + g (-1)) / 2 := by
  have h1 : Integrable g (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  have h2 : Integrable g (Measure.dirac (-1 : ℝ)) := integrable_dirac (by simp)
  rw [rad, integral_smul_measure, integral_add_measure h1 h2, integral_dirac, integral_dirac]
  simp
  ring

lemma ms_pm : MeasurableSet {y : ℝ | y = 1 ∨ y = -1} := by
  have : {y : ℝ | y = 1 ∨ y = -1} = {1, -1} := by
    ext y
    simp
  rw [this]
  exact (measurableSet_singleton (-1 : ℝ)).insert 1

lemma rad_ae : ∀ᵐ y ∂rad, y = 1 ∨ y = -1 := by
  rw [ae_iff, rad]
  simp

instance rad_prob : IsProbabilityMeasure rad := by
  constructor
  rw [rad]
  simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)


section moments

variable {n : ℕ} (μ : Measure (Fin n → ℝ)) (i j : Fin n)

lemma ae_pm (h : μ.map (fun x => x i) = rad) : ∀ᵐ x ∂μ, x i = 1 ∨ x i = -1 := by
  have := rad_ae
  rw [← h] at this
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable ms_pm).1 this

lemma int_proj (h : μ.map (fun x => x i) = rad) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ x, g (x i) ∂μ = (g 1 + g (-1)) / 2 := by
  rw [← int_rad g, ← h]
  exact (integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm

lemma mom1 (h : μ.map (fun x => x i) = rad) : ∫ x, x i ∂μ = 0 := by
  have := int_proj μ i h id measurable_id
  simpa using this

lemma mom2 (h : μ.map (fun x => x i) = rad) : ∫ x, x i ^ 2 ∂μ = 1 := by
  have := int_proj μ i h (fun y => y ^ 2) (measurable_id.pow_const 2)
  norm_num at this
  exact this

lemma corr_eq (hμ : μ ∈ Pn n rad) : corr μ i j = ∫ x, x i * x j ∂μ := by
  simp [corr, mom1 μ i (hμ.2 i), mom1 μ j (hμ.2 j), mom2 μ i (hμ.2 i), mom2 μ j (hμ.2 j)]

lemma intg [IsProbabilityMeasure μ] (hi : μ.map (fun x => x i) = rad)
    (hj : μ.map (fun x => x j) = rad) : Integrable (fun x => x i * x j) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable ?_
  filter_upwards [ae_pm μ i hi, ae_pm μ j hj] with x h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

end moments


noncomputable def Rm {n : ℕ} (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then (if i ∈ S then 3 / 2 else 1) else 0) -
    (if i ∈ S ∧ j ∈ S then 1 / 2 else 0)

lemma Rm_mulVec {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    (Rm S).mulVec x i = (if i ∈ S then 3 / 2 else 1) * x i -
      (if i ∈ S then (1 / 2) * ∑ j ∈ S, x j else 0) := by
  simp only [Matrix.mulVec, dotProduct, Rm, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp [ite_mul]
  · by_cases hi : i ∈ S
    · simp [hi, ite_mul, Finset.mul_sum, Finset.sum_ite_mem]
    · simp [hi]

lemma Rm_psd {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 3) : (Rm S).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, Rm, Matrix.of_apply, star_trivial]
    by_cases h : i = j
    · subst h
      rfl
    · simp [h, Ne.symm h, and_comm]
  · intro x
    simp only [star_trivial]
    have h1 : x ⬝ᵥ (Rm S).mulVec x = ∑ i, x i * ((if i ∈ S then (3 : ℝ) / 2 else 1) * x i -
        (if i ∈ S then (1 / 2) * ∑ j ∈ S, x j else 0)) := by
      simp only [dotProduct, Rm_mulVec]
    set T := ∑ j ∈ S, x j with hT
    have h2 : ∑ i, x i * ((if i ∈ S then (3 : ℝ) / 2 else 1) * x i -
        (if i ∈ S then (1 / 2) * T else 0)) =
        ∑ i, x i ^ 2 + ∑ i ∈ S, ((1 / 2) * x i ^ 2 - (1 / 2) * x i * T) := by
      have hpt : ∀ i, x i * ((if i ∈ S then (3 : ℝ) / 2 else 1) * x i -
          (if i ∈ S then (1 / 2) * T else 0)) =
          x i ^ 2 + (if i ∈ S then ((1 / 2) * x i ^ 2 - (1 / 2) * x i * T) else 0) := by
        intro i
        by_cases hi : i ∈ S <;> simp [hi] <;> ring
      rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter]
    have h3 : ∑ i ∈ S, ((1 / 2) * x i ^ 2 - (1 / 2) * x i * T) =
        (1 / 2) * ∑ i ∈ S, x i ^ 2 - (1 / 2) * T ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hc : T ^ 2 ≤ 3 * ∑ i ∈ S, x i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := S) (f := x)
      rw [hS] at this
      exact_mod_cast this
    have hsub : ∑ i ∈ S, x i ^ 2 ≤ ∑ i, x i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => sq_nonneg _)
    rw [h1, h2, h3]
    linarith

lemma not_surj {n : ℕ} (h3 : 3 ≤ n) :
    ¬ (∀ R : Matrix (Fin n) (Fin n) ℝ, IsCorrMatrix R → ∃ μ ∈ Pn n rad, corr μ = R) := by
  intro hall
  obtain ⟨T, -, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := 3) (by simpa using h3)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
  have hR : IsCorrMatrix (Rm {a, b, c}) := by
    refine ⟨Rm_psd _ hcard, fun i => ?_⟩
    by_cases hi : i ∈ ({a, b, c} : Finset (Fin n))
    · simp only [Rm, Matrix.of_apply, if_true, hi, and_self]
      norm_num
    · simp only [Rm, Matrix.of_apply, hi, if_true, if_false, false_and]
      norm_num
  obtain ⟨μ, hμ, hcorr⟩ := hall _ hR
  have : IsProbabilityMeasure μ := hμ.1
  have e : ∀ i j, ∫ x, x i * x j ∂μ = Rm {a, b, c} i j := fun i j => by
    rw [← corr_eq μ i j hμ, hcorr]
  have hsq : ∀ x : Fin n → ℝ, (x a + x b + x c) ^ 2 =
      ∑ i ∈ ({a, b, c} : Finset (Fin n)), ∑ j ∈ ({a, b, c} : Finset (Fin n)), x i * x j := by
    intro x
    simp [Finset.sum_insert, hab, hac, hbc]
    ring
  have hint : ∀ i ∈ ({a, b, c} : Finset (Fin n)), Integrable
      (fun x : Fin n → ℝ => ∑ j ∈ ({a, b, c} : Finset (Fin n)), x i * x j) μ := fun i _ =>
    integrable_finsetSum _ (fun j _ => intg μ i j (hμ.2 i) (hμ.2 j))
  have hI : Integrable (fun x : Fin n → ℝ =>
      ∑ i ∈ ({a, b, c} : Finset (Fin n)), ∑ j ∈ ({a, b, c} : Finset (Fin n)), x i * x j) μ :=
    integrable_finsetSum _ hint
  have hzero : ∫ x, ∑ i ∈ ({a, b, c} : Finset (Fin n)), ∑ j ∈ ({a, b, c} : Finset (Fin n)),
      x i * x j ∂μ = 0 := by
    rw [integral_finsetSum _ hint]
    have : ∀ i ∈ ({a, b, c} : Finset (Fin n)), ∫ x, ∑ j ∈ ({a, b, c} : Finset (Fin n)),
        x i * x j ∂μ = ∑ j ∈ ({a, b, c} : Finset (Fin n)), Rm {a, b, c} i j := by
      intro i _
      rw [integral_finsetSum _ (fun j _ => intg μ i j (hμ.2 i) (hμ.2 j))]
      exact Finset.sum_congr rfl fun j _ => e i j
    rw [Finset.sum_congr rfl this]
    simp [Finset.sum_insert, hab, hac, hbc, Rm]
    norm_num
  have hae : ∀ᵐ x ∂μ, (1 : ℝ) ≤ ∑ i ∈ ({a, b, c} : Finset (Fin n)),
      ∑ j ∈ ({a, b, c} : Finset (Fin n)), x i * x j := by
    filter_upwards [ae_pm μ a (hμ.2 a), ae_pm μ b (hμ.2 b), ae_pm μ c (hμ.2 c)] with x ha hb hc
    rw [← hsq]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      rw [ha, hb, hc] <;> norm_num
  have := integral_mono_ae (integrable_const (1 : ℝ)) hI hae
  rw [hzero] at this
  simp at this
  linarith

lemma surj_one (R : Matrix (Fin 1) (Fin 1) ℝ) (hR : IsCorrMatrix R) :
    ∃ μ ∈ Pn 1 rad, corr μ = R := by
  have hm : Measurable (fun y : ℝ => fun _ : Fin 1 => y) := measurable_pi_lambda _ fun _ => measurable_id
  have hP : Measure.map (fun y : ℝ => fun _ : Fin 1 => y) rad ∈ Pn 1 rad := by
    refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, fun i => ?_⟩
    rw [Measure.map_map (measurable_pi_apply i) hm]
    have : ((fun x : Fin 1 → ℝ => x i) ∘ fun y : ℝ => fun _ : Fin 1 => y) = id := rfl
    rw [this, Measure.map_id]
  refine ⟨_, hP, ?_⟩
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  subst hij
  rw [corr_eq _ i i hP, hR.2 i]
  have := mom2 _ i (hP.2 i)
  simpa [sq] using this

lemma surj_two (R : Matrix (Fin 2) (Fin 2) ℝ) (hR : IsCorrMatrix R) :
    ∃ μ ∈ Pn 2 rad, corr μ = R := by
  have hherm : R 1 0 = R 0 1 := by
    have := hR.1.1.apply 0 1
    simpa using this
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hR.1).2
  have q1 := hq ![1, 1]
  have q2 := hq ![1, -1]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hR.2 0, hR.2 1, hherm] at q1 q2
  set ρ := R 0 1 with hρ
  have hρ1 : -1 ≤ ρ := by linarith
  have hρ2 : ρ ≤ 1 := by linarith
  have ha : 0 ≤ (1 + ρ) / 4 := by linarith
  have hb : 0 ≤ (1 - ρ) / 4 := by linarith
  have hsum : ENNReal.ofReal ((1 + ρ) / 4) + ENNReal.ofReal ((1 - ρ) / 4) = 2⁻¹ := by
    rw [← ENNReal.ofReal_add ha hb]
    have : (1 + ρ) / 4 + (1 - ρ) / 4 = (2 : ℝ)⁻¹ := by ring
    rw [this, ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  let μ : Measure (Fin 2 → ℝ) :=
    ENNReal.ofReal ((1 + ρ) / 4) • (Measure.dirac ![(1 : ℝ), 1] + Measure.dirac ![(-1 : ℝ), -1]) +
    ENNReal.ofReal ((1 - ρ) / 4) • (Measure.dirac ![(1 : ℝ), -1] + Measure.dirac ![(-1 : ℝ), 1])
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul]
    rw [← add_mul, hsum, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  have hmarg : ∀ i, μ.map (fun x => x i) = rad := by
    intro i
    have hmi : Measurable (fun x : Fin 2 → ℝ => x i) := measurable_pi_apply i
    simp only [μ, Measure.map_add _ _ hmi, Measure.map_smul, Measure.map_dirac' hmi]
    fin_cases i
    · simp only [rad]
      rw [← hsum, add_smul]
      simp
    · simp only [rad]
      rw [← hsum, add_smul]
      simp [add_comm]
  have hd : ∀ v : Fin 2 → ℝ, Integrable (fun x : Fin 2 → ℝ => x 0 * x 1) (Measure.dirac v) :=
    fun v => integrable_dirac (by
      simp only [enorm_mul]
      exact ENNReal.mul_lt_top enorm_lt_top enorm_lt_top)
  have hint01 : ∫ x, x 0 * x 1 ∂μ = ρ := by
    have h1 : Integrable (fun x : Fin 2 → ℝ => x 0 * x 1)
        (Measure.dirac ![(1 : ℝ), 1] + Measure.dirac ![(-1 : ℝ), -1]) := (hd _).add_measure (hd _)
    have h2 : Integrable (fun x : Fin 2 → ℝ => x 0 * x 1)
        (Measure.dirac ![(1 : ℝ), -1] + Measure.dirac ![(-1 : ℝ), 1]) := (hd _).add_measure (hd _)
    simp only [μ]
    rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_add_measure (hd _) (hd _), integral_add_measure (hd _) (hd _), integral_dirac,
      integral_dirac, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    ring
  have hP : μ ∈ Pn 2 rad := ⟨hprob, hmarg⟩
  have hsq : ∀ i, ∫ x, x i * x i ∂μ = 1 := fun i => by simpa [sq] using mom2 μ i (hmarg i)
  refine ⟨μ, hP, ?_⟩
  ext i j
  rw [corr_eq μ i j hP]
  fin_cases i <;> fin_cases j
  · simpa using (hsq 0).trans (hR.2 0).symm
  · simpa using hint01
  · have : ∫ x, x 1 * x 0 ∂μ = ρ := by
      have e : (fun x : Fin 2 → ℝ => x 1 * x 0) = fun x => x 0 * x 1 :=
        funext fun x => mul_comm _ _
      rw [e]
      exact hint01
    simpa [hherm] using this
  · simpa using (hsq 1).trans (hR.2 1).symm

theorem OMA.solution : type_of% @OMA.S_mo_383125.main := by
  intro n hn
  constructor
  · intro h
    by_contra hlt
    exact not_surj (by omega) h
  · intro hle R hR
    interval_cases n
    · exact surj_one R hR
    · exact surj_two R hR
