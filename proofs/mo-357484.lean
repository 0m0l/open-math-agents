import OMAStatements.S_mo_357484

/-! Disproof following Iosif Pinelis, https://mathoverflow.net/a/357543 :
take all coordinates equal to one variable `f` with `E|f| < 1`. -/

namespace OMA.S_mo_357484.CE
open MeasureTheory Filter Topology

noncomputable def P : Measure (Fin 8) := (PMF.uniformOfFintype (Fin 8)).toMeasure

instance : IsProbabilityMeasure P := by unfold P; infer_instance

noncomputable def f (ω : Fin 8) : ℝ := if ω = 0 then 2 else if ω = 1 then -2 else 0

noncomputable def X (n : ℕ) (ω : Fin 8) : Fin n → ℝ := fun _ => f ω

lemma integral_eq (g : Fin 8 → ℝ) : ∫ ω, g ω ∂P = (∑ ω, g ω) / 8 := by
  unfold P
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum, ENNReal.toReal_inv]
  norm_num
  ring

lemma tail_of_bdd (V : Fin 8 → ℝ) (M : ℝ) (hM : 0 ≤ M) (hV : ∀ ω, |V ω| ≤ M) :
    TailBound P V (1 / (2 * (M+1)^2)) := by
  intro t ht
  by_cases htM : t ≤ M
  · calc P {ω | t ≤ |V ω|} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 := Real.add_one_le_exp (-(1 / (2 * (M+1)^2) * t^2))
        have h2 : 1 / (2 * (M+1)^2) * t^2 ≤ 1/2 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
          nlinarith
        linarith
  · have : {ω | t ≤ |V ω|} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have := hV ω
      linarith
    rw [this]; simp

lemma exp_quarter : Real.exp (1/4) ≤ 2 := by
  by_contra h
  push_neg at h
  have h1 : (2:ℝ)^4 < Real.exp (1/4) ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at h1
  have h2 := Real.exp_one_lt_d9
  norm_num at h1
  linarith

lemma psi2_ge (V : Fin 8 → ℝ) (a : ℝ) (ha : 1 ≤ a) (hV : ∀ ω, V ω ^ 2 = a) :
    1 ≤ psi2 P V := by
  have key : ∀ t, ∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / t ^ 2)) ∂P
      = ENNReal.ofReal (Real.exp (a / t^2)) := by
    intro t; simp only [hV]; rw [lintegral_const, measure_univ, mul_one]
  unfold psi2
  apply le_csInf
  · refine ⟨2 * Real.sqrt a, by positivity, ?_⟩
    rw [key]
    have : a / (2 * Real.sqrt a)^2 = 1/4 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; field_simp; norm_num
    rw [this]
    calc ENNReal.ofReal (Real.exp (1/4)) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal exp_quarter
      _ = 2 := by simp
  · rintro t ⟨ht, hle⟩
    rw [key] at hle
    have h2 : Real.exp (a / t^2) ≤ 2 := by
      have := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1
        (hle.trans_eq (by simp : (2:ENNReal) = ENNReal.ofReal 2))
      exact this
    have h1 := Real.add_one_le_exp (a / t^2)
    have h3 : a / t^2 ≤ 1 := by linarith
    rw [div_le_one (by positivity)] at h3
    nlinarith

lemma norm_eq (n : ℕ) (ω : Fin 8) : euclNorm (X n ω) = Real.sqrt n * |f ω| := by
  unfold euclNorm X
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs]

lemma absf (ω : Fin 8) : (|f ω| - 1) ^ 2 = 1 := by
  fin_cases ω <;> simp [f] <;> norm_num

lemma fbd (ω : Fin 8) : |f ω| ≤ 2 := by
  fin_cases ω <;> simp [f]

lemma Eint (n : ℕ) : ∫ ω, euclNorm (X n ω) ∂P = Real.sqrt n / 2 := by
  simp only [norm_eq]
  rw [integral_eq]
  simp [Fin.sum_univ_eight, f]
  ring

lemma adm : Admissible P X := by
  refine ⟨fun n => measurable_of_finite _, fun n i => ⟨Integrable.of_finite, ?_⟩,
    fun n i => ⟨Integrable.of_finite, ?_⟩, ⟨1 / (2 * (2+1)^2), by positivity,
      fun n i => tail_of_bdd _ 2 (by norm_num) (fun ω => fbd ω)⟩, fun n x => ?_⟩
  · rw [integral_eq]; simp [X, Fin.sum_univ_eight, f]
  · rw [integral_eq]; simp [X, Fin.sum_univ_eight, f]; norm_num
  · refine ⟨_, by positivity, tail_of_bdd _ (2 * ∑ i, |x i|) (by positivity) (fun ω => ?_)⟩
    simp only [X]
    rw [← Finset.mul_sum, abs_mul]
    exact mul_le_mul (fbd ω) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)

end OMA.S_mo_357484.CE

open OMA.S_mo_357484 OMA.S_mo_357484.CE Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357484.main) := by
  intro h
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  rcases h with h | h | h | h
  · have hT := h (Fin 8) P X adm
    have : ∀ᶠ n : ℕ in atTop, (∫ ω, euclNorm (X n ω) ∂P) - Real.sqrt n ≤ -1 := by
      filter_upwards [eventually_ge_atTop 4] with n hn
      rw [Eint]
      have : Real.sqrt 4 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have := le_of_tendsto hT this
    linarith
  · have hT := h (Fin 8) P X adm
    have : (fun n : ℕ => (∫ ω, euclNorm (X n ω) ∂P) / Real.sqrt n) =ᶠ[atTop] fun _ => 1/2 := by
      filter_upwards [hev] with n hn
      rw [Eint]
      have : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      field_simp
    have := tendsto_nhds_unique (hT.congr' this) tendsto_const_nhds
    norm_num at this
  · have hT := h (Fin 8) P X adm
    have : ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ psi2 P (fun ω => euclNorm (X n ω) - Real.sqrt n) := by
      filter_upwards [hev] with n hn
      apply psi2_ge _ n (by exact_mod_cast hn)
      intro ω
      rw [norm_eq, show Real.sqrt n * |f ω| - Real.sqrt n = Real.sqrt n * (|f ω| - 1) by ring,
        mul_pow, absf, Real.sq_sqrt (Nat.cast_nonneg _), mul_one]
    have := ge_of_tendsto hT this
    linarith
  · have hT := h (Fin 8) P X adm
    have : ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ psi2 P (fun ω => euclNorm (X n ω) / Real.sqrt n - 1) := by
      filter_upwards [hev] with n hn
      apply psi2_ge _ 1 le_rfl
      intro ω
      have : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
      rw [norm_eq, mul_div_cancel_left₀ _ this.ne', absf]
    have := ge_of_tendsto hT this
    linarith
