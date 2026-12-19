import OMAStatements.S_mo_357484
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.P357484

/-- Coordinates all equal to one variable taking values 2, -2 with probability 1/8 each
and 0 otherwise: mean 0, variance 1, but mean absolute value 1/2. -/
noncomputable def P : Measure (Fin 8) := (PMF.uniformOfFintype (Fin 8)).toMeasure

instance : IsProbabilityMeasure P := by unfold P; infer_instance

def Y (ω : Fin 8) : ℝ := if ω = 0 then 2 else if ω = 1 then -2 else 0

def XX (n : ℕ) (ω : Fin 8) (_ : Fin n) : ℝ := Y ω

theorem integral_P (f : Fin 8 → ℝ) : ∫ ω, f ω ∂P = ∑ ω, (1 / 8 : ℝ) * f ω := by
  unfold P
  rw [PMF.integral_eq_sum]
  simp [PMF.uniformOfFintype_apply]

theorem absY (ω : Fin 8) : |Y ω| = if ω = 0 ∨ ω = 1 then 2 else 0 := by
  fin_cases ω <;> simp [Y]

theorem absY_sub (ω : Fin 8) : (|Y ω| - 1) ^ 2 = 1 := by
  fin_cases ω <;> norm_num [Y]

theorem euclNorm_XX (n : ℕ) (ω : Fin 8) :
    OMA.S_mo_357484.euclNorm (XX n ω) = Real.sqrt n * |Y ω| := by
  unfold OMA.S_mo_357484.euclNorm XX
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs]

theorem P01 : (P {0, 1}).toReal = 1 / 4 := by
  have : ({0, 1} : Set (Fin 8)) = ((({0, 1} : Finset (Fin 8))) : Set (Fin 8)) := by simp
  rw [this]
  unfold P
  rw [PMF.toMeasure_apply_finset]
  rw [ENNReal.toReal_sum (by simp [PMF.uniformOfFintype_apply])]
  simp [PMF.uniformOfFintype_apply]
  norm_num

theorem tail (s : ℝ) : OMA.S_mo_357484.TailBound P (fun ω => Y ω * s) (1 / (4 * (s ^ 2 + 1))) := by
  intro t ht
  rcases ht.lt_or_eq with ht | ht
  · by_cases h2 : t ≤ 2 * |s|
    · have hsub : {ω | t ≤ |Y ω * s|} ⊆ ({0, 1} : Set (Fin 8)) := by
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω
        by_contra hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
        have : Y ω = 0 := by simp [Y, hc.1, hc.2]
        rw [this] at hω; simp at hω; linarith
      have hm : P {ω | t ≤ |Y ω * s|} ≤ P {0, 1} := measure_mono hsub
      have hfin : P {0, 1} ≠ ⊤ := measure_ne_top _ _
      refine hm.trans ?_
      rw [← ENNReal.ofReal_toReal hfin, P01]
      apply ENNReal.ofReal_le_ofReal
      have hst : t ^ 2 ≤ 4 * s ^ 2 := by
        have : t ^ 2 ≤ (2 * |s|) ^ 2 := by
          exact pow_le_pow_left₀ ht.le h2 2
        nlinarith [sq_abs s]
      have hc : 1 / (4 * (s ^ 2 + 1)) * t ^ 2 ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; nlinarith
      have he : Real.exp (-1) ≤ Real.exp (-(1 / (4 * (s ^ 2 + 1)) * t ^ 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h1 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
      have h3 : (1 : ℝ) / 3 < Real.exp (-1) := by
        rw [Real.exp_neg]; rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith
      linarith
    · have he : {ω | t ≤ |Y ω * s|} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [abs_mul, absY]
        split_ifs
        · push Not at h2; linarith
        · simp; exact ht
      rw [he]; simp
  · subst ht
    calc P {ω | 0 ≤ |Y ω * s|} ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(1 / (4 * (s ^ 2 + 1)) * 0 ^ 2))) := by
        norm_num

theorem adm : OMA.S_mo_357484.Admissible P XX := by
  refine ⟨fun n => measurable_of_finite _, fun n i => ⟨Integrable.of_finite, ?_⟩,
    fun n i => ⟨Integrable.of_finite, ?_⟩, ⟨1 / (4 * (1 ^ 2 + 1)), by norm_num, fun n i => ?_⟩,
    fun n x => ?_⟩
  · rw [integral_P]; simp [XX, Y, Fin.sum_univ_eight]
  · rw [integral_P]; simp [XX, Y, Fin.sum_univ_eight]; norm_num
  · have := tail 1
    simp only [mul_one] at this
    exact this
  · have e : (fun ω => ∑ i, XX n ω i * x i) = fun ω => Y ω * ∑ i, x i := by
      funext ω; simp [XX, Finset.mul_sum]
    rw [e]
    exact ⟨_, by positivity, tail _⟩

theorem mean_norm (n : ℕ) : ∫ ω, OMA.S_mo_357484.euclNorm (XX n ω) ∂P = Real.sqrt n / 2 := by
  simp only [euclNorm_XX]
  rw [integral_P]
  simp [absY, Fin.sum_univ_eight]
  ring

theorem psi_lower (c : ℝ) (hc : 1 ≤ c) (V : Fin 8 → ℝ) (hV : ∀ ω, V ω ^ 2 = c) :
    1 ≤ OMA.S_mo_357484.psi2 P V := by
  unfold OMA.S_mo_357484.psi2
  have key : ∀ t : ℝ, 0 < t → (∫⁻ ω, ENNReal.ofReal (Real.exp (V ω ^ 2 / t ^ 2)) ∂P ≤ 2 ↔
      Real.exp (c / t ^ 2) ≤ 2) := by
    intro t ht
    simp only [hV, lintegral_const, measure_univ, mul_one]
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal_iff (by norm_num)
  apply le_csInf
  · refine ⟨c + 1, by linarith, (key _ (by linarith)).mpr ?_⟩
    have : c / (c + 1) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    exact (Real.exp_le_exp.mpr this).trans h2
  · rintro t ⟨ht, hint⟩
    rw [key t ht] at hint
    by_contra hlt
    push Not at hlt
    have ht2 : t ^ 2 < 1 := by nlinarith
    have : 1 < c / t ^ 2 := by rw [lt_div_iff₀ (by positivity)]; linarith
    have h3 : Real.exp 1 < Real.exp (c / t ^ 2) := Real.exp_lt_exp.mpr this
    have := Real.exp_one_gt_d9
    linarith

end OMA.P357484

open MeasureTheory Filter Topology OMA.P357484 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357484.main) := by
  intro h
  rcases h with h | h | h | h
  · have := h (Fin 8) P XX adm
    simp only [mean_norm] at this
    have h2 : Tendsto (fun n : ℕ => -(Real.sqrt n / 2)) atTop (𝓝 0) := by
      refine this.congr (fun n => ?_); ring
    have h3 := (h2.neg).eventually (gt_mem_nhds (show (-0 : ℝ) < 1 / 2 by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h3
    have := hN (N + 1) (by omega)
    simp only [neg_neg] at this
    have : (1 : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      rw [Real.one_le_sqrt]; push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    linarith
  · have := h (Fin 8) P XX adm
    simp only [mean_norm] at this
    have h2 : Tendsto (fun n : ℕ => Real.sqrt n / 2 / Real.sqrt n) atTop (𝓝 (1 / 2)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      field_simp
    have := tendsto_nhds_unique this h2
    norm_num at this
  · have := h (Fin 8) P XX adm
    have h3 := this.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h3
    have h4 := hN (N + 1) (by omega)
    have : 1 ≤ OMA.S_mo_357484.psi2 P
        (fun ω => OMA.S_mo_357484.euclNorm (XX (N + 1) ω) - Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
      apply psi_lower (((N + 1 : ℕ) : ℝ))
      · push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      · intro ω
        rw [euclNorm_XX]
        have e : (Real.sqrt ((N + 1 : ℕ) : ℝ) * |Y ω| - Real.sqrt ((N + 1 : ℕ) : ℝ)) ^ 2
            = Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 * (|Y ω| - 1) ^ 2 := by ring
        rw [e, absY_sub, Real.sq_sqrt (Nat.cast_nonneg _), mul_one]
    linarith
  · have := h (Fin 8) P XX adm
    have h3 := this.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h3
    have h4 := hN (N + 1) (by omega)
    have : 1 ≤ OMA.S_mo_357484.psi2 P
        (fun ω => OMA.S_mo_357484.euclNorm (XX (N + 1) ω) / Real.sqrt ((N + 1 : ℕ) : ℝ) - 1) := by
      apply psi_lower 1 le_rfl
      intro ω
      rw [euclNorm_XX]
      have : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [mul_div_cancel_left₀ _ this.ne', absY_sub]
    linarith
