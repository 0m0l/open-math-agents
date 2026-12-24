import OMAStatements.S_mo_344228

/-!
Give each of the two opposite jumps ±(j², −j²) mass 2⁻ʲ⁻².
On the anti-diagonal, survival confines the first coordinate to [−k₁, k₀],
so if j² > k₀ + k₁, survival requires avoiding the positive jump at every time.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set OMA.S_mo_344228

namespace OMA.Mo344228

private def jump (j : ℕ) : Fin 2 → ℝ := ![(j : ℝ) ^ 2, -((j : ℝ) ^ 2)]

private noncomputable def weight (j : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞)⁻¹)^j * (4 : ℝ≥0∞)⁻¹

private lemma weight_ne_top (j : ℕ) : weight j ≠ ∞ := by
  unfold weight
  finiteness

private lemma weight_real (j : ℕ) : (weight j).toReal = (1 / 2 : ℝ)^j * (1 / 4) := by
  simp [weight, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, one_div]

private noncomputable def pairedAtoms (j : ℕ) : Measure (Fin 2 → ℝ) :=
  weight j • Measure.dirac (jump j) + weight j • Measure.dirac (-jump j)

private noncomputable def law : Measure (Fin 2 → ℝ) := Measure.sum pairedAtoms

private lemma pairedAtoms_univ (j : ℕ) :
    pairedAtoms j univ = ((2 : ℝ≥0∞)⁻¹)^j * (2 : ℝ≥0∞)⁻¹ := by
  simp only [pairedAtoms, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨weight_ne_top j, weight_ne_top j⟩)
    (by finiteness)]
  rw [ENNReal.toReal_add (weight_ne_top j) (weight_ne_top j), weight_real]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private instance law_probability : IsProbabilityMeasure law := by
  refine ⟨?_⟩
  rw [law, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [pairedAtoms_univ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.mul_inv_cancel (by norm_num) (by finiteness)]

private lemma jump_norm (j : ℕ) (r : Fin 2) : ‖jump j r‖ = (j : ℝ)^2 := by
  fin_cases r <;> simp [jump]

private lemma law_centered (r : Fin 2) :
    Integrable (fun x : Fin 2 → ℝ => x r) law ∧ (∫ x, x r ∂law) = 0 := by
  have hd (j : ℕ) (v : Fin 2 → ℝ) :
      Integrable (fun x : Fin 2 → ℝ => x r) (weight j • Measure.dirac v) :=
    (integrable_dirac (by simp)).smul_measure (weight_ne_top j)
  have hp (j : ℕ) : Integrable (fun x : Fin 2 → ℝ => x r) (pairedAtoms j) :=
    (hd j (jump j)).add_measure (hd j (-jump j))
  have hi : Integrable (fun x : Fin 2 → ℝ => x r) law := by
    refine integrable_sum_measure hp ?_
    have h (j : ℕ) : (∫ x, ‖x r‖ ∂pairedAtoms j) =
        (1 / 2 : ℝ) * ((j : ℝ)^2 * (1 / 2)^j) := by
      rw [pairedAtoms, integral_add_measure (hd j _).norm (hd j _).norm]
      simp only [integral_smul_measure, integral_dirac, smul_eq_mul, Pi.neg_apply, norm_neg,
        jump_norm, weight_real]
      ring
    simp_rw [h]
    exact (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ))
      (by norm_num)).mul_left _
  refine ⟨hi, ?_⟩
  rw [law, integral_sum_measure hi]
  have h (j : ℕ) : (∫ x, x r ∂pairedAtoms j) = 0 := by
    rw [pairedAtoms, integral_add_measure (hd j _) (hd j _)]
    simp [integral_smul_measure, integral_dirac, smul_eq_mul]
  simp [h]

private def axis : Set (Fin 2 → ℝ) := {v | v 0 + v 1 = 0}

private lemma axis_measurable : MeasurableSet axis :=
  measurableSet_eq_fun ((measurable_pi_apply 0).add (measurable_pi_apply 1)) measurable_const

private lemma law_axis : law axis = 1 := by
  rw [law, Measure.sum_apply _ axis_measurable]
  have h (j : ℕ) : pairedAtoms j axis = pairedAtoms j univ := by
    have h₁ : jump j ∈ axis := by simp [jump, axis]
    have h₂ : -jump j ∈ axis := by simp [jump, axis]
    simp [pairedAtoms, Measure.add_apply, Measure.dirac_apply_of_mem, h₁, h₂]
  simp_rw [h]
  rw [← Measure.sum_apply _ MeasurableSet.univ]
  exact measure_univ (μ := law)

private lemma law_jump (j : ℕ) : (weight j).toReal ≤ law.real {jump j} := by
  have hle : weight j • Measure.dirac (jump j) ≤ pairedAtoms j :=
    Measure.le_add_right le_rfl
  have h := (hle.trans (Measure.le_sum pairedAtoms j)) {jump j}
  apply ENNReal.toReal_mono (measure_ne_top law _)
  simpa [law] using h

private lemma position_zero {m : ℕ} (x : Fin m → Fin 2 → ℝ) (r : Fin 2) :
    position x 0 r = 0 := by simp [position]

private lemma position_succ {m : ℕ} (x : Fin m → Fin 2 → ℝ) (i : Fin m) (r : Fin 2) :
    position x (i.val + 1) r = position x i.val r + x i r := by
  classical
  have h : (Finset.univ.filter fun q : Fin m => q.val < i.val + 1) =
      insert i (Finset.univ.filter fun q : Fin m => q.val < i.val) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [position, h, Finset.sum_insert (by simp), position, add_comm]

private lemma position_axis {m : ℕ} {x : Fin m → Fin 2 → ℝ}
    (hx : ∀ i, x i ∈ axis) (s : ℕ) : position x s 0 + position x s 1 = 0 := by
  simp only [position, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => hx i

private lemma stays_avoids_jump {m j : ℕ} {k : Fin 2 → ℝ}
    (hk : ∀ r, 0 < k r) (hlarge : k 0 + k 1 < (j : ℝ)^2)
    {x : Fin m → Fin 2 → ℝ} (hx : x ∈ stays k) (ha : ∀ i, x i ∈ axis) (i : Fin m) :
    x i ∈ ({jump j} : Set (Fin 2 → ℝ))ᶜ := by
  rintro (heq : x i = jump j)
  have hprev : position x i.val 1 ≤ k 1 := by
    by_cases h : i.val = 0
    · rw [h, position_zero]
      exact (hk 1).le
    · exact hx _ (Nat.pos_of_ne_zero h) i.isLt.le 1
  have hnext := hx (i.val + 1) (by omega) i.isLt 0
  rw [position_succ, heq] at hnext
  have hj : jump j 0 = (j : ℝ)^2 := rfl
  rw [hj] at hnext
  linarith [position_axis ha i.val]

private lemma survival_bound {m j : ℕ} {k : Fin 2 → ℝ}
    (hk : ∀ r, 0 < k r) (hlarge : k 0 + k 1 < (j : ℝ)^2) :
    (Measure.pi (fun _ : Fin m => law)).real (stays k) ≤
      Real.exp (-(m : ℝ) * (weight j).toReal) := by
  let μ := Measure.pi (fun _ : Fin m => law)
  let A : Set (Fin m → Fin 2 → ℝ) := univ.pi (fun _ => axis)
  let B : Set (Fin m → Fin 2 → ℝ) := univ.pi (fun _ => ({jump j} : Set (Fin 2 → ℝ))ᶜ)
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun _ => axis_measurable
  have hA_one : μ A = 1 := by simp [μ, A, law_axis]
  have hA_null : μ Aᶜ = 0 := (prob_compl_eq_zero_iff hA).mpr hA_one
  have hsub : stays k ∩ A ⊆ B := by
    rintro x ⟨hstay, haxis⟩
    rw [Set.mem_univ_pi] at haxis ⊢
    exact stays_avoids_jump hk hlarge hstay haxis
  have hrect : μ.real B = (law.real ({jump j} : Set (Fin 2 → ℝ))ᶜ)^m := by
    simp [μ, B, measureReal_def]
  have hcompl : law.real ({jump j} : Set (Fin 2 → ℝ))ᶜ ≤ 1 - (weight j).toReal := by
    rw [measureReal_compl (measurableSet_singleton _)]
    have hu : law.real univ = 1 := by simp [measureReal_def]
    rw [hu]
    exact sub_le_sub_left (law_jump j) _
  calc
    μ.real (stays k) = μ.real (stays k ∩ A) := by
      rw [measureReal_def, measureReal_def, measure_inter_conull hA_null]
    _ ≤ μ.real B := measureReal_mono hsub
    _ ≤ (1 - (weight j).toReal)^m := by
      rw [hrect]
      exact pow_le_pow_left₀ measureReal_nonneg hcompl _
    _ ≤ Real.exp (-(m : ℝ) * (weight j).toReal) := by
      rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (measureReal_nonneg.trans hcompl) (Real.one_sub_le_exp_neg _) _

private lemma eventually_large_rate :
    ∀ᶠ j : ℕ in atTop, 2 * Real.log ((4 : ℝ)^j) <
      (4 : ℝ)^j * (weight j).toReal := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))]
    with j hj
  simp only [pow_one] at hj
  have hlin := (div_lt_iff₀ (pow_pos (by norm_num) j : 0 < (2 : ℝ)^j)).mp hj
  have hlog : Real.log 4 ≤ 3 := by
    calc
      Real.log 4 ≤ (4 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 3 := by norm_num
  have hprod : (4 : ℝ)^j * (weight j).toReal = (2 : ℝ)^j * (1 / 4) := by
    rw [weight_real, ← mul_assoc, ← mul_pow]
    norm_num
  rw [Real.log_pow, hprod]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  nlinarith [mul_nonneg hj0 (sub_nonneg.mpr hlog)]

end OMA.Mo344228

open OMA.Mo344228 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344228.main) := by
  intro h
  obtain ⟨C, hC, M, hM⟩ := h 2 (by decide) law law_probability law_centered
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_large_rate
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * C * Real.log 4)
  let j := max (max M N) (max L 1)
  have hjM : M ≤ j := (le_max_left M N).trans (le_max_left _ _)
  have hjN : N ≤ j := (le_max_right M N).trans (le_max_left _ _)
  have hjL : L ≤ j := (le_max_left L 1).trans (le_max_right _ _)
  have hj1 : 1 ≤ j := (le_max_right L 1).trans (le_max_right _ _)
  let m := (4 : ℕ)^j
  have hmM : M ≤ m := hjM.trans (Nat.lt_pow_self (by decide : 1 < 4)).le
  have hm1 : 1 < m := Nat.one_lt_pow (by omega) (by decide)
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (zero_lt_one.trans hm1)
  have hmcast : (m : ℝ) = (4 : ℝ)^j := by simp [m]
  obtain ⟨k, hk, hprob⟩ := hM m hm1 hmM
  have hsize : k 0 + k 1 < (j : ℝ)^2 := by
    have hjbig := hL.trans_le (show (L : ℝ) ≤ j by exact_mod_cast hjL)
    have hjpos : 0 < (j : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hj1)
    have hsum := add_le_add (hk 0).2 (hk 1).2
    rw [hmcast, Real.log_pow] at hsum
    nlinarith [mul_pos hjpos (sub_pos.mpr hjbig)]
  have hrate : 2 * Real.log (m : ℝ) < (m : ℝ) * (weight j).toReal := by
    rw [hmcast]
    exact hN j hjN
  have hstrict : Real.exp (-(m : ℝ) * (weight j).toReal) < 1 / (m : ℝ)^2 := by
    have he : Real.exp (-(2 * Real.log (m : ℝ))) = 1 / (m : ℝ)^2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ← Real.log_pow,
        Real.exp_neg, Real.exp_log (pow_pos hmpos _), one_div]
    rw [← he]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact (not_lt_of_ge hprob) ((survival_bound (fun r => (hk r).1) hsize).trans_lt hstrict)
