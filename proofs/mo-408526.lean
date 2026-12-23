import OMAStatements.S_mo_408526
import Mathlib

-- Disproof: a discrete counterexample where the eight bounds are not sharp.
open MeasureTheory OMA.S_mo_408526

noncomputable def st (u v : ℝ) (q : ℝ) : ℝ := if q ≤ 1 / 2 then u else v

lemma st_mono {u v : ℝ} (h : u ≤ v) : Monotone (st u v) := by
  intro x y hxy
  unfold st
  split_ifs <;> first | exact le_rfl | exact h | (exfalso; linarith)

lemma st_meas (u v : ℝ) : Measurable (st u v) := by
  unfold st
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

lemma int_lo (u v : ℝ) : ∫ q in (0 : ℝ)..(1 / 2), st u v q = u / 2 := by
  rw [intervalIntegral.integral_congr (g := fun _ => u)]
  · simp; ring
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have h2 : x ≤ 1 / 2 := hx.2
    simp only [st, if_pos h2]

lemma int_hi (u v : ℝ) : ∫ q in (1 / 2 : ℝ)..1, st u v q = v / 2 := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => v)]
  · simp; ring
  · refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    simp only [st, if_neg (not_le.2 hx.1)]

lemma int_rev (u v : ℝ) : ∫ q in (0 : ℝ)..(1 / 2), st u v (1 - q) = v / 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun q => st u v q) 1]
  norm_num
  exact int_hi u v

lemma int_all {u v : ℝ} (h : u ≤ v) : ∫ q in (0 : ℝ)..1, st u v q = (u + v) / 2 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    ((st_mono h).intervalIntegrable) ((st_mono h).intervalIntegrable), int_lo, int_hi]
  ring

lemma qlaw_st {u v : ℝ} (h : u < v) :
    qlaw (st u v) = ENNReal.ofReal (1 / 2) • Measure.dirac u + ENNReal.ofReal (1 / 2) • Measure.dirac v := by
  ext T hT
  rw [qlaw, Measure.map_apply (st_meas u v) hT, Measure.restrict_apply ((st_meas u v) hT)]
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hT, smul_eq_mul]
  by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
  · have : st u v ⁻¹' T ∩ Set.Icc 0 1 = Set.Icc 0 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, st]; split_ifs <;> simp [hu, hv]
    rw [this, Real.volume_Icc]
    simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hv, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · have : st u v ⁻¹' T ∩ Set.Icc 0 1 = Set.Icc 0 (1 / 2) := by
      ext x
      by_cases hx : x ≤ 1 / 2
      · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, st, if_pos hx]
        exact ⟨fun h => ⟨h.2.1, hx⟩, fun h => ⟨hu, h.1, by linarith⟩⟩
      · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, st, if_neg hx]
        exact ⟨fun h => absurd h.1 hv, fun h => absurd h.2 hx⟩
    rw [this, Real.volume_Icc]; simp [hu, hv]
  · have : st u v ⁻¹' T ∩ Set.Icc 0 1 = Set.Ioc (1 / 2) 1 := by
      ext x
      by_cases hx : x ≤ 1 / 2
      · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioc, st, if_pos hx]
        exact ⟨fun h => absurd h.1 hu, fun h => absurd hx (not_le.2 h.1)⟩
      · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioc, st, if_neg hx]
        exact ⟨fun h => ⟨not_le.1 hx, h.2.2⟩, fun h => ⟨hv, by linarith [h.1], h.2⟩⟩
    rw [this, Real.volume_Ioc]; simp [hu, hv]
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos]; simp
  · have : st u v ⁻¹' T ∩ Set.Icc 0 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, st]; split_ifs <;> simp [hu, hv]
    rw [this]; simp [hu, hv]

noncomputable def J : Measure (ℝ × Bool × Bool) :=
  ENNReal.ofReal (1 / 4) • (Measure.dirac ((0 : ℝ), (true, true)) + Measure.dirac ((2 : ℝ), (true, false)) +
    Measure.dirac ((2 : ℝ), (false, true)) + Measure.dirac ((1 : ℝ), (false, false)))

lemma q14 : ENNReal.ofReal (1 / 4) = 4⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

lemma q12 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

lemma r12 : ENNReal.ofReal (4⁻¹ + 4⁻¹) = 2⁻¹ := by
  rw [show (4 : ℝ)⁻¹ + 4⁻¹ = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos two_pos]; simp

lemma h44 : (2 : ENNReal)⁻¹ * 2⁻¹ = 4⁻¹ := by
  rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num

lemma h44' (a : ENNReal) : 2⁻¹ * (2⁻¹ * a) = 4⁻¹ * a := by
  rw [← mul_assoc, h44]

lemma J_joint : IsJoint (1 / 4) (1 / 4) (1 / 4) (1 / 4) (st 0 2) (st 1 2) (st 0 2) (st 1 2) J := by
  refine ⟨⟨?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [J, Measure.dirac_apply]
    rw [show (4 : ENNReal)⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4 * 4⁻¹ by ring]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · simp [J, Measure.dirac_apply]
  · simp [J, Measure.dirac_apply]
  · simp [J, Measure.dirac_apply]
  · simp [J, Measure.dirac_apply]
  all_goals
    ext T hT
    rw [Measure.map_apply measurable_fst hT, Measure.restrict_apply (measurable_fst hT)]
    rw [qlaw_st (by norm_num)]
    simp [J, Measure.dirac_apply, Measure.dirac_apply' _ hT, Set.indicator_apply, r12, h44']
  all_goals
    by_cases h0 : (0 : ℝ) ∈ T <;> by_cases h1 : (1 : ℝ) ∈ T <;> by_cases h2 : (2 : ℝ) ∈ T <;>
      simp [h0, h1, h2]

lemma E_zero (μ : Measure (ℝ × Bool × Bool))
    (hμ : IsJoint (1 / 4) (1 / 4) (1 / 4) (1 / 4) (st 0 2) (st 1 2) (st 0 2) (st 1 2) μ) :
    expXYZ 1 0 1 0 μ = 0 := by
  obtain ⟨hP, -, -, hft, -, -, hb, hc, -⟩ := hμ
  have key : ∀ (S : Set (ℝ × Bool × Bool)) (Q : ℝ → ℝ) (c : ENNReal) (T : Set ℝ),
      MeasurableSet T → (μ.restrict S).map Prod.fst = c • qlaw Q →
        μ (Prod.fst ⁻¹' T ∩ S) = c * qlaw Q T := by
    intro S Q c T hT h
    rw [← Measure.restrict_apply (measurable_fst hT), ← Measure.map_apply measurable_fst hT, h]
    rfl
  have mT : MeasurableSet ({ω : ℝ × Bool × Bool | ω.2.2 = true}) :=
    (measurable_snd.comp measurable_snd) (measurableSet_singleton true)
  have N1 : μ (Prod.fst ⁻¹' ({0, 2}ᶜ : Set ℝ) ∩ {ω | ω.2.2 = true}) = 0 := by
    rw [key _ _ _ _ (by measurability) hc, qlaw_st (by norm_num)]
    simp [Measure.dirac_apply]
  have N2 : μ (Prod.fst ⁻¹' ({1, 2}ᶜ : Set ℝ) ∩ {ω | ω.2.1 = false}) = 0 := by
    rw [key _ _ _ _ (by measurability) hb, qlaw_st (by norm_num)]
    simp [Measure.dirac_apply]
  have M2 : μ (Prod.fst ⁻¹' ({2} : Set ℝ) ∩ {ω | ω.2.2 = true}) = ENNReal.ofReal (1 / 4) := by
    rw [key _ _ _ _ (measurableSet_singleton _) hc, qlaw_st (by norm_num)]
    simp [Measure.dirac_apply, r12, h44, q14]
  set A : Set (ℝ × Bool × Bool) := {ω | ω.1 = 2 ∧ ω.2 = (true, true)}
  set B : Set (ℝ × Bool × Bool) := {ω | ω.1 = 2 ∧ ω.2 = (false, true)}
  have hB : ENNReal.ofReal (1 / 4) ≤ μ B := by
    rw [← hft]
    calc μ {ω | ω.2 = (false, true)}
        ≤ μ (B ∪ (Prod.fst ⁻¹' ({0, 2}ᶜ : Set ℝ) ∩ {ω | ω.2.2 = true}) ∪
            (Prod.fst ⁻¹' ({1, 2}ᶜ : Set ℝ) ∩ {ω | ω.2.1 = false})) := by
          apply measure_mono
          rintro ⟨x, y, z⟩ h
          simp only [Set.mem_setOf_eq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          by_cases hx : x = 2
          · left; left; simp [B, hx]
          · by_cases h0 : x = 0
            · right; simp [h0]
            · left; right; simp [hx, h0]
      _ ≤ μ B + 0 + 0 := by
          refine (measure_union_le _ _).trans ?_
          rw [N2]
          refine add_le_add ((measure_union_le _ _).trans ?_) le_rfl
          rw [N1]
      _ = μ B := by simp
  have hA : μ A = 0 := by
    have hAB : μ A + μ B ≤ ENNReal.ofReal (1 / 4) := by
      rw [← M2, ← measure_union _ (by measurability)]
      · apply measure_mono
        rintro ⟨x, y, z⟩ h
        simp only [A, B, Set.mem_union, Set.mem_setOf_eq, Prod.mk.injEq] at h
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
        rcases h with ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ <;> exact ⟨h1, h2⟩
      · rw [Set.disjoint_left]
        rintro ⟨x, y, z⟩ h1 h2
        simp only [A, B, Set.mem_setOf_eq, Prod.mk.injEq] at h1 h2
        rw [h1.2.1] at h2; exact absurd h2.2.1 (by decide)
    have hBt : μ B ≠ ⊤ := measure_ne_top μ B
    have : μ A + μ B ≤ 0 + μ B := by rw [zero_add]; exact hAB.trans hB
    exact le_antisymm ((ENNReal.add_le_add_iff_right hBt).1 this) bot_le
  unfold expXYZ
  apply integral_eq_zero_of_ae
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (measure_union_null hA N1)
  rintro ⟨x, y, z⟩ h
  simp only [Set.mem_setOf_eq, Pi.zero_apply] at h
  cases y <;> cases z <;> simp at h
  by_cases hx : x = 2
  · left; simp [A, hx]
  · right; simp [hx, h]

lemma bound_val : bound 1 0 1 0 (1 / 4) (1 / 4) (1 / 4) (1 / 4) (st 0 2) (st 1 2) (st 0 2) (st 1 2)
    = 1 / 4 := by
  have l : (1 / 4 : ℝ) / (1 / 4 + 1 / 4) = 1 / 2 := by norm_num
  have i1 := int_all (u := 0) (v := 2) (by norm_num)
  have i2 := int_all (u := 1) (v := 2) (by norm_num)
  simp only [bound, l, i1, i2, int_lo, int_rev]
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408526.main) := by
  intro hmain
  have m02 : Monotone (st 0 2) := st_mono (by norm_num)
  have m12 : Monotone (st 1 2) := st_mono (by norm_num)
  have H := hmain 1 0 1 0 (1 / 4) (1 / 4) (1 / 4) (1 / 4) (st 0 2) (st 1 2) (st 0 2) (st 1 2)
    zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    m02 m12 m02 m12 m02.intervalIntegrable m12.intervalIntegrable m02.intervalIntegrable
    m12.intervalIntegrable ⟨J, J_joint⟩
  obtain ⟨μ, hμ, hE⟩ := H.1
  rw [E_zero μ hμ, bound_val] at hE
  norm_num at hE
