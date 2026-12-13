import OMAStatements.S_mo_408526
import Mathlib

namespace OMA.W291

open MeasureTheory

noncomputable def stp (θ v0 v1 : ℝ) : ℝ → ℝ := fun q => if q < θ then v0 else v1

lemma stp_meas (θ v0 v1 : ℝ) : Measurable (stp θ v0 v1) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma stp_mono (θ v0 v1 : ℝ) (h : v0 ≤ v1) : Monotone (stp θ v0 v1) := by
  intro x y hxy
  unfold stp
  split_ifs with h1 h2 h2 <;> linarith

lemma qlaw_stp (θ v0 v1 : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    OMA.S_mo_408526.qlaw (stp θ v0 v1) =
      ENNReal.ofReal θ • Measure.dirac v0 + ENNReal.ofReal (1 - θ) • Measure.dirac v1 := by
  ext s hs
  rw [OMA.S_mo_408526.qlaw, Measure.map_apply (stp_meas θ v0 v1) hs,
    Measure.restrict_apply (stp_meas θ v0 v1 hs)]
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  have hI : volume (Set.Icc (0:ℝ) 1) = ENNReal.ofReal θ + ENNReal.ofReal (1 - θ) := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_add h0 (by linarith)]; ring_nf
  by_cases ha : v0 ∈ s <;> by_cases hb : v1 ∈ s
  · have : stp θ v0 v1 ⁻¹' s ∩ Set.Icc 0 1 = Set.Icc 0 1 := by
      ext x; simp only [stp, Set.mem_inter_iff, Set.mem_preimage]; split_ifs <;> simp [ha, hb]
    rw [this, hI]; simp [ha, hb]
  · have : stp θ v0 v1 ⁻¹' s ∩ Set.Icc 0 1 = Set.Ico 0 θ := by
      ext x; simp only [stp, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ico]
      split_ifs with hx
      · simp only [ha, true_and]; constructor
        · rintro ⟨h, -⟩; exact ⟨h, hx⟩
        · rintro ⟨h, -⟩; exact ⟨h, by linarith⟩
      · simp only [hb, false_and, false_iff, not_and]; intro _ h; exact hx h
    rw [this, Real.volume_Ico]; simp [ha, hb]
  · have : stp θ v0 v1 ⁻¹' s ∩ Set.Icc 0 1 = Set.Icc θ 1 := by
      ext x; simp only [stp, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      split_ifs with hx
      · simp only [ha, false_and, false_iff, not_and]; intro h; linarith
      · simp only [hb, true_and]; constructor
        · rintro ⟨-, h⟩; exact ⟨not_lt.mp hx, h⟩
        · rintro ⟨h, h'⟩; exact ⟨by linarith, h'⟩
    rw [this, Real.volume_Icc]; simp [ha, hb]
  · have : stp θ v0 v1 ⁻¹' s ∩ Set.Icc 0 1 = ∅ := by
      ext x; simp only [stp, Set.mem_inter_iff, Set.mem_preimage]; split_ifs <;> simp [ha, hb]
    rw [this]; simp [ha, hb]

lemma iconst (f : ℝ → ℝ) (lo hi k : ℝ) (h : lo ≤ hi) (hf : ∀ x ∈ Set.Ioo lo hi, f x = k) :
    ∫ x in lo..hi, f x = (hi - lo) * k := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => k) ?_]
  · simp
  · have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ hi := by
      rw [ae_iff]; simp
    filter_upwards [this] with x hx hx'
    rw [Set.uIoc_of_le h] at hx'
    exact hf x ⟨hx'.1, lt_of_le_of_ne hx'.2 hx⟩

lemma int_stp (θ v0 v1 : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hv : v0 ≤ v1) :
    ∫ q in (0:ℝ)..1, stp θ v0 v1 q = θ * v0 + (1 - θ) * v1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((stp_mono θ v0 v1 hv).intervalIntegrable) ((stp_mono θ v0 v1 hv).intervalIntegrable) (b := θ),
    iconst _ 0 θ v0 h0 (fun x hx => by simp [stp, hx.2]),
    iconst _ θ 1 v1 h1 (fun x hx => by simp [stp, not_lt.mpr hx.1.le])]
  ring

lemma bound_val : OMA.S_mo_408526.bound 1 0 1 0 (2/5) (1/5) (1/5) (1/5)
    (stp (1/3) 0 2) (stp (1/2) 1 2) (stp (1/3) 0 2) (stp (1/2) 1 2) = 3/5 := by
  have I1 := int_stp (1/3) 0 2 (by norm_num) (by norm_num) (by norm_num)
  have I2 := int_stp (1/2) 1 2 (by norm_num) (by norm_num) (by norm_num)
  have I3 : ∫ q in (0:ℝ)..(2/5)/(2/5+1/5), stp (1/3) 0 2 (1 - q) = 4/3 := by
    rw [iconst _ 0 _ 2 (by norm_num) (fun x hx => by
      have : ¬ (1 - x < 1/3) := by norm_num at hx; linarith [hx.2]
      simp only [stp]; rw [if_neg this])]; norm_num
  have I4 : ∫ q in (0:ℝ)..(1/5)/(2/5+1/5), stp (1/3) 0 2 q = 0 := by
    rw [iconst _ 0 _ 0 (by norm_num) (fun x hx => by
      have : x < 1/3 := by norm_num at hx; linarith [hx.2]
      simp only [stp]; rw [if_pos this])]; norm_num
  have I5 : ∫ q in (0:ℝ)..(1/5)/(1/5+1/5), stp (1/2) 1 2 q = 1/2 := by
    rw [iconst _ 0 _ 1 (by norm_num) (fun x hx => by
      have : x < 1/2 := by norm_num at hx; linarith [hx.2]
      simp only [stp]; rw [if_pos this])]; norm_num
  have I8 : ∫ q in (0:ℝ)..(1/5)/(1/5+1/5), stp (1/2) 1 2 (1 - q) = 1 := by
    rw [iconst _ 0 _ 2 (by norm_num) (fun x hx => by
      have : ¬ (1 - x < 1/2) := by norm_num at hx; linarith [hx.2]
      simp only [stp]; rw [if_neg this])]; norm_num
  simp only [OMA.S_mo_408526.bound]
  rw [I1, I2, I3, I4, I5, I8]
  norm_num

noncomputable def mu0 : Measure (ℝ × Bool × Bool) := ENNReal.ofReal (1/5) •
  (Measure.dirac ((0:ℝ), true, true) + Measure.dirac ((1:ℝ), false, false) +
    Measure.dirac ((2:ℝ), true, true) + Measure.dirac ((2:ℝ), true, false) +
    Measure.dirac ((2:ℝ), false, true))

set_option maxHeartbeats 2000000 in
lemma mu0_joint : OMA.S_mo_408526.IsJoint (2/5) (1/5) (1/5) (1/5)
    (stp (1/3) 0 2) (stp (1/2) 1 2) (stp (1/3) 0 2) (stp (1/2) 1 2) mu0 := by
  refine ⟨⟨?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mu0]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp (disch := finiteness) [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal']
    norm_num
  · simp [mu0, Measure.dirac_apply]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp (disch := finiteness) [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal']
    norm_num
  · simp [mu0, Measure.dirac_apply]
  · simp [mu0, Measure.dirac_apply]
  · simp [mu0, Measure.dirac_apply]
  · rw [qlaw_stp _ _ _ (by norm_num) (by norm_num)]
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
    by_cases h0 : (0:ℝ) ∈ s <;> by_cases h1 : (1:ℝ) ∈ s <;> by_cases h2 : (2:ℝ) ∈ s <;>
      simp [mu0, Measure.dirac_apply, h0, h1, h2]
    all_goals (rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
               simp (disch := finiteness) [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal']
               norm_num)
  · rw [qlaw_stp _ _ _ (by norm_num) (by norm_num)]
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
    by_cases h0 : (0:ℝ) ∈ s <;> by_cases h1 : (1:ℝ) ∈ s <;> by_cases h2 : (2:ℝ) ∈ s <;>
      simp [mu0, Measure.dirac_apply, h0, h1, h2]
    all_goals (rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
               simp (disch := finiteness) [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal']
               norm_num)
  · rw [qlaw_stp _ _ _ (by norm_num) (by norm_num)]
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
    by_cases h0 : (0:ℝ) ∈ s <;> by_cases h1 : (1:ℝ) ∈ s <;> by_cases h2 : (2:ℝ) ∈ s <;>
      simp [mu0, Measure.dirac_apply, h0, h1, h2]
    all_goals (rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
               simp (disch := finiteness) [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal']
               norm_num)
  · rw [qlaw_stp _ _ _ (by norm_num) (by norm_num)]
    ext s hs
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
    by_cases h0 : (0:ℝ) ∈ s <;> by_cases h1 : (1:ℝ) ∈ s <;> by_cases h2 : (2:ℝ) ∈ s <;>
      simp [mu0, Measure.dirac_apply, h0, h1, h2]
    all_goals (rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
               simp (disch := finiteness) [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal']
               norm_num)

lemma upper (μ : Measure (ℝ × Bool × Bool)) (h : OMA.S_mo_408526.IsJoint (2/5) (1/5) (1/5) (1/5)
    (stp (1/3) 0 2) (stp (1/2) 1 2) (stp (1/3) 0 2) (stp (1/2) 1 2) μ) :
    OMA.S_mo_408526.expXYZ 1 0 1 0 μ ≤ 2/5 := by
  obtain ⟨hP, hac, -, -, -, hYa, hYb, -, hZd⟩ := h
  have mYt : MeasurableSet {ω : ℝ × Bool × Bool | ω.2.1 = true} :=
    measurable_snd.fst (measurableSet_singleton true)
  have mYf : MeasurableSet {ω : ℝ × Bool × Bool | ω.2.1 = false} :=
    measurable_snd.fst (measurableSet_singleton false)
  have mZf : MeasurableSet {ω : ℝ × Bool × Bool | ω.2.2 = false} :=
    measurable_snd.snd (measurableSet_singleton false)
  have mS : MeasurableSet {ω : ℝ × Bool × Bool | ω.2 = (true, true)} :=
    measurable_snd (measurableSet_singleton _)
  have mN0 : MeasurableSet (Prod.fst ⁻¹' ({0} : Set ℝ) : Set (ℝ × Bool × Bool)) :=
    measurable_fst (measurableSet_singleton _)
  have marg : ∀ (A : Set (ℝ × Bool × Bool)) (ν : Measure ℝ), MeasurableSet A →
      (μ.restrict A).map Prod.fst = ν → ∀ t : Set ℝ, MeasurableSet t →
        μ (Prod.fst ⁻¹' t ∩ A) = ν t := by
    intro A ν hA hm t ht
    rw [← hm, Measure.map_apply measurable_fst ht, Measure.restrict_apply (measurable_fst ht)]
  rw [qlaw_stp _ _ _ (by norm_num) (by norm_num)] at hYa hYb hZd
  have F2 := marg _ _ mYt hYa {0} (measurableSet_singleton _)
  have F4 := marg _ _ mZf hZd {0} (measurableSet_singleton _)
  have F5 := marg _ _ mYt hYa (Set.Ioi 2) measurableSet_Ioi
  have F6 := marg _ _ mYf hYb (Set.Ioi 2) measurableSet_Ioi
  simp [Measure.dirac_apply] at F2 F4 F5 F6
  set S := {ω : ℝ × Bool × Bool | ω.2 = (true, true)} with hS
  set N0 := (Prod.fst ⁻¹' ({0} : Set ℝ) : Set (ℝ × Bool × Bool)) with hN0
  have R2 : μ.real (N0 ∩ {ω | ω.2.1 = true}) = 1/5 := by
    rw [measureReal_def, F2]
    simp (disch := finiteness) [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal']
    norm_num
  have RS : μ.real S = 2/5 := by
    rw [measureReal_def, hac]; simp; norm_num
  have R4 : μ.real (N0 ∩ {ω | ω.2.2 = false}) = 0 := by
    rw [measureReal_def, F4]; simp
  have Rlow : μ.real (N0 ∩ {ω | ω.2.1 = true}) ≤ μ.real (S ∩ N0) + μ.real (N0 ∩ {ω | ω.2.2 = false}) := by
    calc μ.real (N0 ∩ {ω | ω.2.1 = true}) ≤ μ.real ((S ∩ N0) ∪ (N0 ∩ {ω | ω.2.2 = false})) := by
          apply measureReal_mono _ (by finiteness)
          rintro ⟨x, y, z⟩ ⟨h1, h2⟩
          simp only [Set.mem_ofPred_eq] at h2
          cases z
          · exact Or.inr ⟨h1, rfl⟩
          · exact Or.inl ⟨by simp [hS, h2], h1⟩
      _ ≤ _ := measureReal_union_le _ _
  have Rpart : μ.real (S ∩ N0) + μ.real (S \ N0) = μ.real S := measureReal_inter_add_sdiff (μ := μ) (s := S) mN0
  have Rdiff : μ.real (S \ N0) ≤ 1/5 := by linarith
  have Nbad : μ (Prod.fst ⁻¹' Set.Ioi (2:ℝ)) = 0 := by
    apply measure_mono_null _ (measure_union_null F5 F6)
    rintro ⟨x, y, z⟩ hx
    cases y
    · exact Or.inr ⟨hx, rfl⟩
    · exact Or.inl ⟨hx, rfl⟩
  have mSN : MeasurableSet (S \ N0) := mS.diff mN0
  unfold OMA.S_mo_408526.expXYZ
  by_cases hint : Integrable (fun ω : ℝ × Bool × Bool =>
      ω.1 * (if ω.2.1 then (1:ℝ) else 0) * (if ω.2.2 then (1:ℝ) else 0)) μ
  · have hg : Integrable ((S \ N0).indicator (fun _ => (2:ℝ))) μ :=
      (integrable_const (2:ℝ)).indicator mSN
    have hae : (fun ω : ℝ × Bool × Bool =>
        ω.1 * (if ω.2.1 then (1:ℝ) else 0) * (if ω.2.2 then (1:ℝ) else 0)) ≤ᵐ[μ]
        (S \ N0).indicator (fun _ => (2:ℝ)) := by
      have : ∀ᵐ ω ∂μ, ω ∉ Prod.fst ⁻¹' Set.Ioi (2:ℝ) := by
        rw [ae_iff]; simp only [not_not]; exact Nbad
      filter_upwards [this] with ω hω
      obtain ⟨x, y, z⟩ := ω
      simp only [Set.mem_preimage, Set.mem_Ioi, not_lt] at hω
      by_cases hx : x = 0
      · subst hx
        have : (0:ℝ) ≤ (S \ N0).indicator (fun _ => (2:ℝ)) (0, y, z) :=
          Set.indicator_nonneg (fun _ _ => by norm_num) _
        simpa using this
      · cases y <;> cases z
        all_goals simp only [Bool.false_eq_true, if_false, if_true, mul_zero, mul_one]
        all_goals try exact Set.indicator_nonneg (fun _ _ => by norm_num) _
        rw [Set.indicator_of_mem (by simp [hS, hN0, hx])]
        exact hω
    calc _ ≤ ∫ ω, (S \ N0).indicator (fun _ => (2:ℝ)) ω ∂μ := integral_mono_ae hint hg hae
      _ = μ.real (S \ N0) * 2 := by rw [integral_indicator_const _ mSN]; simp
      _ ≤ 2/5 := by linarith
  · rw [integral_undef hint]; norm_num

end OMA.W291

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408526.main) := by
  intro h
  have m1 := OMA.W291.stp_mono (1/3) 0 2 (by norm_num)
  have m2 := OMA.W291.stp_mono (1/2) 1 2 (by norm_num)
  have hg := h 1 0 1 0 (2/5) (1/5) (1/5) (1/5) (OMA.W291.stp (1/3) 0 2) (OMA.W291.stp (1/2) 1 2)
    (OMA.W291.stp (1/3) 0 2) (OMA.W291.stp (1/2) 1 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) m1 m2 m1 m2
    m1.intervalIntegrable m2.intervalIntegrable m1.intervalIntegrable m2.intervalIntegrable
    ⟨OMA.W291.mu0, OMA.W291.mu0_joint⟩
  obtain ⟨μ, hμ, heq⟩ := hg.1
  rw [OMA.W291.bound_val] at heq
  have := OMA.W291.upper μ hμ
  linarith
