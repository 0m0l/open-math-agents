import OMAReductions.R_mo_512617_R1

open MeasureTheory OMA.S_mo_512617

namespace MO512617H1

noncomputable def Z (m : ℕ) (z : Fin m → ℝ) : ℝ := ∑ r : Fin m, z r

noncomputable def dens : ℕ → ℝ → ℝ
  | 0, x => if (-1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2 then 1 else 0
  | n + 1, x => ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (x - s)

lemma mem_Icc_symm_iff {m : ℕ} (z : Fin m → ℝ) :
    z ∈ Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2) ↔ ∀ i, -1 / 2 ≤ z i ∧ z i ≤ 1 / 2 := by
  simp only [Set.mem_Icc, Pi.le_def]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma mem_Icc_unit_iff {ι : Type*} (z : ι → ℝ) :
    z ∈ Set.Icc (0 : ι → ℝ) 1 ↔ ∀ i, 0 ≤ z i ∧ z i ≤ 1 := by
  simp only [Set.mem_Icc, Pi.le_def]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma dens_zero_eq : dens 0 = Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => 1) := by
  ext x; simp [dens, Set.indicator]

lemma dens_succ_eq (n : ℕ) (x : ℝ) :
    dens (n + 1) x = ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (x - s) := rfl

lemma dens_measurable : ∀ n, Measurable (dens n)
  | 0 => by
    rw [dens_zero_eq]
    exact measurable_const.indicator measurableSet_Icc
  | n + 1 => by
    have h : dens (n + 1) = fun x => ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (x - s) := by
      ext x; rfl
    rw [h]
    have hm : StronglyMeasurable (fun p : ℝ × ℝ => dens n (p.2 - p.1)) :=
      ((dens_measurable n).comp (measurable_snd.sub measurable_fst)).stronglyMeasurable
    exact (StronglyMeasurable.integral_prod_left
      (μ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))) hm).measurable

lemma dens_nonneg : ∀ n x, 0 ≤ dens n x
  | 0, x => by dsimp only [dens]; split_ifs <;> norm_num
  | n + 1, x => by
    rw [dens_succ_eq]
    exact setIntegral_nonneg measurableSet_Icc (fun s _ => dens_nonneg n (x - s))

lemma dens_le_one : ∀ n x, dens n x ≤ 1
  | 0, x => by dsimp only [dens]; split_ifs <;> norm_num
  | n + 1, x => by
    rw [dens_succ_eq]
    have hint : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have h1 : (∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ)) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
      norm_num
    have hm : IntegrableOn (fun s => dens n (x - s)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      refine hint.mono' ((dens_measurable n).comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
      filter_upwards with s
      rw [Real.norm_of_nonneg (dens_nonneg n _)]
      exact dens_le_one n _
    calc ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (x - s)
        ≤ ∫ _ in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) :=
          setIntegral_mono_on hm hint measurableSet_Icc (fun s _ => dens_le_one n (x - s))
      _ = 1 := h1

lemma dens_even : ∀ n x, dens n (-x) = dens n x
  | 0, x => by
    dsimp only [dens]
    have h' : ((-1 / 2 : ℝ) ≤ -x ∧ -x ≤ 1 / 2) ↔ ((-1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2) := by
      constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    simp only [h']
  | n + 1, x => by
    rw [dens_succ_eq, dens_succ_eq]
    have h1 : (∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (-x - s)) =
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (-x - s) := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
    have h2 : (∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (-x - s)) =
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (x - (-s)) := by
      refine intervalIntegral.integral_congr (fun s _ => ?_)
      rw [show -x - s = -(x - (-s)) by ring, dens_even n]
    have h3 : (∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (x - (-s))) =
        ∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (x - s) := by
      rw [intervalIntegral.integral_comp_neg (fun s => dens n (x - s))]
      norm_num
    have h4 : (∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (x - s)) =
        ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), dens n (x - s) := by
      rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_congr_set Ioc_ae_eq_Icc]
    exact h1.trans (h2.trans (h3.trans h4))

lemma dens_integrable_and_integral : ∀ n, Integrable (dens n) ∧ ∫ x : ℝ, dens n x = 1
  | 0 => by
    rw [dens_zero_eq]
    refine ⟨(integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const isCompact_Icc.measure_ne_top), ?_⟩
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
    norm_num
  | n + 1 => by
    obtain ⟨ih_int, ih_val⟩ := dens_integrable_and_integral n
    let μ0 : Measure ℝ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    let F : ℝ × ℝ → ℝ := fun p => dens n (p.2 - p.1)
    have hF_meas : AEStronglyMeasurable F (μ0.prod volume) :=
      ((dens_measurable n).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    have hF : Integrable F (μ0.prod volume) := by
      refine (integrable_prod_iff hF_meas).2 ⟨?_, ?_⟩
      · filter_upwards with s
        exact ih_int.comp_sub_right s
      · have hconst : (fun s => ∫ t, ‖F (s, t)‖) = fun _ => (1 : ℝ) := by
          ext s
          have hnn : (fun t => ‖F (s, t)‖) = fun t => dens n (t - s) := by
            ext t; exact Real.norm_of_nonneg (dens_nonneg n _)
          rw [hnn, integral_sub_right_eq_self (dens n) s, ih_val]
        rw [hconst]
        exact integrable_const _
    refine ⟨hF.integral_prod_right, ?_⟩
    change ∫ t, (∫ s, F (s, t) ∂μ0) = 1
    rw [← integral_integral_swap hF]
    have hinner : (fun s => ∫ t, F (s, t)) = fun _ => (1 : ℝ) := by
      ext s
      change ∫ t, dens n (t - s) = 1
      rw [integral_sub_right_eq_self (dens n) s, ih_val]
    rw [hinner, integral_const, smul_eq_mul, mul_one]
    simp [μ0, Real.volume_real_Icc]
    norm_num

lemma dens_integrable (n : ℕ) : Integrable (dens n) := (dens_integrable_and_integral n).1

lemma dens_antitone : ∀ n, AntitoneOn (dens n) (Set.Ici 0)
  | 0 => by
    intro x hx y _ hxy
    dsimp only [dens]
    by_cases h1 : (-1 / 2 : ℝ) ≤ x ∧ x ≤ 1 / 2
    · by_cases h2 : (-1 / 2 : ℝ) ≤ y ∧ y ≤ 1 / 2
      · rw [if_pos h1, if_pos h2]
      · rw [if_pos h1, if_neg h2]; norm_num
    · by_cases h2 : (-1 / 2 : ℝ) ≤ y ∧ y ≤ 1 / 2
      · exfalso; apply h1
        have := Set.mem_Ici.mp hx
        exact ⟨by linarith, by linarith [h2.2]⟩
      · rw [if_neg h1, if_neg h2]
  | n + 1 => by
    intro x₁ hx₁ x₂ _ hle
    have hrew (x : ℝ) : dens (n + 1) x = ∫ u in (x - 1 / 2)..(x + 1 / 2), dens n u := by
      rw [dens_succ_eq]
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
      have h := intervalIntegral.integral_comp_sub_left (dens n) x (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      rw [show x - 1 / 2 = x - (1 / 2 : ℝ) by ring, show x + 1 / 2 = x - (-1 / 2 : ℝ) by ring]
      exact h
    rw [hrew x₁, hrew x₂]
    have hi : ∀ a b : ℝ, IntervalIntegrable (dens n) volume a b :=
      fun a b => (dens_integrable n).intervalIntegrable
    by_cases hd : x₂ - x₁ ≤ 1
    · have h1 : (∫ u in (x₁ - 1 / 2)..(x₁ + 1 / 2), dens n u) =
          (∫ u in (x₁ - 1 / 2)..(x₂ - 1 / 2), dens n u) +
          (∫ u in (x₂ - 1 / 2)..(x₁ + 1 / 2), dens n u) :=
        (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
      have h2 : (∫ u in (x₂ - 1 / 2)..(x₂ + 1 / 2), dens n u) =
          (∫ u in (x₁ + 1 / 2)..(x₂ + 1 / 2), dens n u) +
          (∫ u in (x₂ - 1 / 2)..(x₁ + 1 / 2), dens n u) := by
        have h2' := (intervalIntegral.integral_add_adjacent_intervals
          (hi (x₂ - 1 / 2) (x₁ + 1 / 2)) (hi (x₁ + 1 / 2) (x₂ + 1 / 2))).symm
        rw [add_comm (∫ u in (x₂ - 1 / 2)..(x₁ + 1 / 2), dens n u)] at h2'
        exact h2'
      rw [h1, h2]
      refine add_le_add ?_ le_rfl
      have hs1 : (∫ u in (x₁ - 1 / 2)..(x₂ - 1 / 2), dens n u) =
          ∫ s in (0 : ℝ)..(x₂ - x₁), dens n (s + (x₁ - 1 / 2)) := by
        have := intervalIntegral.integral_comp_add_right (dens n) (x₁ - 1 / 2)
          (a := (0 : ℝ)) (b := x₂ - x₁)
        rw [zero_add, show x₂ - x₁ + (x₁ - 1 / 2) = x₂ - 1 / 2 by ring] at this
        exact this.symm
      have hs2 : (∫ u in (x₁ + 1 / 2)..(x₂ + 1 / 2), dens n u) =
          ∫ s in (0 : ℝ)..(x₂ - x₁), dens n (s + (x₁ + 1 / 2)) := by
        have := intervalIntegral.integral_comp_add_right (dens n) (x₁ + 1 / 2)
          (a := (0 : ℝ)) (b := x₂ - x₁)
        rw [zero_add, show x₂ - x₁ + (x₁ + 1 / 2) = x₂ + 1 / 2 by ring] at this
        exact this.symm
      rw [hs1, hs2]
      refine intervalIntegral.integral_mono_on (sub_nonneg.2 hle)
        ((dens_integrable n).comp_add_right _ |>.intervalIntegrable)
        ((dens_integrable n).comp_add_right _ |>.intervalIntegrable) ?_
      intro s hs
      have h0s : 0 ≤ s := hs.1
      have h0x : 0 ≤ x₁ := Set.mem_Ici.mp hx₁
      have habs : |s + (x₁ - 1 / 2)| ≤ s + (x₁ + 1 / 2) := abs_le.2 ⟨by linarith, by linarith⟩
      calc dens n (s + (x₁ + 1 / 2))
          ≤ dens n |s + (x₁ - 1 / 2)| :=
            dens_antitone n (Set.mem_Ici.2 (abs_nonneg _)) (Set.mem_Ici.2 (by linarith)) habs
        _ = dens n (s + (x₁ - 1 / 2)) := by
            rcases le_total 0 (s + (x₁ - 1 / 2)) with hpos | hneg
            · rw [abs_of_nonneg hpos]
            · rw [abs_of_nonpos hneg, dens_even]
    · have hs1 : (∫ u in (x₁ - 1 / 2)..(x₁ + 1 / 2), dens n u) =
          ∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (s + x₁) := by
        have := intervalIntegral.integral_comp_add_right (dens n) x₁ (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        rw [show -1 / 2 + x₁ = x₁ - 1 / 2 by ring, show 1 / 2 + x₁ = x₁ + 1 / 2 by ring] at this
        exact this.symm
      have hs2 : (∫ u in (x₂ - 1 / 2)..(x₂ + 1 / 2), dens n u) =
          ∫ s in (-1 / 2 : ℝ)..(1 / 2), dens n (s + x₂) := by
        have := intervalIntegral.integral_comp_add_right (dens n) x₂ (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        rw [show -1 / 2 + x₂ = x₂ - 1 / 2 by ring, show 1 / 2 + x₂ = x₂ + 1 / 2 by ring] at this
        exact this.symm
      rw [hs1, hs2]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((dens_integrable n).comp_add_right _ |>.intervalIntegrable)
        ((dens_integrable n).comp_add_right _ |>.intervalIntegrable) ?_
      intro s hs
      have h0x : 0 ≤ x₁ := Set.mem_Ici.mp hx₁
      have h1d : 1 < x₂ - x₁ := lt_of_not_ge hd
      have habs : |s + x₁| ≤ s + x₂ := abs_le.2 ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
      calc dens n (s + x₂)
          ≤ dens n |s + x₁| :=
            dens_antitone n (Set.mem_Ici.2 (abs_nonneg _)) (Set.mem_Ici.2 (by linarith [hs.1, h0x, h1d])) habs
        _ = dens n (s + x₁) := by
            rcases le_total 0 (s + x₁) with hpos | hneg
            · rw [abs_of_nonneg hpos]
            · rw [abs_of_nonpos hneg, dens_even]

lemma dens_law : ∀ (n : ℕ) (g : ℝ → ℝ), Measurable g → (∃ C, ∀ t, ‖g t‖ ≤ C) →
    ∫ z in Set.Icc (-1 / 2 : Fin (n + 1) → ℝ) (1 / 2), g (Z (n + 1) z) =
      ∫ t : ℝ, dens n t * g t
  | 0, g, _, _ => by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : e ⁻¹' Set.Icc (-1 / 2 : ℝ) (1 / 2) = Set.Icc (-1 / 2 : Fin 1 → ℝ) (1 / 2) := by
      ext z
      rw [Set.mem_preimage, mem_Icc_symm_iff, Set.mem_Icc]
      exact ⟨fun h i => by rw [Fin.eq_zero i]; exact h, fun h => h 0⟩
    have hZ : ∀ z : Fin 1 → ℝ, Z 1 z = e z := fun z => by simp [Z, e]
    change ∫ z in Set.Icc (-1 / 2 : Fin 1 → ℝ) (1 / 2), g (Z 1 z) = ∫ t : ℝ, dens 0 t * g t
    simp_rw [hZ]
    rw [← hpre]
    have hmp := he.setIntegral_preimage_emb e.measurableEmbedding g (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    erw [hmp]
    rw [← integral_indicator measurableSet_Icc]
    congr 1
    ext t
    rw [dens_zero_eq]
    by_cases ht : t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) <;> simp [Set.indicator]
  | n + 1, g, hg_meas, ⟨C, hg_bd⟩ => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0
    have hpre : e ⁻¹' (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin (n + 1) → ℝ) (1 / 2)) =
        Set.Icc (-1 / 2 : Fin (n + 2) → ℝ) (1 / 2) := by
      ext z
      rw [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, mem_Icc_symm_iff, mem_Icc_symm_iff]
      constructor
      · intro ⟨⟨ha, hb⟩, h⟩ i
        refine Fin.cases ⟨ha, hb⟩ (fun k => h k) i
      · intro h
        exact ⟨h 0, fun k => h k.succ⟩
    have hZ : ∀ z : Fin (n + 2) → ℝ, Z (n + 2) z = (e z).1 + Z (n + 1) (e z).2 := fun z => by
      simp only [Z, Fin.sum_univ_succ, e, MeasurableEquiv.piFinSuccAbove_apply]
      rfl
    change ∫ z in Set.Icc (-1 / 2 : Fin (n + 2) → ℝ) (1 / 2), g (Z (n + 2) z) = _
    simp_rw [hZ]
    rw [← hpre]
    have hmp := he.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin (n + 1) → ℝ) => g (p.1 + Z (n + 1) p.2))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin (n + 1) → ℝ) (1 / 2))
    erw [hmp]
    have hZm : Measurable (Z (n + 1)) := by unfold Z; fun_prop
    have hint_prod : IntegrableOn (fun p : ℝ × (Fin (n + 1) → ℝ) => g (p.1 + Z (n + 1) p.2))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin (n + 1) → ℝ) (1 / 2)) := by
      refine (integrableOn_const (C := C) (isCompact_Icc.prod isCompact_Icc).measure_ne_top).mono'
        (hg_meas.comp (measurable_fst.add (hZm.comp measurable_snd))).aestronglyMeasurable ?_
      filter_upwards with p
      exact hg_bd _
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
    have hinner : ∀ s : ℝ,
        (∫ w in Set.Icc (-1 / 2 : Fin (n + 1) → ℝ) (1 / 2), g (s + Z (n + 1) w)) =
          ∫ t : ℝ, dens n (t - s) * g t := by
      intro s
      rw [dens_law n (fun u => g (s + u)) (hg_meas.comp (measurable_const.add measurable_id))
        ⟨C, fun u => hg_bd _⟩]
      rw [← integral_sub_right_eq_self (fun t => dens n t * g (s + t)) s]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp [add_sub_cancel]
    simp_rw [hinner]
    let μ0 : Measure ℝ := volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))
    let F : ℝ × ℝ → ℝ := fun p => dens n (p.2 - p.1)
    have hF_meas : AEStronglyMeasurable F (μ0.prod volume) :=
      ((dens_measurable n).comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    have hF : Integrable F (μ0.prod volume) := by
      refine (integrable_prod_iff hF_meas).2 ⟨?_, ?_⟩
      · filter_upwards with s
        exact (dens_integrable n).comp_sub_right s
      · have hconst : (fun s => ∫ t, ‖F (s, t)‖) = fun _ => (1 : ℝ) := by
          ext s
          have hnn : (fun t => ‖F (s, t)‖) = fun t => dens n (t - s) := by
            ext t; exact Real.norm_of_nonneg (dens_nonneg n _)
          rw [hnn, integral_sub_right_eq_self (dens n) s, (dens_integrable_and_integral n).2]
        rw [hconst]
        exact integrable_const _
    let G : ℝ × ℝ → ℝ := fun p => dens n (p.2 - p.1) * g p.2
    have hG_meas : AEStronglyMeasurable G (μ0.prod volume) :=
      (((dens_measurable n).comp (measurable_snd.sub measurable_fst)).mul
        (hg_meas.comp measurable_snd)).aestronglyMeasurable
    have hG : Integrable G (μ0.prod volume) := by
      refine (hF.mul_const C).mono' hG_meas ?_
      filter_upwards with p
      rw [norm_mul, Real.norm_of_nonneg (dens_nonneg n _)]
      exact mul_le_mul_of_nonneg_left (hg_bd p.2) (dens_nonneg n _)
    change ∫ s, (∫ t, G (s, t)) ∂μ0 = _
    rw [integral_integral_swap hG]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change (∫ s, dens n (t - s) * g t ∂μ0) = dens (n + 1) t * g t
    rw [integral_mul_const, dens_succ_eq]

lemma unimodal_shrinkage (n : ℕ) {h R : ℝ} (hh : 0 < h) (hR : h ≤ R) :
    (h / R) * ∫ t in (0 : ℝ)..R, dens n t ≤ ∫ t in (0 : ℝ)..h, dens n t := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (dens n) volume a b :=
    fun a b => (dens_integrable n).intervalIntegrable
  have h0R : 0 < R := lt_of_lt_of_le hh hR
  have h_le1 : h * dens n h ≤ ∫ t in (0 : ℝ)..h, dens n t := by
    have hconst : (∫ _ in (0 : ℝ)..h, dens n h) = h * dens n h := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hh.le intervalIntegrable_const (hi 0 h) ?_
    intro t ht
    exact dens_antitone n (Set.mem_Ici.2 ht.1) (Set.mem_Ici.2 hh.le) ht.2
  have h_le2 : ∫ t in h..R, dens n t ≤ (R - h) * dens n h := by
    have hconst : (∫ _ in h..R, dens n h) = (R - h) * dens n h := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hR (hi h R) intervalIntegrable_const ?_
    intro t ht
    exact dens_antitone n (Set.mem_Ici.2 hh.le) (Set.mem_Ici.2 (le_trans hh.le ht.1)) ht.1
  have hcross : h * ∫ t in h..R, dens n t ≤ (R - h) * ∫ t in (0 : ℝ)..h, dens n t := by
    calc h * ∫ t in h..R, dens n t
        ≤ h * ((R - h) * dens n h) := mul_le_mul_of_nonneg_left h_le2 hh.le
      _ = (R - h) * (h * dens n h) := by ring
      _ ≤ (R - h) * ∫ t in (0 : ℝ)..h, dens n t :=
          mul_le_mul_of_nonneg_left h_le1 (sub_nonneg.2 hR)
  have hsplit : (∫ t in (0 : ℝ)..R, dens n t) =
      (∫ t in (0 : ℝ)..h, dens n t) + (∫ t in h..R, dens n t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h R)).symm
  have hmul : h * ∫ t in (0 : ℝ)..R, dens n t ≤ R * ∫ t in (0 : ℝ)..h, dens n t := by
    rw [hsplit]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ h0R]
  linarith

lemma volume_Icc_symm (m : ℕ) :
    (volume (Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2))).toReal = 1 := by
  have hpi : Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2) = Set.univ.pi (fun _ => Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext z; rw [mem_Icc_symm_iff, Set.mem_univ_pi]; simp [Set.mem_Icc]
  rw [hpi, show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
  simp [Real.volume_Icc]
  norm_num

lemma volume_Icc_unit {ι : Type*} [Fintype ι] :
    (volume (Set.Icc (0 : ι → ℝ) 1)).toReal = 1 := by
  have hpi : Set.Icc (0 : ι → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext z; rw [mem_Icc_unit_iff, Set.mem_univ_pi]; simp [Set.mem_Icc]
  rw [hpi, show (volume : Measure (ι → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
  simp [Real.volume_Icc]

lemma volume_preserving_piCongrRight {ι : Type*} [Fintype ι] (f : ι → ℝ ≃ᵐ ℝ)
    (hf : ∀ i, MeasurePreserving (f i) volume volume) :
    MeasurePreserving (MeasurableEquiv.piCongrRight f) volume volume := by
  have hsf : ∀ i, SigmaFinite (Measure.map (f i) volume) := fun i => by
    rw [(hf i).map_eq]; infer_instance
  refine ⟨(MeasurableEquiv.piCongrRight f).measurable, ?_⟩
  change Measure.map (fun z i => f i (z i)) (Measure.pi fun _ => volume) = Measure.pi fun _ => volume
  rw [Measure.pi_map_pi (fun i => (hf i).measurable.aemeasurable)]
  exact congr_arg Measure.pi (funext fun i => (hf i).map_eq)

lemma integral_coord_sq : ∀ (m : ℕ) (r : Fin m),
    ∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), (z r)^2 = 1 / 12
  | 0, r => Fin.elim0 r
  | m + 1, r => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) r
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) r
    have hpre : e ⁻¹' (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2)) =
        Set.Icc (-1 / 2 : Fin (m + 1) → ℝ) (1 / 2) := by
      ext z
      rw [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, mem_Icc_symm_iff, mem_Icc_symm_iff]
      constructor
      · intro ⟨⟨ha, hb⟩, h⟩ i
        by_cases hi : i = r
        · subst hi; exact ⟨ha, hb⟩
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
          exact h k
      · intro h
        exact ⟨h r, fun k => h (r.succAbove k)⟩
    have hz : ∀ z : Fin (m + 1) → ℝ, (z r)^2 = ((e z).1)^2 := fun _ => rfl
    simp_rw [hz]
    rw [← hpre]
    have hmp := he.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin m → ℝ) => (p.1)^2)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2))
    erw [hmp]
    have hint : IntegrableOn (fun p : ℝ × (Fin m → ℝ) => (p.1)^2)
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2)) := by
      exact (continuous_fst.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
    simp_rw [setIntegral_const, smul_eq_mul]
    have hvol : (volume.real (Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2))) = 1 := by
      rw [Measure.real_def, volume_Icc_symm m]
    simp_rw [hvol, one_mul]
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by norm_num)]
    rw [integral_pow]
    norm_num

lemma integral_coord_mul_ne (m : ℕ) (r s : Fin m) (hrs : r ≠ s) :
    ∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), z r * z s = 0 := by
  let f : Fin m → ℝ ≃ᵐ ℝ := fun i => if i = r then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrRight f
  have hf_mp : ∀ i, MeasurePreserving (f i) volume volume := fun i => by
    dsimp only [f]
    split_ifs
    · exact Measure.measurePreserving_neg volume
    · exact MeasurePreserving.id volume
  have he : MeasurePreserving e volume volume := volume_preserving_piCongrRight f hf_mp
  have hpre : e ⁻¹' Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2) = Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2) := by
    ext z
    rw [Set.mem_preimage, mem_Icc_symm_iff, mem_Icc_symm_iff]
    refine forall_congr' (fun i => ?_)
    have hez : e z i = f i (z i) := rfl
    rw [hez]
    dsimp only [f]
    split_ifs
    · change -1 / 2 ≤ -z i ∧ -z i ≤ 1 / 2 ↔ -1 / 2 ≤ z i ∧ z i ≤ 1 / 2
      exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
    · rfl
  have hneg : ∀ z : Fin m → ℝ, (e z) r * (e z) s = -(z r * z s) := fun z => by
    have hr : e z r = -z r := by
      change f r (z r) = -z r
      simp [f]
    have hs : e z s = z s := by
      change f s (z s) = z s
      simp [f, hrs.symm]
    rw [hr, hs]; ring
  have heq : (∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), z r * z s) =
      ∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), (e z) r * (e z) s := by
    conv_rhs => rw [← hpre]
    exact (he.setIntegral_preimage_emb e.measurableEmbedding
      (fun w => w r * w s) (Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2))).symm
  simp_rw [hneg, integral_neg] at heq
  linarith

lemma integral_Z_sq (m : ℕ) :
    ∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), (Z m z)^2 = (m : ℝ) / 12 := by
  have hsq : ∀ z : Fin m → ℝ, (Z m z)^2 = ∑ r : Fin m, ∑ s : Fin m, z r * z s := fun z => by
    simp only [Z, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [hsq]
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin m)),
      IntegrableOn (fun z : Fin m → ℝ => ∑ s : Fin m, z r * z s)
        (Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2)) := by
    intro r _
    exact (continuous_finsetSum _ fun s _ => (continuous_apply r).mul (continuous_apply s)).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_finsetSum _ hint]
  have hinner : ∀ r : Fin m,
      (∫ z in Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2), ∑ s : Fin m, z r * z s) = 1 / 12 := by
    intro r
    have hint2 : ∀ s ∈ (Finset.univ : Finset (Fin m)),
        IntegrableOn (fun z : Fin m → ℝ => z r * z s) (Set.Icc (-1 / 2 : Fin m → ℝ) (1 / 2)) :=
      fun s _ => ((continuous_apply r).mul (continuous_apply s)).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_finsetSum _ hint2]
    rw [Finset.sum_eq_single r]
    · simp_rw [← sq]; exact integral_coord_sq m r
    · intro s _ hsr; exact integral_coord_mul_ne m r s hsr.symm
    · intro h; exact (h (Finset.mem_univ r)).elim
  simp_rw [hinner]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

lemma chebyshev_bound (j : ℕ) (hj : 1 ≤ j) :
    (5 / 6 : ℝ) ≤ ∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
      (if |Z (2 * j) z| ≤ Real.sqrt j then (1 : ℝ) else 0) := by
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hint1 : IntegrableOn (fun z : Fin (2 * j) → ℝ => 1 - (Z (2 * j) z)^2 / (j : ℝ))
      (Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2)) := by
    have hZ : Continuous (Z (2 * j)) := continuous_finsetSum _ (fun r _ => continuous_apply r)
    exact (continuous_const.sub ((hZ.pow 2).div_const _)).continuousOn.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn (fun z : Fin (2 * j) → ℝ =>
      if |Z (2 * j) z| ≤ Real.sqrt j then (1 : ℝ) else 0)
      (Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2)) := by
    have hZ : Measurable (Z (2 * j)) := by unfold Z; fun_prop
    have hm : MeasurableSet {z : Fin (2 * j) → ℝ | |Z (2 * j) z| ≤ Real.sqrt j} :=
      measurableSet_le hZ.abs measurable_const
    refine ((integrableOn_const isCompact_Icc.measure_ne_top (C := (1 : ℝ))).indicator hm).congr_fun ?_ measurableSet_Icc
    intro z _
    by_cases h : |Z (2 * j) z| ≤ Real.sqrt j <;> simp [Set.indicator, h]
  have hmono : (∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        1 - (Z (2 * j) z)^2 / (j : ℝ)) ≤
      ∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        (if |Z (2 * j) z| ≤ Real.sqrt j then (1 : ℝ) else 0) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Icc ?_
    intro z _
    split_ifs with h
    · have hnn : 0 ≤ (Z (2 * j) z)^2 / (j : ℝ) := div_nonneg (sq_nonneg _) hjpos.le
      linarith
    · have hgt : Real.sqrt j < |Z (2 * j) z| := lt_of_not_ge h
      have hsq : (j : ℝ) < (Z (2 * j) z)^2 := by
        have h1 : (Real.sqrt j)^2 < (|Z (2 * j) z|)^2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg j]) hgt
        rwa [Real.sq_sqrt hjpos.le, sq_abs] at h1
      have hge1 : 1 ≤ (Z (2 * j) z)^2 / (j : ℝ) := (one_le_div hjpos).2 hsq.le
      linarith
  have hval : (∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        1 - (Z (2 * j) z)^2 / (j : ℝ)) = 5 / 6 := by
    have ha : IntegrableOn (fun _ : Fin (2 * j) → ℝ => (1 : ℝ))
        (Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2)) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    have hb : IntegrableOn (fun z : Fin (2 * j) → ℝ => (Z (2 * j) z)^2 / (j : ℝ))
        (Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2)) := by
      have hZ : Continuous (Z (2 * j)) := continuous_finsetSum _ (fun r _ => continuous_apply r)
      exact ((hZ.pow 2).div_const _).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_sub ha hb, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, volume_Icc_symm (2 * j), integral_div, integral_Z_sq (2 * j)]
    push_cast
    field_simp [hjpos.ne']
    ring
  linarith

lemma dens_window_lower (j : ℕ) (hj : 1 ≤ j) {h : ℝ} (hh : 0 < h) (hhR : h ≤ Real.sqrt j) :
    (5 / 12 : ℝ) * (h / Real.sqrt j) ≤
      ∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        (if 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h then (1 : ℝ) else 0) := by
  let n : ℕ := 2 * j - 1
  have hn : n + 1 = 2 * j := Nat.sub_add_cancel (by omega)
  let R : ℝ := Real.sqrt j
  have h0R : 0 < R := Real.sqrt_pos.2 (Nat.cast_pos.2 hj)
  let g1 : ℝ → ℝ := Set.indicator (Set.Ioc 0 h) (fun _ => 1)
  have hg1_meas : Measurable g1 := measurable_const.indicator measurableSet_Ioc
  have hg1_bd : ∃ C, ∀ t, ‖g1 t‖ ≤ C := ⟨1, fun t => by
    by_cases ht : t ∈ Set.Ioc 0 h <;> simp [g1, ht]⟩
  have hL : (∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        if 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h then (1 : ℝ) else 0) =
      ∫ t in (0 : ℝ)..h, dens n t := by
    have hg : ∀ z : Fin (2 * j) → ℝ,
        (if 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h then (1 : ℝ) else 0) = g1 (Z (2 * j) z) := fun z => by
      by_cases hz : 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h <;> simp [g1, hz]
    simp_rw [hg]
    rw [← hn]
    rw [dens_law n g1 hg1_meas hg1_bd]
    have hmul : (fun t => dens n t * g1 t) = Set.indicator (Set.Ioc 0 h) (dens n) := by
      ext t; by_cases ht : t ∈ Set.Ioc 0 h <;> simp [g1, ht]
    rw [hmul, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hh.le]
  let g2 : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) (fun _ => 1)
  have hg2_meas : Measurable g2 := measurable_const.indicator measurableSet_Icc
  have hg2_bd : ∃ C, ∀ t, ‖g2 t‖ ≤ C := ⟨1, fun t => by
    by_cases ht : t ∈ Set.Icc (-R) R <;> simp [g2, ht]⟩
  have hR_int : (∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
        if |Z (2 * j) z| ≤ R then (1 : ℝ) else 0) =
      2 * ∫ t in (0 : ℝ)..R, dens n t := by
    have hg : ∀ z : Fin (2 * j) → ℝ,
        (if |Z (2 * j) z| ≤ R then (1 : ℝ) else 0) = g2 (Z (2 * j) z) := fun z => by
      by_cases hz : |Z (2 * j) z| ≤ R
      · have hmem : Z (2 * j) z ∈ Set.Icc (-R) R := abs_le.1 hz
        simp [g2, hz, hmem]
      · have hmem : Z (2 * j) z ∉ Set.Icc (-R) R := fun hc => hz (abs_le.2 hc)
        simp [g2, hz, hmem]
    simp_rw [hg]
    rw [← hn, dens_law n g2 hg2_meas hg2_bd]
    have hmul : (fun t => dens n t * g2 t) = Set.indicator (Set.Icc (-R) R) (dens n) := by
      ext t; by_cases ht : t ∈ Set.Icc (-R) R <;> simp [g2, ht]
    rw [hmul, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hi : ∀ a b : ℝ, IntervalIntegrable (dens n) volume a b :=
      fun a b => (dens_integrable n).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-R) 0) (hi 0 R)]
    have heven : (∫ t in (-R)..0, dens n t) = ∫ t in (0 : ℝ)..R, dens n t := by
      have hc := intervalIntegral.integral_comp_neg (dens n) (a := (0 : ℝ)) (b := R)
      simp_rw [dens_even n] at hc
      rw [neg_zero] at hc
      exact hc.symm
    rw [heven, two_mul]
  have hcheb : (5 / 6 : ℝ) ≤ 2 * ∫ t in (0 : ℝ)..R, dens n t := by
    rw [← hR_int]; exact chebyshev_bound j hj
  have hshrink := unimodal_shrinkage n hh hhR
  rw [hL]
  calc (5 / 12 : ℝ) * (h / R)
      = (h / R) * ((5 / 6 : ℝ) / 2) := by ring
    _ ≤ (h / R) * ∫ t in (0 : ℝ)..R, dens n t := by
        refine mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hh.le h0R.le)
    _ ≤ ∫ t in (0 : ℝ)..h, dens n t := hshrink

lemma pair_integral_eq {k j : ℕ} (S T : Finset (Fin k)) (hS : S.card = j) (hT : T.card = j)
    (hdisj : Disjoint S T) (h : ℝ) :
    (∫ x in Set.Icc (0 : Sample k) 1,
      if subsetSum x S < subsetSum x T ∧ subsetSum x T - subsetSum x S ≤ h then (1 : ℝ) else 0) =
    ∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
      if 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h then (1 : ℝ) else 0 := by
  let p : Fin k → Prop := fun i => i ∈ S ∪ T
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => ℝ) p
  have he1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin k => ℝ) p
  have hpre1 : e1 ⁻¹' (Set.Icc (0 : {i : Fin k // p i} → ℝ) 1 ×ˢ
        Set.Icc (0 : {i : Fin k // ¬ p i} → ℝ) 1) =
      Set.Icc (0 : Sample k) 1 := by
    ext x
    rw [Set.mem_preimage, Set.mem_prod, mem_Icc_unit_iff, mem_Icc_unit_iff, mem_Icc_unit_iff]
    constructor
    · intro ⟨h1, h2⟩ i
      by_cases hi : p i
      · exact h1 ⟨i, hi⟩
      · exact h2 ⟨i, hi⟩
    · intro h
      exact ⟨fun i => h i.1, fun i => h i.1⟩
  let sumS (y : {i : Fin k // p i} → ℝ) : ℝ :=
    ∑ i : S, y ⟨i.1, Finset.mem_union_left T i.2⟩
  let sumT (y : {i : Fin k // p i} → ℝ) : ℝ :=
    ∑ i : T, y ⟨i.1, Finset.mem_union_right S i.2⟩
  have hsubS : ∀ x : Sample k, subsetSum x S = sumS (e1 x).1 := fun x => by
    unfold subsetSum sumS
    rw [← Finset.sum_coe_sort S]
    rfl
  have hsubT : ∀ x : Sample k, subsetSum x T = sumT (e1 x).1 := fun x => by
    unfold subsetSum sumT
    rw [← Finset.sum_coe_sort T]
    rfl
  simp_rw [hsubS, hsubT]
  have hstep1 :
      (∫ x in Set.Icc (0 : Sample k) 1,
        if sumS (e1 x).1 < sumT (e1 x).1 ∧ sumT (e1 x).1 - sumS (e1 x).1 ≤ h then (1 : ℝ) else 0) =
      ∫ y in Set.Icc (0 : {i : Fin k // p i} → ℝ) 1,
        if sumS y < sumT y ∧ sumT y - sumS y ≤ h then (1 : ℝ) else 0 := by
    rw [← hpre1]
    have hmp1 := he1.setIntegral_preimage_emb e1.measurableEmbedding
      (fun q : ({i : Fin k // p i} → ℝ) × ({i : Fin k // ¬ p i} → ℝ) =>
        if sumS q.1 < sumT q.1 ∧ sumT q.1 - sumS q.1 ≤ h then (1 : ℝ) else 0)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
    erw [hmp1]
    have hsmS : Measurable sumS := by unfold sumS; fun_prop
    have hsmT : Measurable sumT := by unfold sumT; fun_prop
    have hint_prod : IntegrableOn
        (fun q : ({i : Fin k // p i} → ℝ) × ({i : Fin k // ¬ p i} → ℝ) =>
          if sumS q.1 < sumT q.1 ∧ sumT q.1 - sumS q.1 ≤ h then (1 : ℝ) else 0)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      have hmeas : Measurable (fun q : ({i : Fin k // p i} → ℝ) × ({i : Fin k // ¬ p i} → ℝ) =>
          if sumS q.1 < sumT q.1 ∧ sumT q.1 - sumS q.1 ≤ h then (1 : ℝ) else 0) := by
        refine Measurable.ite ?_ measurable_const measurable_const
        exact (measurableSet_lt (hsmS.comp measurable_fst) (hsmT.comp measurable_fst)).inter
          (measurableSet_le ((hsmT.comp measurable_fst).sub (hsmS.comp measurable_fst)) measurable_const)
      refine (integrableOn_const (C := 1) (isCompact_Icc.prod isCompact_Icc).measure_ne_top).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards with q
      split_ifs <;> norm_num
    have hsp :
        (∫ q : (Subtype p → ℝ) × ({i : Fin k // ¬ p i} → ℝ) in Set.Icc 0 1 ×ˢ Set.Icc 0 1,
          if sumS q.1 < sumT q.1 ∧ sumT q.1 - sumS q.1 ≤ h then (1 : ℝ) else 0) =
        ∫ y : Subtype p → ℝ in Set.Icc 0 1,
          ∫ _ : {i : Fin k // ¬ p i} → ℝ in Set.Icc 0 1,
            if sumS y < sumT y ∧ sumT y - sumS y ≤ h then (1 : ℝ) else 0 := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod
        (fun q : (Subtype p → ℝ) × ({i : Fin k // ¬ p i} → ℝ) =>
          if sumS q.1 < sumT q.1 ∧ sumT q.1 - sumS q.1 ≤ h then (1 : ℝ) else 0)
        hint_prod
    convert hsp.trans (by
      have hvol : (volume.real (Set.Icc (0 : {i : Fin k // ¬ p i} → ℝ) 1)) = 1 := by
        rw [Measure.real_def, volume_Icc_unit]
      simp_rw [setIntegral_const, hvol, one_smul]
      rfl)
    · rfl
  rw [hstep1]
  let eFin : Fin (2 * j) ≃ Fin j ⊕ Fin j :=
    (finSumFinEquiv.trans (finCongr (two_mul j).symm)).symm
  let eS : S ≃ Fin j := S.equivFinOfCardEq hS
  let eT : T ≃ Fin j := T.equivFinOfCardEq hT
  let eST : Fin j ⊕ Fin j ≃ {i : Fin k // p i} :=
    { toFun := fun s => match s with
        | Sum.inl a => ⟨(eS.symm a).1, Finset.mem_union_left T (eS.symm a).2⟩
        | Sum.inr b => ⟨(eT.symm b).1, Finset.mem_union_right S (eT.symm b).2⟩
      invFun := fun i =>
        if hi : i.1 ∈ S then Sum.inl (eS ⟨i.1, hi⟩)
        else Sum.inr (eT ⟨i.1, (Finset.mem_union.1 i.2).resolve_left hi⟩)
      left_inv := fun s => by
        rcases s with a | b
        · simp
        · have hnot : (eT.symm b).1 ∉ S :=
            Finset.disjoint_right.1 hdisj (eT.symm b).2
          simp [dif_neg hnot]
      right_inv := fun i => by
        by_cases hi : i.1 ∈ S
        · simp [dif_pos hi]
        · simp [dif_neg hi] }
  let e2 : Fin (2 * j) ≃ {i : Fin k // p i} := eFin.trans eST
  let me2 := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e2
  have hme2 := volume_measurePreserving_piCongrLeft (fun _ => ℝ) e2
  have happly2 : ∀ w r, me2 w (e2 r) = w r :=
    fun w r => Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e2 w r
  have hpre2 : me2 ⁻¹' Set.Icc (0 : {i : Fin k // p i} → ℝ) 1 =
      Set.Icc (0 : Fin (2 * j) → ℝ) 1 := by
    ext w
    rw [Set.mem_preimage, mem_Icc_unit_iff, mem_Icc_unit_iff]
    constructor
    · intro h r; rw [← happly2 w r]; exact h (e2 r)
    · intro h i
      have heq : me2 w i = w (e2.symm i) := by
        rw [← happly2 w (e2.symm i), e2.apply_symm_apply]
      rw [heq]; exact h (e2.symm i)
  have hsumS2 : ∀ w : Fin (2 * j) → ℝ,
      sumS (me2 w) = ∑ a : Fin j, w (eFin.symm (Sum.inl a)) := fun w => by
    unfold sumS
    rw [← Equiv.sum_comp eS.symm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have heq : (⟨(eS.symm a).1, Finset.mem_union_left T (eS.symm a).2⟩ : {i : Fin k // p i}) =
        e2 (eFin.symm (Sum.inl a)) := by
      simp [e2, eST]
    rw [heq, happly2]
  have hsumT2 : ∀ w : Fin (2 * j) → ℝ,
      sumT (me2 w) = ∑ b : Fin j, w (eFin.symm (Sum.inr b)) := fun w => by
    unfold sumT
    rw [← Equiv.sum_comp eT.symm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have heq : (⟨(eT.symm b).1, Finset.mem_union_right S (eT.symm b).2⟩ : {i : Fin k // p i}) =
        e2 (eFin.symm (Sum.inr b)) := by
      simp [e2, eST]
    rw [heq, happly2]
  let sumL (w : Fin (2 * j) → ℝ) : ℝ := ∑ a : Fin j, w (eFin.symm (Sum.inl a))
  let sumR (w : Fin (2 * j) → ℝ) : ℝ := ∑ b : Fin j, w (eFin.symm (Sum.inr b))
  have hstep2 :
      (∫ y in Set.Icc (0 : {i : Fin k // p i} → ℝ) 1,
        if sumS y < sumT y ∧ sumT y - sumS y ≤ h then (1 : ℝ) else 0) =
      ∫ w in Set.Icc (0 : Fin (2 * j) → ℝ) 1,
        if sumL w < sumR w ∧ sumR w - sumL w ≤ h then (1 : ℝ) else 0 := by
    have hmp2 := hme2.setIntegral_preimage_emb me2.measurableEmbedding
      (fun y : {i : Fin k // p i} → ℝ =>
        if sumS y < sumT y ∧ sumT y - sumS y ≤ h then (1 : ℝ) else 0)
      (Set.Icc (0 : {i : Fin k // p i} → ℝ) 1)
    rw [← hmp2, hpre2]
    refine setIntegral_congr_fun measurableSet_Icc (fun w _ => ?_)
    rw [hsumS2 w, hsumT2 w]
  rw [hstep2]
  let f : Fin (2 * j) → ℝ ≃ᵐ ℝ := fun r =>
    match eFin r with
    | Sum.inl _ => MeasurableEquiv.subLeft (1 / 2)
    | Sum.inr _ => MeasurableEquiv.addRight (-1 / 2)
  let me3 := MeasurableEquiv.piCongrRight f
  have hf_mp : ∀ r, MeasurePreserving (f r) volume volume := fun r => by
    dsimp only [f]
    cases eFin r
    · exact Measure.measurePreserving_sub_left volume (1 / 2)
    · exact measurePreserving_add_right volume (-1 / 2)
  have hme3 := volume_preserving_piCongrRight f hf_mp
  have hpre3 : me3 ⁻¹' Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2) =
      Set.Icc (0 : Fin (2 * j) → ℝ) 1 := by
    ext w
    rw [Set.mem_preimage, mem_Icc_symm_iff, mem_Icc_unit_iff]
    refine forall_congr' (fun r => ?_)
    have happly3 : me3 w r = f r (w r) := rfl
    rw [happly3]
    dsimp only [f]
    cases hr : eFin r
    · change -1 / 2 ≤ 1 / 2 - w r ∧ 1 / 2 - w r ≤ 1 / 2 ↔ 0 ≤ w r ∧ w r ≤ 1
      exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
    · change -1 / 2 ≤ w r + (-1 / 2) ∧ w r + (-1 / 2) ≤ 1 / 2 ↔ 0 ≤ w r ∧ w r ≤ 1
      exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
  have hZ3 : ∀ w : Fin (2 * j) → ℝ, Z (2 * j) (me3 w) = sumR w - sumL w := fun w => by
    unfold Z sumR sumL
    rw [← Equiv.sum_comp eFin.symm, Fintype.sum_sum_type]
    have hL : (∑ a : Fin j, me3 w (eFin.symm (Sum.inl a))) =
        (j : ℝ) * (1 / 2) - ∑ a : Fin j, w (eFin.symm (Sum.inl a)) := by
      have hterm : ∀ a : Fin j, me3 w (eFin.symm (Sum.inl a)) =
          1 / 2 - w (eFin.symm (Sum.inl a)) := fun a => by
        change f (eFin.symm (Sum.inl a)) (w (eFin.symm (Sum.inl a))) = _
        dsimp only [f]
        simp only [Equiv.apply_symm_apply]
        rfl
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hR : (∑ b : Fin j, me3 w (eFin.symm (Sum.inr b))) =
        (∑ b : Fin j, w (eFin.symm (Sum.inr b))) - (j : ℝ) * (1 / 2) := by
      have hterm : ∀ b : Fin j, me3 w (eFin.symm (Sum.inr b)) =
          w (eFin.symm (Sum.inr b)) - 1 / 2 := fun b => by
        change f (eFin.symm (Sum.inr b)) (w (eFin.symm (Sum.inr b))) = _
        dsimp only [f]
        simp only [Equiv.apply_symm_apply]
        change w (eFin.symm (Sum.inr b)) + (-1 / 2) = w (eFin.symm (Sum.inr b)) - 1 / 2
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hL, hR]
    ring
  have hcond : ∀ w : Fin (2 * j) → ℝ,
      (sumL w < sumR w ∧ sumR w - sumL w ≤ h) ↔
      (0 < Z (2 * j) (me3 w) ∧ Z (2 * j) (me3 w) ≤ h) := fun w => by
    rw [hZ3 w, sub_pos]
  simp_rw [hcond]
  rw [← hpre3]
  exact hme3.setIntegral_preimage_emb me3.measurableEmbedding
    (fun z : Fin (2 * j) → ℝ => if 0 < Z (2 * j) z ∧ Z (2 * j) z ≤ h then (1 : ℝ) else 0)
    (Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2))

end MO512617H1

theorem OMA.solution : OMA.R_mo_512617_R1.H1 := by
  classical
  intro k j hj hjk
  dsimp only
  let sets := (Finset.univ : Finset (Fin k)).powersetCard j
  let h : ℝ := Real.sqrt j / (32 * (k.choose j : ℝ))
  let near := fun (p : Finset (Fin k) × Finset (Fin k)) (x : Sample k) =>
    Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧ subsetSum x p.2 - subsetSum x p.1 ≤ h
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hcho_pos : 0 < k.choose j := Nat.choose_pos (by omega)
  have hcho_real_pos : (0 : ℝ) < k.choose j := Nat.cast_pos.2 hcho_pos
  have hh_pos : 0 < h := div_pos (Real.sqrt_pos.2 hjpos) (by positivity)
  have h32 : (1 : ℝ) ≤ 32 * (k.choose j : ℝ) := by
    have h1 : (1 : ℝ) ≤ k.choose j := by exact_mod_cast hcho_pos
    linarith
  have hh_le : h ≤ Real.sqrt j := div_le_self (Real.sqrt_nonneg j) h32
  have hint : ∀ p ∈ sets.product sets,
      IntegrableOn (fun x : Sample k => if near p x then (1 : ℝ) else 0)
        (Set.Icc (0 : Sample k) 1) := by
    intro p _
    have hm : MeasurableSet {x : Sample k | near p x} := by
      by_cases hd : Disjoint p.1 p.2
      · simp only [near, hd, true_and]
        exact (measurableSet_lt (OMA.R_mo_512617_R1.sum_meas p.1) (OMA.R_mo_512617_R1.sum_meas p.2)).inter
          (measurableSet_le ((OMA.R_mo_512617_R1.sum_meas p.2).sub (OMA.R_mo_512617_R1.sum_meas p.1))
            measurable_const)
      · simp [near, hd]
    refine ((integrableOn_const isCompact_Icc.measure_ne_top (C := (1 : ℝ))).indicator hm).congr_fun ?_ measurableSet_Icc
    intro x _
    by_cases hx : near p x <;> simp [Set.indicator, hx]
  have hswap : (∫ x in Set.Icc (0 : Sample k) 1,
        ∑ p ∈ sets.product sets, if near p x then (1 : ℝ) else 0) =
      ∑ p ∈ sets.product sets, ∫ x in Set.Icc (0 : Sample k) 1,
        if near p x then (1 : ℝ) else 0 := by
    rw [integral_finsetSum _ hint]
  have hgoal_eq : (∫ x in Set.Icc (0 : Sample k) 1,
        ∑ p ∈ sets.product sets, @ite ℝ (near p x) (Classical.propDecidable _) 1 0) =
      ∫ x in Set.Icc (0 : Sample k) 1, ∑ p ∈ sets.product sets, if near p x then (1 : ℝ) else 0 := by
    refine setIntegral_congr_fun measurableSet_Icc (fun x _ => Finset.sum_congr rfl (fun p _ => ?_))
    split_ifs <;> rfl
  change 5 * ((k - j).choose j : ℝ) / 384 ≤
    ∫ x in Set.Icc (0 : Sample k) 1, ∑ p ∈ sets.product sets, @ite ℝ (near p x) (Classical.propDecidable _) 1 0
  rw [hgoal_eq, hswap]
  let c : ℝ := ∫ z in Set.Icc (-1 / 2 : Fin (2 * j) → ℝ) (1 / 2),
    if 0 < MO512617H1.Z (2 * j) z ∧ MO512617H1.Z (2 * j) z ≤ h then (1 : ℝ) else 0
  have hterm : ∀ p ∈ sets.product sets,
      (∫ x in Set.Icc (0 : Sample k) 1, if near p x then (1 : ℝ) else 0) =
      if Disjoint p.1 p.2 then c else 0 := by
    intro p hp
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    have hS : p.1.card = j := (Finset.mem_powersetCard.1 hp1).2
    have hT : p.2.card = j := (Finset.mem_powersetCard.1 hp2).2
    by_cases hd : Disjoint p.1 p.2
    · simp only [near, hd, true_and, ↓reduceIte]
      exact MO512617H1.pair_integral_eq p.1 p.2 hS hT hd h
    · simp [near, hd]
  rw [Finset.sum_congr rfl hterm]
  have hcount : (∑ p ∈ sets.product sets, if Disjoint p.1 p.2 then c else 0) =
      ((k.choose j : ℝ) * ((k - j).choose j : ℝ)) * c := by
    rw [Finset.product_eq_sprod, Finset.sum_product]
    have hinner : ∀ S ∈ sets,
        (∑ T ∈ sets, if Disjoint S T then c else 0) = ((k - j).choose j : ℝ) * c := by
      intro S hSmem
      have hScard : S.card = j := (Finset.mem_powersetCard.1 hSmem).2
      have hfilt : sets.filter (Disjoint S) = Sᶜ.powersetCard j := by
        ext T
        simp only [Finset.mem_filter, sets, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.subset_compl_iff_disjoint_left, and_comm]
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_compl, Fintype.card_fin, hScard, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hcount]
  have hwin := MO512617H1.dens_window_lower j hj hh_pos hh_le
  have hcalc : ((k.choose j : ℝ) * ((k - j).choose j : ℝ)) *
      ((5 / 12 : ℝ) * (h / Real.sqrt j)) = 5 * ((k - j).choose j : ℝ) / 384 := by
    dsimp only [h]
    have hsq : Real.sqrt j ≠ 0 := (Real.sqrt_pos.2 hjpos).ne'
    field_simp [hcho_real_pos.ne', hsq]
    ring
  rw [← hcalc]
  exact mul_le_mul_of_nonneg_left hwin (by positivity)
