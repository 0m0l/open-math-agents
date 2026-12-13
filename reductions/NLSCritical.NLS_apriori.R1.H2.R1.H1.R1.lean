import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1` of the minimal-energy almost-periodic
compactness step `NLSCritical.NLS_apriori.R1.H2.R1.H1` for the 3D energy-critical defocusing NLS.
Credit: @ssydyc2

- `H1` (Bulk pointwise tightness of minimal-energy solutions): under the subcritical induction
  hypothesis below `E > 0`, any local Schwartz solution of energy at most `E + eps` at any bulk
  time `t` with sufficiently large forward and backward `L^10` spacetime tails is localized in both
  physical and frequency space up to `eta` around some `(x, N)` with uniform radius `R >= 1`.
- `H2` (Trimming, continuous median scale, and symmetry rescaling): on any subinterval `[a, b]`
  where a local Schwartz solution of energy at least `E / 2` satisfies pointwise tightness with
  radius `R >= 1` and small error `eta <= eta0(E)`, time-translation, smooth median frequency
  normalization, and energy-critical rescaling produce a local Schwartz solution with the same
  initial energy, `L^10` integral equal to that on `[a, b]`, a continuous scale `N' >= 1` attaining
  `1`, and tightness radius `2 * R ^ 2`.
- `main`: trims a near-threshold large-`L^10` solution via the intermediate value theorem on the
  cumulative `L^10` integral and combines `H1` and `H2`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1

/-- Bulk pointwise tightness of minimal-energy solutions below threshold `E > 0`: at any time `t`
bounded away from both endpoints in `L^10` norm, the solution is localized in physical and
frequency space around some `(x, N)` with radius `R >= 1`. -/
def H1 : Prop :=
  ∀ E : ℝ, 0 < E →
    (∀ e : ℝ, e < E → ∃ M : ℝ, ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ e → NLSCritical.L10_local l s.u ≤ M) →
    ∀ η > 0, ∃ R : ℝ, 1 ≤ R ∧ ∃ ε > 0, ∃ B > 0,
      ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
        NLSCritical.energy (s.u 0) ≤ E + ε →
        ∀ t ∈ Set.Icc (-l) l,
          B ≤ ∫ τ in Set.Icc (-l) t, ∫ y, ‖s.u τ y‖ ^ 10 →
          B ≤ ∫ τ in Set.Icc t l, ∫ y, ‖s.u τ y‖ ^ 10 →
          ∃ x : EuclideanSpace ℝ (Fin 3), ∃ N : ℝ, 0 < N ∧
            (∫ y in {y : EuclideanSpace ℝ (Fin 3) | R / N ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)

/-- Trimming, continuous median frequency scale, and energy-critical rescaling on a compact
subinterval `[a, b]` with pointwise tightness. -/
def H2 : Prop :=
  ∀ E : ℝ, 0 < E → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
      ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
      E / 2 ≤ NLSCritical.energy (s.u 0) →
      ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ R : ℝ, 1 ≤ R →
      (∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3), ∃ N : ℝ, 0 < N ∧
        (∫ y in {y : EuclideanSpace ℝ (Fin 3) | R / N ≤ ‖y - x‖},
          ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
            (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
        (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
          ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
      ∃ l' > 0, ∃ s' : NLSCritical.LocalSchwartzSolution l',
        ∃ x' : ℝ → EuclideanSpace ℝ (Fin 3), ∃ N' : ℝ → ℝ,
          NLSCritical.energy (s'.u 0) = NLSCritical.energy (s.u 0) ∧
          NLSCritical.L10_local l' s'.u = ∫ t in Set.Icc a b, ∫ y, ‖s.u t y‖ ^ 10 ∧
          ContinuousOn N' (Set.Icc (-l') l') ∧
          (∀ t ∈ Set.Icc (-l') l', 1 ≤ N' t) ∧ (∃ t₀ ∈ Set.Icc (-l') l', N' t₀ = 1) ∧
          (∀ t ∈ Set.Icc (-l') l',
            ∫ y in {y : EuclideanSpace ℝ (Fin 3) | (2 * R ^ 2) / N' t ≤ ‖y - x' t‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s'.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s'.u t y‖ ^ 6) ≤ η) ∧
          (∀ t ∈ Set.Icc (-l') l',
            ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) |
                ‖ξ‖ ≤ N' t / (2 * R ^ 2) ∨ (2 * R ^ 2) * N' t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s'.u t) ξ‖ ^ 2 ≤ η)

lemma trim_interval_L10 {l B L : ℝ} (hl : 0 < l) (hB : 0 < B)
    {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t)
    (hf_int : MeasureTheory.IntegrableOn f (Set.Icc (-l) l))
    (htot : 2 * B + max L 1 < ∫ τ in Set.Icc (-l) l, f τ) :
    ∃ a b : ℝ, -l ≤ a ∧ a < b ∧ b ≤ l ∧
      L ≤ ∫ τ in Set.Icc a b, f τ ∧
      (∀ t ∈ Set.Icc a b, B ≤ ∫ τ in Set.Icc (-l) t, f τ) ∧
      (∀ t ∈ Set.Icc a b, B ≤ ∫ τ in Set.Icc t l, f τ) := by
  have hll : -l ≤ l := by linarith
  have hf_ii : IntervalIntegrable f MeasureTheory.volume (-l) l :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hll).mpr hf_int
  let F : ℝ → ℝ := fun t => ∫ τ in (-l)..t, f τ
  have hF_eq : ∀ t ∈ Set.Icc (-l) l, F t = ∫ τ in Set.Icc (-l) t, f τ := by
    intro t ht
    rw [show F t = ∫ τ in (-l)..t, f τ from rfl,
      intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hF_cont : ContinuousOn F (Set.Icc (-l) l) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hf_ii
      (Set.left_mem_uIcc (a := -l) (b := l))
    simpa only [Set.uIcc_of_le hll, F] using h
  have hF_neg : F (-l) = 0 := intervalIntegral.integral_same
  have hF_pos : F l = ∫ τ in Set.Icc (-l) l, f τ := hF_eq l ⟨hll, le_rfl⟩
  have hF_mono : ∀ {x y : ℝ}, x ∈ Set.Icc (-l) l → y ∈ Set.Icc (-l) l → x ≤ y → F x ≤ F y := by
    intro x y hx hy hxy
    rw [hF_eq x hx, hF_eq y hy]
    exact MeasureTheory.setIntegral_mono_set
      (hf_int.mono_set (Set.Icc_subset_Icc le_rfl hy.2))
      (Filter.Eventually.of_forall hf_nn)
      (Filter.Eventually.of_forall (Set.Icc_subset_Icc le_rfl hxy))
  have hB_mem : B ∈ Set.Icc (F (-l)) (F l) := by
    rw [hF_neg, hF_pos]
    exact ⟨hB.le, by linarith [le_max_right L 1]⟩
  obtain ⟨a, ha_mem, hFa⟩ := intermediate_value_Icc hll hF_cont hB_mem
  have hFB_mem : F l - B ∈ Set.Icc (F (-l)) (F l) := by
    rw [hF_neg]
    exact ⟨by rw [hF_pos]; linarith [le_max_right L 1], by linarith⟩
  obtain ⟨b, hb_mem, hFb⟩ := intermediate_value_Icc hll hF_cont hFB_mem
  have hab_lt : a < b := by
    by_contra hge
    push Not at hge
    have hle : F b ≤ F a := hF_mono hb_mem ha_mem hge
    rw [hFa, hFb, hF_pos] at hle
    linarith [le_max_right L 1]
  have hf_ab : IntervalIntegrable f MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab_lt.le).mpr
      (hf_int.mono_set (Set.Icc_subset_Icc ha_mem.1 hb_mem.2))
  have hf_na : IntervalIntegrable f MeasureTheory.volume (-l) a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha_mem.1).mpr
      (hf_int.mono_set (Set.Icc_subset_Icc le_rfl ha_mem.2))
  have hIab : ∫ τ in Set.Icc a b, f τ = F b - F a := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hf_na hf_ab
    have heq : ∫ τ in a..b, f τ = ∫ τ in Set.Icc a b, f τ := by
      rw [intervalIntegral.integral_of_le hab_lt.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
    dsimp only [F] at hadd ⊢
    linarith
  refine ⟨a, b, ha_mem.1, hab_lt, hb_mem.2, ?_, ?_, ?_⟩
  · rw [hIab, hFa, hFb, hF_pos]
    linarith [le_max_left L 1]
  · intro t ht
    have ht_mem : t ∈ Set.Icc (-l) l := ⟨le_trans ha_mem.1 ht.1, le_trans ht.2 hb_mem.2⟩
    rw [← hF_eq t ht_mem, ← hFa]
    exact hF_mono ha_mem ht_mem ht.1
  · intro t ht
    have ht_mem : t ∈ Set.Icc (-l) l := ⟨le_trans ha_mem.1 ht.1, le_trans ht.2 hb_mem.2⟩
    have hf_nt : IntervalIntegrable f MeasureTheory.volume (-l) t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht_mem.1).mpr
        (hf_int.mono_set (Set.Icc_subset_Icc le_rfl ht_mem.2))
    have hf_tl : IntervalIntegrable f MeasureTheory.volume t l :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht_mem.2).mpr
        (hf_int.mono_set (Set.Icc_subset_Icc ht_mem.1 le_rfl))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hf_nt hf_tl
    have htl_eq : ∫ τ in t..l, f τ = ∫ τ in Set.Icc t l, f τ := by
      rw [intervalIntegral.integral_of_le ht_mem.2, MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hFt_le : F t ≤ F b := hF_mono ht_mem hb_mem ht.2
    dsimp only [F] at hadd hFt_le hFb
    linarith

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1.H1 := by
  intro h1 h2 E hE hIH hfail
  obtain ⟨η₀, hη₀_pos, hrescale⟩ := h2 E hE
  have h1E := h1 E hE hIH
  have hchoice : ∀ η : ℝ, 0 < η →
      ∃ R : ℝ, 1 ≤ R ∧ ∃ ε > 0, ∃ B > 0,
        ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
          NLSCritical.energy (s.u 0) ≤ E + ε →
          ∀ t ∈ Set.Icc (-l) l,
            B ≤ ∫ τ in Set.Icc (-l) t, ∫ y, ‖s.u τ y‖ ^ 10 →
            B ≤ ∫ τ in Set.Icc t l, ∫ y, ‖s.u τ y‖ ^ 10 →
            ∃ x : EuclideanSpace ℝ (Fin 3), ∃ N : ℝ, 0 < N ∧
              (∫ y in {y : EuclideanSpace ℝ (Fin 3) | R / N ≤ ‖y - x‖},
                ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                  (1 / 6) * ‖s.u t y‖ ^ 6) ≤ min η η₀) ∧
              (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N / R ∨ R * N ≤ ‖ξ‖},
                ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ min η η₀) := by
    intro η hη
    exact h1E (min η η₀) (lt_min hη hη₀_pos)
  let Rraw : ℝ → ℝ := fun η => if hη : 0 < η then Classical.choose (hchoice η hη) else 1
  refine ⟨fun η => 2 * (Rraw η) ^ 2, ?_, ?_⟩
  · intro η hη
    have hRge : 1 ≤ Rraw η := by
      dsimp only [Rraw]
      rw [dif_pos hη]
      exact (Classical.choose_spec (hchoice η hη)).1
    positivity
  · intro η hη L
    have hspec := Classical.choose_spec (hchoice η hη)
    have hRraw_eq : Rraw η = Classical.choose (hchoice η hη) := by
      dsimp only [Rraw]; rw [dif_pos hη]
    rw [← hRraw_eq] at hspec
    obtain ⟨hRge, ε, hε_pos, B, hB_pos, hbulk⟩ := hspec
    obtain ⟨Mhalf, hMhalf⟩ := hIH (E / 2) (by linarith)
    let Mbig : ℝ := max Mhalf (2 * B + max L 1)
    obtain ⟨l, hl, s, hsE, hsL10⟩ := hfail (min ε η) (lt_min hε_pos hη) Mbig
    have hsE_half : E / 2 ≤ NLSCritical.energy (s.u 0) := by
      by_contra hlt
      push Not at hlt
      have hle := hMhalf l hl s hlt.le
      have hM_le : Mhalf ≤ Mbig := le_max_left _ _
      linarith
    have hsE_eps : NLSCritical.energy (s.u 0) ≤ E + ε :=
      le_trans hsE (by linarith [min_le_left ε η])
    have hsE_eta : NLSCritical.energy (s.u 0) ≤ E + η :=
      le_trans hsE (by linarith [min_le_right ε η])
    have htot : 2 * B + max L 1 < ∫ τ in Set.Icc (-l) l, ∫ y, ‖s.u τ y‖ ^ 10 := by
      have hle : 2 * B + max L 1 ≤ Mbig := le_max_right _ _
      exact lt_of_le_of_lt hle hsL10
    have hf_nn : ∀ τ : ℝ, 0 ≤ ∫ y, ‖s.u τ y‖ ^ 10 := fun τ =>
      MeasureTheory.integral_nonneg fun _ => by positivity
    obtain ⟨a, b, hla, hab, hbl, hLab, hleft, hright⟩ :=
      trim_interval_L10 hl hB_pos hf_nn s.L10_loc htot
    have htight_ab : ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3), ∃ N : ℝ, 0 < N ∧
        (∫ y in {y : EuclideanSpace ℝ (Fin 3) | Rraw η / N ≤ ‖y - x‖},
          ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
            (1 / 6) * ‖s.u t y‖ ^ 6) ≤ min η η₀) ∧
        (∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N / Rraw η ∨ Rraw η * N ≤ ‖ξ‖},
          ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ min η η₀) := by
      intro t ht
      exact hbulk l hl s hsE_eps t ⟨le_trans hla ht.1, le_trans ht.2 hbl⟩
        (hleft t ht) (hright t ht)
    obtain ⟨l', hl', s', x', N', hE_eq, hL10_eq, hNcont, hNge, ht₀, hphys, hfreq⟩ :=
      hrescale l hl s a b hla hab hbl hsE_half (min η η₀) (lt_min hη hη₀_pos)
        (min_le_right η η₀) (Rraw η) hRge htight_ab
    refine ⟨l', hl', s', x', N', ?_, ?_, ?_, hNcont, hNge, ht₀, ?_, ?_⟩
    · rw [hE_eq]; exact hsE_half
    · rw [hE_eq]; exact hsE_eta
    · rw [hL10_eq]; exact hLab
    · intro t ht; exact le_trans (hphys t ht) (min_le_left η η₀)
    · intro t ht; exact le_trans (hfreq t ht) (min_le_left η η₀)

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1
