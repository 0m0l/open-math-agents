import OMAStatements.S_mo_352734

open MeasureTheory Filter Topology
open scoped NNReal ENNReal ComplexConjugate

namespace OMA.P_mo_352734

open OMA.S_mo_352734

/-! ### Section 1: $N$-Dimensional 0th-order du Bois-Reymond lemma -/

private lemma ae_eq_zero_of_forall_rat_Ioc_1d {f : ℝ → ℝ} (hf : Integrable f volume)
    (h0 : ∀ p q : ℚ, ∫ x in Set.Ioc (p : ℝ) (q : ℝ), f x = 0) :
    f =ᵐ[volume] 0 := by
  have hIoc : ∀ a b : ℝ, ∫ x in Set.Ioc a b, f x = 0 := by
    intro a b
    by_cases hab : a < b
    · -- Approximate Ioo a b from inside by rational Ioc (p n) (q n)
      have hex_p : ∀ n : ℕ, ∃ p : ℚ, a < (p : ℝ) ∧ (p : ℝ) < a + (b - a) / ((n : ℝ) + 3) := fun n =>
        exists_rat_btwn (by have : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (by linarith) (by positivity); linarith)
      have hex_q : ∀ n : ℕ, ∃ q : ℚ, b - (b - a) / ((n : ℝ) + 3) < (q : ℝ) ∧ (q : ℝ) < b := fun n =>
        exists_rat_btwn (by have : 0 < (b - a) / ((n : ℝ) + 3) := div_pos (by linarith) (by positivity); linarith)
      choose p hp1 hp2 using hex_p
      choose q hq1 hq2 using hex_q
      have hlim : Tendsto (fun n : ℕ => ∫ x : ℝ, (Set.Ioc (p n : ℝ) (q n : ℝ)).indicator f x)
          atTop (𝓝 (∫ x : ℝ, (Set.Ioo a b).indicator f x)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
          (fun n => hf.aestronglyMeasurable.indicator measurableSet_Ioc) hf.norm
          (fun n => ae_of_all _ fun x => by
            by_cases hx : x ∈ Set.Ioc (p n : ℝ) (q n : ℝ)
            · simp [Set.indicator_of_mem hx]
            · simp [Set.indicator_of_notMem hx])
          (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ Set.Ioo a b
        · rw [Set.indicator_of_mem hx]
          have hgap : 0 < min (x - a) (b - x) := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
          obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / min (x - a) (b - x))
          refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
          have hδ : (b - a) / ((n : ℝ) + 3) < min (x - a) (b - x) := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
            have h1 := (div_lt_iff₀ hgap).mp hM
            have h2 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith
          have hx' : x ∈ Set.Ioc (p n : ℝ) (q n : ℝ) :=
            ⟨by linarith [hp2 n, lt_min_iff.mp hδ], by linarith [hq1 n, lt_min_iff.mp hδ]⟩
          rw [Set.indicator_of_mem hx']
        · rw [Set.indicator_of_notMem hx]
          refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
          have hnot : x ∉ Set.Ioc (p n : ℝ) (q n : ℝ) := fun hmem =>
            hx ⟨lt_trans (hp1 n) hmem.1, lt_of_le_of_lt hmem.2 (hq2 n)⟩
          rw [Set.indicator_of_notMem hnot]
      have hzero : (fun n : ℕ => ∫ x : ℝ, (Set.Ioc (p n : ℝ) (q n : ℝ)).indicator f x) = fun _ => 0 := by
        ext n; rw [integral_indicator measurableSet_Ioc]; exact h0 (p n) (q n)
      rw [hzero] at hlim
      have heq := tendsto_nhds_unique hlim tendsto_const_nhds
      rw [integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      exact heq
    · rw [Set.Ioc_eq_empty hab, setIntegral_empty]
  let g : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g volume := hf.congr hg_ae
  let gp : ℝ → ℝ := fun x => max (g x) 0
  let gm : ℝ → ℝ := fun x => max (-g x) 0
  have hgp_meas : Measurable gp := hg_meas.max measurable_const
  have hgm_meas : Measurable gm := hg_meas.neg.max measurable_const
  have hgp_int : Integrable gp volume := hg_int.pos_part
  have hgm_int : Integrable gm volume := hg_int.neg.pos_part
  let ν₁ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (gp x))
  let ν₂ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (gm x))
  have : IsFiniteMeasure ν₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgp_int.lintegral_lt_top⟩
  have : IsFiniteMeasure ν₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hgm_int.lintegral_lt_top⟩
  have hν_eq : ν₁ = ν₂ := by
    refine Measure.ext_of_Ioc ν₁ ν₂ fun a b _ => ?_
    rw [withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hgp_int.integrableOn (ae_of_all _ fun _ => le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hgm_int.integrableOn (ae_of_all _ fun _ => le_max_right _ _)]
    congr 1
    have hsub : ∀ x : ℝ, gp x - gm x = g x := fun x => by
      dsimp [gp, gm]
      rcases le_total (g x) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hg0 : ∫ x in Set.Ioc a b, g x = 0 := by
      rw [← setIntegral_congr_ae measurableSet_Ioc (hg_ae.mono fun x hx _ => hx)]
      exact hIoc a b
    have hdiff : (∫ x in Set.Ioc a b, gp x) - (∫ x in Set.Ioc a b, gm x) = 0 := by
      rw [← integral_sub hgp_int.integrableOn hgm_int.integrableOn]
      simpa [hsub] using hg0
    linarith
  have hg_nonpos : ∀ᵐ x ∂volume, g x ≤ 0 := by
    let S : Set ℝ := {x : ℝ | 0 < g x}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hg_meas
    have hν2_zero : ν₂ S = 0 := by
      rw [withDensity_apply _ hS]
      exact setLIntegral_eq_zero hS fun x hx => by
        dsimp [S, gm] at hx ⊢; rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
    have hν1_zero : ∫⁻ x in S, ENNReal.ofReal (gp x) = 0 := by
      rw [← withDensity_apply _ hS]; change ν₁ S = 0; rw [hν_eq, hν2_zero]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hgp_meas)).mp hν1_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at hae
    refine hae.mono fun x hx => ?_
    by_contra hgt; push Not at hgt
    have h1 := hx hgt; dsimp [gp] at h1
    rw [max_eq_left hgt.le, ENNReal.ofReal_eq_zero] at h1; linarith
  have hg_nonneg : ∀ᵐ x ∂volume, 0 ≤ g x := by
    let S : Set ℝ := {x : ℝ | g x < 0}
    have hS : MeasurableSet S := measurableSet_lt hg_meas measurable_const
    have hν1_zero : ν₁ S = 0 := by
      rw [withDensity_apply _ hS]
      exact setLIntegral_eq_zero hS fun x hx => by
        dsimp [S, gp] at hx ⊢; rw [max_eq_right (by linarith), ENNReal.ofReal_zero]
    have hν2_zero : ∫⁻ x in S, ENNReal.ofReal (gm x) = 0 := by
      rw [← withDensity_apply _ hS]; change ν₂ S = 0; rw [← hν_eq, hν1_zero]
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hgm_meas)).mp hν2_zero
    rw [Filter.EventuallyEq, ae_restrict_iff' hS] at hae
    refine hae.mono fun x hx => ?_
    by_contra hlt; push Not at hlt
    have h1 := hx hlt; dsimp [gm] at h1
    rw [max_eq_left (by linarith), ENNReal.ofReal_eq_zero] at h1; linarith
  exact hg_ae.trans (by filter_upwards [hg_nonpos, hg_nonneg] with x h1 h2; exact le_antisymm h1 h2)

/-- $N$-dimensional rational-box vanishing implies a.e. vanishing, by Fubini induction on `N`. -/
private lemma ae_eq_zero_of_forall_rat_box :
    ∀ {N : ℕ} {f : RN N → ℝ}, Integrable f volume →
      (∀ p q : Fin N → ℚ, ∫ x in Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ)), f x = 0) →
      f =ᵐ[volume] 0
  | 0, f, _, h0 => by
    have h1 := h0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    have huniv : Set.univ.pi (fun j : Fin 0 => Set.Ioc ((Fin.elim0 j : ℚ) : ℝ) ((Fin.elim0 j : ℚ) : ℝ)) = Set.univ := by
      ext x; simp
    rw [huniv, Measure.restrict_univ] at h1
    have hval : (∫ x : RN 0, f x) = f (fun j => Fin.elim0 j) := by
      have huniq : (fun x : RN 0 => f x) = fun _ => f (fun j => Fin.elim0 j) := by
        ext x; congr 1; ext j; exact Fin.elim0 j
      rw [huniq, integral_const]
      have hvol : (volume : Measure (RN 0)).real Set.univ = 1 := by
        simp [Measure.real, volume]
      rw [hvol, smul_eq_mul, one_mul]
    rw [hval] at h1
    exact ae_of_all _ fun x => by
      have hx : x = fun j => Fin.elim0 j := by ext j; exact Fin.elim0 j
      rw [hx]; exact h1
  | N + 1, f, hf, h0 => by
    let e : RN (N + 1) ≃ᵐ ℝ × RN N := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    let g : ℝ × RN N → ℝ := f ∘ e.symm
    have hg_int : Integrable g (volume.prod volume) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
    -- For every fixed rational box S' in ℝ^N, the slice integral vanishes for a.e. t ∈ ℝ
    have hslice_zero : ∀ p' q' : Fin N → ℚ, ∀ᵐ t ∂volume,
        ∫ y in Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ)), g (t, y) = 0 := by
      intro p' q'
      let S' : Set (RN N) := Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ))
      have hS' : MeasurableSet S' := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
      let gS : ℝ × RN N → ℝ := (Set.univ ×ˢ S').indicator g
      have hgS_int : Integrable gS (volume.prod volume) :=
        hg_int.indicator (MeasurableSet.univ.prod hS')
      have h1d_int : Integrable (fun t : ℝ => ∫ y : RN N, gS (t, y)) volume :=
        hgS_int.integral_prod_left
      have h1d_eq : ∀ t : ℝ, (∫ y : RN N, gS (t, y)) = ∫ y in S', g (t, y) := by
        intro t
        have : (fun y => gS (t, y)) = S'.indicator (fun y => g (t, y)) := by
          ext y; by_cases hy : y ∈ S' <;> simp [gS, hy]
        rw [this, integral_indicator hS']
      have h1d_zero : ∀ p₀ q₀ : ℚ, ∫ t in Set.Ioc (p₀ : ℝ) (q₀ : ℝ), (∫ y : RN N, gS (t, y)) = 0 := by
        intro p₀ q₀
        let I₀ : Set ℝ := Set.Ioc (p₀ : ℝ) (q₀ : ℝ)
        have hI₀ : MeasurableSet I₀ := measurableSet_Ioc
        let p : Fin (N + 1) → ℚ := Fin.cons p₀ p'
        let q : Fin (N + 1) → ℚ := Fin.cons q₀ q'
        let B : Set (RN (N + 1)) := Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ))
        have hpre : e.symm ⁻¹' B = I₀ ×ˢ S' := by
          ext ⟨t, y⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, B, I₀, S', p, q]
          constructor
          · intro h
            refine ⟨by simpa [e] using h 0, fun j => by simpa [e] using h j.succ⟩
          · rintro ⟨ht, hy⟩ j
            refine Fin.cases ?_ ?_ j
            · simpa [e] using ht
            · intro i; simpa [e] using hy i
        have hind : (∫ t in I₀, ∫ y : RN N, gS (t, y)) = ∫ z in I₀ ×ˢ S', g z ∂(volume.prod volume) := by
          have h1 : (∫ t in I₀, ∫ y : RN N, gS (t, y)) =
              ∫ t : ℝ, ∫ y : RN N, (I₀ ×ˢ S').indicator g (t, y) := by
            rw [← integral_indicator hI₀]
            congr 1; ext t
            by_cases ht : t ∈ I₀
            · rw [Set.indicator_of_mem ht]
              congr 1; ext y; by_cases hy : y ∈ S' <;> simp [gS, ht, hy]
            · rw [Set.indicator_of_notMem ht]
              symm
              have : (fun y => (I₀ ×ˢ S').indicator g (t, y)) = fun _ => 0 := by
                ext y; simp [ht]
              rw [this, integral_zero]
          rw [h1, ← integral_prod _ (hg_int.indicator (hI₀.prod hS')), integral_indicator (hI₀.prod hS')]
        rw [hind, ← hpre]
        have hmp_symm : MeasurePreserving e.symm (volume.prod volume) volume := hmp.symm
        have hset_eq : (∫ z in e.symm ⁻¹' B, g z ∂(volume.prod volume)) = ∫ x in B, f x := by
          dsimp [g]
          exact hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding f B
        rw [hset_eq]
        exact h0 p q
      filter_upwards [ae_eq_zero_of_forall_rat_Ioc_1d h1d_int h1d_zero] with t ht
      rw [← h1d_eq t]; exact ht
    have hall : ∀ᵐ t ∂volume, Integrable (fun y => g (t, y)) volume ∧
        ∀ p' q' : Fin N → ℚ, ∫ y in Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ)), g (t, y) = 0 := by
      have h1 : ∀ᵐ t ∂volume, Integrable (fun y => g (t, y)) volume := hg_int.prod_right_ae
      have h2 : ∀ᵐ t ∂volume, ∀ p' q' : Fin N → ℚ,
          ∫ y in Set.univ.pi (fun j => Set.Ioc (p' j : ℝ) (q' j : ℝ)), g (t, y) = 0 := by
        rw [ae_all_iff]; intro p'; rw [ae_all_iff]; intro q'; exact hslice_zero p' q'
      filter_upwards [h1, h2] with t ht1 ht2 using ⟨ht1, ht2⟩
    have hae_ae : ∀ᵐ t ∂volume, ∀ᵐ y ∂volume, g (t, y) = 0 :=
      hall.mono fun t ⟨hint, hbox⟩ => ae_eq_zero_of_forall_rat_box hint hbox
    -- Lift a.e.-a.e. vanishing to product measure using measurable representative g'
    let g' : ℝ × RN N → ℝ := hg_int.aestronglyMeasurable.mk g
    have hg'_meas : Measurable g' := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hg'_ae : g =ᵐ[volume.prod volume] g' := hg_int.aestronglyMeasurable.ae_eq_mk
    have hg'_zero : g' =ᵐ[volume.prod volume] 0 := by
      have hS : MeasurableSet {z : ℝ × RN N | g' z ≠ 0} :=
        (measurableSet_eq_fun hg'_meas measurable_const).compl
      have hae_eq_slice : ∀ᵐ t ∂volume, ∀ᵐ y ∂volume, g (t, y) = g' (t, y) :=
        Measure.ae_ae_of_ae_prod hg'_ae
      have hzero_slice : ∀ᵐ t ∂volume, volume {y : RN N | g' (t, y) ≠ 0} = 0 := by
        filter_upwards [hae_ae, hae_eq_slice] with t ht1 ht2
        rw [ae_iff] at ht1 ht2
        have hsub : {y : RN N | g' (t, y) ≠ 0} ⊆ {y | ¬ g (t, y) = 0} ∪ {y | ¬ g (t, y) = g' (t, y)} := by
          intro y hy; by_cases h : g (t, y) = g' (t, y)
          · left; intro h0; exact hy (h.symm.trans h0)
          · right; exact h
        exact measure_mono_null hsub (measure_union_null ht1 ht2)
      rw [Filter.EventuallyEq, ae_iff]
      change (volume.prod volume) {z : ℝ × RN N | g' z ≠ 0} = 0
      rw [Measure.prod_apply hS]
      have hpre_eq : ∀ t : ℝ, Prod.mk t ⁻¹' {z : ℝ × RN N | g' z ≠ 0} = {y : RN N | g' (t, y) ≠ 0} :=
        fun _ => rfl
      simp_rw [hpre_eq]
      rw [lintegral_congr_ae hzero_slice, lintegral_zero]
    have hg_zero : g =ᵐ[volume.prod volume] 0 := hg'_ae.trans hg'_zero
    have hf_zero : (g ∘ e) =ᵐ[volume] ((fun _ : ℝ × RN N => (0 : ℝ)) ∘ e) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hg_zero
    refine hf_zero.mono fun x hx => ?_
    simpa [g] using hx

private lemma contDiff_finset_prod' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma volume_box_pi {N : ℕ} (a b : Fin N → ℝ) :
    volume (Set.univ.pi fun j : Fin N => Set.Ioo (a j) (b j)) =
    ∏ j : Fin N, ENNReal.ofReal (b j - a j) := by
  change (Measure.pi fun _ : Fin N => (volume : Measure ℝ))
    (Set.univ.pi fun j : Fin N => Set.Ioo (a j) (b j)) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Ioo]

private lemma volume_box_pi_lt_top {N : ℕ} (a b : Fin N → ℝ) :
    volume (Set.univ.pi fun j : Fin N => Set.Ioo (a j) (b j)) < ⊤ := by
  rw [volume_box_pi]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

/-- Smooth compactly supported product bump on an open box `∏ j, Ioo (a j) (b j)`. -/
private lemma box_bump_testFun {N : ℕ} (a b : RN N) (hab : ∀ j : Fin N, a j < b j) (n : ℕ) :
    ∃ ψ : RN N → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Set.univ.pi (fun j => Set.Icc (a j) (b j)) ∧
      (∀ x : RN N, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (∀ x : RN N, (∀ j : Fin N, |x j - (a j + b j) / 2| ≤ ((b j - a j) / 2) * (1 - 1 / ((n : ℝ) + 2))) → ψ x = 1) ∧
      (∀ x : RN N, x ∉ Set.univ.pi (fun j => Set.Ioo (a j) (b j)) → ψ x = 0) := by
  let c : RN N := fun j => (a j + b j) / 2
  let r : RN N := fun j => (b j - a j) / 2
  have hr : ∀ j, 0 < r j := fun j => by dsimp [r]; linarith [hab j]
  let bump : ∀ j : Fin N, ContDiffBump (c j) := fun j =>
    ⟨r j * (1 - 1 / ((n : ℝ) + 2)), r j,
      mul_pos (hr j) (by
        have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith),
      by
        have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        nlinarith [hr j]⟩
  let ψ : RN N → ℝ := fun x => ∏ j : Fin N, bump j (x j)
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_finset_prod' Finset.univ (fun j (x : RN N) => bump j (x j))
      fun j _ => (bump j).contDiff.comp (contDiff_apply ℝ ℝ j)
  · have hsub : Function.support ψ ⊆ Set.univ.pi (fun j => Set.Icc (a j) (b j)) := by
      intro x hx j _
      rw [Function.mem_support] at hx
      have hne : bump j (x j) ≠ 0 := by
        intro h0; exact hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hmem : x j ∈ Metric.closedBall (c j) (r j) :=
        (bump j).tsupport_eq ▸ subset_tsupport _ hne
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
      dsimp [c, r] at hmem; exact ⟨by linarith, by linarith⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun j => isCompact_Icc) hsub
  · refine closure_minimal (fun x hx j _ => ?_) (isClosed_set_pi fun _ _ => isClosed_Icc)
    rw [Function.mem_support] at hx
    have hne : bump j (x j) ≠ 0 := fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hmem : x j ∈ Metric.closedBall (c j) (r j) := (bump j).tsupport_eq ▸ subset_tsupport _ hne
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hmem
    dsimp [c, r] at hmem; exact ⟨by linarith, by linarith⟩
  · intro x
    exact ⟨Finset.prod_nonneg fun j _ => (bump j).nonneg,
      Finset.prod_le_one (fun j _ => (bump j).nonneg) (fun j _ => (bump j).le_one)⟩
  · intro x hx
    refine Finset.prod_eq_one fun j _ => (bump j).one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact hx j
  · intro x hx
    simp only [Set.mem_univ_pi, Set.mem_Ioo, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ j) ((bump j).zero_of_le_dist ?_)
    rw [Real.dist_eq]
    by_contra hlt; push Not at hlt
    have habs := abs_lt.mp hlt
    dsimp [bump, c, r] at habs
    exact hj ⟨by linarith, by linarith⟩

/-- Complex $N$-dimensional 0th-order du Bois-Reymond lemma on an open box `∏ j, Ioo (A j) (B j)`. -/
private lemma ae_eq_zero_of_forall_testFun_box {N : ℕ} (A B : RN N) {f : RN N → ℂ}
    (hf : IntegrableOn f (Set.univ.pi fun j => Set.Ioo (A j) (B j)) volume)
    (h0 : ∀ φ : RN N → ℂ, IsTestFun N φ →
      tsupport φ ⊆ Set.univ.pi (fun j => Set.Ioo (A j) (B j)) →
      ∫ x in Set.univ.pi (fun j => Set.Ioo (A j) (B j)), f x * φ x = 0) :
    ∀ᵐ x ∂(volume.restrict (Set.univ.pi fun j => Set.Ioo (A j) (B j))), f x = 0 := by
  let U : Set (RN N) := Set.univ.pi fun j => Set.Ioo (A j) (B j)
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  -- Step 1: ∫_box f = 0 for every sub-box strictly inside U
  have hsub_zero : ∀ a b : RN N, (∀ j, A j < a j ∧ a j < b j ∧ b j < B j) →
      ∫ x in Set.univ.pi (fun j => Set.Ioo (a j) (b j)), f x = 0 := by
    intro a b hab
    let K : Set (RN N) := Set.univ.pi fun j => Set.Ioo (a j) (b j)
    have hK_meas : MeasurableSet K := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hK_sub : K ⊆ U := fun x hx j _ =>
      ⟨lt_trans (hab j).1 (hx j trivial).1, lt_trans (hx j trivial).2 (hab j).2.2⟩
    choose ψ hψ_cd hψ_cs hψ_supp hψ_bd hψ_one hψ_zero using
      fun n => box_bump_testFun a b (fun j => (hab j).2.1) n
    have hlim : Tendsto (fun n : ℕ => ∫ x in U, f x * ((ψ n x : ℝ) : ℂ))
        atTop (𝓝 (∫ x in U, K.indicator f x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
        (fun n => hf.aestronglyMeasurable.mul (Complex.ofRealCLM.continuous.comp (hψ_cd n).continuous).aestronglyMeasurable)
        hf.norm
        (fun n => ae_of_all _ fun x => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_bd n x).1]
          exact mul_le_of_le_one_right (norm_nonneg _) (hψ_bd n x).2)
        (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        have hgap : ∀ j : Fin N, 0 < (b j - a j) / 2 - |x j - (a j + b j) / 2| := fun j => by
          have hmem := hx j trivial
          have : |x j - (a j + b j) / 2| < (b j - a j) / 2 := by
            rw [abs_lt]; constructor <;> linarith [hmem.1, hmem.2]
          linarith
        have hM_ex : ∃ M : ℕ, ∀ j : Fin N,
            ((b j - a j) / 2) / ((b j - a j) / 2 - |x j - (a j + b j) / 2|) < (M : ℝ) := by
          obtain ⟨M, hM⟩ := exists_nat_gt (∑ j : Fin N,
            ((b j - a j) / 2) / ((b j - a j) / 2 - |x j - (a j + b j) / 2|))
          refine ⟨M, fun j => lt_of_le_of_lt ?_ hM⟩
          exact Finset.single_le_sum (f := fun i : Fin N =>
            ((b i - a i) / 2) / ((b i - a i) / 2 - |x i - (a i + b i) / 2|))
            (fun i _ => div_nonneg (by linarith [(hab i).2.1]) (hgap i).le) (Finset.mem_univ j)
        obtain ⟨M, hM⟩ := hM_ex
        refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
        have h1 : ψ n x = 1 := hψ_one n x fun j => by
          have hMj := hM j
          have hnj : ((b j - a j) / 2) / ((b j - a j) / 2 - |x j - (a j + b j) / 2|) < (n : ℝ) + 2 := by
            have : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hlt : ((b j - a j) / 2) / ((n : ℝ) + 2) < (b j - a j) / 2 - |x j - (a j + b j) / 2| := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
            have h2 := (div_lt_iff₀ (hgap j)).mp hnj
            linarith
          have h3 : ((b j - a j) / 2) * (1 - 1 / ((n : ℝ) + 2)) =
              (b j - a j) / 2 - ((b j - a j) / 2) / ((n : ℝ) + 2) := by ring
          linarith
        rw [h1, Complex.ofReal_one, mul_one]
      · rw [Set.indicator_of_notMem hx]
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        rw [hψ_zero n x hx, Complex.ofReal_zero, mul_zero]
    have hzero : (fun n : ℕ => ∫ x in U, f x * ((ψ n x : ℝ) : ℂ)) = fun _ => 0 := by
      ext n
      refine h0 (fun x => ((ψ n x : ℝ) : ℂ))
        ⟨Complex.ofRealCLM.contDiff.comp (hψ_cd n), (hψ_cs n).comp_left Complex.ofReal_zero⟩ ?_
      have hts : tsupport (fun x => ((ψ n x : ℝ) : ℂ)) ⊆ tsupport (ψ n) :=
        closure_mono (Function.support_comp_subset Complex.ofReal_zero (ψ n))
      exact hts.trans ((hψ_supp n).trans fun x hx j _ =>
        ⟨lt_of_lt_of_le (hab j).1 (hx j trivial).1, lt_of_le_of_lt (hx j trivial).2 (hab j).2.2⟩)
    rw [hzero] at hlim
    have heq := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [setIntegral_indicator hK_meas, Set.inter_eq_right.mpr hK_sub] at heq
    exact heq
  -- Step 2: Extend to f0 = U.indicator f on all rational boxes ∏ j, Ioc (p j) (q j)
  let f0 : RN N → ℂ := U.indicator f
  have hf0_int : Integrable f0 volume := (integrable_indicator_iff hU_meas).mpr hf
  have hrat_box : ∀ p q : Fin N → ℚ,
      ∫ x in Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ)), f0 x = 0 := by
    intro p q
    let BoxIoc : Set (RN N) := Set.univ.pi fun j => Set.Ioc (p j : ℝ) (q j : ℝ)
    let BoxIoo : Set (RN N) := Set.univ.pi fun j => Set.Ioo (p j : ℝ) (q j : ℝ)
    have hIoc_ae : BoxIoc =ᵐ[volume] BoxIoo := by
      have hcoord : ∀ j : Fin N, Set.Ioc (p j : ℝ) (q j : ℝ) =ᵐ[volume] Set.Ioo (p j : ℝ) (q j : ℝ) :=
        fun j => Ioo_ae_eq_Ioc.symm
      exact Measure.ae_eq_set_pi fun j _ => hcoord j
    rw [setIntegral_congr_set hIoc_ae]
    by_cases hne : ∀ j : Fin N, max (p j : ℝ) (A j) < min (q j : ℝ) (B j)
    · let a' : RN N := fun j => max (p j : ℝ) (A j)
      let b' : RN N := fun j => min (q j : ℝ) (B j)
      let W : Set (RN N) := Set.univ.pi fun j => Set.Ioo (a' j) (b' j)
      have hW_sub : W ⊆ U := fun x hx j _ =>
        ⟨lt_of_le_of_lt (le_max_right _ _) (hx j trivial).1,
          lt_of_lt_of_le (hx j trivial).2 (min_le_right _ _)⟩
      have hinter : BoxIoo ∩ U = W := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ioo, BoxIoo, U, W, a', b',
          max_lt_iff, lt_min_iff]
        constructor
        · rintro ⟨h1, h2⟩ j; exact ⟨⟨(h1 j).1, (h2 j).1⟩, ⟨(h1 j).2, (h2 j).2⟩⟩
        · intro h; exact ⟨fun j => ⟨(h j).1.1, (h j).2.1⟩, fun j => ⟨(h j).1.2, (h j).2.2⟩⟩
      dsimp [f0]
      rw [setIntegral_indicator hU_meas, hinter]
      let δ : ℕ → RN N := fun n j => (b' j - a' j) / ((n : ℝ) + 3)
      let Wn : ℕ → Set (RN N) := fun n => Set.univ.pi fun j => Set.Ioo (a' j + δ n j) (b' j - δ n j)
      have hWn_sub : ∀ n, Wn n ⊆ W := fun n x hx j _ => by
        have hδ : 0 < δ n j := div_pos (by linarith [hne j]) (by positivity)
        exact ⟨by linarith [(hx j trivial).1], by linarith [(hx j trivial).2]⟩
      have hfW : IntegrableOn f W volume := hf.mono_set hW_sub
      have hlim : Tendsto (fun n : ℕ => ∫ x in W, (Wn n).indicator f x) atTop (𝓝 (∫ x in W, f x)) := by
        refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
          (fun n => hfW.aestronglyMeasurable.indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo))
          hfW.norm
          (fun n => ae_of_all _ fun x => by
            by_cases hx : x ∈ Wn n
            · simp [Set.indicator_of_mem hx]
            · simp [Set.indicator_of_notMem hx])
          ((ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).mpr
            (ae_of_all _ fun x hx => ?_))
        have hgap : ∀ j : Fin N, 0 < min (x j - a' j) (b' j - x j) := fun j =>
          lt_min (sub_pos.mpr (hx j trivial).1) (sub_pos.mpr (hx j trivial).2)
        have hM_ex : ∃ M : ℕ, ∀ j : Fin N,
            (b' j - a' j) / min (x j - a' j) (b' j - x j) < (M : ℝ) := by
          obtain ⟨M, hM⟩ := exists_nat_gt (∑ j : Fin N, (b' j - a' j) / min (x j - a' j) (b' j - x j))
          refine ⟨M, fun j => lt_of_le_of_lt ?_ hM⟩
          exact Finset.single_le_sum (f := fun i : Fin N => (b' i - a' i) / min (x i - a' i) (b' i - x i))
            (fun i _ => div_nonneg (by linarith [hne i]) (hgap i).le) (Finset.mem_univ j)
        obtain ⟨M, hM⟩ := hM_ex
        refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
        have hx' : x ∈ Wn n := by
          intro j _
          have hδ : δ n j < min (x j - a' j) (b' j - x j) := by
            dsimp [δ]
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
            have h1 := (div_lt_iff₀ (hgap j)).mp (hM j)
            have h2 : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith [hgap j]
          exact ⟨by linarith [lt_min_iff.mp hδ], by linarith [lt_min_iff.mp hδ]⟩
        rw [Set.indicator_of_mem hx']
      have hzero : (fun n : ℕ => ∫ x in W, (Wn n).indicator f x) = fun _ => 0 := by
        ext n
        rw [setIntegral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
          Set.inter_eq_right.mpr (hWn_sub n)]
        refine hsub_zero (fun j => a' j + δ n j) (fun j => b' j - δ n j) fun j => ?_
        have hab' : a' j < b' j := hne j
        have hδ : 0 < δ n j := div_pos (by linarith) (by positivity)
        have h2δ : 2 * δ n j < b' j - a' j := by
          dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
          nlinarith
        have haA : A j ≤ a' j := le_max_right _ _
        have hbB : b' j ≤ B j := min_le_right _ _
        exact ⟨by linarith, by linarith, by linarith⟩
      rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · push Not at hne
      obtain ⟨j₀, hj₀⟩ := hne
      have hemp : BoxIoo ∩ U = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Ioo, Set.mem_empty_iff_false,
          iff_false, BoxIoo, U]
        intro ⟨h1, h2⟩
        have hmax : max (p j₀ : ℝ) (A j₀) < x j₀ := max_lt (h1 j₀).1 (h2 j₀).1
        have hmin : x j₀ < min (q j₀ : ℝ) (B j₀) := lt_min (h1 j₀).2 (h2 j₀).2
        linarith
      dsimp [f0]
      rw [setIntegral_indicator hU_meas, hemp, setIntegral_empty]
  -- Step 3: Split into real and imaginary parts and apply ae_eq_zero_of_forall_rat_box
  have hre : (fun x => (f0 x).re) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_rat_box (Complex.reCLM.integrable_comp hf0_int) fun p q => ?_
    have h1 := congrArg Complex.re (hrat_box p q)
    rw [Complex.zero_re] at h1
    have h2 : (∫ x in Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ)), f0 x).re =
        ∫ x in Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ)), (f0 x).re :=
      (Complex.reCLM.integral_comp_comm hf0_int.integrableOn).symm
    linarith
  have him : (fun x => (f0 x).im) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_forall_rat_box (Complex.imCLM.integrable_comp hf0_int) fun p q => ?_
    have h1 := congrArg Complex.im (hrat_box p q)
    rw [Complex.zero_im] at h1
    have h2 : (∫ x in Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ)), f0 x).im =
        ∫ x in Set.univ.pi (fun j => Set.Ioc (p j : ℝ) (q j : ℝ)), (f0 x).im :=
      (Complex.imCLM.integral_comp_comm hf0_int.integrableOn).symm
    linarith
  rw [ae_restrict_iff' hU_meas]
  filter_upwards [hre, him] with x h1 h2 hx
  have hf0x : f0 x = 0 := Complex.ext h1 h2
  simpa [f0, Set.indicator_of_mem hx] using hf0x

/-- Global $L^2(\mathbb{R}^N)$ 0th-order du Bois-Reymond lemma via exhaustion by boxes `(-n-1, n+1)^N`. -/
private lemma ae_eq_zero_of_forall_testFun {N : ℕ} {f : L2_RN N}
    (h0 : ∀ φ : RN N → ℂ, IsTestFun N φ → ∫ x : RN N, (f : RN N → ℂ) x * φ x = 0) :
    f = 0 := by
  let U : ℕ → Set (RN N) := fun n => Set.univ.pi fun _ : Fin N => Set.Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hU_meas : ∀ n, MeasurableSet (U n) := fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hU_fin : ∀ n, IsFiniteMeasure (volume.restrict (U n)) := fun n => ⟨by
    rw [Measure.restrict_apply_univ]
    exact volume_box_pi_lt_top _ _⟩
  have hU_zero : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (U n)), (f : RN N → ℂ) x = 0 := by
    intro n
    have : IsFiniteMeasure (volume.restrict (U n)) := hU_fin n
    have hf_int : IntegrableOn (f : RN N → ℂ) (U n) volume :=
      ((Lp.memLp f).restrict (U n)).integrable one_le_two
    refine ae_eq_zero_of_forall_testFun_box _ _ hf_int fun φ hφ hsupp => ?_
    have h1 := h0 φ hφ
    have hrew : (fun x => (f : RN N → ℂ) x * φ x) = (U n).indicator (fun x => (f : RN N → ℂ) x * φ x) := by
      ext x
      by_cases hx : x ∈ U n
      · simp [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx]
        have hφ0 : φ x = 0 := by by_contra hne; exact hx (hsupp (subset_tsupport φ hne))
        simp [hφ0]
    rw [← integral_indicator (hU_meas n), ← hrew]
    exact h1
  have hall : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∈ U n → (f : RN N → ℂ) x = 0 := by
    rw [ae_all_iff]; intro n
    exact (ae_restrict_iff' (hU_meas n)).mp (hU_zero n)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 volume).symm
  filter_upwards [hall] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hmem : x ∈ U n := fun j _ => by
    have hj : |x j| ≤ ‖x‖ := norm_le_pi_norm x j
    rw [abs_le] at hj
    exact ⟨by linarith, by linarith⟩
  rw [Pi.zero_apply]
  exact hx n hmem

/-! ### Section 2: `FormDomain`, Completeness, and Riesz Resolvent `R = (H + I)⁻¹` -/

private lemma inner_self_re_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (@inner ℂ E _ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
  change (Complex.ofReal ‖x‖).re * (Complex.ofReal ‖x‖).re -
    (Complex.ofReal ‖x‖).im * (Complex.ofReal ‖x‖).im = ‖x‖ ^ 2
  simp [sq]

private lemma l2_integrable_inner {α : Type*} [MeasurableSpace α] {μ : Measure α} (u v : Lp ℂ 2 μ) :
    Integrable (fun x => @inner ℂ ℂ _ ((u : α → ℂ) x) ((v : α → ℂ) x)) μ := by
  have hm : AEStronglyMeasurable (fun x => @inner ℂ ℂ _ ((u : α → ℂ) x) ((v : α → ℂ) x)) μ := by
    have heq : (fun x => @inner ℂ ℂ _ ((u : α → ℂ) x) ((v : α → ℂ) x)) =
        fun x => (v : α → ℂ) x * Complex.conjCLE ((u : α → ℂ) x) := by
      ext x; simp [RCLike.inner_apply]
    rw [heq]
    exact (Lp.aestronglyMeasurable v).mul
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
  refine ((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).mono' hm (ae_of_all _ fun x => ?_)
  rw [Pi.mul_apply, RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]

private lemma memLp_two_integrable_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (hf.norm.integrable_mul hf.norm).congr (ae_of_all _ fun x => by dsimp only; rw [Pi.mul_apply, sq])

private noncomputable def ofTestFun {N : ℕ} (φ : RN N → ℂ) (hφ : IsTestFun N φ) : L2_RN N :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2 (p := 2) (μ := volume)).toLp φ

private lemma ofTestFun_coeFn {N : ℕ} (φ : RN N → ℂ) (hφ : IsTestFun N φ) :
    (ofTestFun φ hφ : RN N → ℂ) =ᵐ[volume] φ :=
  MemLp.coeFn_toLp _

private lemma l2_inner_eq {N : ℕ} (u v : L2_RN N) :
    @inner ℂ (L2_RN N) _ u v = ∫ x : RN N, star ((u : RN N → ℂ) x) * (v : RN N → ℂ) x := by
  rw [L2.inner_def]
  congr 1; ext x
  simp [RCLike.inner_apply, mul_comm]

private lemma l2_inner_ofTestFun {N : ℕ} (u : L2_RN N) (φ : RN N → ℂ) (hφ : IsTestFun N φ) :
    @inner ℂ (L2_RN N) _ u (ofTestFun φ hφ) = ∫ x : RN N, star ((u : RN N → ℂ) x) * φ x := by
  rw [l2_inner_eq]
  exact integral_congr_ae ((ofTestFun_coeFn φ hφ).mono fun x hx => by dsimp only; rw [hx])

private lemma hasMagWeakDeriv_unique {N : ℕ} {A : RN N → RN N} {j : Fin N} {u v₁ v₂ : L2_RN N}
    (h₁ : HasMagWeakDeriv A j u v₁) (h₂ : HasMagWeakDeriv A j u v₂) : v₁ = v₂ := by
  suffices h : v₁ - v₂ = 0 from sub_eq_zero.mp h
  refine ae_eq_zero_of_forall_testFun fun φ hφ => ?_
  have hi1 : Integrable (fun x => (v₁ : RN N → ℂ) x * φ x) volume :=
    ((Lp.memLp v₁).integrable_mul (Lp.memLp (ofTestFun φ hφ))).congr
      ((ofTestFun_coeFn φ hφ).mono fun x hx => by dsimp only; rw [Pi.mul_apply, hx])
  have hi2 : Integrable (fun x => (v₂ : RN N → ℂ) x * φ x) volume :=
    ((Lp.memLp v₂).integrable_mul (Lp.memLp (ofTestFun φ hφ))).congr
      ((ofTestFun_coeFn φ hφ).mono fun x hx => by dsimp only; rw [Pi.mul_apply, hx])
  have hae : (fun x => ((v₁ - v₂ : L2_RN N) : RN N → ℂ) x * φ x) =ᵐ[volume]
      fun x => (v₁ : RN N → ℂ) x * φ x - (v₂ : RN N → ℂ) x * φ x :=
    (Lp.coeFn_sub v₁ v₂).mono fun x hx => by dsimp only; rw [hx, Pi.sub_apply, sub_mul]
  rw [integral_congr_ae hae, integral_sub hi1 hi2, h₁ φ hφ, h₂ φ hφ, sub_self]

private lemma magWeakDeriv_eq {N : ℕ} {A : RN N → RN N} {j : Fin N} {u v : L2_RN N}
    (h : HasMagWeakDeriv A j u v) : magWeakDeriv A j u = v := by
  have hex : ∃ w, HasMagWeakDeriv A j u w := ⟨v, h⟩
  simp only [magWeakDeriv, dif_pos hex]
  exact hasMagWeakDeriv_unique hex.choose_spec h

private lemma hasMagWeakDeriv_magWeakDeriv {N : ℕ} {A : RN N → RN N} {j : Fin N} {u : L2_RN N}
    (h : ∃ v, HasMagWeakDeriv A j u v) : HasMagWeakDeriv A j u (magWeakDeriv A j u) := by
  simp only [magWeakDeriv, dif_pos h]
  exact h.choose_spec

private lemma hasMagWeakDeriv_zero {N : ℕ} (A : RN N → RN N) (j : Fin N) :
    HasMagWeakDeriv A j 0 0 := by
  intro φ _
  have h1 : (fun x => ((0 : L2_RN N) : RN N → ℂ) x * φ x) =ᵐ[volume] fun _ => 0 :=
    (Lp.coeFn_zero ℂ 2 volume).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, zero_mul]
  have h2 : (fun x => ((0 : L2_RN N) : RN N → ℂ) x *
      (-fderiv ℝ φ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φ x)) =ᵐ[volume] fun _ => 0 :=
    (Lp.coeFn_zero ℂ 2 volume).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, zero_mul]
  rw [integral_congr_ae h1, integral_congr_ae h2, integral_zero]

private lemma isTestFun_fderiv_single {N : ℕ} {φ : RN N → ℂ} (hφ : IsTestFun N φ) (j : Fin N) :
    IsTestFun N (fun x => fderiv ℝ φ x (Pi.single j 1)) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ φ x (Pi.single j 1)) := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := by
      rw [contDiff_infty]
      intro n
      exact (contDiff_infty.mp hφ.1 (n + 1)).fderiv_right le_rfl
    exact hf.clm_apply contDiff_const
  have hsupp : Function.support (fun x => fderiv ℝ φ x (Pi.single j 1)) ⊆ tsupport φ := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hzero : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ φ x = 0 := by
      rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
    exact hx (by simp [hfd])
  exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hφ.2 hsupp⟩

private lemma isTestFun_magRHS {N : ℕ} {A : RN N → RN N} (hA : ContDiff ℝ (⊤ : ℕ∞) A) (j : Fin N)
    {φ : RN N → ℂ} (hφ : IsTestFun N φ) :
    IsTestFun N (fun x => -fderiv ℝ φ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φ x) := by
  have h1 := isTestFun_fderiv_single hφ j
  have hAj : ContDiff ℝ (⊤ : ℕ∞) (fun x => (A x j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ j).comp hA)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x => -fderiv ℝ φ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φ x) :=
    h1.1.neg.sub ((contDiff_const.mul hAj).mul hφ.1)
  have hcs : HasCompactSupport (fun x => -fderiv ℝ φ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φ x) :=
    h1.2.neg.sub hφ.2.mul_left
  exact ⟨hcd, hcs⟩

private lemma hasMagWeakDeriv_add {N : ℕ} {A : RN N → RN N} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    {j : Fin N} {u₁ u₂ v₁ v₂ : L2_RN N}
    (h₁ : HasMagWeakDeriv A j u₁ v₁) (h₂ : HasMagWeakDeriv A j u₂ v₂) :
    HasMagWeakDeriv A j (u₁ + u₂) (v₁ + v₂) := by
  intro φ hφ
  let ψ : RN N → ℂ := fun x => -fderiv ℝ φ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φ x
  have hψ : IsTestFun N ψ := isTestFun_magRHS hA j hφ
  have hLv : ∀ w : L2_RN N, Integrable (fun x => (w : RN N → ℂ) x * φ x) volume := fun w =>
    ((Lp.memLp w).integrable_mul (Lp.memLp (ofTestFun φ hφ))).congr
      ((ofTestFun_coeFn φ hφ).mono fun x hx => by dsimp only; rw [Pi.mul_apply, hx])
  have hLu : ∀ w : L2_RN N, Integrable (fun x => (w : RN N → ℂ) x * ψ x) volume := fun w =>
    ((Lp.memLp w).integrable_mul (Lp.memLp (ofTestFun ψ hψ))).congr
      ((ofTestFun_coeFn ψ hψ).mono fun x hx => by dsimp only; rw [Pi.mul_apply, hx])
  have hae_v : (fun x => ((v₁ + v₂ : L2_RN N) : RN N → ℂ) x * φ x) =ᵐ[volume]
      fun x => (v₁ : RN N → ℂ) x * φ x + (v₂ : RN N → ℂ) x * φ x :=
    (Lp.coeFn_add v₁ v₂).mono fun x hx => by dsimp only; rw [hx, Pi.add_apply, add_mul]
  have hae_u : (fun x => ((u₁ + u₂ : L2_RN N) : RN N → ℂ) x * ψ x) =ᵐ[volume]
      fun x => (u₁ : RN N → ℂ) x * ψ x + (u₂ : RN N → ℂ) x * ψ x :=
    (Lp.coeFn_add u₁ u₂).mono fun x hx => by dsimp only; rw [hx, Pi.add_apply, add_mul]
  change (∫ x, ((v₁ + v₂ : L2_RN N) : RN N → ℂ) x * φ x) = ∫ x, ((u₁ + u₂ : L2_RN N) : RN N → ℂ) x * ψ x
  rw [integral_congr_ae hae_v, integral_congr_ae hae_u, integral_add (hLv v₁) (hLv v₂),
    integral_add (hLu u₁) (hLu u₂), h₁ φ hφ, h₂ φ hφ]

private lemma hasMagWeakDeriv_smul {N : ℕ} {A : RN N → RN N} {j : Fin N} (c : ℂ) {u v : L2_RN N}
    (h : HasMagWeakDeriv A j u v) : HasMagWeakDeriv A j (c • u) (c • v) := by
  intro φ hφ
  have hae_v : (fun x => ((c • v : L2_RN N) : RN N → ℂ) x * φ x) =ᵐ[volume]
      fun x => c * ((v : RN N → ℂ) x * φ x) :=
    (Lp.coeFn_smul c v).mono fun x hx => by dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hae_u : (fun x => ((c • u : L2_RN N) : RN N → ℂ) x *
      (-fderiv ℝ φ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φ x)) =ᵐ[volume]
      fun x => c * ((u : RN N → ℂ) x * (-fderiv ℝ φ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φ x)) :=
    (Lp.coeFn_smul c u).mono fun x hx => by dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [integral_congr_ae hae_v, integral_congr_ae hae_u, integral_const_mul, integral_const_mul, h φ hφ]

private lemma hasMagWeakDeriv_of_tendsto {N : ℕ} {A : RN N → RN N} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    {j : Fin N} {u_seq v_seq : ℕ → L2_RN N} {u v : L2_RN N}
    (hwd : ∀ n, HasMagWeakDeriv A j (u_seq n) (v_seq n))
    (hu : Tendsto u_seq atTop (𝓝 u)) (hv : Tendsto v_seq atTop (𝓝 v)) :
    HasMagWeakDeriv A j u v := by
  intro φ hφ
  let ψ : RN N → ℂ := fun x => -fderiv ℝ φ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φ x
  have hψ : IsTestFun N ψ := isTestFun_magRHS hA j hφ
  let φc : RN N → ℂ := fun x => star (φ x)
  let ψc : RN N → ℂ := fun x => star (ψ x)
  have hφc : IsTestFun N φc := ⟨Complex.conjCLE.contDiff.comp hφ.1, hφ.2.comp_left (star_zero ℂ)⟩
  have hψc : IsTestFun N ψc := ⟨Complex.conjCLE.contDiff.comp hψ.1, hψ.2.comp_left (star_zero ℂ)⟩
  have hrew : ∀ (w : L2_RN N) (g : RN N → ℂ) (hg : IsTestFun N g),
      (∫ x, (w : RN N → ℂ) x * g x) =
      @inner ℂ (L2_RN N) _ (ofTestFun (fun x => star (g x)) ⟨Complex.conjCLE.contDiff.comp hg.1, hg.2.comp_left (star_zero ℂ)⟩) w := by
    intro w g hg
    rw [l2_inner_eq]
    let gc : RN N → ℂ := fun x => star (g x)
    have hgc : IsTestFun N gc := ⟨Complex.conjCLE.contDiff.comp hg.1, hg.2.comp_left (star_zero ℂ)⟩
    refine integral_congr_ae ((ofTestFun_coeFn gc hgc).mono fun x hx => ?_)
    dsimp only; rw [hx]; simp [gc, mul_comm]
  rw [hrew v φ hφ, hrew u ψ hψ]
  have hL : Tendsto (fun n => @inner ℂ (L2_RN N) _ (ofTestFun φc hφc) (v_seq n))
      atTop (𝓝 (@inner ℂ (L2_RN N) _ (ofTestFun φc hφc) v)) :=
    tendsto_const_nhds.inner hv
  have hR : Tendsto (fun n => @inner ℂ (L2_RN N) _ (ofTestFun ψc hψc) (u_seq n))
      atTop (𝓝 (@inner ℂ (L2_RN N) _ (ofTestFun ψc hψc) u)) :=
    tendsto_const_nhds.inner hu
  have heq : (fun n => @inner ℂ (L2_RN N) _ (ofTestFun φc hφc) (v_seq n)) =
      fun n => @inner ℂ (L2_RN N) _ (ofTestFun ψc hψc) (u_seq n) := by
    ext n; rw [← hrew (v_seq n) φ hφ, ← hrew (u_seq n) ψ hψ]; exact hwd n φ hφ
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- Every convergent sequence in $L^2(\mathbb{R}^N)$ has an a.e.-convergent subsequence. -/
private lemma exists_subseq_ae_tendsto {N : ℕ} {u_seq : ℕ → L2_RN N} {u : L2_RN N}
    (hu : Tendsto u_seq atTop (𝓝 u)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => (u_seq (k n) : RN N → ℂ) x) atTop (𝓝 ((u : RN N → ℂ) x)) := by
  have hex : ∀ n : ℕ, ∃ M : ℕ, ∀ m ≥ M, ‖u_seq m - u‖ < (2⁻¹ : ℝ) ^ n := fun n => by
    have h := (Metric.tendsto_atTop.mp hu) ((2⁻¹ : ℝ) ^ n) (by positivity)
    obtain ⟨M, hM⟩ := h
    exact ⟨M, fun m hm => by simpa [dist_eq_norm] using hM m hm⟩
  choose M hM using hex
  let k : ℕ → ℕ := Nat.rec (M 0) (fun n prev => max (prev + 1) (M (n + 1)))
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun n => by
    change k n < max (k n + 1) (M (n + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hk_bound : ∀ n : ℕ, ‖u_seq (k n) - u‖ < (2⁻¹ : ℝ) ^ n := fun n => by
    cases n with
    | zero => exact hM 0 (M 0) le_rfl
    | succ m => exact hM (m + 1) _ (le_max_right _ _)
  refine ⟨k, hk_strict, ?_⟩
  let g : ℕ → RN N → ENNReal := fun n x => ‖(u_seq (k n) : RN N → ℂ) x - (u : RN N → ℂ) x‖ₑ ^ (2 : ℝ)
  have hg_meas : ∀ n, AEMeasurable (g n) volume := fun n =>
    (((Lp.aestronglyMeasurable (u_seq (k n))).sub (Lp.aestronglyMeasurable u)).enorm).pow_const 2
  have hg_int : ∀ n, ∫⁻ x, g n x = ENNReal.ofReal (‖u_seq (k n) - u‖ ^ 2) := fun n => by
    have hae : g n =ᵐ[volume] fun x => ‖((u_seq (k n) - u : L2_RN N) : RN N → ℂ) x‖ₑ ^ (2 : ℝ) :=
      (Lp.coeFn_sub (u_seq (k n)) u).mono fun x hx => by
        dsimp only [g]; rw [hx, Pi.sub_apply]
    rw [lintegral_congr_ae hae]
    have hnorm : ‖u_seq (k n) - u‖ = (eLpNorm (u_seq (k n) - u) 2 volume).toReal :=
      Lp.norm_def (u_seq (k n) - u)
    rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hlt : (∫⁻ x, ‖((u_seq (k n) - u : L2_RN N) : RN N → ℂ) x‖ₑ ^ (2 : ℝ)) < ⊤ := by
      have hmem := (Lp.memLp (u_seq (k n) - u)).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hmem
      simp only [ENNReal.toReal_ofNat, one_div] at hmem
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hmem
      exact lt_irrefl ⊤ hmem
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
      show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, ENNReal.ofReal_toReal hlt.ne]
  have hsum_lt : (∫⁻ x, ∑' n, g n x) < ⊤ := by
    rw [lintegral_tsum hg_meas]
    simp_rw [hg_int]
    have hle : (∑' n : ℕ, ENNReal.ofReal (‖u_seq (k n) - u‖ ^ 2)) ≤
        ∑' n : ℕ, ENNReal.ofReal ((4⁻¹ : ℝ) ^ n) := by
      refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
      have h1 := (hk_bound n).le
      have h2 : ‖u_seq (k n) - u‖ ^ 2 ≤ ((2⁻¹ : ℝ) ^ n) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u_seq (k n) - u)]) h1
      have h3 : ((2⁻¹ : ℝ) ^ n) ^ 2 = (4⁻¹ : ℝ) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith
    refine lt_of_le_of_lt hle ?_
    have hgeom : Summable (fun n : ℕ => (4⁻¹ : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ x ∂volume, (∑' n, g n x) < ⊤ := ae_lt_top' (AEMeasurable.tsum hg_meas) hsum_lt.ne
  filter_upwards [hae_fin] with x hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum_real : Summable (fun n : ℕ => ‖(u_seq (k n) : RN N → ℂ) x - (u : RN N → ℂ) x‖ ^ 2) := by
    have h1 : ∀ n, ENNReal.ofReal (‖(u_seq (k n) : RN N → ℂ) x - (u : RN N → ℂ) x‖ ^ 2) = g n x := fun n => by
      dsimp [g]
      rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
    have h2 : (∑' n, ENNReal.ofReal (‖(u_seq (k n) : RN N → ℂ) x - (u : RN N → ℂ) x‖ ^ 2)) ≠ ⊤ := by
      simp_rw [h1]; exact hx.ne
    refine summable_of_sum_le (c := (∑' n, ENNReal.ofReal (‖(u_seq (k n) : RN N → ℂ) x - (u : RN N → ℂ) x‖ ^ 2)).toReal)
      (fun _ => sq_nonneg _) fun s => ?_
    have hle_e : ENNReal.ofReal (∑ n ∈ s, ‖(u_seq (k n) : RN N → ℂ) x - (u : RN N → ℂ) x‖ ^ 2) ≤
        ∑' n, ENNReal.ofReal (‖(u_seq (k n) : RN N → ℂ) x - (u : RN N → ℂ) x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      exact ENNReal.sum_le_tsum s
    have htr := ENNReal.toReal_mono h2 hle_e
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at htr
  have hsq0 : Tendsto (fun n => ‖(u_seq (k n) : RN N → ℂ) x - (u : RN N → ℂ) x‖ ^ 2) atTop (𝓝 0) :=
    hsum_real.tendsto_atTop_zero
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq0.sqrt

/-- Coordinate-`j` integration by parts for smooth compactly supported functions on `ℝ^{m+1}`. -/
private lemma integral_fderiv_single_mul {m : ℕ} (j : Fin (m + 1)) {φ ψ : RN (m + 1) → ℂ}
    (hφ : IsTestFun (m + 1) φ) (hψ : IsTestFun (m + 1) ψ) :
    ∫ x : RN (m + 1), fderiv ℝ φ x (Pi.single j 1) * ψ x =
    - ∫ x : RN (m + 1), φ x * fderiv ℝ ψ x (Pi.single j 1) := by
  let e : RN (m + 1) ≃ᵐ ℝ × RN m := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have hφ' := isTestFun_fderiv_single hφ j
  have hψ' := isTestFun_fderiv_single hψ j
  have hi1 : Integrable (fun x => fderiv ℝ φ x (Pi.single j 1) * ψ x) volume :=
    (hφ'.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.mul_left
  have hi2 : Integrable (fun x => φ x * fderiv ℝ ψ x (Pi.single j 1)) volume :=
    (hφ.1.continuous.mul hψ'.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_right
  have hg1 : Integrable (fun z : ℝ × RN m => fderiv ℝ φ (e.symm z) (Pi.single j 1) * ψ (e.symm z))
      (volume.prod volume) := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi1
  have hg2 : Integrable (fun z : ℝ × RN m => φ (e.symm z) * fderiv ℝ ψ (e.symm z) (Pi.single j 1))
      (volume.prod volume) := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi2
  -- Bound supports of φ and ψ inside closedBall 0 R
  obtain ⟨R, hR⟩ := (hφ.2.union hψ.2).isBounded.subset_closedBall (0 : RN (m + 1))
  let M : ℝ := max R 1
  have hM : 0 < M := by positivity
  -- Rewrite both integrals via e.symm and Fubini
  have hL : (∫ x : RN (m + 1), fderiv ℝ φ x (Pi.single j 1) * ψ x) =
      ∫ y : RN m, ∫ t : ℝ, fderiv ℝ φ (e.symm (t, y)) (Pi.single j 1) * ψ (e.symm (t, y)) := by
    rw [← hmp.symm.integral_comp' (f := e.symm) (g := fun x => fderiv ℝ φ x (Pi.single j 1) * ψ x),
      integral_prod_symm _ hg1]
  have hR_eq : (∫ x : RN (m + 1), φ x * fderiv ℝ ψ x (Pi.single j 1)) =
      ∫ y : RN m, ∫ t : ℝ, φ (e.symm (t, y)) * fderiv ℝ ψ (e.symm (t, y)) (Pi.single j 1) := by
    rw [← hmp.symm.integral_comp' (f := e.symm) (g := fun x => φ x * fderiv ℝ ψ x (Pi.single j 1)),
      integral_prod_symm _ hg2]
  rw [hL, hR_eq, ← integral_neg]
  congr 1; ext y
  -- 1D integration by parts along the slice t ↦ e.symm (t, y)
  let γ : ℝ → RN (m + 1) := fun t => e.symm (t, y)
  have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • Pi.single j (1 : ℝ) := fun t => by
    ext i
    dsimp [γ, e]
    by_cases hi : i = j
    · subst hi; simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_same]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_apply_succAbove]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (Pi.single j (1 : ℝ)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => γ 0 + s • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ))).const_add (γ 0)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)
  have hdφ : ∀ t : ℝ, HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ (γ t) (Pi.single j 1)) t := fun t =>
    (hφ.1.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hdψ : ∀ t : ℝ, HasDerivAt (fun s => ψ (γ s)) (fderiv ℝ ψ (γ t) (Pi.single j 1)) t := fun t =>
    (hψ.1.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hout : ∀ t : ℝ, M < |t| → φ (γ t) = 0 ∧ ψ (γ t) = 0 := by
    intro t ht
    have hnorm : R < ‖γ t‖ := by
      have hj : γ t j = t := by dsimp [γ, e]; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hle : |t| ≤ ‖γ t‖ := by simpa [hj, Real.norm_eq_abs] using norm_le_pi_norm (γ t) j
      have : R ≤ M := le_max_left _ _
      linarith
    have hnot : γ t ∉ tsupport φ ∪ tsupport ψ := fun hmem => by
      have hcb := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hcb
      linarith
    have h1 : γ t ∉ tsupport φ := fun h => hnot (Or.inl h)
    have h2 : γ t ∉ tsupport ψ := fun h => hnot (Or.inr h)
    exact ⟨by by_contra hne; exact h1 (subset_tsupport φ hne),
      by by_contra hne; exact h2 (subset_tsupport ψ hne)⟩
  let M1 : ℝ := M + 1
  have h1_eq : (∫ t : ℝ, fderiv ℝ φ (γ t) (Pi.single j 1) * ψ (γ t)) =
      ∫ t in (-M1)..M1, fderiv ℝ φ (γ t) (Pi.single j 1) * ψ (γ t) := by
    rw [intervalIntegral.integral_of_le (by dsimp [M1]; linarith), ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioc (-M1) M1
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hgt : M < |t| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by dsimp [M1] at h; linarith)]; dsimp [M1] at h; linarith
        · rw [abs_of_pos (by dsimp [M1] at h; linarith)]; dsimp [M1] at h; linarith
      rw [(hout t hgt).2, mul_zero]
  have h2_eq : (∫ t : ℝ, φ (γ t) * fderiv ℝ ψ (γ t) (Pi.single j 1)) =
      ∫ t in (-M1)..M1, φ (γ t) * fderiv ℝ ψ (γ t) (Pi.single j 1) := by
    rw [intervalIntegral.integral_of_le (by dsimp [M1]; linarith), ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht : t ∈ Set.Ioc (-M1) M1
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have hgt : M < |t| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by dsimp [M1] at h; linarith)]; dsimp [M1] at h; linarith
        · rw [abs_of_pos (by dsimp [M1] at h; linarith)]; dsimp [M1] at h; linarith
      rw [(hout t hgt).1, zero_mul]
  rw [h1_eq, h2_eq]
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t => φ (γ t)) (v := fun t => ψ (γ t))
    (u' := fun t => fderiv ℝ φ (γ t) (Pi.single j 1))
    (v' := fun t => fderiv ℝ ψ (γ t) (Pi.single j 1))
    (a := -M1) (b := M1)
    (fun t _ => hdφ t) (fun t _ => hdψ t)
    ((hφ'.1.continuous.comp hγ_cont).intervalIntegrable _ _)
    ((hψ'.1.continuous.comp hγ_cont).intervalIntegrable _ _)
  have hM1_pos : M < |M1| := by rw [abs_of_pos (by dsimp [M1]; linarith)]; dsimp [M1]; linarith
  have hM1_neg : M < |-M1| := by rw [abs_neg]; exact hM1_pos
  rw [(hout M1 hM1_pos).1, (hout (-M1) hM1_neg).1, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hsym : (∫ t in (-M1)..M1, fderiv ℝ φ (γ t) (Pi.single j 1) * ψ (γ t)) =
      - ∫ t in (-M1)..M1, φ (γ t) * fderiv ℝ ψ (γ t) (Pi.single j 1) := by
    calc _ = - (- ∫ t in (-M1)..M1, fderiv ℝ φ (γ t) (Pi.single j 1) * ψ (γ t)) := (neg_neg _).symm
      _ = - ∫ t in (-M1)..M1, φ (γ t) * fderiv ℝ ψ (γ t) (Pi.single j 1) := by rw [← hibp]
  exact hsym

/-- Every smooth compactly supported function lies in `FormDomain A V`. -/
private lemma ofTestFun_mem_formDomain {m : ℕ} {A : RN (m + 1) → RN (m + 1)} {V : RN (m + 1) → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    {φ : RN (m + 1) → ℂ} (hφ : IsTestFun (m + 1) φ) :
    FormDomain A V (ofTestFun φ hφ) := by
  refine ⟨fun j => ?_, ?_⟩
  · let w : RN (m + 1) → ℂ := fun x => fderiv ℝ φ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φ x
    have h1 := isTestFun_fderiv_single hφ j
    have hAj : ContDiff ℝ (⊤ : ℕ∞) (fun x => (A x j : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ j).comp hA)
    have hw : IsTestFun (m + 1) w := ⟨h1.1.sub ((contDiff_const.mul hAj).mul hφ.1), h1.2.sub hφ.2.mul_left⟩
    refine ⟨ofTestFun w hw, fun ψ hψ => ?_⟩
    have hL : (∫ x, (ofTestFun w hw : RN (m + 1) → ℂ) x * ψ x) = ∫ x, w x * ψ x :=
      integral_congr_ae ((ofTestFun_coeFn w hw).mono fun x hx => by dsimp only; rw [hx])
    have hR : (∫ x, (ofTestFun φ hφ : RN (m + 1) → ℂ) x *
        (-fderiv ℝ ψ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * ψ x)) =
        ∫ x, φ x * (-fderiv ℝ ψ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * ψ x) :=
      integral_congr_ae ((ofTestFun_coeFn φ hφ).mono fun x hx => by dsimp only; rw [hx])
    rw [hL, hR]
    have hi1 : Integrable (fun x => fderiv ℝ φ x (Pi.single j 1) * ψ x) volume :=
      (h1.1.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.mul_left
    have hi2 : Integrable (fun x => (Complex.I * (A x j : ℂ) * φ x) * ψ x) volume :=
      ((continuous_const.mul hAj.continuous).mul hφ.1.continuous |>.mul hψ.1.continuous).integrable_of_hasCompactSupport
        hψ.2.mul_left
    have hi3 : Integrable (fun x => φ x * (-fderiv ℝ ψ x (Pi.single j 1))) volume :=
      (hφ.1.continuous.mul (isTestFun_fderiv_single hψ j).1.continuous.neg).integrable_of_hasCompactSupport
        hφ.2.mul_right
    have hi4 : Integrable (fun x => φ x * (Complex.I * (A x j : ℂ) * ψ x)) volume :=
      (hφ.1.continuous.mul ((continuous_const.mul hAj.continuous).mul hψ.1.continuous)).integrable_of_hasCompactSupport
        hφ.2.mul_right
    have heqL : (fun x => w x * ψ x) = fun x => fderiv ℝ φ x (Pi.single j 1) * ψ x -
        (Complex.I * (A x j : ℂ) * φ x) * ψ x := by ext x; dsimp [w]; ring
    have heqR : (fun x => φ x * (-fderiv ℝ ψ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * ψ x)) =
        fun x => φ x * (-fderiv ℝ ψ x (Pi.single j 1)) - φ x * (Complex.I * (A x j : ℂ) * ψ x) := by
      ext x; ring
    rw [heqL, heqR, integral_sub hi1 hi2, integral_sub hi3 hi4, integral_fderiv_single_mul j hφ hψ]
    have hneg : (fun x => φ x * (-fderiv ℝ ψ x (Pi.single j 1))) =
        fun x => -(φ x * fderiv ℝ ψ x (Pi.single j 1)) := by ext x; ring
    have hsame : (fun x => (Complex.I * (A x j : ℂ) * φ x) * ψ x) =
        fun x => φ x * (Complex.I * (A x j : ℂ) * ψ x) := by ext x; ring
    rw [hneg, integral_neg, hsame]
  · unfold HasSqrtVMul
    have hcont : Continuous (fun x => (Real.sqrt (V x) : ℂ) * φ x) :=
      (Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp hV.continuous)).mul hφ.1.continuous
    have hmem : MemLp (fun x => (Real.sqrt (V x) : ℂ) * φ x) 2 volume :=
      hcont.memLp_of_hasCompactSupport hφ.2.mul_left
    have hae : (fun x => (Real.sqrt (V x) : ℂ) * (ofTestFun φ hφ : RN (m + 1) → ℂ) x) =ᵐ[volume]
        fun x => (Real.sqrt (V x) : ℂ) * φ x :=
      (ofTestFun_coeFn φ hφ).mono fun x hx => by dsimp only; rw [hx]
    exact hmem.ae_eq hae.symm

private lemma sqrtVMul_coeFn {N : ℕ} {V : RN N → ℝ} {u : L2_RN N} (h : HasSqrtVMul V u) :
    (sqrtVMul V u : RN N → ℂ) =ᵐ[volume] fun x => (Real.sqrt (V x) : ℂ) * (u : RN N → ℂ) x := by
  simp only [sqrtVMul, dif_pos h]
  exact h.coeFn_toLp

private lemma hasSqrtVMul_zero {N : ℕ} (V : RN N → ℝ) : HasSqrtVMul V (0 : L2_RN N) := by
  unfold HasSqrtVMul
  have hae : (fun x : RN N => (Real.sqrt (V x) : ℂ) * ((0 : L2_RN N) : RN N → ℂ) x) =ᵐ[volume] 0 :=
    (Lp.coeFn_zero ℂ 2 volume).mono fun x hx => by dsimp only; rw [hx, Pi.zero_apply, mul_zero]
  exact (MemLp.zero (p := 2) (μ := volume)).ae_eq hae.symm

private lemma sqrtVMul_zero {N : ℕ} (V : RN N → ℝ) : sqrtVMul V (0 : L2_RN N) = 0 := by
  apply Lp.ext
  refine (sqrtVMul_coeFn (hasSqrtVMul_zero V)).trans ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 volume] with x hx
  rw [hx, Pi.zero_apply, mul_zero]

private lemma hasSqrtVMul_add {N : ℕ} {V : RN N → ℝ} {u₁ u₂ : L2_RN N}
    (h₁ : HasSqrtVMul V u₁) (h₂ : HasSqrtVMul V u₂) : HasSqrtVMul V (u₁ + u₂) := by
  unfold HasSqrtVMul at h₁ h₂ ⊢
  have hae : (fun x => (Real.sqrt (V x) : ℂ) * ((u₁ + u₂ : L2_RN N) : RN N → ℂ) x) =ᵐ[volume]
      fun x => (Real.sqrt (V x) : ℂ) * (u₁ : RN N → ℂ) x + (Real.sqrt (V x) : ℂ) * (u₂ : RN N → ℂ) x :=
    (Lp.coeFn_add u₁ u₂).mono fun x hx => by dsimp only; rw [hx, Pi.add_apply, mul_add]
  exact (h₁.add h₂).ae_eq hae.symm

private lemma sqrtVMul_add {N : ℕ} {V : RN N → ℝ} {u₁ u₂ : L2_RN N}
    (h₁ : HasSqrtVMul V u₁) (h₂ : HasSqrtVMul V u₂) :
    sqrtVMul V (u₁ + u₂) = sqrtVMul V u₁ + sqrtVMul V u₂ := by
  apply Lp.ext
  filter_upwards [sqrtVMul_coeFn (hasSqrtVMul_add h₁ h₂), Lp.coeFn_add (sqrtVMul V u₁) (sqrtVMul V u₂),
    sqrtVMul_coeFn h₁, sqrtVMul_coeFn h₂, Lp.coeFn_add u₁ u₂] with x h12 hadd h1 h2 hu
  rw [h12, hadd, Pi.add_apply, h1, h2, hu, Pi.add_apply, mul_add]

private lemma hasSqrtVMul_smul {N : ℕ} {V : RN N → ℝ} (c : ℂ) {u : L2_RN N}
    (h : HasSqrtVMul V u) : HasSqrtVMul V (c • u) := by
  unfold HasSqrtVMul at h ⊢
  have hae : (fun x => (Real.sqrt (V x) : ℂ) * ((c • u : L2_RN N) : RN N → ℂ) x) =ᵐ[volume]
      fun x => c • ((Real.sqrt (V x) : ℂ) * (u : RN N → ℂ) x) :=
    (Lp.coeFn_smul c u).mono fun x hx => by dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  exact (h.const_smul c).ae_eq hae.symm

private lemma sqrtVMul_smul {N : ℕ} {V : RN N → ℝ} (c : ℂ) {u : L2_RN N}
    (h : HasSqrtVMul V u) : sqrtVMul V (c • u) = c • sqrtVMul V u := by
  apply Lp.ext
  filter_upwards [sqrtVMul_coeFn (hasSqrtVMul_smul c h), Lp.coeFn_smul c (sqrtVMul V u),
    sqrtVMul_coeFn h, Lp.coeFn_smul c u] with x hcu hsm h1 hu
  rw [hcu, hsm, Pi.smul_apply, smul_eq_mul, h1, hu, Pi.smul_apply, smul_eq_mul]; ring

/-- Abstract complex Hilbert space projection onto a closed `ℂ`-subspace. -/
private lemma hilbert_proj_exists_C {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : Submodule ℂ E) (hM : IsClosed (M : Set E)) (x : E) :
    ∃ p ∈ M, ∀ q ∈ M, @inner ℂ E _ (x - p) q = 0 := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hne : (M : Set E).Nonempty := ⟨0, M.zero_mem⟩
  have hconv : Convex ℝ (M : Set E) := (M.restrictScalars ℝ).convex
  obtain ⟨p, hp_mem, hp_inf⟩ := exists_norm_eq_iInf_of_complete_convex hne hM.isComplete hconv x
  have hp_min : ∀ q ∈ M, ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := fun q hq => by
    have hle : ‖x - p‖ ≤ ‖x - q‖ := by
      rw [hp_inf]
      exact ciInf_le (f := fun w : (M : Set E) => ‖x - (w : E)‖)
        ⟨(0 : ℝ), by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq⟩
    exact sq_le_sq' (by linarith [norm_nonneg (x - p)]) hle
  have hre_zero : ∀ q ∈ M, (@inner ℂ E _ (x - p) q).re = 0 := by
    intro q hq
    let c : ℝ := (@inner ℂ E _ (x - p) q).re
    have hineq : ∀ ε : ℝ, 2 * ε * c ≤ ε ^ 2 * ‖q‖ ^ 2 := by
      intro ε
      have hmem : p + (ε : ℂ) • q ∈ M := M.add_mem hp_mem (M.smul_mem (ε : ℂ) hq)
      have h1 := hp_min (p + (ε : ℂ) • q) hmem
      have hsub : x - (p + (ε : ℂ) • q) = (x - p) - (ε : ℂ) • q := by abel
      rw [hsub, @norm_sub_sq ℂ E _ _ _ (x - p) ((ε : ℂ) • q), inner_smul_right,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h1
      simp only [RCLike.re_to_complex] at h1
      have hre : ((ε : ℂ) * @inner ℂ E _ (x - p) q).re = ε * c := by
        simp [c, Complex.mul_re]
      rw [hre] at h1
      linarith
    have hden : 0 < ‖q‖ ^ 2 + 1 := by positivity
    have h1 := hineq (c / (‖q‖ ^ 2 + 1))
    have h2 : 2 * c ^ 2 * (‖q‖ ^ 2 + 1) ≤ c ^ 2 * ‖q‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (‖q‖ ^ 2 + 1))
      have hL : 2 * (c / (‖q‖ ^ 2 + 1)) * c * (‖q‖ ^ 2 + 1) ^ 2 = 2 * c ^ 2 * (‖q‖ ^ 2 + 1) := by
        field_simp [hden.ne']
      have hR : (c / (‖q‖ ^ 2 + 1)) ^ 2 * ‖q‖ ^ 2 * (‖q‖ ^ 2 + 1) ^ 2 = c ^ 2 * ‖q‖ ^ 2 := by
        field_simp [hden.ne']
      linarith
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c, sq_nonneg ‖q‖])
  refine ⟨p, hp_mem, fun q hq => ?_⟩
  apply Complex.ext
  · exact hre_zero q hq
  · have h := hre_zero (Complex.I • q) (M.smul_mem Complex.I hq)
    rw [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im] at h
    simp only [zero_mul, one_mul, zero_sub, neg_eq_zero] at h
    exact h

private abbrev HForm (N : ℕ) : Type :=
  WithLp 2 (L2_RN N × WithLp 2 (WithLp 2 (Fin N → L2_RN N) × L2_RN N))

private noncomputable def formEmbed {N : ℕ} (A : RN N → RN N) (V : RN N → ℝ) (u : L2_RN N) :
    HForm N :=
  WithLp.toLp 2 (u, WithLp.toLp 2
    (WithLp.toLp 2 (fun j : Fin N => ((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j u), sqrtVMul V u))

private lemma hform_ext {N : ℕ} {p q : HForm N}
    (h1 : p.ofLp.1 = q.ofLp.1)
    (h2 : ∀ j : Fin N, p.ofLp.2.ofLp.1.ofLp j = q.ofLp.2.ofLp.1.ofLp j)
    (h3 : p.ofLp.2.ofLp.2 = q.ofLp.2.ofLp.2) : p = q := by
  apply (WithLp.equiv 2 _).injective
  refine Prod.ext h1 ?_
  apply (WithLp.equiv 2 _).injective
  refine Prod.ext ?_ h3
  apply (WithLp.equiv 2 _).injective
  funext j
  exact h2 j

private lemma formEmbed_inner {N : ℕ} (A : RN N → RN N) (V : RN N → ℝ) (u φ : L2_RN N) :
    @inner ℂ (HForm N) _ (formEmbed A V u) (formEmbed A V φ) =
    @inner ℂ (L2_RN N) _ u φ + magForm A V u φ := by
  unfold formEmbed magForm
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply]
  have hsum : (∑ j : Fin N, @inner ℂ (L2_RN N) _
      (((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j u)
      (((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j φ)) =
      (1 / 2 : ℂ) * ∑ j : Fin N, @inner ℂ (L2_RN N) _ (magWeakDeriv A j u) (magWeakDeriv A j φ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, ← mul_assoc]
    congr 1
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, hsq, one_div]
  rw [hsum]

private noncomputable def formSubmodule {N : ℕ} {A : RN N → RN N} {V : RN N → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) : Submodule ℂ (HForm N) where
  carrier := { p | ∃ u : L2_RN N, FormDomain A V u ∧ p = formEmbed A V u }
  zero_mem' := ⟨0, ⟨fun j => ⟨0, hasMagWeakDeriv_zero A j⟩, hasSqrtVMul_zero V⟩,
    hform_ext rfl (fun j => by
      change 0 = ((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j 0
      rw [magWeakDeriv_eq (hasMagWeakDeriv_zero A j), smul_zero])
      (by change 0 = sqrtVMul V 0; rw [sqrtVMul_zero])⟩
  add_mem' := by
    rintro p₁ p₂ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
    refine ⟨u₁ + u₂, ⟨fun j => ⟨magWeakDeriv A j u₁ + magWeakDeriv A j u₂,
      hasMagWeakDeriv_add hA (hasMagWeakDeriv_magWeakDeriv (hu₁.1 j))
        (hasMagWeakDeriv_magWeakDeriv (hu₂.1 j))⟩, hasSqrtVMul_add hu₁.2 hu₂.2⟩,
      hform_ext rfl (fun j => ?_) (by
        change sqrtVMul V u₁ + sqrtVMul V u₂ = sqrtVMul V (u₁ + u₂)
        exact (sqrtVMul_add hu₁.2 hu₂.2).symm)⟩
    change ((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j u₁ + ((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j u₂ =
      ((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j (u₁ + u₂)
    rw [magWeakDeriv_eq (hasMagWeakDeriv_add hA (hasMagWeakDeriv_magWeakDeriv (hu₁.1 j))
      (hasMagWeakDeriv_magWeakDeriv (hu₂.1 j))), smul_add]
  smul_mem' := by
    rintro c p ⟨u, hu, rfl⟩
    refine ⟨c • u, ⟨fun j => ⟨c • magWeakDeriv A j u,
      hasMagWeakDeriv_smul c (hasMagWeakDeriv_magWeakDeriv (hu.1 j))⟩, hasSqrtVMul_smul c hu.2⟩,
      hform_ext rfl (fun j => ?_) (by
        change c • sqrtVMul V u = sqrtVMul V (c • u)
        exact (sqrtVMul_smul c hu.2).symm)⟩
    change c • (((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j u) =
      ((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j (c • u)
    rw [magWeakDeriv_eq (hasMagWeakDeriv_smul c (hasMagWeakDeriv_magWeakDeriv (hu.1 j))), smul_comm]

private lemma formSubmodule_isClosed {N : ℕ} {A : RN N → RN N} {V : RN N → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) : IsClosed (formSubmodule (V := V) hA : Set (HForm N)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hmem hlim
  choose u hu hseq using hmem
  have hnorm_le : ∀ q : HForm N, ‖q.ofLp.1‖ ≤ ‖q‖ ∧
      (∀ j : Fin N, ‖q.ofLp.2.ofLp.1.ofLp j‖ ≤ ‖q‖) ∧ ‖q.ofLp.2.ofLp.2‖ ≤ ‖q‖ := by
    intro q
    have hsq : ‖q‖ ^ 2 = ‖q.ofLp.1‖ ^ 2 + (∑ j : Fin N, ‖q.ofLp.2.ofLp.1.ofLp j‖ ^ 2) +
        ‖q.ofLp.2.ofLp.2‖ ^ 2 := by
      have h1 : ‖q‖ ^ 2 = (@inner ℂ (HForm N) _ q q).re := (inner_self_re_eq_norm_sq q).symm
      have hq_eq : q = WithLp.toLp 2 (q.ofLp.1, WithLp.toLp 2 (q.ofLp.2.ofLp.1, q.ofLp.2.ofLp.2)) :=
        hform_ext rfl (fun _ => rfl) rfl
      rw [h1]; conv_lhs => rw [hq_eq]
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, PiLp.inner_apply,
        Complex.add_re, Complex.add_re, Complex.re_sum]
      simp_rw [inner_self_re_eq_norm_sq]
      ring
    refine ⟨?_, fun j => ?_, ?_⟩
    · have hsum_nn : 0 ≤ ∑ j : Fin N, ‖q.ofLp.2.ofLp.1.ofLp j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [norm_nonneg q.ofLp.1, norm_nonneg q, sq_nonneg ‖q.ofLp.2.ofLp.2‖]
    · have hj : ‖q.ofLp.2.ofLp.1.ofLp j‖ ^ 2 ≤ ∑ i : Fin N, ‖q.ofLp.2.ofLp.1.ofLp i‖ ^ 2 :=
        Finset.single_le_sum (f := fun i => ‖q.ofLp.2.ofLp.1.ofLp i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [norm_nonneg (q.ofLp.2.ofLp.1.ofLp j), norm_nonneg q,
        sq_nonneg ‖q.ofLp.1‖, sq_nonneg ‖q.ofLp.2.ofLp.2‖]
    · have hsum_nn : 0 ≤ ∑ j : Fin N, ‖q.ofLp.2.ofLp.1.ofLp j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [norm_nonneg q.ofLp.2.ofLp.2, norm_nonneg q, sq_nonneg ‖q.ofLp.1‖]
  have hlim_u : Tendsto u atTop (𝓝 p.ofLp.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    have h1 := (hnorm_le (seq n - p)).1
    have heq : (seq n - p).ofLp.1 = u n - p.ofLp.1 := by rw [hseq n]; rfl
    rwa [heq] at h1
  have hlim_d : ∀ j : Fin N, Tendsto (fun n => magWeakDeriv A j (u n)) atTop
      (𝓝 ((Real.sqrt 2 : ℂ) • p.ofLp.2.ofLp.1.ofLp j)) := by
    intro j
    have hsub : Tendsto (fun n => (seq n).ofLp.2.ofLp.1.ofLp j) atTop (𝓝 (p.ofLp.2.ofLp.1.ofLp j)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hnorm_le (seq n - p)).2.1 j) hlim
    have hsc := hsub.const_smul (Real.sqrt 2 : ℂ)
    refine hsc.congr fun n => ?_
    rw [hseq n]
    change (Real.sqrt 2 : ℂ) • (((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j (u n)) = magWeakDeriv A j (u n)
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'), one_smul]
  have hlim_v : Tendsto (fun n => sqrtVMul V (u n)) atTop (𝓝 p.ofLp.2.ofLp.2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hlim ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    have h1 := (hnorm_le (seq n - p)).2.2
    have heq : (seq n - p).ofLp.2.ofLp.2 = sqrtVMul V (u n) - p.ofLp.2.ofLp.2 := by rw [hseq n]; rfl
    rwa [heq] at h1
  have hwd_lim : ∀ j : Fin N, HasMagWeakDeriv A j p.ofLp.1 ((Real.sqrt 2 : ℂ) • p.ofLp.2.ofLp.1.ofLp j) :=
    fun j => hasMagWeakDeriv_of_tendsto hA
      (fun n => hasMagWeakDeriv_magWeakDeriv ((hu n).1 j)) hlim_u (hlim_d j)
  -- Use a.e.-convergent subsequence to identify p.ofLp.2.ofLp.2 = √V * p.ofLp.1
  obtain ⟨k₁, hk₁_mono, hk₁_ae⟩ := exists_subseq_ae_tendsto hlim_u
  obtain ⟨k₂, hk₂_mono, hk₂_ae⟩ := exists_subseq_ae_tendsto (hlim_v.comp hk₁_mono.tendsto_atTop)
  have hsqrt_ae : (fun x => (Real.sqrt (V x) : ℂ) * (p.ofLp.1 : RN N → ℂ) x) =ᵐ[volume]
      (p.ofLp.2.ofLp.2 : RN N → ℂ) := by
    have hcoe : ∀ n, (sqrtVMul V (u (k₁ (k₂ n))) : RN N → ℂ) =ᵐ[volume]
        fun x => (Real.sqrt (V x) : ℂ) * (u (k₁ (k₂ n)) : RN N → ℂ) x :=
      fun n => sqrtVMul_coeFn (hu (k₁ (k₂ n))).2
    have hall_coe : ∀ᵐ x ∂volume, ∀ n, (sqrtVMul V (u (k₁ (k₂ n))) : RN N → ℂ) x =
        (Real.sqrt (V x) : ℂ) * (u (k₁ (k₂ n)) : RN N → ℂ) x := ae_all_iff.mpr hcoe
    filter_upwards [hk₁_ae, hk₂_ae, hall_coe] with x hx1 hx2 hxc
    have ht1 : Tendsto (fun n => (Real.sqrt (V x) : ℂ) * (u (k₁ (k₂ n)) : RN N → ℂ) x)
        atTop (𝓝 ((Real.sqrt (V x) : ℂ) * (p.ofLp.1 : RN N → ℂ) x)) :=
      (hx1.comp hk₂_mono.tendsto_atTop).const_mul _
    have ht2 : Tendsto (fun n => (Real.sqrt (V x) : ℂ) * (u (k₁ (k₂ n)) : RN N → ℂ) x)
        atTop (𝓝 ((p.ofLp.2.ofLp.2 : RN N → ℂ) x)) := by
      simpa [hxc] using hx2
    exact tendsto_nhds_unique ht1 ht2
  have hV_mem : HasSqrtVMul V p.ofLp.1 := (Lp.memLp p.ofLp.2.ofLp.2).ae_eq hsqrt_ae.symm
  have hV_eq : sqrtVMul V p.ofLp.1 = p.ofLp.2.ofLp.2 := by
    apply Lp.ext
    exact (sqrtVMul_coeFn hV_mem).trans hsqrt_ae
  refine ⟨p.ofLp.1, ⟨fun j => ⟨_, hwd_lim j⟩, hV_mem⟩, hform_ext rfl (fun j => ?_) hV_eq.symm⟩
  change p.ofLp.2.ofLp.1.ofLp j = ((Real.sqrt 2)⁻¹ : ℂ) • magWeakDeriv A j p.ofLp.1
  rw [magWeakDeriv_eq (hwd_lim j), smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'), one_smul]

/-- Existence and uniqueness of the resolvent `R f = (H + I)⁻¹ f`. -/
private lemma resolvent_exists {N : ℕ} {A : RN N → RN N} {V : RN N → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (f : L2_RN N) :
    ∃ u : L2_RN N, FormDomain A V u ∧
      ∀ φ : L2_RN N, FormDomain A V φ →
        @inner ℂ (L2_RN N) _ u φ + magForm A V u φ = @inner ℂ (L2_RN N) _ f φ := by
  let x : HForm N := WithLp.toLp 2 (f, 0)
  obtain ⟨p, hp_mem, hp_orth⟩ := hilbert_proj_exists_C (formSubmodule (V := V) hA)
    (formSubmodule_isClosed hA) x
  rcases hp_mem with ⟨u, hu, rfl⟩
  refine ⟨u, hu, fun φ hφ => ?_⟩
  have horth := hp_orth (formEmbed A V φ) ⟨φ, hφ, rfl⟩
  rw [inner_sub_left, formEmbed_inner] at horth
  have hx_inner : @inner ℂ (HForm N) _ x (formEmbed A V φ) = @inner ℂ (L2_RN N) _ f φ := by
    simp [x, formEmbed, WithLp.prod_inner_apply]
  rw [hx_inner] at horth
  exact (sub_eq_zero.mp horth).symm

private lemma magForm_self_eq {N : ℕ} (A : RN N → RN N) (V : RN N → ℝ) (u : L2_RN N) :
    magForm A V u u =
    (((1 / 2 : ℝ) * (∑ j : Fin N, ‖magWeakDeriv A j u‖ ^ 2) + ‖sqrtVMul V u‖ ^ 2 : ℝ) : ℂ) := by
  unfold magForm
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
  push_cast
  ring

private lemma resolvent_unique {N : ℕ} {A : RN N → RN N} {V : RN N → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) {f u₁ u₂ : L2_RN N}
    (h₁ : FormDomain A V u₁ ∧ ∀ φ, FormDomain A V φ →
      @inner ℂ (L2_RN N) _ u₁ φ + magForm A V u₁ φ = @inner ℂ (L2_RN N) _ f φ)
    (h₂ : FormDomain A V u₂ ∧ ∀ φ, FormDomain A V φ →
      @inner ℂ (L2_RN N) _ u₂ φ + magForm A V u₂ φ = @inner ℂ (L2_RN N) _ f φ) :
    u₁ = u₂ := by
  have hsub_mem : FormDomain A V (u₁ - u₂) := by
    have hneg : FormDomain A V ((-1 : ℂ) • u₂) :=
      ⟨fun j => ⟨(-1 : ℂ) • magWeakDeriv A j u₂,
        hasMagWeakDeriv_smul (-1) (hasMagWeakDeriv_magWeakDeriv (h₂.1.1 j))⟩,
        hasSqrtVMul_smul (-1) h₂.1.2⟩
    have hadd : FormDomain A V (u₁ + (-1 : ℂ) • u₂) :=
      ⟨fun j => ⟨magWeakDeriv A j u₁ + (-1 : ℂ) • magWeakDeriv A j u₂,
        hasMagWeakDeriv_add hA (hasMagWeakDeriv_magWeakDeriv (h₁.1.1 j))
          (hasMagWeakDeriv_smul (-1) (hasMagWeakDeriv_magWeakDeriv (h₂.1.1 j)))⟩,
        hasSqrtVMul_add h₁.1.2 hneg.2⟩
    simpa [sub_eq_add_neg, neg_one_smul] using hadd
  have hdiff : @inner ℂ (L2_RN N) _ (u₁ - u₂) (u₁ - u₂) + magForm A V (u₁ - u₂) (u₁ - u₂) = 0 := by
    have ha := h₁.2 (u₁ - u₂) hsub_mem
    have hb := h₂.2 (u₁ - u₂) hsub_mem
    have hwd_sub : ∀ j : Fin N, magWeakDeriv A j (u₁ - u₂) = magWeakDeriv A j u₁ - magWeakDeriv A j u₂ := fun j => by
      have := hasMagWeakDeriv_add hA (hasMagWeakDeriv_magWeakDeriv (h₁.1.1 j))
        (hasMagWeakDeriv_smul (-1) (hasMagWeakDeriv_magWeakDeriv (h₂.1.1 j)))
      simpa [sub_eq_add_neg, neg_one_smul] using magWeakDeriv_eq this
    have hv_sub : sqrtVMul V (u₁ - u₂) = sqrtVMul V u₁ - sqrtVMul V u₂ := by
      have := sqrtVMul_add h₁.1.2 (hasSqrtVMul_smul (-1) h₂.1.2)
      rw [sqrtVMul_smul (-1) h₂.1.2] at this
      simpa [sub_eq_add_neg, neg_one_smul] using this
    unfold magForm at ha hb ⊢
    simp_rw [hwd_sub, hv_sub] at ha hb ⊢
    simp_rw [inner_sub_left, Finset.sum_sub_distrib]
    linear_combination ha - hb
  have hre := congrArg Complex.re hdiff
  rw [Complex.add_re, inner_self_re_eq_norm_sq, magForm_self_eq, Complex.ofReal_re, Complex.zero_re] at hre
  have hsum_nn : 0 ≤ ∑ j : Fin N, ‖magWeakDeriv A j (u₁ - u₂)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm0 : ‖u₁ - u₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u₁ - u₂‖, sq_nonneg ‖sqrtVMul V (u₁ - u₂)‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

private noncomputable def resolventCLM {N : ℕ} {A : RN N → RN N} {V : RN N → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) : L2_RN N →L[ℂ] L2_RN N :=
  let raw : L2_RN N → L2_RN N := fun f => (resolvent_exists (V := V) hA f).choose
  have hspec : ∀ f, FormDomain A V (raw f) ∧ ∀ φ, FormDomain A V φ →
      @inner ℂ (L2_RN N) _ (raw f) φ + magForm A V (raw f) φ = @inner ℂ (L2_RN N) _ f φ :=
    fun f => (resolvent_exists (V := V) hA f).choose_spec
  have hadd : ∀ f g, raw (f + g) = raw f + raw g := fun f g => by
    have hfg : FormDomain A V (raw f + raw g) :=
      ⟨fun j => ⟨magWeakDeriv A j (raw f) + magWeakDeriv A j (raw g),
        hasMagWeakDeriv_add hA (hasMagWeakDeriv_magWeakDeriv ((hspec f).1.1 j))
          (hasMagWeakDeriv_magWeakDeriv ((hspec g).1.1 j))⟩,
        hasSqrtVMul_add (hspec f).1.2 (hspec g).1.2⟩
    refine resolvent_unique hA (hspec (f + g)) ⟨hfg, fun φ hφ => ?_⟩
    have hwd : ∀ j, magWeakDeriv A j (raw f + raw g) = magWeakDeriv A j (raw f) + magWeakDeriv A j (raw g) :=
      fun j => magWeakDeriv_eq (hasMagWeakDeriv_add hA (hasMagWeakDeriv_magWeakDeriv ((hspec f).1.1 j))
        (hasMagWeakDeriv_magWeakDeriv ((hspec g).1.1 j)))
    have hv : sqrtVMul V (raw f + raw g) = sqrtVMul V (raw f) + sqrtVMul V (raw g) :=
      sqrtVMul_add (hspec f).1.2 (hspec g).1.2
    unfold magForm
    simp_rw [hwd, hv, inner_add_left, Finset.sum_add_distrib]
    have hf := (hspec f).2 φ hφ
    have hg := (hspec g).2 φ hφ
    unfold magForm at hf hg
    linear_combination hf + hg
  have hsmul : ∀ (c : ℂ) f, raw (c • f) = c • raw f := fun c f => by
    have hcf : FormDomain A V (c • raw f) :=
      ⟨fun j => ⟨c • magWeakDeriv A j (raw f),
        hasMagWeakDeriv_smul c (hasMagWeakDeriv_magWeakDeriv ((hspec f).1.1 j))⟩,
        hasSqrtVMul_smul c (hspec f).1.2⟩
    refine resolvent_unique hA (hspec (c • f)) ⟨hcf, fun φ hφ => ?_⟩
    have hwd : ∀ j, magWeakDeriv A j (c • raw f) = c • magWeakDeriv A j (raw f) :=
      fun j => magWeakDeriv_eq (hasMagWeakDeriv_smul c (hasMagWeakDeriv_magWeakDeriv ((hspec f).1.1 j)))
    have hv : sqrtVMul V (c • raw f) = c • sqrtVMul V (raw f) :=
      sqrtVMul_smul c (hspec f).1.2
    unfold magForm
    simp_rw [hwd, hv, inner_smul_left, ← Finset.mul_sum]
    have hf := (hspec f).2 φ hφ
    unfold magForm at hf
    linear_combination (starRingEnd ℂ c) * hf
  have hbound : ∀ f, ‖raw f‖ ≤ 1 * ‖f‖ := fun f => by
    rw [one_mul]
    have h1 := (hspec f).2 (raw f) (hspec f).1
    have hre := congrArg Complex.re h1
    rw [Complex.add_re, inner_self_re_eq_norm_sq, magForm_self_eq, Complex.ofReal_re] at hre
    have hsum_nn : 0 ≤ ∑ j : Fin N, ‖magWeakDeriv A j (raw f)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs : (@inner ℂ (L2_RN N) _ f (raw f)).re ≤ ‖f‖ * ‖raw f‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm f (raw f))
    have hsq : ‖raw f‖ ^ 2 ≤ ‖f‖ * ‖raw f‖ := by nlinarith [sq_nonneg ‖sqrtVMul V (raw f)‖]
    by_cases h0 : ‖raw f‖ = 0
    · rw [h0]; exact norm_nonneg f
    · have hpos : 0 < ‖raw f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  LinearMap.mkContinuous { toFun := raw, map_add' := hadd, map_smul' := hsmul } 1 hbound

private lemma resolventCLM_spec {N : ℕ} {A : RN N → RN N} {V : RN N → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (f : L2_RN N) :
    FormDomain A V (resolventCLM (V := V) hA f) ∧
    (∀ φ : L2_RN N, FormDomain A V φ →
      @inner ℂ (L2_RN N) _ (resolventCLM (V := V) hA f) φ +
        magForm A V (resolventCLM (V := V) hA f) φ = @inner ℂ (L2_RN N) _ f φ) ∧
    ‖resolventCLM (V := V) hA f‖ ^ 2 +
      (1 / 2 : ℝ) * (∑ j : Fin N, ‖magWeakDeriv A j (resolventCLM (V := V) hA f)‖ ^ 2) +
      ‖sqrtVMul V (resolventCLM (V := V) hA f)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hs := (resolvent_exists (V := V) hA f).choose_spec
  change FormDomain A V ((resolvent_exists (V := V) hA f).choose) ∧ _
  refine ⟨hs.1, hs.2, ?_⟩
  let u := (resolvent_exists (V := V) hA f).choose
  have h1 := hs.2 u hs.1
  have hre := congrArg Complex.re h1
  rw [Complex.add_re, inner_self_re_eq_norm_sq, magForm_self_eq, Complex.ofReal_re] at hre
  change ‖u‖ ^ 2 + ((1 / 2 : ℝ) * (∑ j : Fin N, ‖magWeakDeriv A j u‖ ^ 2) + ‖sqrtVMul V u‖ ^ 2) =
    (@inner ℂ (L2_RN N) _ f u).re at hre
  change ‖u‖ ^ 2 + (1 / 2 : ℝ) * (∑ j : Fin N, ‖magWeakDeriv A j u‖ ^ 2) + ‖sqrtVMul V u‖ ^ 2 ≤ ‖f‖ ^ 2
  have hcs : (@inner ℂ (L2_RN N) _ f u).re ≤ ‖f‖ * ‖u‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm f u)
  have hsum_nn : 0 ≤ ∑ j : Fin N, ‖magWeakDeriv A j u‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu_le : ‖u‖ ≤ ‖f‖ := by
    by_cases h0 : ‖u‖ = 0
    · rw [h0]; exact norm_nonneg f
    · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith [sq_nonneg ‖sqrtVMul V u‖]
  nlinarith [norm_nonneg f]

private lemma resolventCLM_selfAdjoint {N : ℕ} {A : RN N → RN N} {V : RN N → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (f g : L2_RN N) :
    @inner ℂ (L2_RN N) _ (resolventCLM (V := V) hA f) g =
    @inner ℂ (L2_RN N) _ f (resolventCLM (V := V) hA g) := by
  let R := resolventCLM (V := V) hA
  have hf := (resolventCLM_spec (V := V) hA f)
  have hg := (resolventCLM_spec (V := V) hA g)
  have h1 := hf.2.1 (R g) hg.1
  have h2 := hg.2.1 (R f) hf.1
  have hconj : (starRingEnd ℂ) (@inner ℂ (L2_RN N) _ (R g) (R f) + magForm A V (R g) (R f)) =
      @inner ℂ (L2_RN N) _ (R f) (R g) + magForm A V (R f) (R g) := by
    unfold magForm
    simp only [map_add, map_mul, map_sum, inner_conj_symm]
    congr 1; congr 1
    simp [map_ofNat]
  calc @inner ℂ (L2_RN N) _ (R f) g
    = (starRingEnd ℂ) (@inner ℂ (L2_RN N) _ g (R f)) := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) (@inner ℂ (L2_RN N) _ (R g) (R f) + magForm A V (R g) (R f)) := by rw [← h2]
    _ = @inner ℂ (L2_RN N) _ (R f) (R g) + magForm A V (R f) (R g) := hconj
    _ = @inner ℂ (L2_RN N) _ f (R g) := h1

private lemma resolventCLM_pos {m : ℕ} {A : RN (m + 1) → RN (m + 1)} {V : RN (m + 1) → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hV : ContDiff ℝ (⊤ : ℕ∞) V) {f : L2_RN (m + 1)} (hf : f ≠ 0) :
    0 < (@inner ℂ (L2_RN (m + 1)) _ (resolventCLM (V := V) hA f) f).re := by
  let R := resolventCLM (V := V) hA
  have hsp := resolventCLM_spec (V := V) hA f
  have h1 := hsp.2.1 (R f) hsp.1
  have hre := congrArg Complex.re h1
  rw [Complex.add_re, inner_self_re_eq_norm_sq, magForm_self_eq, Complex.ofReal_re] at hre
  have hsym : (@inner ℂ (L2_RN (m + 1)) _ (R f) f).re = (@inner ℂ (L2_RN (m + 1)) _ f (R f)).re := by
    rw [← inner_conj_symm f (R f), Complex.conj_re]
  rw [hsym, ← hre]
  have hsum_nn : 0 ≤ ∑ j : Fin (m + 1), ‖magWeakDeriv A j (R f)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRf_ne : R f ≠ 0 := by
    intro h0
    apply hf
    refine ae_eq_zero_of_forall_testFun fun φ hφ => ?_
    let φc : RN (m + 1) → ℂ := fun x => star (φ x)
    have hφc : IsTestFun (m + 1) φc := ⟨Complex.conjCLE.contDiff.comp hφ.1, hφ.2.comp_left (star_zero ℂ)⟩
    have h2 := hsp.2.1 (ofTestFun φc hφc) (ofTestFun_mem_formDomain hA hV hφc)
    rw [h0, inner_zero_left] at h2
    have hmag0 : magForm A V 0 (ofTestFun φc hφc) = 0 := by
      unfold magForm
      have hw0 : ∀ j, magWeakDeriv A j (0 : L2_RN (m + 1)) = 0 :=
        fun j => magWeakDeriv_eq (hasMagWeakDeriv_zero A j)
      simp [hw0, sqrtVMul_zero]
    rw [hmag0, add_zero] at h2
    have h3 : @inner ℂ (L2_RN (m + 1)) _ (ofTestFun φc hφc) f = 0 := by
      rw [← inner_conj_symm, ← h2, map_zero]
    rw [l2_inner_eq] at h3
    have hae : (fun x => star ((ofTestFun φc hφc : RN (m + 1) → ℂ) x) * (f : RN (m + 1) → ℂ) x) =ᵐ[volume]
        fun x => (f : RN (m + 1) → ℂ) x * φ x :=
      (ofTestFun_coeFn φc hφc).mono fun x hx => by
        dsimp only; rw [hx]; simp [φc, mul_comm]
    rw [← integral_congr_ae hae]
    exact h3
  have hpos : 0 < ‖R f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hRf_ne)
  nlinarith [sq_nonneg ‖sqrtVMul V (R f)‖]

/-! ### Section 3: Orthonormal Fourier basis on boxes `(-a, a)^N` and magnetic Fourier decay -/

private def boxSet (N : ℕ) (a : ℝ) : Set (RN N) :=
  Set.univ.pi fun _ : Fin N => Set.Ioo (-a) a

private noncomputable abbrev μBox (N : ℕ) (a : ℝ) : Measure (RN N) :=
  volume.restrict (boxSet N a)

private abbrev L2_Box (N : ℕ) (a : ℝ) : Type :=
  Lp ℂ 2 (μBox N a)

private lemma boxSet_measurable (N : ℕ) (a : ℝ) : MeasurableSet (boxSet N a) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private lemma isFiniteMeasure_μBox (N : ℕ) (a : ℝ) : IsFiniteMeasure (μBox N a) := ⟨by
  rw [Measure.restrict_apply_univ]
  exact volume_box_pi_lt_top _ _⟩

private lemma integral_pi_prod_Ioo :
    ∀ {N : ℕ} {a : ℝ}, 0 < a → ∀ (f : Fin N → ℝ → ℂ),
      (∀ j, Continuous (f j)) →
      (∫ x in boxSet N a, ∏ j : Fin N, f j (x j)) = ∏ j : Fin N, ∫ t in Set.Ioo (-a) a, f j t
  | 0, a, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const]
    have hvol : (μBox 0 a).real Set.univ = 1 := by
      simp [μBox, Measure.real, boxSet, volume]
    change (μBox 0 a).real Set.univ • (1 : ℂ) = 1
    rw [hvol]; simp
  | N + 1, a, ha, f, hf => by
    let e : RN (N + 1) ≃ᵐ ℝ × RN N := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    have hpre : e.symm ⁻¹' boxSet (N + 1) a = Set.Ioo (-a) a ×ˢ boxSet N a := by
      ext ⟨t, y⟩
      simp only [Set.mem_preimage, Set.mem_prod, boxSet, Set.mem_univ_pi]
      constructor
      · intro h; exact ⟨by simpa [e] using h 0, fun j => by simpa [e] using h j.succ⟩
      · rintro ⟨ht, hy⟩ j; refine Fin.cases ?_ ?_ j
        · simpa [e] using ht
        · intro i; simpa [e] using hy i
    have hcont : Continuous (fun x : RN (N + 1) => ∏ j : Fin (N + 1), f j (x j)) :=
      continuous_finsetProd _ fun j _ => (hf j).comp (continuous_apply j)
    have hbd_int : IntegrableOn (fun x : RN (N + 1) => ∏ j : Fin (N + 1), f j (x j)) (boxSet (N + 1) a) volume :=
      (hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
        (fun x hx j _ => ⟨(hx j trivial).1.le, (hx j trivial).2.le⟩)
    have hcomp_eq : (∫ x in boxSet (N + 1) a, ∏ j : Fin (N + 1), f j (x j)) =
        ∫ z in Set.Ioo (-a) a ×ˢ boxSet N a, f 0 z.1 * ∏ j : Fin N, f j.succ (z.2 j) ∂(volume.prod volume) := by
      rw [← hpre, ← hmp.symm.setIntegral_preimage_emb e.symm.measurableEmbedding]
      refine setIntegral_congr_fun (measurableSet_Ioo.prod (boxSet_measurable N a) |>.congr hpre.symm) fun z _ => ?_
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [hcomp_eq]
    have hprod_int : Integrable (fun z : ℝ × RN N => f 0 z.1 * ∏ j : Fin N, f j.succ (z.2 j))
        ((volume.restrict (Set.Ioo (-a) a)).prod (μBox N a)) := by
      have h1 : Integrable (f 0) (volume.restrict (Set.Ioo (-a) a)) :=
        ((hf 0).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hcont2 : Continuous (fun y : RN N => ∏ j : Fin N, f j.succ (y j)) :=
        continuous_finsetProd _ fun (j : Fin N) _ => (hf j.succ).comp (continuous_apply j)
      have h2 : Integrable (fun y : RN N => ∏ j : Fin N, f j.succ (y j)) (μBox N a) :=
        (hcont2.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set
          (fun y hy j _ => ⟨(hy j trivial).1.le, (hy j trivial).2.le⟩)
      exact h1.mul_prod h2
    have hres : (volume.prod volume).restrict (Set.Ioo (-a) a ×ˢ boxSet N a) =
        (volume.restrict (Set.Ioo (-a) a)).prod (μBox N a) :=
      (Measure.prod_restrict (Set.Ioo (-a) a) (boxSet N a)).symm
    change (∫ z, f 0 z.1 * ∏ j : Fin N, f j.succ (z.2 j) ∂((volume.prod volume).restrict (Set.Ioo (-a) a ×ˢ boxSet N a))) = _
    rw [hres, integral_prod _ hprod_int, Fin.prod_univ_succ]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, integral_pi_prod_Ioo ha (fun j => f j.succ) (fun j => hf j.succ)]

private lemma integral_exp_I_int_Ioo {a : ℝ} (ha : 0 < a) (n : ℤ) :
    (∫ t in Set.Ioo (-a) a, Complex.exp (Complex.I * (((n : ℝ) * Real.pi / a * t : ℝ) : ℂ))) =
    if n = 0 then ((2 * a : ℝ) : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, ↓reduceIte]
    push_cast; ring
  · rw [if_neg hn]
    let ω : ℝ := (n : ℝ) * Real.pi / a
    have hω : ω ≠ 0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.pi_ne_zero) ha.ne'
    have hIω : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) / (Complex.I * (ω : ℂ))
    have hF : ∀ t : ℝ, HasDerivAt F (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * ((ω * s : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t := by
        have hm : HasDerivAt (fun s : ℝ => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
        simpa using hm.ofReal_comp.const_mul Complex.I
      exact (h1.cexp.div_const (Complex.I * (ω : ℂ))).congr_deriv (by rw [mul_div_cancel_right₀ _ hIω])
    have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -a) (b := a)
      (fun t _ => hF t) (hcont.intervalIntegrable (-a) a)
    rw [hftc]
    dsimp [F]
    have hplus : ω * a = (n : ℝ) * Real.pi := by dsimp [ω]; field_simp [ha.ne']
    have hminus : ω * (-a) = -((n : ℝ) * Real.pi) := by dsimp [ω]; field_simp [ha.ne']
    rw [hplus, hminus]
    have hexp_eq : Complex.exp (Complex.I * (((n : ℝ) * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-((n : ℝ) * Real.pi) : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨n, ?_⟩
      push_cast; ring
    rw [hexp_eq, sub_self]

/-- Fourier mode $e_k(x) = (2a)^{-N/2} \exp\big(i \frac{\pi}{a} \sum_j k_j x_j\big)$ on `(-a, a)^N`. -/
private noncomputable def fourierModeFun {N : ℕ} (a : ℝ) (k : Fin N → ℤ) (x : RN N) : ℂ :=
  (((Real.sqrt (2 * a)) ^ N)⁻¹ : ℝ) *
    Complex.exp (Complex.I * (((Real.pi / a) * ∑ j : Fin N, (k j : ℝ) * x j : ℝ) : ℂ))

private lemma fourierModeFun_continuous {N : ℕ} (a : ℝ) (k : Fin N → ℤ) :
    Continuous (fourierModeFun a k) := by
  unfold fourierModeFun
  fun_prop

private lemma fourierModeFun_memLp {N : ℕ} (a : ℝ) (k : Fin N → ℤ) :
    MemLp (fourierModeFun a k) 2 (μBox N a) := by
  have : IsFiniteMeasure (μBox N a) := isFiniteMeasure_μBox N a
  refine MemLp.of_bound (fourierModeFun_continuous a k).aestronglyMeasurable
    |((Real.sqrt (2 * a)) ^ N)⁻¹| (ae_of_all _ fun x => ?_)
  unfold fourierModeFun
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private noncomputable def fourierMode {N : ℕ} (a : ℝ) (k : Fin N → ℤ) : L2_Box N a :=
  (fourierModeFun_memLp a k).toLp (fourierModeFun a k)

private lemma fourierMode_coeFn {N : ℕ} (a : ℝ) (k : Fin N → ℤ) :
    (fourierMode a k : RN N → ℂ) =ᵐ[μBox N a] fourierModeFun a k :=
  (fourierModeFun_memLp a k).coeFn_toLp

private lemma fourierMode_orthonormal {N : ℕ} {a : ℝ} (ha : 0 < a) :
    Orthonormal ℂ (fourierMode (N := N) a) := by
  rw [orthonormal_iff_ite]
  intro k m
  rw [L2.inner_def]
  have hae : (fun x => @inner ℂ ℂ _ ((fourierMode a k : RN N → ℂ) x) ((fourierMode a m : RN N → ℂ) x)) =ᵐ[μBox N a]
      fun x => ((((2 * a : ℝ) ^ N)⁻¹ : ℝ) : ℂ) *
        ∏ j : Fin N, Complex.exp (Complex.I * ((((m j - k j : ℤ) : ℝ) * Real.pi / a * x j : ℝ) : ℂ)) := by
    filter_upwards [fourierMode_coeFn a k, fourierMode_coeFn a m] with x hk hm
    rw [hk, hm]
    unfold fourierModeFun
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul]
    have hsq : (((Real.sqrt (2 * a)) ^ N)⁻¹ : ℝ) * (((Real.sqrt (2 * a)) ^ N)⁻¹ : ℝ) = ((2 * a) ^ N)⁻¹ := by
      rw [← mul_inv, ← mul_pow, Real.mul_self_sqrt (by linarith)]
    have hprod : (∏ j : Fin N, Complex.exp (Complex.I * ((((m j - k j : ℤ) : ℝ) * Real.pi / a * x j : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (((Real.pi / a) * ∑ j : Fin N, (m j : ℝ) * x j : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (((Real.pi / a) * ∑ j : Fin N, (k j : ℝ) * x j : ℝ) : ℂ))) := by
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      have hsum : (∑ j : Fin N, Complex.I * ((((m j - k j : ℤ) : ℝ) * Real.pi / a * x j : ℝ) : ℂ)) =
          Complex.I * (((Real.pi / a) * ∑ j : Fin N, ((m j : ℝ) * x j - (k j : ℝ) * x j) : ℝ) : ℂ) := by
        rw [← Finset.mul_sum]; congr 1
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, Finset.sum_sub_distrib]
      push_cast; ring
    rw [hprod]
    calc _ = ((((Real.sqrt (2 * a)) ^ N)⁻¹ * ((Real.sqrt (2 * a)) ^ N)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (((Real.pi / a) * ∑ j : Fin N, (m j : ℝ) * x j : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * (((Real.pi / a) * ∑ j : Fin N, (k j : ℝ) * x j : ℝ) : ℂ)))) := by
          push_cast; ring
      _ = _ := by rw [hsq]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_pi_prod_Ioo ha (fun j t => Complex.exp (Complex.I * ((((m j - k j : ℤ) : ℝ) * Real.pi / a * t : ℝ) : ℂ)))
      (fun _ => by fun_prop)]
  simp_rw [integral_exp_I_int_Ioo ha]
  by_cases hkm : k = m
  · subst hkm
    simp only [sub_self, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hne : ((2 : ℂ) * (a : ℂ)) ^ N ≠ 0 :=
      pow_ne_zero N (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'))
    push_cast
    exact inv_mul_cancel₀ hne
  · rw [if_neg hkm]
    have hex : ∃ j : Fin N, m j - k j ≠ 0 := by
      by_contra hall; push Not at hall
      exact hkm (funext fun j => (sub_eq_zero.mp (hall j)).symm)
    obtain ⟨j₀, hj₀⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀), mul_zero]

/-- Completeness of the Fourier orthonormal basis on `(-a, a)^N` via Stone–Weierstrass on `Fin N → Circle`
and our $N$-dimensional du Bois-Reymond lemma. -/
private lemma fourierMode_orthogonal_eq_bot {N : ℕ} {a : ℝ} (ha : 0 < a) :
    (Submodule.span ℂ (Set.range (fourierMode (N := N) a)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  have hinner0 : ∀ k : Fin N → ℤ, @inner ℂ (L2_Box N a) _ (fourierMode a k) g = 0 := fun k =>
    (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.subset_span ⟨k, rfl⟩)
  -- Define monomials E k on the compact torus X = Fin N → Circle
  let X := Fin N → Circle
  let E : (Fin N → ℤ) → C(X, ℂ) := fun k =>
    ⟨fun z => ∏ j : Fin N, ((z j : ℂ) ^ (k j)),
      continuous_finsetProd _ fun j _ =>
        Continuous.zpow₀ (continuous_subtype_val.comp (continuous_apply j)) (k j)
          (fun z => Or.inl (Circle.coe_ne_zero (z j)))⟩
  have hE_zero : E 0 = 1 := by ext z; simp [E]
  have hE_mul : ∀ k m : Fin N → ℤ, E k * E m = E (k + m) := fun k m => by
    ext z; simp only [ContinuousMap.mul_apply, E, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply]
    refine Finset.prod_congr rfl fun j _ => (zpow_add₀ (Circle.coe_ne_zero (z j)) (k j) (m j)).symm
  have hE_star : ∀ k : Fin N → ℤ, star (E k) = E (-k) := fun k => by
    ext z; simp only [ContinuousMap.star_apply, E, ContinuousMap.coe_mk, star_prod, Pi.neg_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hconj_inv : (starRingEnd ℂ) (z j : ℂ) = (z j : ℂ)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
    rw [Complex.star_def, map_zpow₀, hconj_inv, inv_zpow, zpow_neg]
  let A_alg : StarSubalgebra ℂ C(X, ℂ) :=
    { carrier := (Submodule.span ℂ (Set.range E) : Set C(X, ℂ))
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun c => by
        have h1 : algebraMap ℂ C(X, ℂ) c = c • E 0 := by ext z; simp [E]
        rw [h1]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
      mul_mem' := by
        intro f₁ f₂ hf₁ hf₂
        induction hf₁ using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨k, rfl⟩
          induction hf₂ using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨m, rfl⟩
            rw [hE_mul]
            exact Submodule.subset_span ⟨k + m, rfl⟩
          | zero => simp
          | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
          | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
        | zero => simp
        | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
      star_mem' := by
        intro f hf
        induction hf using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨k, rfl⟩
          rw [hE_star]
          exact Submodule.subset_span ⟨-k, rfl⟩
        | zero => simp
        | add x₁ x₂ _ _ ih₁ ih₂ => rw [star_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul c x _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star c) ih }
  have hsep : A_alg.SeparatesPoints := by
    intro z w hne
    have hex : ∃ j : Fin N, z j ≠ w j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨E (Pi.single j₀ (1 : ℤ)), ⟨E (Pi.single j₀ (1 : ℤ)), Submodule.subset_span ⟨Pi.single j₀ (1 : ℤ), rfl⟩, rfl⟩, ?_⟩
    have hval : ∀ u : X, E (Pi.single j₀ (1 : ℤ)) u = (u j₀ : ℂ) := fun u => by
      change (∏ j : Fin N, ((u j : ℂ) ^ ((Pi.single j₀ (1 : ℤ) : Fin N → ℤ) j))) = (u j₀ : ℂ)
      rw [Finset.prod_eq_single j₀]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    rw [hval z, hval w]
    exact fun heq => hj₀ (Subtype.ext heq)
  have hdense : A_alg.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A_alg hsep
  -- Embedding q : RN N → Fin N → Circle
  let q : RN N → X := fun x j => Circle.exp (Real.pi / a * x j)
  have hq_cont : Continuous q := continuous_pi fun j => Circle.exp.continuous.comp (continuous_const.mul (continuous_apply j))
  have hE_orth : ∀ k : Fin N → ℤ, ∫ x in boxSet N a, (g : RN N → ℂ) x * E k (q x) = 0 := by
    intro k
    have h0 := hinner0 (-k)
    rw [L2.inner_def] at h0
    have hae : (fun x => @inner ℂ ℂ _ ((fourierMode a (-k) : RN N → ℂ) x) ((g : RN N → ℂ) x)) =ᵐ[μBox N a]
        fun x => (((Real.sqrt (2 * a)) ^ N)⁻¹ : ℝ) * ((g : RN N → ℂ) x * E k (q x)) := by
      filter_upwards [fourierMode_coeFn a (-k)] with x hk
      rw [hk]
      unfold fourierModeFun
      simp only [RCLike.inner_apply, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
        Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg, neg_neg]
      have hE_eq : E k (q x) = Complex.exp (Complex.I * (((Real.pi / a) * ∑ j : Fin N, (k j : ℝ) * x j : ℝ) : ℂ)) := by
        change (∏ j : Fin N, ((Circle.exp (Real.pi / a * x j) : ℂ) ^ (k j))) = _
        have h1 : ∀ j : Fin N, (Circle.exp (Real.pi / a * x j) : ℂ) ^ (k j) =
            Complex.exp (Complex.I * (((Real.pi / a) * ((k j : ℝ) * x j) : ℝ) : ℂ)) := fun j => by
          rw [Circle.coe_exp, ← Complex.exp_int_mul]
          congr 1; push_cast; ring
        simp_rw [h1, ← Complex.exp_sum]
        congr 1
        rw [← Finset.mul_sum]; congr 1
        push_cast; rw [Finset.mul_sum]
      rw [hE_eq]; ring
    rw [integral_congr_ae hae, integral_const_mul] at h0
    have hc_ne : ((((Real.sqrt (2 * a)) ^ N)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero N (Real.sqrt_pos.mpr (by linarith)).ne'))
    exact (mul_eq_zero.mp h0).resolve_left hc_ne
  -- Every P ∈ A_alg integrates to 0 against g on boxSet N a
  have : IsFiniteMeasure (μBox N a) := isFiniteMeasure_μBox N a
  have hg_int : IntegrableOn (g : RN N → ℂ) (boxSet N a) volume := (Lp.memLp g).integrable one_le_two
  have hP_orth : ∀ P : C(X, ℂ), P ∈ A_alg → ∫ x in boxSet N a, (g : RN N → ℂ) x * P (q x) = 0 := by
    intro P hP
    change P ∈ Submodule.span ℂ (Set.range E) at hP
    induction hP using Submodule.span_induction with
    | mem F hF => rcases hF with ⟨k, rfl⟩; exact hE_orth k
    | zero => simp
    | add F₁ F₂ _ _ ih₁ ih₂ =>
      have hi : ∀ F : C(X, ℂ), IntegrableOn (fun x => (g : RN N → ℂ) x * F (q x)) (boxSet N a) volume := fun F => by
        refine (hg_int.norm.const_mul ‖F‖).mono'
          ((Lp.aestronglyMeasurable g).mul (F.continuous.comp hq_cont).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm F (q x)) (norm_nonneg _)
      have hadd : (fun x => (g : RN N → ℂ) x * (F₁ + F₂) (q x)) =
          fun x => (g : RN N → ℂ) x * F₁ (q x) + (g : RN N → ℂ) x * F₂ (q x) := by
        ext x; simp [mul_add]
      rw [hadd, integral_add (hi F₁) (hi F₂), ih₁, ih₂, add_zero]
    | smul c F _ ih =>
      have hsm : (fun x => (g : RN N → ℂ) x * (c • F) (q x)) =
          fun x => c * ((g : RN N → ℂ) x * F (q x)) := by
        ext x; simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring
      rw [hsm, integral_const_mul, ih, mul_zero]
  -- By density of A_alg, EVERY F ∈ C(X, ℂ) integrates to 0 against g on boxSet N a
  have hF_orth : ∀ F : C(X, ℂ), ∫ x in boxSet N a, (g : RN N → ℂ) x * F (q x) = 0 := by
    intro F
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    let M : ℝ := (∫ x in boxSet N a, ‖(g : RN N → ℂ) x‖) + 1
    have hM : 0 < M := by
      dsimp [M]
      have hnn : 0 ≤ ∫ x in boxSet N a, ‖(g : RN N → ℂ) x‖ :=
        integral_nonneg (f := fun x => ‖(g : RN N → ℂ) x‖) fun x => norm_nonneg _
      linarith
    have hmem : F ∈ closure (A_alg : Set C(X, ℂ)) := by
      have : F ∈ (A_alg.topologicalClosure : Set C(X, ℂ)) := by rw [hdense]; trivial
      exact this
    obtain ⟨P, hP_mem, hP_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / M) (div_pos hε hM)
    have hdiff_eq : (∫ x in boxSet N a, (g : RN N → ℂ) x * F (q x)) =
        ∫ x in boxSet N a, (g : RN N → ℂ) x * (F (q x) - P (q x)) := by
      have hi : ∀ H : C(X, ℂ), IntegrableOn (fun x => (g : RN N → ℂ) x * H (q x)) (boxSet N a) volume := fun H => by
        refine (hg_int.norm.const_mul ‖H‖).mono'
          ((Lp.aestronglyMeasurable g).mul (H.continuous.comp hq_cont).aestronglyMeasurable)
          (ae_of_all _ fun x => ?_)
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm H (q x)) (norm_nonneg _)
      have hsub : (fun x => (g : RN N → ℂ) x * (F (q x) - P (q x))) =
          fun x => (g : RN N → ℂ) x * F (q x) - (g : RN N → ℂ) x * P (q x) := by ext x; ring
      rw [hsub, integral_sub (hi F) (hi P), hP_orth P hP_mem, sub_zero]
    rw [hdiff_eq]
    have hle : ‖∫ x in boxSet N a, (g : RN N → ℂ) x * (F (q x) - P (q x))‖ ≤
        (ε / M) * ∫ x in boxSet N a, ‖(g : RN N → ℂ) x‖ := by
      calc ‖∫ x in boxSet N a, (g : RN N → ℂ) x * (F (q x) - P (q x))‖
        ≤ ∫ x in boxSet N a, ‖(g : RN N → ℂ) x * (F (q x) - P (q x))‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ x in boxSet N a, (ε / M) * ‖(g : RN N → ℂ) x‖ := by
          refine integral_mono_ae ?_ (hg_int.norm.const_mul (ε / M)) (ae_of_all _ fun x => ?_)
          · refine (hg_int.norm.const_mul ‖F - P‖).mono'
              (((Lp.aestronglyMeasurable g).mul ((F - P).continuous.comp hq_cont).aestronglyMeasurable).norm)
              (ae_of_all _ fun x => ?_)
            rw [norm_norm, norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (F - P) (q x)) (norm_nonneg _)
          · dsimp only; rw [norm_mul, mul_comm]
            have hd : ‖F (q x) - P (q x)‖ ≤ ε / M :=
              (ContinuousMap.norm_coe_le_norm (F - P) (q x)).trans (by simpa [dist_eq_norm] using hP_dist.le)
            exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
        _ = (ε / M) * ∫ x in boxSet N a, ‖(g : RN N → ℂ) x‖ := integral_const_mul _ _
    have hlt : (ε / M) * ∫ x in boxSet N a, ‖(g : RN N → ℂ) x‖ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hM]
      dsimp [M]; nlinarith
    exact hle.trans hlt
  -- Apply du Bois-Reymond on boxSet N a by descending every φ ∈ C_c^∞(boxSet N a) to C(X, ℂ)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 (μBox N a)).symm
  refine ae_eq_zero_of_forall_testFun_box _ _ hg_int fun φ hφ hsupp => ?_
  -- Construct continuous descent F_φ : C(X, ℂ) via Complex.arg on Circle \ {-1}
  let invq : X → RN N := fun z j => (a / Real.pi) * Complex.arg (z j : ℂ)
  let Ffun : X → ℂ := fun z => if ∀ j : Fin N, (z j : ℂ) ≠ -1 then φ (invq z) else 0
  have hinv_q : ∀ x ∈ boxSet N a, (∀ j : Fin N, (q x j : ℂ) ≠ -1) ∧ invq (q x) = x := by
    intro x hx
    have hθ : ∀ j : Fin N, -Real.pi < Real.pi / a * x j ∧ Real.pi / a * x j < Real.pi := fun j => by
      have hj := hx j trivial
      have hpi : 0 < Real.pi := Real.pi_pos
      constructor
      · rw [div_mul_eq_mul_div, lt_div_iff₀ ha]; nlinarith [hj.1]
      · rw [div_mul_eq_mul_div, div_lt_iff₀ ha]; nlinarith [hj.2]
    refine ⟨fun j hneg => ?_, funext fun j => ?_⟩
    · have harg : Complex.arg (q x j : ℂ) = Real.pi / a * x j := by
        dsimp [q]
        rw [Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨(hθ j).1, (hθ j).2.le⟩
      rw [hneg, Complex.arg_neg_one] at harg
      linarith [(hθ j).2]
    · dsimp [invq, q]
      rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨(hθ j).1, (hθ j).2.le⟩]
      field_simp [ha.ne', Real.pi_ne_zero]
  have hF_cont : Continuous Ffun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : ∀ j : Fin N, (z j : ℂ) ≠ -1
    · -- On the open set U₁ = {w | ∀ j, (w j : ℂ) ≠ -1}, Ffun agrees with φ ∘ invq (continuous!)
      let U₁ : Set X := {w : X | ∀ j : Fin N, (w j : ℂ) ≠ -1}
      have hU₁_open : IsOpen U₁ := by
        have hU₁_eq : U₁ = ⋂ j : Fin N, (fun w : X => (w j : ℂ)) ⁻¹' {c : ℂ | c ≠ -1} := by
          ext w; simp [U₁]
        rw [hU₁_eq]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_ne.preimage (continuous_subtype_val.comp (continuous_apply j : Continuous fun w : X => w j))
      have hU₁_mem : U₁ ∈ 𝓝 z := hU₁_open.mem_nhds hz
      have hinv_contAt : ContinuousAt invq z := by
        refine continuousAt_pi.mpr fun j => ContinuousAt.mul continuousAt_const ?_
        have hslit : (z j : ℂ) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          by_cases him : (z j : ℂ).im = 0
          · left
            have hnorm1 : ‖(z j : ℂ)‖ = 1 := Circle.norm_coe (z j)
            have hre_sq : (z j : ℂ).re ^ 2 = 1 := by
              have hns : (z j : ℂ).re ^ 2 + (z j : ℂ).im ^ 2 = 1 := by
                have := Complex.normSq_eq_norm_sq (z j : ℂ)
                rw [hnorm1, one_pow, Complex.normSq_apply] at this
                linarith
              rw [him, zero_pow two_ne_zero, add_zero] at hns; exact hns
            have hre_or : (z j : ℂ).re = 1 ∨ (z j : ℂ).re = -1 := sq_eq_one_iff.mp hre_sq
            rcases hre_or with h1 | hm1
            · linarith
            · exfalso; exact hz j (Complex.ext hm1 (by simpa using him))
          · right; exact him
        exact (Complex.continuousAt_arg hslit).comp (f := fun w : X => (w j : ℂ))
          (continuous_subtype_val.comp (continuous_apply j : Continuous fun w : X => w j)).continuousAt
      have hev : Ffun =ᶠ[𝓝 z] fun w => φ (invq w) := by
        filter_upwards [hU₁_mem] with w hw
        dsimp [U₁] at hw; dsimp [Ffun]; rw [if_pos hw]
      exact ((hφ.1.continuous.continuousAt.comp hinv_contAt)).congr hev.symm
    · -- On the open complement of the compact set q '' tsupport φ, Ffun = 0 identically!
      let K : Set X := q '' tsupport φ
      have hK_closed : IsClosed K := (hφ.2.image hq_cont).isClosed
      have hz_notK : z ∉ K := by
        rintro ⟨x, hx, rfl⟩
        exact hz (hinv_q x (hsupp hx)).1
      have hU₂_mem : Kᶜ ∈ 𝓝 z := hK_closed.isOpen_compl.mem_nhds hz_notK
      have hev : Ffun =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hU₂_mem] with w hw
        dsimp [Ffun]
        split_ifs with h1
        · by_contra hne
          have hmem_supp : invq w ∈ tsupport φ := subset_tsupport φ hne
          have hq_inv : q (invq w) = w := by
            ext j
            dsimp [q, invq]
            have hdiv : Real.pi / a * (a / Real.pi * Complex.arg (w j : ℂ)) = Complex.arg (w j : ℂ) := by
              field_simp [ha.ne', Real.pi_ne_zero]
            rw [hdiv]
            have h1w := Complex.norm_mul_exp_arg_mul_I (w j : ℂ)
            rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1w
            exact h1w
          exact hw ⟨invq w, hmem_supp, hq_inv⟩
        · rfl
      exact continuousAt_const.congr hev.symm
  have h0 := hF_orth ⟨Ffun, hF_cont⟩
  have hcongr : (∫ x in boxSet N a, (g : RN N → ℂ) x * Ffun (q x)) =
      ∫ x in boxSet N a, (g : RN N → ℂ) x * φ x := by
    refine setIntegral_congr_fun (boxSet_measurable N a) fun x hx => ?_
    obtain ⟨h1, h2⟩ := hinv_q x hx
    dsimp [Ffun]; rw [if_pos h1, h2]
  change (∫ x in boxSet N a, (g : RN N → ℂ) x * φ x) = 0
  rw [← hcongr]
  exact h0

private noncomputable def boxFourierBasis {N : ℕ} {a : ℝ} (ha : 0 < a) :
    HilbertBasis (Fin N → ℤ) ℂ (L2_Box N a) :=
  HilbertBasis.mkOfOrthogonalEqBot (fourierMode_orthonormal ha) (fourierMode_orthogonal_eq_bot ha)

/-- Cutoff function `χ_L(x) = ∏ j, bump(x j)` equal to `1` on `[-L, L]^N` and supported in `[-3L/2, 3L/2]^N`. -/
private noncomputable def boxCutoff {N : ℕ} {L : ℝ} (hL : 0 < L) : RN N → ℝ :=
  let b : ContDiffBump (0 : ℝ) := ⟨L, 3 * L / 2, hL, by linarith⟩
  fun x => ∏ j : Fin N, b (x j)

private lemma boxCutoff_props {N : ℕ} {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ (⊤ : ℕ∞) (boxCutoff (N := N) hL) ∧
    HasCompactSupport (boxCutoff (N := N) hL) ∧
    tsupport (boxCutoff (N := N) hL) ⊆ boxSet N (2 * L) ∧
    (∀ x : RN N, 0 ≤ boxCutoff hL x ∧ boxCutoff hL x ≤ 1) ∧
    (∀ x ∈ boxSet N L, boxCutoff hL x = 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨L, 3 * L / 2, hL, by linarith⟩
  refine ⟨contDiff_finset_prod' Finset.univ (fun j (x : RN N) => b (x j))
    fun j _ => b.contDiff.comp (contDiff_apply ℝ ℝ j), ?_, ?_, ?_, ?_⟩
  · have hsub : Function.support (boxCutoff (N := N) hL) ⊆ Set.univ.pi (fun _ => Set.Icc (-(3 * L / 2)) (3 * L / 2)) := by
      intro x hx j _
      rw [Function.mem_support] at hx
      have hne : b (x j) ≠ 0 := fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hmem : x j ∈ Metric.closedBall (0 : ℝ) (3 * L / 2) := b.tsupport_eq ▸ subset_tsupport _ hne
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
      exact hmem
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun _ => isCompact_Icc) hsub
  · have hcl : tsupport (boxCutoff (N := N) hL) ⊆ Set.univ.pi (fun _ => Set.Icc (-(3 * L / 2)) (3 * L / 2)) := by
      refine closure_minimal (fun x hx j _ => ?_) (isClosed_set_pi fun _ _ => isClosed_Icc)
      rw [Function.mem_support] at hx
      have hne : b (x j) ≠ 0 := fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hmem : x j ∈ Metric.closedBall (0 : ℝ) (3 * L / 2) := b.tsupport_eq ▸ subset_tsupport _ hne
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hmem
      exact hmem
    exact hcl.trans fun x hx j _ => ⟨by linarith [(hx j trivial).1], by linarith [(hx j trivial).2]⟩
  · intro x
    exact ⟨Finset.prod_nonneg fun _ _ => b.nonneg,
      Finset.prod_le_one (fun _ _ => b.nonneg) (fun _ _ => b.le_one)⟩
  · intro x hx
    refine Finset.prod_eq_one fun j _ => b.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    exact ⟨(hx j trivial).1.le, (hx j trivial).2.le⟩

/-! ### Section 4: Compactness of the resolvent `resolventCLM` -/

/-- Lift an element of `L2_Box N a` to `L2_RN N` by zero-extension outside `boxSet N a`. -/
private noncomputable def extendBox {N : ℕ} (a : ℝ) (w : L2_Box N a) : L2_RN N :=
  ((memLp_indicator_iff_restrict (boxSet_measurable N a)).mpr (Lp.memLp w)).toLp
    ((boxSet N a).indicator (w : RN N → ℂ))

private lemma extendBox_coeFn {N : ℕ} (a : ℝ) (w : L2_Box N a) :
    (extendBox a w : RN N → ℂ) =ᵐ[volume] (boxSet N a).indicator (w : RN N → ℂ) :=
  MemLp.coeFn_toLp _

private lemma extendBox_norm_eq {N : ℕ} (a : ℝ) (w : L2_Box N a) :
    ‖extendBox a w‖ = ‖w‖ := by
  have hsq : ‖extendBox a w‖ ^ 2 = ‖w‖ ^ 2 := by
    have h1 : ‖extendBox a w‖ ^ 2 = (@inner ℂ (L2_RN N) _ (extendBox a w) (extendBox a w)).re :=
      (inner_self_re_eq_norm_sq _).symm
    have h2 : ‖w‖ ^ 2 = (@inner ℂ (L2_Box N a) _ w w).re := (inner_self_re_eq_norm_sq _).symm
    rw [h1, h2, L2.inner_def, L2.inner_def]
    congr 1
    have hae : (fun x => @inner ℂ ℂ _ ((extendBox a w : RN N → ℂ) x) ((extendBox a w : RN N → ℂ) x)) =ᵐ[volume]
        (boxSet N a).indicator (fun x => @inner ℂ ℂ _ ((w : RN N → ℂ) x) ((w : RN N → ℂ) x)) :=
      (extendBox_coeFn a w).mono fun x hx => by
        dsimp only; rw [hx]
        by_cases hmem : x ∈ boxSet N a <;> simp [hmem]
    rw [integral_congr_ae hae, integral_indicator (boxSet_measurable N a)]
  nlinarith [norm_nonneg (extendBox a w), norm_nonneg w]

private lemma extendBox_add {N : ℕ} (a : ℝ) (w₁ w₂ : L2_Box N a) :
    extendBox a (w₁ + w₂) = extendBox a w₁ + extendBox a w₂ := by
  apply Lp.ext
  have hae : (boxSet N a).indicator ((w₁ + w₂ : L2_Box N a) : RN N → ℂ) =ᵐ[volume]
      fun x => (boxSet N a).indicator (w₁ : RN N → ℂ) x + (boxSet N a).indicator (w₂ : RN N → ℂ) x := by
    have h1 := (ae_restrict_iff' (boxSet_measurable N a)).mp (Lp.coeFn_add w₁ w₂)
    filter_upwards [h1] with x hx
    by_cases hmem : x ∈ boxSet N a
    · simp only [Set.indicator_of_mem hmem]; rw [hx hmem, Pi.add_apply]
    · simp [Set.indicator_of_notMem hmem]
  filter_upwards [extendBox_coeFn a (w₁ + w₂), Lp.coeFn_add (extendBox a w₁) (extendBox a w₂),
    extendBox_coeFn a w₁, extendBox_coeFn a w₂, hae] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5]

private lemma extendBox_smul {N : ℕ} (a : ℝ) (c : ℂ) (w : L2_Box N a) :
    extendBox a (c • w) = c • extendBox a w := by
  apply Lp.ext
  have hae : (boxSet N a).indicator ((c • w : L2_Box N a) : RN N → ℂ) =ᵐ[volume]
      fun x => c • (boxSet N a).indicator (w : RN N → ℂ) x := by
    have h1 := (ae_restrict_iff' (boxSet_measurable N a)).mp (Lp.coeFn_smul c w)
    filter_upwards [h1] with x hx
    by_cases hmem : x ∈ boxSet N a
    · simp only [Set.indicator_of_mem hmem]; rw [hx hmem, Pi.smul_apply]
    · simp [Set.indicator_of_notMem hmem]
  filter_upwards [extendBox_coeFn a (c • w), Lp.coeFn_smul c (extendBox a w),
    extendBox_coeFn a w, hae] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4]

private lemma extendBox_sub {N : ℕ} (a : ℝ) (w₁ w₂ : L2_Box N a) :
    extendBox a (w₁ - w₂) = extendBox a w₁ - extendBox a w₂ := by
  have := extendBox_add a w₁ ((-1 : ℂ) • w₂)
  rw [extendBox_smul] at this
  simpa [sub_eq_add_neg, neg_one_smul] using this

private lemma hilbertBasis_hasSum_sq_norm_inner {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis ι ℂ E) (w : E) :
    HasSum (fun i : ι => ‖@inner ℂ E _ (b i) w‖ ^ 2) (‖w‖ ^ 2) := by
  have h1 : HasSum (fun i : ι => @inner ℂ E _ w (b.repr w i • b i)) (@inner ℂ E _ w w) :=
    (innerSL ℂ w).hasSum (b.hasSum_repr w)
  have h2 := Complex.reCLM.hasSum h1
  rw [Complex.reCLM_apply, inner_self_re_eq_norm_sq] at h2
  refine h2.congr_fun fun i => ?_
  rw [Complex.reCLM_apply, inner_smul_right, HilbertBasis.repr_apply_apply,
    ← inner_conj_symm (b i) w, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re, RCLike.norm_conj]

private lemma l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (z : Lp ℂ 2 μ) : ‖z‖ ^ 2 = ∫ x : α, ‖(z : α → ℂ) x‖ ^ 2 ∂μ := by
  have hs : ‖z‖ ^ 2 = (@inner ℂ (Lp ℂ 2 μ) _ z z).re := (inner_self_re_eq_norm_sq z).symm
  rw [hs, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (l2_integrable_inner z z)]
  congr 1; ext x
  simp only [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

private lemma cutoffL2_memLp {N : ℕ} {L : ℝ} (hL : 0 < L) (u : L2_RN N) :
    MemLp (fun x : RN N => ((boxCutoff hL x : ℝ) : ℂ) * (u : RN N → ℂ) x) 2 (μBox N (2 * L)) := by
  obtain ⟨hχ_cd, _, _, hχ_bd, _⟩ := boxCutoff_props (N := N) hL
  refine ((Lp.memLp u).restrict (boxSet N (2 * L))).mono
    ((Complex.ofRealCLM.continuous.comp hχ_cd.continuous).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u).restrict) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_bd x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd x).2

private noncomputable def cutoffL2 {N : ℕ} {L : ℝ} (hL : 0 < L) (u : L2_RN N) : L2_Box N (2 * L) :=
  (cutoffL2_memLp hL u).toLp (fun x : RN N => ((boxCutoff hL x : ℝ) : ℂ) * (u : RN N → ℂ) x)

private lemma cutoffL2_coeFn {N : ℕ} {L : ℝ} (hL : 0 < L) (u : L2_RN N) :
    (cutoffL2 hL u : RN N → ℂ) =ᵐ[μBox N (2 * L)]
      fun x => ((boxCutoff hL x : ℝ) : ℂ) * (u : RN N → ℂ) x :=
  (cutoffL2_memLp hL u).coeFn_toLp

private lemma cutoffL2_norm_le {N : ℕ} {L : ℝ} (hL : 0 < L) (u : L2_RN N) :
    ‖cutoffL2 hL u‖ ≤ ‖u‖ := by
  obtain ⟨hχ_cd, _, _, hχ_bd, _⟩ := boxCutoff_props (N := N) hL
  have hsq : ‖cutoffL2 hL u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
    have hae : (fun x => ‖(cutoffL2 hL u : RN N → ℂ) x‖ ^ 2) =ᵐ[μBox N (2 * L)]
        fun x => (boxCutoff hL x) ^ 2 * ‖(u : RN N → ℂ) x‖ ^ 2 :=
      (cutoffL2_coeFn hL u).mono fun x hx => by
        dsimp only; rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_bd x).1, mul_pow]
    rw [integral_congr_ae hae]
    have hu2_int : Integrable (fun x => ‖(u : RN N → ℂ) x‖ ^ 2) volume :=
      memLp_two_integrable_norm_sq (Lp.memLp u)
    calc
      (∫ x in boxSet N (2 * L), (boxCutoff hL x) ^ 2 * ‖(u : RN N → ℂ) x‖ ^ 2)
        ≤ ∫ x in boxSet N (2 * L), ‖(u : RN N → ℂ) x‖ ^ 2 := by
          refine integral_mono_ae ?_ hu2_int.integrableOn (ae_of_all _ fun x => ?_)
          · refine hu2_int.integrableOn.mono'
              (((hχ_cd.continuous.pow 2).aestronglyMeasurable).mul hu2_int.integrableOn.aestronglyMeasurable)
              (ae_of_all _ fun x => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            have hχsq : (boxCutoff hL x) ^ 2 ≤ 1 := by nlinarith [(hχ_bd x).1, (hχ_bd x).2]
            exact mul_le_of_le_one_left (sq_nonneg _) hχsq
          · have hχsq : (boxCutoff hL x) ^ 2 ≤ 1 := by nlinarith [(hχ_bd x).1, (hχ_bd x).2]
            exact mul_le_of_le_one_left (sq_nonneg _) hχsq
      _ ≤ ∫ x : RN N, ‖(u : RN N → ℂ) x‖ ^ 2 :=
          setIntegral_le_integral hu2_int (ae_of_all _ fun _ => sq_nonneg _)
  nlinarith [norm_nonneg (cutoffL2 hL u), norm_nonneg u]

private lemma cutoffL2_tail_bound {N : ℕ} {V : RN N → ℝ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hV_nn : ∀ x, 0 ≤ V x) (hV_out : ∀ x, x ∉ boxSet N L → (16 / ε ^ 2 : ℝ) ≤ V x)
    {u : L2_RN N} (hu_Vmem : HasSqrtVMul V u) (hu_V : ‖sqrtVMul V u‖ ^ 2 ≤ 1) :
    ‖u - extendBox (2 * L) (cutoffL2 hL u)‖ ≤ ε / 4 := by
  obtain ⟨_, _, hχ_supp, hχ_bd, hχ_one⟩ := boxCutoff_props (N := N) hL
  let a : ℝ := 2 * L
  let w := cutoffL2 hL u
  have hsq : ‖u - extendBox a w‖ ^ 2 ≤ (ε / 4) ^ 2 := by
    have h4 : (∫ x : RN N, V x * ‖(u : RN N → ℂ) x‖ ^ 2) = ‖sqrtVMul V u‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral (sqrtVMul V u)]
      refine integral_congr_ae ((sqrtVMul_coeFn hu_Vmem).mono fun x hx => ?_)
      dsimp only; rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hV_nn x)]
    have hw_ae_all : ∀ᵐ x ∂volume, (extendBox a w : RN N → ℂ) x =
        ((boxCutoff hL x : ℝ) : ℂ) * (u : RN N → ℂ) x := by
      have h1 := (ae_restrict_iff' (boxSet_measurable N a)).mp (cutoffL2_coeFn hL u)
      filter_upwards [extendBox_coeFn a w, h1] with x he hw'
      rw [he]
      by_cases hmem : x ∈ boxSet N a
      · rw [Set.indicator_of_mem hmem, hw' hmem]
      · rw [Set.indicator_of_notMem hmem]
        have hχ0 : boxCutoff hL x = 0 := by
          by_contra hne; exact hmem (hχ_supp (subset_tsupport _ hne))
        simp [hχ0]
    have hpt_ae : ∀ᵐ x ∂volume, ‖((u - extendBox a w : L2_RN N) : RN N → ℂ) x‖ ^ 2 ≤
        (ε ^ 2 / 16) * (V x * ‖(u : RN N → ℂ) x‖ ^ 2) := by
      filter_upwards [Lp.coeFn_sub u (extendBox a w), hw_ae_all] with x hsub hwx
      rw [hsub, Pi.sub_apply, hwx]
      have hfac : (u : RN N → ℂ) x - ((boxCutoff hL x : ℝ) : ℂ) * (u : RN N → ℂ) x =
          (((1 - boxCutoff hL x : ℝ) : ℂ)) * (u : RN N → ℂ) x := by push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(hχ_bd x).2]), mul_pow]
      by_cases hxL : x ∈ boxSet N L
      · rw [hχ_one x hxL, sub_self, zero_pow two_ne_zero, zero_mul]
        exact mul_nonneg (by positivity) (mul_nonneg (hV_nn x) (sq_nonneg _))
      · have hVge := hV_out x hxL
        have h1χ : (1 - boxCutoff hL x) ^ 2 ≤ 1 := by nlinarith [(hχ_bd x).1, (hχ_bd x).2]
        have hεV : 1 ≤ (ε ^ 2 / 16) * V x := by
          have h1 := mul_le_mul_of_nonneg_left hVge (by positivity : (0 : ℝ) ≤ ε ^ 2 / 16)
          have heq : (ε ^ 2 / 16) * (16 / ε ^ 2) = 1 := by field_simp [hε.ne']
          linarith
        calc
          (1 - boxCutoff hL x) ^ 2 * ‖(u : RN N → ℂ) x‖ ^ 2
            ≤ 1 * ‖(u : RN N → ℂ) x‖ ^ 2 := mul_le_mul_of_nonneg_right h1χ (sq_nonneg _)
          _ ≤ ((ε ^ 2 / 16) * V x) * ‖(u : RN N → ℂ) x‖ ^ 2 := mul_le_mul_of_nonneg_right hεV (sq_nonneg _)
          _ = (ε ^ 2 / 16) * (V x * ‖(u : RN N → ℂ) x‖ ^ 2) := by ring
    have hiV : Integrable (fun x => V x * ‖(u : RN N → ℂ) x‖ ^ 2) volume := by
      refine (memLp_two_integrable_norm_sq (Lp.memLp (sqrtVMul V u))).congr ?_
      filter_upwards [sqrtVMul_coeFn hu_Vmem] with x hx
      rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (hV_nn x)]
    have hle_int := integral_mono_ae (memLp_two_integrable_norm_sq (Lp.memLp (u - extendBox a w)))
      (hiV.const_mul (ε ^ 2 / 16)) hpt_ae
    rw [← l2_norm_sq_eq_integral, integral_const_mul, h4] at hle_int
    nlinarith [hu_V]
  nlinarith [norm_nonneg (u - extendBox a w)]

private lemma mag_fourier_coeff_decay {N : ℕ} {A : RN N → RN N} {L MA Mχ : ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hL : 0 < L) (hMA_nn : 0 ≤ MA) (hMχ_nn : 0 ≤ Mχ)
    (hA_bd : ∀ x ∈ boxSet N (2 * L), ∀ j : Fin N, |A x j| ≤ MA)
    (hχ'_bd : ∀ j : Fin N, ∀ x ∈ boxSet N (2 * L), |fderiv ℝ (boxCutoff hL) x (Pi.single j 1)| ≤ Mχ)
    {u : L2_RN N} (j : Fin N) (hu_wd : ∃ v, HasMagWeakDeriv A j u v) :
    ∃ g : L2_Box N (2 * L),
      ‖g‖ ^ 2 ≤ 2 * ‖magWeakDeriv A j u‖ ^ 2 + 2 * (MA + Mχ) ^ 2 * ‖u‖ ^ 2 ∧
      ∀ k : Fin N → ℤ,
        (Complex.I * (((Real.pi / (2 * L)) * (k j : ℝ) : ℝ) : ℂ)) *
          @inner ℂ (L2_Box N (2 * L)) _ (boxFourierBasis (by linarith : 0 < 2 * L) k) (cutoffL2 hL u) =
        @inner ℂ (L2_Box N (2 * L)) _ (boxFourierBasis (by linarith : 0 < 2 * L) k) g := by
  let a : ℝ := 2 * L
  have ha : 0 < a := by positivity
  let χ : RN N → ℝ := boxCutoff hL
  obtain ⟨hχ_cd, hχ_cs, hχ_supp, hχ_bd, _⟩ := boxCutoff_props (N := N) hL
  have hχ'_cd : Continuous (fun x => fderiv ℝ χ x (Pi.single j 1)) := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ χ) := by
      rw [contDiff_infty]; intro n
      exact (contDiff_infty.mp hχ_cd (n + 1)).fderiv_right le_rfl
    exact (hf.clm_apply contDiff_const).continuous
  let gfun : RN N → ℂ := fun x =>
    ((χ x : ℝ) : ℂ) * (magWeakDeriv A j u : RN N → ℂ) x +
    (Complex.I * (A x j : ℂ) * ((χ x : ℝ) : ℂ) + ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ)) * (u : RN N → ℂ) x
  have hcoeff_bd : ∀ x ∈ boxSet N a,
      ‖Complex.I * (A x j : ℂ) * ((χ x : ℝ) : ℂ) + ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ)‖ ≤ MA + Mχ := by
    intro x hx
    calc
      ‖Complex.I * (A x j : ℂ) * ((χ x : ℝ) : ℂ) + ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ)‖
        ≤ ‖Complex.I * (A x j : ℂ) * ((χ x : ℝ) : ℂ)‖ + ‖((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |A x j| * χ x + |fderiv ℝ χ x (Pi.single j 1)| := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (hχ_bd x).1, Real.norm_eq_abs]
      _ ≤ MA * 1 + Mχ := add_le_add (mul_le_mul (hA_bd x hx j) (hχ_bd x).2 (hχ_bd x).1 hMA_nn) (hχ'_bd j x hx)
      _ = MA + Mχ := by ring
  have hg_memLp : MemLp gfun 2 (μBox N a) := by
    have h1 : MemLp (fun x => ((χ x : ℝ) : ℂ) * (magWeakDeriv A j u : RN N → ℂ) x) 2 (μBox N a) := by
      refine ((Lp.memLp (magWeakDeriv A j u)).restrict (boxSet N a)).mono
        ((Complex.ofRealCLM.continuous.comp hχ_cd.continuous).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (magWeakDeriv A j u)).restrict) (ae_of_all _ fun x => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_bd x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd x).2
    have h2 : MemLp (fun x => (Complex.I * (A x j : ℂ) * ((χ x : ℝ) : ℂ) +
        ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ)) * (u : RN N → ℂ) x) 2 (μBox N a) := by
      have hcont_c : Continuous (fun x => Complex.I * (A x j : ℂ) * ((χ x : ℝ) : ℂ) +
          ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ)) :=
        ((continuous_const.mul (Complex.ofRealCLM.continuous.comp ((continuous_apply j).comp hA.continuous))).mul
          (Complex.ofRealCLM.continuous.comp hχ_cd.continuous)).add (Complex.ofRealCLM.continuous.comp hχ'_cd)
      refine (((Lp.memLp u).restrict (boxSet N a)).const_mul ((MA + Mχ : ℝ) : ℂ)).mono
        (hcont_c.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).restrict) ?_
      refine (ae_restrict_iff' (boxSet_measurable N a)).mpr (ae_of_all _ fun x hx => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (add_nonneg hMA_nn hMχ_nn)]
      exact mul_le_mul_of_nonneg_right (hcoeff_bd x hx) (norm_nonneg _)
    exact h1.add h2
  let g : L2_Box N a := hg_memLp.toLp gfun
  refine ⟨g, ?_, fun k => ?_⟩
  · have h1 : ‖g‖ ^ 2 = ∫ x in boxSet N a, ‖gfun x‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral g]
      exact integral_congr_ae (hg_memLp.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
    rw [h1]
    have hpt : ∀ x ∈ boxSet N a, ‖gfun x‖ ^ 2 ≤
        2 * ‖(magWeakDeriv A j u : RN N → ℂ) x‖ ^ 2 + 2 * (MA + Mχ) ^ 2 * ‖(u : RN N → ℂ) x‖ ^ 2 := by
      intro x hx
      have htri : ‖gfun x‖ ≤ ‖(magWeakDeriv A j u : RN N → ℂ) x‖ + (MA + Mχ) * ‖(u : RN N → ℂ) x‖ := by
        dsimp [gfun]
        calc
          ‖_ + _‖
            ≤ ‖((χ x : ℝ) : ℂ) * (magWeakDeriv A j u : RN N → ℂ) x‖ +
                ‖(Complex.I * (A x j : ℂ) * ((χ x : ℝ) : ℂ) + ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ)) *
                  (u : RN N → ℂ) x‖ := norm_add_le _ _
          _ ≤ ‖(magWeakDeriv A j u : RN N → ℂ) x‖ + (MA + Mχ) * ‖(u : RN N → ℂ) x‖ := by
              apply add_le_add
              · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_bd x).1]
                exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bd x).2
              · rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hcoeff_bd x hx) (norm_nonneg _)
      have hsq := sq_le_sq' (by linarith [norm_nonneg (gfun x)]) htri
      nlinarith [sq_nonneg (‖(magWeakDeriv A j u : RN N → ℂ) x‖ - (MA + Mχ) * ‖(u : RN N → ℂ) x‖)]
    have hiD : Integrable (fun x => ‖(magWeakDeriv A j u : RN N → ℂ) x‖ ^ 2) volume :=
      memLp_two_integrable_norm_sq (Lp.memLp (magWeakDeriv A j u))
    have hiU : Integrable (fun x => ‖(u : RN N → ℂ) x‖ ^ 2) volume := memLp_two_integrable_norm_sq (Lp.memLp u)
    have hg2_int : Integrable (fun x => ‖gfun x‖ ^ 2) (μBox N a) := memLp_two_integrable_norm_sq hg_memLp
    have hrhs_int : Integrable (fun x => 2 * ‖(magWeakDeriv A j u : RN N → ℂ) x‖ ^ 2 +
        2 * (MA + Mχ) ^ 2 * ‖(u : RN N → ℂ) x‖ ^ 2) volume :=
      (hiD.const_mul 2).add (hiU.const_mul (2 * (MA + Mχ) ^ 2))
    calc
      (∫ x in boxSet N a, ‖gfun x‖ ^ 2)
        ≤ ∫ x in boxSet N a, (2 * ‖(magWeakDeriv A j u : RN N → ℂ) x‖ ^ 2 +
            2 * (MA + Mχ) ^ 2 * ‖(u : RN N → ℂ) x‖ ^ 2) :=
          integral_mono_ae hg2_int hrhs_int.integrableOn
            ((ae_restrict_iff' (boxSet_measurable N a)).mpr (ae_of_all _ hpt))
      _ ≤ ∫ x : RN N, (2 * ‖(magWeakDeriv A j u : RN N → ℂ) x‖ ^ 2 +
            2 * (MA + Mχ) ^ 2 * ‖(u : RN N → ℂ) x‖ ^ 2) :=
          setIntegral_le_integral hrhs_int (ae_of_all _ fun _ => by positivity)
      _ = 2 * ‖magWeakDeriv A j u‖ ^ 2 + 2 * (MA + Mχ) ^ 2 * ‖u‖ ^ 2 := by
          rw [integral_add (hiD.const_mul 2) (hiU.const_mul _), integral_const_mul, integral_const_mul,
            ← l2_norm_sq_eq_integral, ← l2_norm_sq_eq_integral]
  · let ekc : RN N → ℂ := fun x => star (fourierModeFun a k x)
    let φk : RN N → ℂ := fun x => ((χ x : ℝ) : ℂ) * ekc x
    have hekc_cd : ContDiff ℝ (⊤ : ℕ∞) ekc := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fourierModeFun a k) := by
        unfold fourierModeFun
        have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : RN N =>
            Complex.I * (((Real.pi / a) * ∑ i : Fin N, (k i : ℝ) * x i : ℝ) : ℂ)) :=
          contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
            (contDiff_const.mul (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i))))
        exact contDiff_const.mul (Complex.contDiff_exp.comp hlin)
      exact Complex.conjCLE.contDiff.comp h1
    have hφk_test : IsTestFun N φk :=
      ⟨(Complex.ofRealCLM.contDiff.comp hχ_cd).mul hekc_cd,
        (hχ_cs.comp_left Complex.ofReal_zero).mul_right⟩
    have hfd_φk : ∀ x : RN N,
        fderiv ℝ φk x (Pi.single j 1) =
        ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ) * ekc x -
        (Complex.I * (((Real.pi / a) * (k j : ℝ) : ℝ) : ℂ)) * φk x := by
      intro x
      let γ : ℝ → RN N := fun t => x + t • Pi.single j (1 : ℝ)
      have hγ0 : γ 0 = x := by simp [γ]
      have hγ : HasDerivAt γ (Pi.single j (1 : ℝ)) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add x
        rw [one_smul] at h1
        exact h1
      have hd_lhs : HasDerivAt (fun t => φk (γ t)) (fderiv ℝ φk x (Pi.single j 1)) 0 := by
        have h := (hφk_test.1.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
        rwa [hγ0] at h
      have hd_χ : HasDerivAt (fun t => ((χ (γ t) : ℝ) : ℂ)) ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ) 0 := by
        have h := (hχ_cd.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
        rw [hγ0] at h
        exact h.ofReal_comp
      have hsum_γ : ∀ t : ℝ, (∑ i : Fin N, (k i : ℝ) * (γ t i)) =
          (∑ i : Fin N, (k i : ℝ) * x i) + (k j : ℝ) * t := fun t => by
        have hpt : ∀ i : Fin N, (k i : ℝ) * (γ t i) =
            (k i : ℝ) * x i + (k i : ℝ) * (t * (Pi.single j (1 : ℝ) : RN N) i) := fun i => by
          dsimp [γ]; ring
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      let c₀ : ℝ := (Real.pi / a) * ∑ i : Fin N, (k i : ℝ) * x i
      let ω : ℝ := (Real.pi / a) * (k j : ℝ)
      have hekc_γ : ∀ t : ℝ, ekc (γ t) = ((((Real.sqrt (2 * a)) ^ N)⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((c₀ + ω * t : ℝ) : ℂ))) := fun t => by
        dsimp [ekc, fourierModeFun, c₀, ω]
        simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, neg_mul]
        congr 2; congr 1; congr 1
        rw [hsum_γ t]; push_cast; ring
      have hd_arg : HasDerivAt (fun t : ℝ => -Complex.I * (((c₀ + ω * t : ℝ) : ℂ))) (-Complex.I * (ω : ℂ)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => c₀ + ω * t) ω 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ω).const_add c₀
        simpa using hlin.ofReal_comp.const_mul (-Complex.I)
      have hd_ekc : HasDerivAt (fun t => ekc (γ t))
          (((((Real.sqrt (2 * a)) ^ N)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (c₀ : ℂ)) * (-Complex.I * (ω : ℂ)))) 0 := by
        have h := (hd_arg.cexp).const_mul ((((Real.sqrt (2 * a)) ^ N)⁻¹ : ℝ) : ℂ)
        simp only [mul_zero, add_zero] at h
        exact h.congr_of_eventuallyEq (Eventually.of_forall hekc_γ)
      have hd_rhs := hd_χ.mul hd_ekc
      have heq := hd_lhs.unique hd_rhs
      have hekc0 : ekc x = ((((Real.sqrt (2 * a)) ^ N)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (c₀ : ℂ)) := by
        simpa [hγ0] using hekc_γ 0
      rw [heq, hγ0]
      dsimp [φk]
      rw [hekc0]
      dsimp [ω]
      ring
    have hwd := hasMagWeakDeriv_magWeakDeriv hu_wd φk hφk_test
    have hrestrict : ∀ F : RN N → ℂ, (∀ x, x ∉ boxSet N a → F x = 0) →
        (∫ x : RN N, F x) = ∫ x in boxSet N a, F x := fun F hF => by
      rw [← integral_indicator (boxSet_measurable N a)]
      congr 1; ext x
      by_cases hx : x ∈ boxSet N a
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hF x hx]
    have hχ_out : ∀ x, x ∉ boxSet N a → χ x = 0 ∧ fderiv ℝ χ x (Pi.single j 1) = 0 := by
      intro x hx
      have hnot : x ∉ tsupport χ := fun h => hx (hχ_supp h)
      have hzero : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hfd : fderiv ℝ χ x = 0 := by rw [hzero.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      exact ⟨by simpa using hzero.eq_of_nhds, by simp [hfd]⟩
    have hL_eq : (∫ x : RN N, (magWeakDeriv A j u : RN N → ℂ) x * φk x) =
        ∫ x in boxSet N a, (magWeakDeriv A j u : RN N → ℂ) x * φk x :=
      hrestrict _ fun x hx => by simp [φk, (hχ_out x hx).1]
    have hR_eq : (∫ x : RN N, (u : RN N → ℂ) x * (-fderiv ℝ φk x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φk x)) =
        ∫ x in boxSet N a, (u : RN N → ℂ) x * (-fderiv ℝ φk x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φk x) :=
      hrestrict _ fun x hx => by
        rw [hfd_φk x, (hχ_out x hx).2]; simp [φk, (hχ_out x hx).1]
    rw [hL_eq, hR_eq] at hwd
    have hb_eq : boxFourierBasis ha k = fourierMode a k :=
      congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (fourierMode_orthonormal ha) (fourierMode_orthogonal_eq_bot ha)) k
    have hinner_w : @inner ℂ (L2_Box N a) _ (boxFourierBasis ha k) (cutoffL2 hL u) =
        ∫ x in boxSet N a, ekc x * (((χ x : ℝ) : ℂ) * (u : RN N → ℂ) x) := by
      rw [hb_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [fourierMode_coeFn a k, cutoffL2_coeFn hL u] with x hk hwx
      rw [hk, hwx]; simp [RCLike.inner_apply, ekc, χ, mul_comm]
    have hinner_g : @inner ℂ (L2_Box N a) _ (boxFourierBasis ha k) g =
        ∫ x in boxSet N a, ekc x * gfun x := by
      rw [hb_eq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [fourierMode_coeFn a k, hg_memLp.coeFn_toLp] with x hk hgx
      rw [hk, hgx]; simp [RCLike.inner_apply, ekc, mul_comm]
    rw [hinner_w, hinner_g, ← integral_const_mul]
    have hekc_memLp : MemLp ekc 2 (μBox N a) := by
      have : IsFiniteMeasure (μBox N a) := isFiniteMeasure_μBox N a
      refine MemLp.of_bound hekc_cd.continuous.aestronglyMeasurable
        |((Real.sqrt (2 * a)) ^ N)⁻¹| (ae_of_all _ fun x => ?_)
      dsimp [ekc, fourierModeFun]
      rw [RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hi_L : Integrable (fun x => (magWeakDeriv A j u : RN N → ℂ) x * φk x) (μBox N a) :=
      ((Lp.memLp (magWeakDeriv A j u)).restrict (boxSet N a)).integrable_mul
        ((Lp.memLp (ofTestFun φk hφk_test)).restrict (boxSet N a)) |>.congr
        ((ae_restrict_iff' (boxSet_measurable N a)).mpr
          ((ofTestFun_coeFn φk hφk_test).mono fun x hx _ => by dsimp only; rw [Pi.mul_apply, hx]))
    have hi_g : Integrable (fun x => ekc x * gfun x) (μBox N a) :=
      hekc_memLp.integrable_mul hg_memLp
    have hi_w : Integrable (fun x => (Complex.I * (((Real.pi / a) * (k j : ℝ) : ℝ) : ℂ)) *
        (ekc x * (((χ x : ℝ) : ℂ) * (u : RN N → ℂ) x))) (μBox N a) :=
      (hekc_memLp.integrable_mul (cutoffL2_memLp hL u)).const_mul _
    have hsub_eq : (fun x => (Complex.I * (((Real.pi / a) * (k j : ℝ) : ℝ) : ℂ)) *
          (ekc x * (((χ x : ℝ) : ℂ) * (u : RN N → ℂ) x)) - ekc x * gfun x) =
        fun x => (u : RN N → ℂ) x * (-fderiv ℝ φk x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φk x) -
          (magWeakDeriv A j u : RN N → ℂ) x * φk x := by
      ext x; rw [hfd_φk x]; dsimp [gfun, φk]; ring
    have hdiff0 : (∫ x in boxSet N a, ((Complex.I * (((Real.pi / a) * (k j : ℝ) : ℝ) : ℂ)) *
        (ekc x * (((χ x : ℝ) : ℂ) * (u : RN N → ℂ) x)) - ekc x * gfun x)) = 0 := by
      rw [hsub_eq]
      have hi_R : Integrable (fun x => (u : RN N → ℂ) x *
          (-fderiv ℝ φk x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φk x)) (μBox N a) := by
        have htest_rhs := isTestFun_magRHS hA j hφk_test
        exact ((Lp.memLp u).restrict (boxSet N a)).integrable_mul
          ((Lp.memLp (ofTestFun _ htest_rhs)).restrict (boxSet N a)) |>.congr
          ((ae_restrict_iff' (boxSet_measurable N a)).mpr
            ((ofTestFun_coeFn _ htest_rhs).mono fun x hx _ => by dsimp only; rw [Pi.mul_apply, hx]))
      rw [integral_sub hi_R hi_L, hwd, sub_self]
    rw [integral_sub hi_w hi_g] at hdiff0
    exact sub_eq_zero.mp hdiff0

private lemma fourier_proj_approx {N : ℕ} {a ε C_grad : ℝ} (ha : 0 < a) (hε : 0 < ε)
    {K : ℕ} (hK_pos : (0 : ℝ) < (K : ℝ))
    (hK_bound : (a / (Real.pi * (K : ℝ))) ^ 2 * C_grad ≤ (ε / 4) ^ 2)
    (w : L2_Box N a) (gj : Fin N → L2_Box N a)
    (hsum_gj_le : ∑ j : Fin N, ‖gj j‖ ^ 2 ≤ C_grad)
    (hgj_eq : ∀ (j : Fin N) (k : Fin N → ℤ),
      (Complex.I * (((Real.pi / a) * (k j : ℝ) : ℝ) : ℂ)) *
        @inner ℂ (L2_Box N a) _ (boxFourierBasis ha k) w =
      @inner ℂ (L2_Box N a) _ (boxFourierBasis ha k) (gj j)) :
    let b := boxFourierBasis (N := N) ha
    let SK : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N => Finset.Icc (-(K : ℤ)) (K : ℤ)
    let Pw : L2_Box N a := ∑ k ∈ SK, (@inner ℂ (L2_Box N a) _ (b k) w) • b k
    ‖w - Pw‖ ≤ ε / 4 ∧ ‖Pw‖ ≤ ‖w‖ := by
  intro b SK Pw
  have hPw_inner : ∀ k : Fin N → ℤ,
      @inner ℂ (L2_Box N a) _ (b k) (w - Pw) =
      if k ∈ SK then 0 else @inner ℂ (L2_Box N a) _ (b k) w := by
    intro k
    rw [inner_sub_right, inner_sum]
    have hsum_k : (∑ m ∈ SK, @inner ℂ (L2_Box N a) _ (b k) ((@inner ℂ (L2_Box N a) _ (b m) w) • b m)) =
        if k ∈ SK then @inner ℂ (L2_Box N a) _ (b k) w else 0 := by
      simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    rw [hsum_k]
    split_ifs <;> simp
  have herr_sum : HasSum (fun k : Fin N → ℤ => if k ∈ SK then (0 : ℝ) else ‖@inner ℂ (L2_Box N a) _ (b k) w‖ ^ 2)
      (‖w - Pw‖ ^ 2) := by
    have h := hilbertBasis_hasSum_sq_norm_inner b (w - Pw)
    refine h.congr_fun fun k => ?_
    rw [hPw_inner k]; split_ifs <;> simp
  have hsum_gj : HasSum (fun k : Fin N → ℤ => (a / (Real.pi * (K : ℝ))) ^ 2 *
      ∑ j : Fin N, ‖@inner ℂ (L2_Box N a) _ (b k) (gj j)‖ ^ 2)
      ((a / (Real.pi * (K : ℝ))) ^ 2 * ∑ j : Fin N, ‖gj j‖ ^ 2) :=
    (hasSum_sum fun j _ => hilbertBasis_hasSum_sq_norm_inner b (gj j)).mul_left _
  have hpt_le : ∀ k : Fin N → ℤ,
      (if k ∈ SK then (0 : ℝ) else ‖@inner ℂ (L2_Box N a) _ (b k) w‖ ^ 2) ≤
      (a / (Real.pi * (K : ℝ))) ^ 2 * ∑ j : Fin N, ‖@inner ℂ (L2_Box N a) _ (b k) (gj j)‖ ^ 2 := by
    intro k
    by_cases hk : k ∈ SK
    · rw [if_pos hk]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · rw [if_neg hk]
      have hex : ∃ j : Fin N, (K : ℤ) < |k j| := by
        by_contra hall; push Not at hall
        apply hk
        simp only [SK, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j; exact abs_le.mp (hall j)
      obtain ⟨j₀, hj₀⟩ := hex
      have hkj_ge : (K : ℝ) ≤ |(k j₀ : ℝ)| := by
        have : (K : ℤ) ≤ |k j₀| := hj₀.le
        exact_mod_cast this
      have h1 := congrArg norm (hgj_eq j₀ k)
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (div_pos Real.pi_pos ha)] at h1
      have h2 : (Real.pi / a * (K : ℝ)) * ‖@inner ℂ (L2_Box N a) _ (b k) w‖ ≤
          ‖@inner ℂ (L2_Box N a) _ (b k) (gj j₀)‖ := by
        rw [← h1]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkj_ge (div_nonneg Real.pi_pos.le ha.le)) (norm_nonneg _)
      have h3 : ‖@inner ℂ (L2_Box N a) _ (b k) w‖ ≤
          (a / (Real.pi * (K : ℝ))) * ‖@inner ℂ (L2_Box N a) _ (b k) (gj j₀)‖ := by
        have hpos : 0 < Real.pi / a * (K : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
        have hinv : (Real.pi / a * (K : ℝ))⁻¹ = a / (Real.pi * (K : ℝ)) := by
          field_simp [ha.ne', Real.pi_ne_zero, hK_pos.ne']
        rwa [hinv] at hmul
      have hsq := sq_le_sq' (by linarith [norm_nonneg (@inner ℂ (L2_Box N a) _ (b k) w)]) h3
      rw [mul_pow] at hsq
      have hjle : ‖@inner ℂ (L2_Box N a) _ (b k) (gj j₀)‖ ^ 2 ≤
          ∑ j : Fin N, ‖@inner ℂ (L2_Box N a) _ (b k) (gj j)‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ‖@inner ℂ (L2_Box N a) _ (b k) (gj j)‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
      exact hsq.trans (mul_le_mul_of_nonneg_left hjle (sq_nonneg _))
  have hsq_err : ‖w - Pw‖ ^ 2 ≤ (ε / 4) ^ 2 :=
    (hasSum_le hpt_le herr_sum hsum_gj).trans
      ((mul_le_mul_of_nonneg_left hsum_gj_le (sq_nonneg _)).trans hK_bound)
  have hPw_sq : ‖Pw‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hparseval := hilbertBasis_hasSum_sq_norm_inner b w
    have hPw_s : ‖Pw‖ ^ 2 = ∑ k ∈ SK, ‖@inner ℂ (L2_Box N a) _ (b k) w‖ ^ 2 := by
      rw [← inner_self_re_eq_norm_sq Pw]
      dsimp [Pw]
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Complex.re_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos hk, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hPw_s]
    exact sum_le_hasSum SK (fun _ _ => sq_nonneg _) hparseval
  exact ⟨by nlinarith [norm_nonneg (w - Pw)], by nlinarith [norm_nonneg Pw, norm_nonneg w]⟩

private lemma extendBox_sum {N : ℕ} (a : ℝ) (s : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (f : (Fin N → ℤ) → L2_Box N a) :
    extendBox a (∑ k ∈ s, c k • f k) = ∑ k ∈ s, c k • extendBox a (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.ext
    refine (extendBox_coeFn a 0).trans ?_
    have h1 := (ae_restrict_iff' (boxSet_measurable N a)).mp (Lp.coeFn_zero ℂ 2 (μBox N a))
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 volume] with x hx1 hx2
    rw [hx2, Pi.zero_apply]
    by_cases hmem : x ∈ boxSet N a
    · rw [Set.indicator_of_mem hmem, hx1 hmem, Pi.zero_apply]
    · rw [Set.indicator_of_notMem hmem]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, extendBox_add, extendBox_smul, ih, Finset.sum_insert hk]

/-- Compactness of `resolventCLM`: the image of the closed unit ball is totally bounded. -/
private lemma resolventCLM_totallyBounded {N : ℕ} {A : RN N → RN N} {V : RN N → ℝ}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hV_nn : ∀ x : RN N, 0 ≤ V x)
    (hV_inf : Tendsto V (cocompact (RN N)) atTop) :
    TotallyBounded (resolventCLM (V := V) hA '' Metric.closedBall 0 1) := by
  let R := resolventCLM (V := V) hA
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hev_V : ∀ᶠ x in cocompact (RN N), (16 / ε ^ 2 : ℝ) ≤ V x :=
    hV_inf.eventually (eventually_ge_atTop (16 / ε ^ 2))
  obtain ⟨K_comp, hK_comp, hK_V⟩ := Filter.mem_cocompact.mp hev_V
  obtain ⟨L₀, hL₀⟩ := hK_comp.isBounded.subset_closedBall (0 : RN N)
  let L : ℝ := max L₀ 1 + 1
  have hL : 0 < L := by positivity
  have hV_out : ∀ x : RN N, x ∉ boxSet N L → (16 / ε ^ 2 : ℝ) ≤ V x := by
    intro x hx
    apply hK_V
    intro hxK
    have hcb := hL₀ hxK
    rw [Metric.mem_closedBall, dist_zero_right] at hcb
    apply hx
    intro j _
    have hj : |x j| ≤ ‖x‖ := Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j
    rw [abs_le] at hj
    have hL0 : L₀ ≤ max L₀ 1 := le_max_left _ _
    dsimp [L]
    exact ⟨by linarith, by linarith⟩
  let a : ℝ := 2 * L
  have ha : 0 < a := by positivity
  obtain ⟨hχ_cd, _, _, _, _⟩ := boxCutoff_props (N := N) hL
  have hcompact_a : IsCompact (Set.univ.pi fun _ : Fin N => Set.Icc (-a) a) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨MA0, hMA0⟩ := hcompact_a.exists_bound_of_continuousOn hA.continuous.continuousOn
  let MA : ℝ := max MA0 0
  have hMA_nn : 0 ≤ MA := le_max_right _ _
  have hA_bd : ∀ x ∈ boxSet N a, ∀ j : Fin N, |A x j| ≤ MA := fun x hx j => by
    have hmem : x ∈ Set.univ.pi fun _ : Fin N => Set.Icc (-a) a :=
      fun i _ => ⟨(hx i trivial).1.le, (hx i trivial).2.le⟩
    exact (Real.norm_eq_abs (A x j) ▸ norm_le_pi_norm (A x) j).trans ((hMA0 x hmem).trans (le_max_left _ _))
  have hχ'_cd : ∀ j : Fin N, Continuous (fun x => fderiv ℝ (boxCutoff (N := N) hL) x (Pi.single j 1)) := fun j => by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (boxCutoff (N := N) hL)) := by
      rw [contDiff_infty]; intro n
      exact (contDiff_infty.mp hχ_cd (n + 1)).fderiv_right le_rfl
    exact (hf.clm_apply contDiff_const).continuous
  have hMχ_ex : ∃ Mχ : ℝ, 0 ≤ Mχ ∧
      ∀ j : Fin N, ∀ x ∈ boxSet N a, |fderiv ℝ (boxCutoff hL) x (Pi.single j 1)| ≤ Mχ := by
    choose mj hmj using fun j : Fin N =>
      hcompact_a.exists_bound_of_continuousOn (hχ'_cd j).continuousOn
    refine ⟨∑ j : Fin N, max (mj j) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _, fun j x hx => ?_⟩
    have hmem : x ∈ Set.univ.pi fun _ : Fin N => Set.Icc (-a) a :=
      fun i _ => ⟨(hx i trivial).1.le, (hx i trivial).2.le⟩
    have h1 : |fderiv ℝ (boxCutoff hL) x (Pi.single j 1)| ≤ max (mj j) 0 :=
      (Real.norm_eq_abs _ ▸ hmj j x hmem).trans (le_max_left _ _)
    exact h1.trans (Finset.single_le_sum (f := fun i => max (mj i) 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ j))
  obtain ⟨Mχ, hMχ_nn, hχ'_bd⟩ := hMχ_ex
  let b := boxFourierBasis (N := N) ha
  let C_grad : ℝ := 4 + 2 * (N : ℝ) * (MA + Mχ) ^ 2
  have hC_grad_nn : 0 ≤ C_grad := by positivity
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((4 * a / (Real.pi * ε)) * Real.sqrt C_grad)
  let K : ℕ := max K0 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp [K]; positivity
  have hK_bound : (a / (Real.pi * (K : ℝ))) ^ 2 * C_grad ≤ (ε / 4) ^ 2 := by
    have h1 : (4 * a / (Real.pi * ε)) * Real.sqrt C_grad < (K : ℝ) :=
      lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 1)
    have h2 : a * Real.sqrt C_grad / (Real.pi * (K : ℝ)) ≤ ε / 4 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi * (K : ℝ))]
      have h3 : (4 * a / (Real.pi * ε)) * Real.sqrt C_grad * (Real.pi * ε) < (K : ℝ) * (Real.pi * ε) :=
        mul_lt_mul_of_pos_right h1 (by positivity)
      have hL_eq : (4 * a / (Real.pi * ε)) * Real.sqrt C_grad * (Real.pi * ε) = 4 * (a * Real.sqrt C_grad) := by
        field_simp [Real.pi_ne_zero, hε.ne']
      linarith
    have hnn : 0 ≤ a * Real.sqrt C_grad / (Real.pi * (K : ℝ)) := by positivity
    have hsq := sq_le_sq' (by linarith) h2
    have heq : (a * Real.sqrt C_grad / (Real.pi * (K : ℝ))) ^ 2 = (a / (Real.pi * (K : ℝ))) ^ 2 * C_grad := by
      rw [div_pow, mul_pow, Real.sq_sqrt hC_grad_nn, div_pow]; ring
    linarith
  let SK : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N => Finset.Icc (-(K : ℤ)) (K : ℤ)
  let V_fin : Submodule ℂ (L2_RN N) := Submodule.span ℂ ((fun k => extendBox a (b k)) '' (SK : Set (Fin N → ℤ)))
  have hV_fd : FiniteDimensional ℂ V_fin :=
    FiniteDimensional.span_of_finite ℂ ((SK.finite_toSet).image _)
  have happrox : ∀ f ∈ Metric.closedBall (0 : L2_RN N) 1,
      ∃ y : L2_RN N, y ∈ V_fin ∧ ‖y‖ ≤ 1 ∧ ‖R f - y‖ ≤ ε / 2 := by
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    let u := R f
    obtain ⟨hu_dom, _, hu_en⟩ := resolventCLM_spec (V := V) hA f
    have hf_sq : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
    have hu_norm : ‖u‖ ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ j : Fin N, ‖magWeakDeriv A j u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have : ‖u‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖sqrtVMul V u‖]
      nlinarith [norm_nonneg u]
    have hu_grad : ∑ j : Fin N, ‖magWeakDeriv A j u‖ ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖sqrtVMul V u‖]
    have hu_V : ‖sqrtVMul V u‖ ^ 2 ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ j : Fin N, ‖magWeakDeriv A j u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith [sq_nonneg ‖u‖]
    let w : L2_Box N a := cutoffL2 hL u
    have hw_norm : ‖w‖ ≤ 1 := (cutoffL2_norm_le hL u).trans hu_norm
    have htail : ‖u - extendBox a w‖ ≤ ε / 4 :=
      cutoffL2_tail_bound hL hε hV_nn hV_out hu_dom.2 hu_V
    choose gj hgj_norm hgj_eq using fun j : Fin N =>
      mag_fourier_coeff_decay hA hL hMA_nn hMχ_nn hA_bd hχ'_bd j (hu_dom.1 j)
    have hsum_gj_le : ∑ j : Fin N, ‖gj j‖ ^ 2 ≤ C_grad := by
      calc
        ∑ j : Fin N, ‖gj j‖ ^ 2
          ≤ ∑ j : Fin N, (2 * ‖magWeakDeriv A j u‖ ^ 2 + 2 * (MA + Mχ) ^ 2 * ‖u‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hgj_norm j
        _ = 2 * (∑ j : Fin N, ‖magWeakDeriv A j u‖ ^ 2) + (N : ℝ) * (2 * (MA + Mχ) ^ 2 * ‖u‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 2 * 2 + (N : ℝ) * (2 * (MA + Mχ) ^ 2 * 1) := by
            have hu_sq : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
            have h1 : 2 * (MA + Mχ) ^ 2 * ‖u‖ ^ 2 ≤ 2 * (MA + Mχ) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hu_sq (by positivity)
            nlinarith [Nat.cast_nonneg (α := ℝ) N]
        _ = C_grad := by dsimp [C_grad]; ring
    obtain ⟨hPw_err, hPw_norm⟩ := fourier_proj_approx ha hε hK_pos hK_bound w gj hsum_gj_le hgj_eq
    let Pw : L2_Box N a := ∑ k ∈ SK, (@inner ℂ (L2_Box N a) _ (b k) w) • b k
    let y : L2_RN N := extendBox a Pw
    have hy_mem : y ∈ V_fin := by
      dsimp [y, Pw]
      rw [extendBox_sum]
      exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    have hy_norm : ‖y‖ ≤ 1 := by
      rw [show ‖y‖ = ‖Pw‖ from extendBox_norm_eq a Pw]
      exact hPw_norm.trans hw_norm
    have hy_dist : ‖u - y‖ ≤ ε / 2 := by
      have h1 : ‖extendBox a w - y‖ = ‖w - Pw‖ := by
        dsimp [y]; rw [← extendBox_sub, extendBox_norm_eq]
      have htri : ‖u - y‖ ≤ ‖u - extendBox a w‖ + ‖extendBox a w - y‖ := by
        have : u - y = (u - extendBox a w) + (extendBox a w - y) := by abel
        rw [this]; exact norm_add_le _ _
      linarith
    exact ⟨y, hy_mem, hy_norm, hy_dist⟩
  have hball_compact : IsCompact (Metric.closedBall (0 : V_fin) 1) := isCompact_closedBall _ _
  have hball_tb : TotallyBounded (Subtype.val '' Metric.closedBall (0 : V_fin) 1) :=
    (hball_compact.image continuous_subtype_val).totallyBounded
  obtain ⟨t, ht_fin, ht_cov⟩ := (Metric.totallyBounded_iff.mp hball_tb) (ε / 2) (by linarith)
  refine ⟨t, ht_fin, fun z hz => ?_⟩
  rcases hz with ⟨f, hf, rfl⟩
  obtain ⟨y, hy_mem, hy_norm, hy_dist⟩ := happrox f hf
  have hy_in : y ∈ Subtype.val '' Metric.closedBall (0 : V_fin) 1 :=
    ⟨⟨y, hy_mem⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm, rfl⟩
  have hcov := ht_cov hy_in
  simp only [Set.mem_iUnion, Metric.mem_ball] at hcov ⊢
  obtain ⟨c, hc_mem, hc_dist⟩ := hcov
  refine ⟨c, hc_mem, ?_⟩
  calc
    dist (R f) c
      ≤ dist (R f) y + dist y c := dist_triangle _ _ _
    _ = ‖R f - y‖ + dist y c := by rw [dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hy_dist hc_dist
    _ = ε := by ring

/-! ### Section 5: Spectral theorem for compact self-adjoint strictly positive operators -/

/-- On any closed nontrivial `R`-invariant subspace `M` of a complex Hilbert space `E`,
a compact self-adjoint strictly positive operator `R` achieves its numerical radius `μ > 0`
at a unit eigenvector `e ∈ M`. -/
private lemma exists_max_eigenvector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {R : E →L[ℂ] E}
    (hsa : ∀ u v : E, @inner ℂ E _ (R u) v = @inner ℂ E _ u (R v))
    (hpos : ∀ u : E, u ≠ 0 → 0 < (@inner ℂ E _ (R u) u).re)
    (hnorm : ∀ u : E, ‖R u‖ ≤ ‖u‖)
    (hcomp : TotallyBounded (R '' Metric.closedBall 0 1))
    {M : Submodule ℂ E} (hM_closed : IsClosed (M : Set E)) (hM_inv : ∀ u ∈ M, R u ∈ M)
    (hM_ne : ∃ u ∈ M, u ≠ 0) :
    ∃ (e : E) (μ : ℝ), e ∈ M ∧ ‖e‖ = 1 ∧ 0 < μ ∧ μ ≤ 1 ∧ R e = (μ : ℂ) • e ∧
      ∀ u ∈ M, (@inner ℂ E _ (R u) u).re ≤ μ * ‖u‖ ^ 2 := by
  have hnonneg : ∀ u : E, 0 ≤ (@inner ℂ E _ (R u) u).re := fun u => by
    by_cases h0 : u = 0
    · subst h0; simp
    · exact (hpos u h0).le
  let S : Set ℝ := { r : ℝ | ∃ u ∈ M, ‖u‖ = 1 ∧ r = (@inner ℂ E _ (R u) u).re }
  have hS_ne : S.Nonempty := by
    obtain ⟨u₀, hu₀M, hu₀ne⟩ := hM_ne
    let e₀ : E := ((‖u₀‖ : ℂ)⁻¹) • u₀
    refine ⟨(@inner ℂ E _ (R e₀) e₀).re, e₀, M.smul_mem _ hu₀M, ?_, rfl⟩
    dsimp [e₀]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀ne)]
  have hS_bdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro r ⟨u, _, hu1, rfl⟩
    calc (@inner ℂ E _ (R u) u).re ≤ ‖@inner ℂ E _ (R u) u‖ := Complex.re_le_norm _
      _ ≤ ‖R u‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right (hnorm u) (norm_nonneg u)
      _ = 1 := by rw [hu1]; norm_num
  let μ : ℝ := sSup S
  have hμ_pos : 0 < μ := by
    obtain ⟨u₀, hu₀M, hu₀ne⟩ := hM_ne
    let e₀ : E := ((‖u₀‖ : ℂ)⁻¹) • u₀
    have he₀_norm : ‖e₀‖ = 1 := by
      dsimp [e₀]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u₀),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀ne)]
    have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
    exact lt_of_lt_of_le (hpos e₀ he₀_ne) (le_csSup hS_bdd ⟨e₀, M.smul_mem _ hu₀M, he₀_norm, rfl⟩)
  have hμ_le1 : μ ≤ 1 := csSup_le hS_ne (fun r hr => by
    rcases hr with ⟨u, _, hu1, rfl⟩
    calc (@inner ℂ E _ (R u) u).re ≤ ‖@inner ℂ E _ (R u) u‖ := Complex.re_le_norm _
      _ ≤ ‖R u‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right (hnorm u) (norm_nonneg u)
      _ = 1 := by rw [hu1]; norm_num)
  have hRayleigh : ∀ u ∈ M, (@inner ℂ E _ (R u) u).re ≤ μ * ‖u‖ ^ 2 := by
    intro u hu
    by_cases h0 : u = 0
    · subst h0; simp
    · let e₀ : E := ((‖u‖ : ℂ)⁻¹) • u
      have he₀_norm : ‖e₀‖ = 1 := by
        dsimp [e₀]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
      have h1 : (@inner ℂ E _ (R e₀) e₀).re ≤ μ :=
        le_csSup hS_bdd ⟨e₀, M.smul_mem _ hu, he₀_norm, rfl⟩
      have h2 : (@inner ℂ E _ (R e₀) e₀).re = (@inner ℂ E _ (R u) u).re / ‖u‖ ^ 2 := by
        dsimp [e₀]
        rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
          map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          ← sq, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, inv_mul_eq_div]
      rw [h2, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h0))] at h1
      exact h1
  -- Key 3-line bound: ‖R u‖ ≤ μ * ‖u‖ for all u ∈ M!
  have hR_le_μ : ∀ u ∈ M, ‖R u‖ ≤ μ * ‖u‖ := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp
    · let v := R u
      by_cases hv0 : v = 0
      · dsimp [v] at hv0; rw [hv0, norm_zero]; positivity
      · let t : ℝ := ‖v‖ / ‖u‖
        have ht : 0 < t := div_pos (norm_pos_iff.mpr hv0) (norm_pos_iff.mpr hu0)
        have hvM : v ∈ M := hM_inv u hu
        have hplus := hRayleigh ((t : ℂ) • u + v) (M.add_mem (M.smul_mem _ hu) hvM)
        have hminus := hnonneg ((t : ℂ) • u - v)
        have hpol : (@inner ℂ E _ (R ((t : ℂ) • u + v)) ((t : ℂ) • u + v)).re -
            (@inner ℂ E _ (R ((t : ℂ) • u - v)) ((t : ℂ) • u - v)).re = 4 * t * ‖v‖ ^ 2 := by
          have h1 : @inner ℂ E _ (R ((t : ℂ) • u + v)) ((t : ℂ) • u + v) -
              @inner ℂ E _ (R ((t : ℂ) • u - v)) ((t : ℂ) • u - v) =
              (2 * (t : ℂ)) * @inner ℂ E _ (R u) v + (2 * (t : ℂ)) * @inner ℂ E _ (R v) u := by
            simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
              inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
            ring
          have h2 : @inner ℂ E _ (R v) u = @inner ℂ E _ v (R u) := hsa v u
          have h3 : @inner ℂ E _ (R u) v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
            change @inner ℂ E _ v v = _; rw [inner_self_eq_norm_sq_to_K]; simp
          rw [h2, show @inner ℂ E _ v (R u) = ((‖v‖ ^ 2 : ℝ) : ℂ) from h3] at h1
          have hre := congrArg Complex.re h1
          rw [Complex.sub_re] at hre
          rw [hre]
          have : (2 * (t : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ) + 2 * (t : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) =
              (((4 * t * ‖v‖ ^ 2 : ℝ) : ℂ)) := by push_cast; ring
          rw [this, Complex.ofReal_re]
        have hnorm_sum : ‖(t : ℂ) • u + v‖ ≤ 2 * ‖v‖ := by
          calc ‖(t : ℂ) • u + v‖ ≤ ‖(t : ℂ) • u‖ + ‖v‖ := norm_add_le _ _
            _ = t * ‖u‖ + ‖v‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
            _ = 2 * ‖v‖ := by dsimp [t]; field_simp [norm_ne_zero_iff.mpr hu0]; ring
        have hnorm_sq : ‖(t : ℂ) • u + v‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
          have := sq_le_sq' (by linarith [norm_nonneg ((t : ℂ) • u + v)]) hnorm_sum
          nlinarith
        have hineq : 4 * t * ‖v‖ ^ 2 ≤ 4 * μ * ‖v‖ ^ 2 := by nlinarith
        have htle : t ≤ μ := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv0)]
        dsimp [t] at htle
        exact (div_le_iff₀ (norm_pos_iff.mpr hu0)).mp htle
  -- Pick maximizing sequence u_n ∈ M with ‖u_n‖ = 1 and Re ⟨R u_n, u_n⟩ → μ
  have hex_seq : ∀ n : ℕ, ∃ u ∈ M, ‖u‖ = 1 ∧ μ - 1 / ((n : ℝ) + 1) < (@inner ℂ E _ (R u) u).re := fun n => by
    have hlt : μ - 1 / ((n : ℝ) + 1) < sSup S := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨u, huM, hu1, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨u, huM, hu1, hr⟩
  choose useq huM hu1 hu_lim_low using hex_seq
  have hdiff_zero : Tendsto (fun n => R (useq n) - (μ : ℂ) • useq n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ n : ℕ, ‖R (useq n) - (μ : ℂ) • useq n‖ ≤ Real.sqrt (2 * μ / ((n : ℝ) + 1)) := by
      intro n
      have hsq : ‖R (useq n) - (μ : ℂ) • useq n‖ ^ 2 ≤ 2 * μ / ((n : ℝ) + 1) := by
        rw [@norm_sub_sq ℂ E _ _ _ (R (useq n)) ((μ : ℂ) • useq n), inner_smul_right,
          norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ_pos.le, hu1 n, mul_one]
        simp only [RCLike.re_to_complex]
        have hRu : ‖R (useq n)‖ ^ 2 ≤ μ ^ 2 := by
          have := hR_le_μ (useq n) (huM n)
          rw [hu1 n, mul_one] at this
          exact sq_le_sq' (by linarith [norm_nonneg (R (useq n))]) this
        have hre : ((μ : ℂ) * @inner ℂ E _ (R (useq n)) (useq n)).re = μ * (@inner ℂ E _ (R (useq n)) (useq n)).re := by
          simp [Complex.mul_re]
        rw [hre]
        have hlow := hu_lim_low n
        have : 2 * μ * (μ - 1 / ((n : ℝ) + 1)) ≤ 2 * μ * (@inner ℂ E _ (R (useq n)) (useq n)).re := by nlinarith
        have hmul : 2 * μ * (1 / ((n : ℝ) + 1)) = 2 * μ / ((n : ℝ) + 1) := by ring
        linarith
      calc ‖R (useq n) - (μ : ℂ) • useq n‖ = Real.sqrt (‖R (useq n) - (μ : ℂ) • useq n‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * μ / ((n : ℝ) + 1)) := Real.sqrt_le_sqrt hsq
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    have h0 : Tendsto (fun n : ℕ => 2 * μ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * μ)
    have h0' : Tendsto (fun n : ℕ => 2 * μ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      h0.congr fun n => by ring
    simpa using h0'.sqrt
  -- Extract strongly convergent subsequence of R (useq n) by compactness of closure (R '' closedBall 0 1)
  have hK_comp : IsCompact (closure (R '' Metric.closedBall 0 1)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hcomp.closure, isClosed_closure.isComplete⟩
  have hmem_K : ∀ n : ℕ, R (useq n) ∈ closure (R '' Metric.closedBall 0 1) := fun n =>
    subset_closure ⟨useq n, by rw [Metric.mem_closedBall, dist_zero_right, hu1 n], rfl⟩
  obtain ⟨y, _, φsub, hφ_mono, hR_lim⟩ := hK_comp.tendsto_subseq hmem_K
  let e : E := ((μ : ℂ)⁻¹) • y
  have hu_lim : Tendsto (fun n => useq (φsub n)) atTop (𝓝 e) := by
    have h1 : Tendsto (fun n => R (useq (φsub n)) - (R (useq (φsub n)) - (μ : ℂ) • useq (φsub n)))
        atTop (𝓝 (y - 0)) := hR_lim.sub (hdiff_zero.comp hφ_mono.tendsto_atTop)
    rw [sub_zero] at h1
    have h2 := h1.const_smul ((μ : ℂ)⁻¹)
    refine h2.congr fun n => ?_
    have hsub : R (useq (φsub n)) - (R (useq (φsub n)) - (μ : ℂ) • useq (φsub n)) = (μ : ℂ) • useq (φsub n) := by abel
    rw [hsub, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hμ_pos.ne'), one_smul]
  have heM : e ∈ M := hM_closed.mem_of_tendsto hu_lim (Eventually.of_forall fun n => huM (φsub n))
  have he1 : ‖e‖ = 1 := by
    have h := hu_lim.norm
    have hconst : (fun n => ‖useq (φsub n)‖) = fun _ => (1 : ℝ) := funext fun n => hu1 (φsub n)
    rw [hconst] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hRe : R e = (μ : ℂ) • e := by
    have h1 : Tendsto (fun n => R (useq (φsub n))) atTop (𝓝 (R e)) := (R.continuous.tendsto e).comp hu_lim
    have hRe_eq : R e = y := tendsto_nhds_unique h1 hR_lim
    rw [hRe_eq]
    change y = (μ : ℂ) • ((μ : ℂ)⁻¹ • y)
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hμ_pos.ne'), one_smul]
  exact ⟨e, μ, heM, he1, hμ_pos, hμ_le1, hRe, hRayleigh⟩

private structure EigenPrefix (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R : E →L[ℂ] E) (k : ℕ) where
  vec : Fin k → E
  val : Fin k → ℝ
  orthonorm : Orthonormal ℂ vec
  val_pos : ∀ i : Fin k, 0 < val i
  val_le1 : ∀ i : Fin k, val i ≤ 1
  eigen : ∀ i : Fin k, R (vec i) = (val i : ℂ) • vec i
  isMax : ∀ i : Fin k, ∀ u : E,
    (∀ j : Fin k, j < i → @inner ℂ E _ (vec j) u = 0) →
    (@inner ℂ E _ (R u) u).re ≤ val i * ‖u‖ ^ 2

private lemma exists_mem_orthogonal_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k : ℕ} (v : Fin k → E) (hinf : ∃ f : Fin (k + 1) → E, LinearIndependent ℂ f) :
    ∃ u ∈ (Submodule.span ℂ (Set.range v))ᗮ, u ≠ 0 := by
  obtain ⟨f, hf⟩ := hinf
  let T : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun c i => @inner ℂ E _ (v i) (∑ m : Fin (k + 1), c m • f m)
      map_add' := fun c₁ c₂ => by
        ext i; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, inner_add_right]
      map_smul' := fun a c => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          ← Finset.smul_sum, inner_smul_right] }
  have hlt : Module.finrank ℂ (Fin k → ℂ) < Module.finrank ℂ (Fin (k + 1) → ℂ) := by
    simp
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨∑ m : Fin (k + 1), c m • f m, ?_, ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      have h0 : T c i = 0 := congrFun (LinearMap.mem_ker.mp hc_ker) i
      exact h0
    | zero => simp
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul a y _ ih => rw [inner_smul_left, ih, mul_zero]
  · intro h0
    have hcz : ∀ m : Fin (k + 1), c m = 0 := by
      have := (Fintype.linearIndependent_iff.mp hf) c h0
      exact this
    exact hc_ne (funext hcz)

/-- Spectral theorem for a compact self-adjoint strictly positive operator on an infinite-dimensional
complex Hilbert space. -/
private lemma spectral_theorem_compact_selfAdjoint_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : E →L[ℂ] E)
    (hsa : ∀ u v : E, @inner ℂ E _ (R u) v = @inner ℂ E _ u (R v))
    (hpos : ∀ u : E, u ≠ 0 → 0 < (@inner ℂ E _ (R u) u).re)
    (hnorm : ∀ u : E, ‖R u‖ ≤ ‖u‖)
    (hcomp : TotallyBounded (R '' Metric.closedBall 0 1))
    (hinf : ∀ k : ℕ, ∃ f : Fin (k + 1) → E, LinearIndependent ℂ f) :
    ∃ (b : HilbertBasis ℕ ℂ E) (μ : ℕ → ℝ),
      (∀ k : ℕ, 0 < μ k ∧ μ k ≤ 1) ∧
      Tendsto μ atTop (𝓝 0) ∧
      ∀ k : ℕ, R (b k) = (μ k : ℂ) • b k := by
  let step : ∀ k : ℕ, EigenPrefix E R k → EigenPrefix E R (k + 1) := fun k prev =>
    let M : Submodule ℂ E := (Submodule.span ℂ (Set.range prev.vec))ᗮ
    have hM_closed : IsClosed (M : Set E) := Submodule.isClosed_orthogonal _
    have hM_inv : ∀ u ∈ M, R u ∈ M := fun u hu => by
      rw [Submodule.mem_orthogonal] at hu ⊢
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨i, rfl⟩
        rw [← hsa, prev.eigen i, inner_smul_left, hu _ (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
      | smul a y _ ih => rw [inner_smul_left, ih, mul_zero]
    have hM_ne : ∃ u ∈ M, u ≠ 0 := exists_mem_orthogonal_ne_zero prev.vec (hinf k)
    have hex := exists_max_eigenvector hsa hpos hnorm hcomp hM_closed hM_inv hM_ne
    let e := hex.choose
    let μ := hex.choose_spec.choose
    have hsp : e ∈ M ∧ ‖e‖ = 1 ∧ 0 < μ ∧ μ ≤ 1 ∧ R e = (μ : ℂ) • e ∧
        ∀ u ∈ M, (@inner ℂ E _ (R u) u).re ≤ μ * ‖u‖ ^ 2 := hex.choose_spec.choose_spec
    { vec := Fin.snoc prev.vec e
      val := Fin.snoc prev.val μ
      orthonorm := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [Fin.snoc_last, inner_self_eq_norm_sq_to_K, hsp.2.1]
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last j').ne']
            exact (Submodule.mem_orthogonal' _ _).mp hsp.1 (prev.vec j') (Submodule.subset_span ⟨j', rfl⟩)
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last i').ne]
            exact (Submodule.mem_orthogonal _ _).mp hsp.1 (prev.vec i') (Submodule.subset_span ⟨i', rfl⟩)
          · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
            exact orthonormal_iff_ite.mp prev.orthonorm i' j'
      val_pos := fun i => Fin.lastCases (by simp [Fin.snoc_last, hsp.2.2.1])
        (fun i' => by simp [Fin.snoc_castSucc, prev.val_pos i']) i
      val_le1 := fun i => Fin.lastCases (by simp [Fin.snoc_last, hsp.2.2.2.1])
        (fun i' => by simp [Fin.snoc_castSucc, prev.val_le1 i']) i
      eigen := fun i => Fin.lastCases (by simp [Fin.snoc_last, hsp.2.2.2.2.1])
        (fun i' => by simp [Fin.snoc_castSucc, prev.eigen i']) i
      isMax := fun i => Fin.lastCases
        (fun u hu => by
          simp only [Fin.snoc_last]
          apply hsp.2.2.2.2.2 u
          rw [Submodule.mem_orthogonal]
          intro x hx
          induction hx using Submodule.span_induction with
          | mem y hy =>
            rcases hy with ⟨j, rfl⟩
            simpa [Fin.snoc_castSucc] using hu j.castSucc (Fin.castSucc_lt_last j)
          | zero => simp
          | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
          | smul a y _ ih => rw [inner_smul_left, ih, mul_zero])
        (fun i' u hu => by
          simp only [Fin.snoc_castSucc]
          exact prev.isMax i' u fun j hj => by
            simpa [Fin.snoc_castSucc] using hu j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hj))
        i }
  let pref0 : EigenPrefix E R 0 :=
    { vec := Fin.elim0, val := Fin.elim0,
      orthonorm := by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i,
      val_pos := fun i => Fin.elim0 i, val_le1 := fun i => Fin.elim0 i,
      eigen := fun i => Fin.elim0 i, isMax := fun i => Fin.elim0 i }
  let pref : ∀ k : ℕ, EigenPrefix E R k := Nat.rec pref0 step
  let φ : ℕ → E := fun n => (pref (n + 1)).vec (Fin.last n)
  let μ : ℕ → ℝ := fun n => (pref (n + 1)).val (Fin.last n)
  -- Coherence of prefix across steps
  have hcoh : ∀ (k : ℕ) (i : Fin k), (pref k).vec i = φ i.1 ∧ (pref k).val i = μ i.1 := by
    intro k
    induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ m ih =>
      intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · exact ⟨rfl, rfl⟩
      · simp only [pref, step, Fin.snoc_castSucc]
        exact ih i'
  have hφ_ortho : Orthonormal ℂ φ := by
    rw [orthonormal_iff_ite]
    intro m n
    let N := max m n + 1
    have hm : m < N := by dsimp [N]; omega
    have hn : n < N := by dsimp [N]; omega
    rw [← (hcoh N ⟨m, hm⟩).1, ← (hcoh N ⟨n, hn⟩).1]
    have h := orthonormal_iff_ite.mp (pref N).orthonorm ⟨m, hm⟩ ⟨n, hn⟩
    simpa [Fin.ext_iff] using h
  have hμ_bounds : ∀ k : ℕ, 0 < μ k ∧ μ k ≤ 1 := fun k =>
    ⟨(pref (k + 1)).val_pos (Fin.last k), (pref (k + 1)).val_le1 (Fin.last k)⟩
  have hφ_eigen : ∀ k : ℕ, R (φ k) = (μ k : ℂ) • φ k := fun k =>
    (pref (k + 1)).eigen (Fin.last k)
  have hμ_anti : Antitone μ := antitone_nat_of_succ_le fun k => by
    have h1 := (pref (k + 2)).isMax ⟨k, by omega⟩ (φ (k + 1)) fun j hj => by
      rw [(hcoh (k + 2) j).1]
      have hne : j.1 ≠ k + 1 := by
        have : j.1 < k := hj
        omega
      simpa [hne] using orthonormal_iff_ite.mp hφ_ortho j.1 (k + 1)
    rw [(hcoh (k + 2) ⟨k, by omega⟩).2, hφ_eigen (k + 1), inner_smul_left,
      inner_self_eq_norm_sq_to_K, hφ_ortho.1 (k + 1)] at h1
    simpa using h1
  -- μ k → 0 by compactness of R and orthonormality of φ
  have hμ_zero : Tendsto μ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hge : ∀ k : ℕ, ε ≤ μ k := fun k => by
      obtain ⟨m, hm, hdist⟩ := hnot k
      rw [Real.dist_eq, sub_zero, abs_of_pos (hμ_bounds m).1] at hdist
      exact hdist.trans (hμ_anti hm)
    have hK_comp : IsCompact (closure (R '' Metric.closedBall 0 1)) :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨hcomp.closure, isClosed_closure.isComplete⟩
    have hmem_K : ∀ k : ℕ, R (φ k) ∈ closure (R '' Metric.closedBall 0 1) := fun k =>
      subset_closure ⟨φ k, by rw [Metric.mem_closedBall, dist_zero_right, hφ_ortho.1 k], rfl⟩
    obtain ⟨y, _, sub, hsub_mono, hlim⟩ := hK_comp.tendsto_subseq hmem_K
    have hcauchy := hlim.cauchySeq
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨M, hM⟩ := hcauchy ε hε
    have hdist_lt := hM M le_rfl (M + 1) (Nat.le_succ M)
    dsimp only [Function.comp_apply] at hdist_lt
    rw [dist_eq_norm, hφ_eigen (sub M), hφ_eigen (sub (M + 1))] at hdist_lt
    have hne : sub M ≠ sub (M + 1) := (hsub_mono (Nat.lt_succ_self M)).ne
    have hsq : ‖(μ (sub M) : ℂ) • φ (sub M) - (μ (sub (M + 1)) : ℂ) • φ (sub (M + 1))‖ ^ 2 =
        μ (sub M) ^ 2 + μ (sub (M + 1)) ^ 2 := by
      rw [@norm_sub_sq ℂ E _ _ _ ((μ (sub M) : ℂ) • φ (sub M)) ((μ (sub (M + 1)) : ℂ) • φ (sub (M + 1))),
        inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hφ_ortho (sub M) (sub (M + 1)),
        if_neg hne, mul_zero, mul_zero, RCLike.re_to_complex, Complex.zero_re, mul_zero, sub_zero,
        norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hμ_bounds (sub M)).1.le, Real.norm_of_nonneg (hμ_bounds (sub (M + 1))).1.le,
        hφ_ortho.1 (sub M), hφ_ortho.1 (sub (M + 1)), mul_one, mul_one]
    have hge_sq : ε ^ 2 ≤ μ (sub M) ^ 2 + μ (sub (M + 1)) ^ 2 := by
      have h1 : ε ^ 2 ≤ μ (sub M) ^ 2 := sq_le_sq' (by linarith [(hμ_bounds (sub M)).1]) (hge (sub M))
      linarith [sq_nonneg (μ (sub (M + 1)))]
    have hlt_sq : ‖(μ (sub M) : ℂ) • φ (sub M) - (μ (sub (M + 1)) : ℂ) • φ (sub (M + 1))‖ ^ 2 < ε ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg ((μ (sub M) : ℂ) • φ (sub M) - (μ (sub (M + 1)) : ℂ) • φ (sub (M + 1)))]) hdist_lt
    linarith
  -- Completeness: (span ℂ (range φ))ᗮ = ⊥
  have hbot : (Submodule.span ℂ (Set.range φ))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    by_contra hw_ne
    have hle : ∀ k : ℕ, (@inner ℂ E _ (R w) w).re ≤ μ k * ‖w‖ ^ 2 := fun k => by
      have h1 := (pref (k + 1)).isMax (Fin.last k) w fun j hj => by
        rw [(hcoh (k + 1) j).1]
        exact (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨j.1, rfl⟩)
      exact h1
    have hlim_0 : Tendsto (fun k => μ k * ‖w‖ ^ 2) atTop (𝓝 0) := by
      simpa using hμ_zero.mul_const (‖w‖ ^ 2)
    have hle0 : (@inner ℂ E _ (R w) w).re ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_0 hle
    linarith [hpos w hw_ne]
  let b : HilbertBasis ℕ ℂ E := HilbertBasis.mkOfOrthogonalEqBot hφ_ortho hbot
  refine ⟨b, μ, hμ_bounds, hμ_zero, fun k => ?_⟩
  have hbk : b k = φ k := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hφ_ortho hbot) k
  rw [hbk]
  exact hφ_eigen k

/-- `L2_RN (m + 1)` is infinite-dimensional: indicators of disjoint unit cubes are linearly independent. -/
private lemma l2_RN_inf_dim (m k : ℕ) :
    ∃ f : Fin (k + 1) → L2_RN (m + 1), LinearIndependent ℂ f := by
  let Q : ℕ → Set (RN (m + 1)) := fun n =>
    Set.univ.pi fun _ : Fin (m + 1) => Set.Ioo (n : ℝ) ((n : ℝ) + 1)
  have hQ_meas : ∀ n, MeasurableSet (Q n) := fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hQ_vol : ∀ n, volume (Q n) = 1 := fun n => by
    rw [volume_box_pi]
    simp
  have hmem : ∀ n, MemLp ((Q n).indicator (fun _ : RN (m + 1) => (1 : ℂ))) 2 volume := fun n =>
    (memLp_indicator_const 2 (hQ_meas n) (1 : ℂ) (Or.inr (by rw [hQ_vol n]; exact ENNReal.one_ne_top)))
  let g : ℕ → L2_RN (m + 1) := fun n => (hmem n).toLp _
  have hortho : Orthonormal ℂ (fun i : Fin (k + 1) => g i.1) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    have hae : (fun x => @inner ℂ ℂ _ ((g i.1 : RN (m + 1) → ℂ) x) ((g j.1 : RN (m + 1) → ℂ) x)) =ᵐ[volume]
        (Q i.1 ∩ Q j.1).indicator (fun _ => (1 : ℂ)) := by
      filter_upwards [(hmem i.1).coeFn_toLp, (hmem j.1).coeFn_toLp] with x hi hj
      rw [hi, hj]
      by_cases h1 : x ∈ Q i.1 <;> by_cases h2 : x ∈ Q j.1 <;> simp [h1, h2]
    rw [integral_congr_ae hae, integral_indicator ((hQ_meas i.1).inter (hQ_meas j.1))]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Set.inter_self, setIntegral_const, Measure.real, hQ_vol i.1]
      simp
    · rw [if_neg hij]
      have hemp : Q i.1 ∩ Q j.1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        have hx1 := h1 0 trivial
        have hx2 := h2 0 trivial
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          linarith [hx1.2, hx2.1]
        · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
          linarith [hx2.2, hx1.1]
      rw [hemp, setIntegral_empty]
  exact ⟨fun i => g i.1, hortho.linearIndependent⟩

end OMA.P_mo_352734

theorem OMA.solution : type_of% @OMA.S_mo_352734.main := by
  intro N hN A V hA hV hV_nn hV_inf
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  let R := OMA.P_mo_352734.resolventCLM (V := V) hA
  have hnorm : ∀ u : OMA.S_mo_352734.L2_RN (m + 1), ‖R u‖ ≤ ‖u‖ := fun u => by
    have h := (OMA.P_mo_352734.resolventCLM_spec (V := V) hA u).2.2
    have hsum_nn : 0 ≤ ∑ j : Fin (m + 1), ‖OMA.S_mo_352734.magWeakDeriv A j (R u)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : ‖R u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      nlinarith [sq_nonneg ‖OMA.S_mo_352734.sqrtVMul V (R u)‖]
    nlinarith [norm_nonneg (R u), norm_nonneg u]
  obtain ⟨b, μ, hμ_bd, hμ_zero, hR_eig⟩ :=
    OMA.P_mo_352734.spectral_theorem_compact_selfAdjoint_pos R
      (OMA.P_mo_352734.resolventCLM_selfAdjoint hA)
      (fun _ hu => OMA.P_mo_352734.resolventCLM_pos hA hV hu)
      hnorm
      (OMA.P_mo_352734.resolventCLM_totallyBounded hA hV_nn hV_inf)
      (OMA.P_mo_352734.l2_RN_inf_dim m)
  let lam : ℕ → ℝ := fun k => (μ k)⁻¹ - 1
  refine ⟨b, lam, ?_, ?_, ?_⟩
  · intro k
    dsimp [lam]
    have h1 : 1 ≤ (μ k)⁻¹ := (one_le_inv₀ (hμ_bd k).1).mpr (hμ_bd k).2
    linarith
  · rw [tendsto_atTop_atTop]
    intro M
    let ε : ℝ := (max M 0 + 2)⁻¹
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hμ_zero) ε hε
    refine ⟨K, fun k hk => ?_⟩
    have hdist := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hμ_bd k).1] at hdist
    have hinv : max M 0 + 2 < (μ k)⁻¹ := by
      have := inv_strictAnti₀ (hμ_bd k).1 hdist
      simpa [ε] using this
    dsimp [lam]
    linarith [le_max_left M 0]
  · intro k
    have hμk_ne : ((μ k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hμ_bd k).1.ne'
    have hbk_eq : b k = R (((μ k)⁻¹ : ℂ) • b k) := by
      rw [map_smul, hR_eig k, smul_smul, inv_mul_cancel₀ hμk_ne, one_smul]
    have hsp := OMA.P_mo_352734.resolventCLM_spec (V := V) hA (((μ k)⁻¹ : ℂ) • b k)
    rw [← hbk_eq] at hsp
    refine ⟨hsp.1, fun φ hφ => ?_⟩
    have h1 := hsp.2.1 φ hφ
    have h2 : @inner ℂ (OMA.S_mo_352734.L2_RN (m + 1)) _ ((lam k : ℂ) • b k) φ =
        @inner ℂ (OMA.S_mo_352734.L2_RN (m + 1)) _ (((μ k)⁻¹ : ℂ) • b k) φ -
        @inner ℂ (OMA.S_mo_352734.L2_RN (m + 1)) _ (b k) φ := by
      rw [← inner_sub_left]
      congr 1
      rw [show (lam k : ℂ) = ((μ k)⁻¹ : ℂ) - 1 by dsimp [lam]; push_cast; ring, sub_smul, one_smul]
    rw [h2]
    linear_combination h1



