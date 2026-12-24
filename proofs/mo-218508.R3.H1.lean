import OMAReductions.R_mo_218508_R3

namespace OMA.Proof_mo_218508_R3_H1

open Set Real MeasureTheory
open scoped ENNReal

private noncomputable def rotLin (θ : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun z := (z.1 * cos θ - z.2 * sin θ, z.1 * sin θ + z.2 * cos θ)
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' c x := by ext <;> dsimp <;> ring

private lemma rotLin_eq_toLin (θ : ℝ) :
    rotLin θ = Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      !![cos θ, -sin θ; sin θ, cos θ] := by
  apply LinearMap.ext
  rintro ⟨s, u⟩
  rw [Matrix.toLin_finTwoProd_apply]
  ext <;> dsimp [rotLin] <;> ring

private lemma det_rotLin (θ : ℝ) : LinearMap.det (rotLin θ) = 1 := by
  rw [rotLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_two_of]
  have h := cos_sq_add_sin_sq θ
  nlinarith

private lemma map_rotLin_volume (θ : ℝ) :
    Measure.map (rotLin θ) (volume : Measure (ℝ × ℝ)) = volume := by
  have hdet : LinearMap.det (rotLin θ) ≠ 0 := by rw [det_rotLin]; norm_num
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (ℝ × ℝ))) hdet,
    det_rotLin]
  simp

private lemma lintegral_comp_rotLin (θ : ℝ) (h : ℝ × ℝ → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ z : ℝ × ℝ, h (rotLin θ z) = ∫⁻ x : ℝ × ℝ, h x := by
  have hmeas : Measurable (rotLin θ) :=
    (rotLin θ).continuous_of_finiteDimensional.measurable
  rw [← lintegral_map hh hmeas, map_rotLin_volume]

private lemma lintegral_Iio_eq_Ioi_neg (φ : ℝ → ℝ≥0∞) :
    ∫⁻ d in Iio (0 : ℝ), φ d = ∫⁻ r in Ioi (0 : ℝ), φ (-r) := by
  rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_neg_eq_self (μ := (volume : Measure ℝ)) (fun r => (Iio (0 : ℝ)).indicator φ r)]
  congr 1
  ext r
  by_cases hr : 0 < r
  · have hnr : -r ∈ Iio (0 : ℝ) := by simp [hr]
    simp [hr, hnr]
  · have hnr : -r ∉ Iio (0 : ℝ) := by simp [hr]
    simp [hr, hnr]

private lemma lintegral_Ioo_shift_pi (ψ : ℝ → ℝ≥0∞) :
    ∫⁻ θ in Ioo (0 : ℝ) π, ψ (θ - π) = ∫⁻ t in Ioo (-π) 0, ψ t := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun θ => (Ioo (0 : ℝ) π).indicator (fun t => ψ (t - π)) θ) π]
  congr 1
  ext t
  by_cases ht : t ∈ Ioo (-π) 0
  · have htp : t + π ∈ Ioo (0 : ℝ) π := by
      rcases ht with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    simp [ht, htp]
  · have htp : t + π ∉ Ioo (0 : ℝ) π := by
      intro ⟨h1, h2⟩
      exact ht ⟨by linarith, by linarith⟩
    simp [ht, htp]

private lemma lintegral_split_pos_neg (φ : ℝ → ℝ≥0∞) :
    ∫⁻ d : ℝ, φ d = (∫⁻ d in Ioi (0 : ℝ), φ d) + (∫⁻ d in Iio (0 : ℝ), φ d) := by
  have hae : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
    rw [ae_eq_univ]
    have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
      ext x
      simp only [mem_compl_iff, mem_union, mem_Ioi, mem_Iio, mem_singleton_iff]
      constructor
      · intro h
        push Not at h
        linarith
      · rintro rfl
        simp
    rw [hcompl]
    exact volume_singleton
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio (0 : ℝ)) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [mem_Ioi.mp h1, mem_Iio.mp h2]
  rw [← setLIntegral_univ, ← setLIntegral_congr hae,
    lintegral_union measurableSet_Iio hdisj]

private lemma polar_target_ae_eq_union :
    (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π ∪ Ioi (0 : ℝ) ×ˢ Ioo (-π) 0 : Set (ℝ × ℝ)) =ᵐ[volume]
      polarCoord.target := by
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π ∪ Ioi (0 : ℝ) ×ˢ Ioo (-π) 0 ⊆ polarCoord.target := by
    rintro ⟨r, θ⟩ (⟨hr, hθ⟩ | ⟨hr, hθ⟩)
    · exact ⟨hr, by linarith [hθ.1, pi_pos], hθ.2⟩
    · exact ⟨hr, hθ.1, by linarith [hθ.2, pi_pos]⟩
  have hdiff : polarCoord.target \ (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π ∪ Ioi (0 : ℝ) ×ˢ Ioo (-π) 0) ⊆
      Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ) := by
    rintro ⟨r, θ⟩ ⟨⟨hr, hθ1, hθ2⟩, hnot⟩
    refine ⟨hr, ?_⟩
    simp only [mem_singleton_iff]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot (Or.inr ⟨hr, hθ1, hlt⟩)
    · exact hnot (Or.inl ⟨hr, hgt, hθ2⟩)
  have hzero : volume (polarCoord.target \
      (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π ∪ Ioi (0 : ℝ) ×ˢ Ioo (-π) 0)) = 0 := by
    refine measure_mono_null hdiff ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_singleton, mul_zero]
  refine Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨hzero, ?_⟩)
  have hempty : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π ∪ Ioi (0 : ℝ) ×ˢ Ioo (-π) 0) \ polarCoord.target = ∅ := by
    ext x
    simp only [mem_diff, mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun hx => hsub hx
  rw [hempty, measure_empty]

private lemma lintegral_polar_half_signed (H : ℝ × ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ d : ℝ, ENNReal.ofReal |d| * H (d * cos θ, d * sin θ) =
      ∫⁻ v : ℝ × ℝ, H v := by
  have hF_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * H (polarCoord.symm p)) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul ?_
    exact hH.comp continuous_polarCoord_symm.measurable
  have hφ_meas : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal |q.2| * H (q.2 * cos q.1, q.2 * sin q.1)) := by
    have h1 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal |q.2|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd)
    have h2 : Measurable (fun q : ℝ × ℝ => (q.2 * cos q.1, q.2 * sin q.1)) :=
      (measurable_snd.mul (continuous_cos.measurable.comp measurable_fst)).prodMk
        (measurable_snd.mul (continuous_sin.measurable.comp measurable_fst))
    exact h1.mul (hH.comp h2)
  rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  simp_rw [lintegral_split_pos_neg]
  rw [lintegral_add_left (hφ_meas.lintegral_prod_right')]
  have hF_swap : Measurable (Function.uncurry fun θ r : ℝ =>
      ENNReal.ofReal r * H (polarCoord.symm (r, θ))) :=
    hF_meas.comp measurable_swap
  have hpos :
      ∫⁻ θ in Ioo (0 : ℝ) π, ∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal |d| * H (d * cos θ, d * sin θ) =
        ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π, ENNReal.ofReal p.1 * H (polarCoord.symm p) := by
    have h1 : ∀ θ : ℝ,
        ∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal |d| * H (d * cos θ, d * sin θ) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * H (polarCoord.symm (r, θ)) := by
      intro θ
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [abs_of_pos hr]
      rfl
    simp_rw [h1]
    rw [lintegral_lintegral_swap hF_swap.aemeasurable]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hF_meas.aemeasurable]
  have hneg :
      ∫⁻ θ in Ioo (0 : ℝ) π, ∫⁻ d in Iio (0 : ℝ), ENNReal.ofReal |d| * H (d * cos θ, d * sin θ) =
        ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) 0, ENNReal.ofReal p.1 * H (polarCoord.symm p) := by
    have h1 : ∀ θ : ℝ,
        ∫⁻ d in Iio (0 : ℝ), ENNReal.ofReal |d| * H (d * cos θ, d * sin θ) =
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * H (polarCoord.symm (r, θ - π)) := by
      intro θ
      rw [lintegral_Iio_eq_Ioi_neg]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [abs_neg, abs_of_pos hr]
      have hcoord : ((-r) * cos θ, (-r) * sin θ) = polarCoord.symm (r, θ - π) := by
        simp [polarCoord, cos_sub_pi, sin_sub_pi]
      rw [hcoord]
    simp_rw [h1]
    rw [lintegral_Ioo_shift_pi (fun t => ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * H (polarCoord.symm (r, t)))]
    rw [lintegral_lintegral_swap hF_swap.aemeasurable]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hF_meas.aemeasurable]
  rw [hpos, hneg]
  have hdisj : Disjoint (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) (Ioi (0 : ℝ) ×ˢ Ioo (-π) 0) := by
    rw [Set.disjoint_left]
    rintro ⟨r, θ⟩ ⟨_, h1⟩ ⟨_, h2⟩
    linarith [h1.1, h2.2]
  rw [← lintegral_union (measurableSet_Ioi.prod measurableSet_Ioo) hdisj,
    setLIntegral_congr polar_target_ae_eq_union]
  simpa [smul_eq_mul] using lintegral_comp_polarCoord_symm H

private lemma lintegral_chord_identity (K : Set (ℝ × ℝ)) (hKm : MeasurableSet K) :
    let p := fun (θ s u : ℝ) => (s * cos θ - u * sin θ, s * sin θ + u * cos θ)
    let F := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ≥0∞)) (p θ s u)
    (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ s : ℝ, ∫⁻ d : ℝ,
      ENNReal.ofReal |d| * ∫⁻ u : ℝ, F θ s u * F θ s (u + d)) = (volume K) ^ 2 := by
  intro p F
  let indK : ℝ × ℝ → ℝ≥0∞ := K.indicator (fun _ => (1 : ℝ≥0∞))
  have hindK : Measurable indK := measurable_const.indicator hKm
  have hF_meas : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      F q.1.1.1 q.1.1.2 q.2 * F q.1.1.1 q.1.1.2 (q.2 + q.1.2)) := by
    have hp1 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => p q.1.1.1 q.1.1.2 q.2) := by
      dsimp [p]; fun_prop
    have hp2 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => p q.1.1.1 q.1.1.2 (q.2 + q.1.2)) := by
      dsimp [p]; fun_prop
    exact (hindK.comp hp1.measurable).mul (hindK.comp hp2.measurable)
  have hL3_meas : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      ∫⁻ u : ℝ, F q.1.1 q.1.2 u * F q.1.1 q.1.2 (u + q.2)) :=
    hF_meas.lintegral_prod_right'
  have hrot_step : ∀ θ d : ℝ,
      ∫⁻ s : ℝ, ∫⁻ u : ℝ, F θ s u * F θ s (u + d) =
        ∫⁻ x : ℝ × ℝ, indK x * indK (x + (-(d * sin θ), d * cos θ)) := by
    intro θ d
    have hinner_meas : Measurable (fun z : ℝ × ℝ => F θ z.1 z.2 * F θ z.1 (z.2 + d)) := by
      have hp1 : Continuous (fun z : ℝ × ℝ => p θ z.1 z.2) := by dsimp [p]; fun_prop
      have hp2 : Continuous (fun z : ℝ × ℝ => p θ z.1 (z.2 + d)) := by dsimp [p]; fun_prop
      exact (hindK.comp hp1.measurable).mul (hindK.comp hp2.measurable)
    rw [← lintegral_prod _ hinner_meas.aemeasurable, ← Measure.volume_eq_prod]
    have hshift : ∀ z : ℝ × ℝ,
        F θ z.1 z.2 * F θ z.1 (z.2 + d) =
          indK (rotLin θ z) * indK (rotLin θ z + (-(d * sin θ), d * cos θ)) := by
      intro z
      have hp_eq : p θ z.1 (z.2 + d) = rotLin θ z + (-(d * sin θ), d * cos θ) := by
        ext <;> dsimp [p, rotLin] <;> ring
      simp only [F, indK, hp_eq]
      rfl
    simp_rw [hshift]
    have hx_meas : Measurable (fun x : ℝ × ℝ =>
        indK x * indK (x + (-(d * sin θ), d * cos θ))) :=
      hindK.mul (hindK.comp (measurable_id.add_const _))
    exact lintegral_comp_rotLin θ _ hx_meas
  have hinner_θ : ∀ θ : ℝ,
      (∫⁻ s : ℝ, ∫⁻ d : ℝ, ENNReal.ofReal |d| * ∫⁻ u : ℝ, F θ s u * F θ s (u + d)) =
        ∫⁻ x : ℝ × ℝ, indK x * ∫⁻ d : ℝ,
          ENNReal.ofReal |d| * indK (x + (-(d * sin θ), d * cos θ)) := by
    intro θ
    have hsd_meas : Measurable (fun q : ℝ × ℝ =>
        ENNReal.ofReal |q.2| * ∫⁻ u : ℝ, F θ q.1 u * F θ q.1 (u + q.2)) := by
      have h1 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal |q.2|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd)
      have h2 : Measurable (fun q : ℝ × ℝ => ((θ, q.1), q.2)) :=
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd
      exact h1.mul (hL3_meas.comp h2)
    rw [lintegral_lintegral_swap hsd_meas.aemeasurable]
    have hmul : ∀ d : ℝ,
        (∫⁻ s : ℝ, ENNReal.ofReal |d| * ∫⁻ u : ℝ, F θ s u * F θ s (u + d)) =
          ∫⁻ x : ℝ × ℝ, indK x * (ENNReal.ofReal |d| * indK (x + (-(d * sin θ), d * cos θ))) := by
      intro d
      have hs_meas : Measurable (fun s : ℝ => ∫⁻ u : ℝ, F θ s u * F θ s (u + d)) :=
        hL3_meas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      have hx_meas : Measurable (fun x : ℝ × ℝ =>
          indK x * indK (x + (-(d * sin θ), d * cos θ))) :=
        hindK.mul (hindK.comp (measurable_id.add_const _))
      rw [lintegral_const_mul _ hs_meas, hrot_step θ d, ← lintegral_const_mul _ hx_meas]
      congr 1
      ext x
      ring
    simp_rw [hmul]
    have hdx_meas : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        indK q.2 * (ENNReal.ofReal |q.1| * indK (q.2 + (-(q.1 * sin θ), q.1 * cos θ)))) := by
      have h1 : Measurable (fun q : ℝ × (ℝ × ℝ) => ENNReal.ofReal |q.1|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_fst)
      have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) => q.2 + (-(q.1 * sin θ), q.1 * cos θ)) := by
        fun_prop
      exact (hindK.comp measurable_snd).mul (h1.mul (hindK.comp h2.measurable))
    rw [lintegral_lintegral_swap hdx_meas.aemeasurable]
    congr 1
    ext x
    have hd_meas : Measurable (fun d : ℝ =>
        ENNReal.ofReal |d| * indK (x + (-(d * sin θ), d * cos θ))) := by
      have h1 : Measurable (fun d : ℝ => ENNReal.ofReal |d|) :=
        ENNReal.measurable_ofReal.comp continuous_abs.measurable
      have h2 : Continuous (fun d : ℝ => x + (-(d * sin θ), d * cos θ)) := by fun_prop
      exact h1.mul (hindK.comp h2.measurable)
    exact lintegral_const_mul _ hd_meas
  simp_rw [hinner_θ]
  have hθx_meas : Measurable (fun q : ℝ × (ℝ × ℝ) =>
      indK q.2 * ∫⁻ d : ℝ, ENNReal.ofReal |d| * indK (q.2 + (-(d * sin q.1), d * cos q.1))) := by
    have hinner_d : Measurable (fun r : (ℝ × (ℝ × ℝ)) × ℝ =>
        ENNReal.ofReal |r.2| * indK (r.1.2 + (-(r.2 * sin r.1.1), r.2 * cos r.1.1))) := by
      have h1 : Measurable (fun r : (ℝ × (ℝ × ℝ)) × ℝ => ENNReal.ofReal |r.2|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd)
      have h2 : Continuous (fun r : (ℝ × (ℝ × ℝ)) × ℝ =>
          r.1.2 + (-(r.2 * sin r.1.1), r.2 * cos r.1.1)) := by fun_prop
      exact h1.mul (hindK.comp h2.measurable)
    exact (hindK.comp measurable_snd).mul hinner_d.lintegral_prod_right'
  rw [lintegral_lintegral_swap hθx_meas.aemeasurable]
  have hpolar_x : ∀ x : ℝ × ℝ,
      (∫⁻ θ in Ioc (0 : ℝ) π, indK x * ∫⁻ d : ℝ,
        ENNReal.ofReal |d| * indK (x + (-(d * sin θ), d * cos θ))) =
          indK x * volume K := by
    intro x
    have hθ_meas : Measurable (fun θ : ℝ =>
        ∫⁻ d : ℝ, ENNReal.ofReal |d| * indK (x + (-(d * sin θ), d * cos θ))) := by
      have h1 : Measurable (fun q : ℝ × ℝ =>
          ENNReal.ofReal |q.2| * indK (x + (-(q.2 * sin q.1), q.2 * cos q.1))) := by
        have ha : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal |q.2|) :=
          ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd)
        have hb : Continuous (fun q : ℝ × ℝ => x + (-(q.2 * sin q.1), q.2 * cos q.1)) := by
          fun_prop
        exact ha.mul (hindK.comp hb.measurable)
      exact h1.lintegral_prod_right'
    rw [lintegral_const_mul _ hθ_meas]
    congr 1
    let Hx : ℝ × ℝ → ℝ≥0∞ := fun v => indK (x + (-v.2, v.1))
    have hHx : Measurable Hx := by
      have hc : Continuous (fun v : ℝ × ℝ => x + (-v.2, v.1)) := by fun_prop
      exact hindK.comp hc.measurable
    have heq : (∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ d : ℝ,
        ENNReal.ofReal |d| * indK (x + (-(d * sin θ), d * cos θ))) =
        ∫⁻ θ in Ioc (0 : ℝ) π, ∫⁻ d : ℝ, ENNReal.ofReal |d| * Hx (d * cos θ, d * sin θ) := rfl
    rw [heq, lintegral_polar_half_signed Hx hHx]
    have hrot90 : ∀ v : ℝ × ℝ, Hx v = indK (x + rotLin (π / 2) v) := by
      intro v
      have h : rotLin (π / 2) v = (-v.2, v.1) := by
        ext <;> simp [rotLin, cos_pi_div_two, sin_pi_div_two]
      simp [Hx, h]
    simp_rw [hrot90]
    rw [lintegral_comp_rotLin (π / 2) (fun w => indK (x + w))
      (hindK.comp (measurable_const.add measurable_id))]
    rw [lintegral_add_left_eq_self indK x]
    exact lintegral_indicator_one hKm
  simp_rw [hpolar_x]
  rw [lintegral_mul_const _ hindK]
  have hvol : ∫⁻ a : ℝ × ℝ, indK a = volume K := by
    change ∫⁻ a : ℝ × ℝ, K.indicator 1 a = volume K
    exact lintegral_indicator_one hKm
  rw [hvol, sq]

end OMA.Proof_mo_218508_R3_H1

theorem OMA.solution : OMA.R_mo_218508_R3.H1 := by
  intro K hK
  open Set Real MeasureTheory in
  open scoped ENNReal in
  let p := fun (θ s u : ℝ) => (s * cos θ - u * sin θ, s * sin θ + u * cos θ)
  let f := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ)) (p θ s u)
  let g := fun (θ s d : ℝ) => ∫ u : ℝ, f θ s u * f θ s (u + d)
  let F := fun (θ s u : ℝ) => K.indicator (fun _ => (1 : ℝ≥0∞)) (p θ s u)
  let L3 := fun (θ s d : ℝ) => ∫⁻ u : ℝ, F θ s u * F θ s (u + d)
  let L2 := fun (θ s : ℝ) => ∫⁻ d : ℝ, ENNReal.ofReal |d| * L3 θ s d
  let L1 := fun (θ : ℝ) => ∫⁻ s : ℝ, L2 θ s
  let L0 := ∫⁻ θ in Ioc (0 : ℝ) π, L1 θ
  change (∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) = (volume.real K) ^ 2
  have hKm : MeasurableSet K := hK.measurableSet
  have hKfin : volume K < ⊤ := hK.measure_lt_top
  have hL0_eq : L0 = (volume K) ^ 2 :=
    OMA.Proof_mo_218508_R3_H1.lintegral_chord_identity K hKm
  have hL0_ne_top : L0 ≠ ⊤ := by
    rw [hL0_eq]
    exact ENNReal.pow_ne_top hKfin.ne
  have hindR : Measurable (K.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hKm
  have hindE : Measurable (K.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hKm
  have hF_meas : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      F q.1.1.1 q.1.1.2 q.2 * F q.1.1.1 q.1.1.2 (q.2 + q.1.2)) := by
    have hp1 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => p q.1.1.1 q.1.1.2 q.2) := by
      dsimp [p]; fun_prop
    have hp2 : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ => p q.1.1.1 q.1.1.2 (q.2 + q.1.2)) := by
      dsimp [p]; fun_prop
    exact (hindE.comp hp1.measurable).mul (hindE.comp hp2.measurable)
  have hL3_meas : Measurable (fun q : (ℝ × ℝ) × ℝ => L3 q.1.1 q.1.2 q.2) :=
    hF_meas.lintegral_prod_right'
  have hL2_integrand_meas : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal |q.2| * L3 q.1.1 q.1.2 q.2) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_snd)).mul hL3_meas
  have hL2_meas : Measurable (fun q : ℝ × ℝ => L2 q.1 q.2) :=
    hL2_integrand_meas.lintegral_prod_right'
  have hL1_meas : Measurable L1 := hL2_meas.lintegral_prod_right'
  have hf_nonneg : ∀ θ s u, 0 ≤ f θ s u := fun θ s u =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hofReal_f : ∀ θ s u, ENNReal.ofReal (f θ s u) = F θ s u := by
    intro θ s u
    by_cases h : p θ s u ∈ K <;> simp [f, F, h]
  have hg_eq : ∀ θ s d, g θ s d = (L3 θ s d).toReal := by
    intro θ s d
    have hmeas : Measurable (fun u : ℝ => f θ s u * f θ s (u + d)) := by
      have hp1 : Continuous (fun u : ℝ => p θ s u) := by dsimp [p]; fun_prop
      have hp2 : Continuous (fun u : ℝ => p θ s (u + d)) := by dsimp [p]; fun_prop
      exact (hindR.comp hp1.measurable).mul (hindR.comp hp2.measurable)
    have hnn : 0 ≤ᵐ[volume] (fun u : ℝ => f θ s u * f θ s (u + d)) :=
      Filter.Eventually.of_forall fun u => mul_nonneg (hf_nonneg θ s u) (hf_nonneg θ s (u + d))
    rw [show g θ s d = ∫ u : ℝ, f θ s u * f θ s (u + d) from rfl,
      integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun u => ?_
    rw [ENNReal.ofReal_mul (hf_nonneg θ s u), hofReal_f, hofReal_f]
  have hg_meas : Measurable (fun q : (ℝ × ℝ) × ℝ => g q.1.1 q.1.2 q.2) := by
    have : (fun q : (ℝ × ℝ) × ℝ => g q.1.1 q.1.2 q.2) = fun q => (L3 q.1.1 q.1.2 q.2).toReal := by
      ext q; exact hg_eq q.1.1 q.1.2 q.2
    rw [this]
    exact ENNReal.measurable_toReal.comp hL3_meas
  have hdg_nonneg : ∀ θ s d, 0 ≤ |d| * g θ s d := fun θ s d => by
    rw [hg_eq]
    exact mul_nonneg (abs_nonneg d) ENNReal.toReal_nonneg
  have hI2_eq : ∀ θ s,
      (∫ d : ℝ, |d| * g θ s d) = (∫⁻ d : ℝ, ENNReal.ofReal (|d| * g θ s d)).toReal := by
    intro θ s
    have hgd : Measurable (fun d : ℝ => g θ s d) :=
      hg_meas.comp ((measurable_const (a := (θ, s))).prodMk measurable_id)
    have hmeas : Measurable (fun d : ℝ => |d| * g θ s d) :=
      continuous_abs.measurable.mul hgd
    exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun d => hdg_nonneg θ s d) hmeas.aestronglyMeasurable
  have hI2_meas : Measurable (fun q : ℝ × ℝ => ∫ d : ℝ, |d| * g q.1 q.2 d) := by
    have : (fun q : ℝ × ℝ => ∫ d : ℝ, |d| * g q.1 q.2 d) =
        fun q => (∫⁻ d : ℝ, ENNReal.ofReal (|d| * g q.1 q.2 d)).toReal := by
      ext q; exact hI2_eq q.1 q.2
    rw [this]
    have hinner : Measurable (fun r : (ℝ × ℝ) × ℝ => ENNReal.ofReal (|r.2| * g r.1.1 r.1.2 r.2)) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp measurable_snd).mul hg_meas)
    exact ENNReal.measurable_toReal.comp hinner.lintegral_prod_right'
  have hI2_eq_L2 : ∀ θ s, L2 θ s < ⊤ → (∫ d : ℝ, |d| * g θ s d) = (L2 θ s).toReal := by
    intro θ s hfin
    rw [hI2_eq θ s]
    congr 1
    have hL2_d : Measurable (fun d : ℝ => ENNReal.ofReal |d| * L3 θ s d) :=
      hL2_integrand_meas.comp ((measurable_const (a := (θ, s))).prodMk measurable_id)
    have hae : ∀ᵐ d : ℝ, ENNReal.ofReal |d| * L3 θ s d < ⊤ :=
      ae_lt_top hL2_d hfin.ne
    refine lintegral_congr_ae (hae.mono fun d hd => ?_)
    dsimp only
    rw [hg_eq]
    by_cases hd0 : d = 0
    · simp [hd0]
    · have habs_pos : 0 < |d| := abs_pos.mpr hd0
      have hne0 : ENNReal.ofReal |d| ≠ 0 := (ENNReal.ofReal_pos.mpr habs_pos).ne'
      have hL3_ne_top : L3 θ s d ≠ ⊤ := by
        intro htop
        rw [htop, ENNReal.mul_top hne0] at hd
        exact lt_irrefl _ hd
      rw [ENNReal.ofReal_mul (abs_nonneg d), ENNReal.ofReal_toReal hL3_ne_top]
  have hI1_eq : ∀ θ,
      (∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) =
        (∫⁻ s : ℝ, ENNReal.ofReal (∫ d : ℝ, |d| * g θ s d)).toReal := by
    intro θ
    have hmeas : Measurable (fun s : ℝ => ∫ d : ℝ, |d| * g θ s d) :=
      hI2_meas.comp (measurable_const.prodMk measurable_id)
    have hnn : 0 ≤ᵐ[volume] (fun s : ℝ => ∫ d : ℝ, |d| * g θ s d) :=
      Filter.Eventually.of_forall fun s => by
        change 0 ≤ ∫ d : ℝ, |d| * g θ s d
        rw [hI2_eq]
        exact ENNReal.toReal_nonneg
    exact integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable
  have hI1_meas : Measurable (fun θ : ℝ => ∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) := by
    have : (fun θ : ℝ => ∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) =
        fun θ => (∫⁻ s : ℝ, ENNReal.ofReal (∫ d : ℝ, |d| * g θ s d)).toReal := by
      ext θ; exact hI1_eq θ
    rw [this]
    exact ENNReal.measurable_toReal.comp
      (ENNReal.measurable_ofReal.comp hI2_meas).lintegral_prod_right'
  have hI1_eq_L1 : ∀ θ, L1 θ < ⊤ →
      (∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) = (L1 θ).toReal := by
    intro θ hfin
    rw [hI1_eq θ]
    congr 1
    have hL2_s : Measurable (fun s : ℝ => L2 θ s) :=
      hL2_meas.comp (measurable_const.prodMk measurable_id)
    have hae : ∀ᵐ s : ℝ, L2 θ s < ⊤ :=
      ae_lt_top hL2_s hfin.ne
    refine lintegral_congr_ae (hae.mono fun s hs => ?_)
    dsimp only
    rw [hI2_eq_L2 θ s hs, ENNReal.ofReal_toReal hs.ne]
  have hI0_eq :
      (∫ θ in Ioc (0 : ℝ) π, ∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) =
        (∫⁻ θ in Ioc (0 : ℝ) π, ENNReal.ofReal (∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d)).toReal := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) π)]
        (fun θ : ℝ => ∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d) :=
      Filter.Eventually.of_forall fun θ => by
        change 0 ≤ ∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d
        rw [hI1_eq]
        exact ENNReal.toReal_nonneg
    exact integral_eq_lintegral_of_nonneg_ae hnn hI1_meas.aestronglyMeasurable
  rw [hI0_eq]
  have hae_θ : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) π), L1 θ < ⊤ :=
    ae_lt_top hL1_meas hL0_ne_top
  have hlint_eq :
      (∫⁻ θ in Ioc (0 : ℝ) π, ENNReal.ofReal (∫ s : ℝ, ∫ d : ℝ, |d| * g θ s d)) = L0 := by
    refine lintegral_congr_ae (hae_θ.mono fun θ hθ => ?_)
    dsimp only
    rw [hI1_eq_L1 θ hθ, ENNReal.ofReal_toReal hθ.ne]
  rw [hlint_eq, hL0_eq, ENNReal.toReal_pow]
  rfl
