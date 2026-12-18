import OMAStatements.S_mo_478744
import Mathlib

namespace OMA.P478744
open MeasureTheory OMA.S_mo_478744

noncomputable def ker {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : ℝ :=
  ∏ i, Real.exp (-(y i ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)

lemma heat_eq {d : ℕ} {t : ℝ} (ht : 0 < t) (f : Space d → ℝ) (x : Space d) :
    heat t f x = ∫ y, ker t y * f (x - project y) := by
  rw [heat, if_neg (not_le.2 ht)]; rfl

lemma ker_nonneg {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : 0 ≤ ker t y :=
  Finset.prod_nonneg fun i _ => div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

lemma ker_neg {d : ℕ} (t : ℝ) (y : Fin d → ℝ) : ker t (-y) = ker t y := by
  simp [ker, neg_sq]

lemma project_neg {d : ℕ} (y : Fin d → ℝ) : project (-y) = -project y := by
  funext i; simp [project]

lemma measurable_project {d : ℕ} : Measurable (project : (Fin d → ℝ) → Space d) := by
  unfold project; fun_prop

lemma gauss1 {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)) ∧
    ∫ x : ℝ, Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t) = 1 := by
  have hb : 0 < 1 / (4 * t) := by positivity
  have e : ∀ x : ℝ, Real.exp (-(x ^ 2) / (4 * t)) = Real.exp (-(1 / (4 * t)) * x ^ 2) := by
    intro x; congr 1; field_simp
  simp_rw [e]
  refine ⟨(integrable_exp_neg_mul_sq hb).div_const _, ?_⟩
  rw [integral_div, integral_gaussian]
  have : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by field_simp
  rw [this, div_self]
  exact Real.sqrt_ne_zero'.2 (by positivity)

lemma ker_int {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (ker (d := d) t) ∧ ∫ y, ker (d := d) t y = 1 := by
  obtain ⟨hi, he⟩ := gauss1 ht
  constructor
  · exact Integrable.fintype_prod
      (f := fun _ x => Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t))
      (μ := fun _ => volume) (fun _ => hi)
  · unfold ker
    rw [volume_pi, integral_fintype_prod_eq_prod
      (f := fun _ x => Real.exp (-(x ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t))
      (μ := fun _ => volume)]
    simp [he]

lemma test_meas_bdd {d : ℕ} {g : Space d → ℝ} (hg : SmoothTest g) :
    Measurable g ∧ ∃ C, ∀ x, ‖g x‖ ≤ C := by
  have hc : Continuous (fun y : Fin d → ℝ => g (project y)) := hg.continuous
  let s : Space d → (Fin d → ℝ) := fun x i =>
    ((AddCircle.measurableEquivIco (1 : ℝ) 0 (x i) : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)
  have hs : ∀ x, project (s x) = x := by
    intro x; funext i
    exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x i)
  have hsm : Measurable s := by
    refine measurable_pi_lambda _ fun i => ?_
    exact measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco (1 : ℝ) 0).measurable.comp (measurable_pi_apply i))
  have hmem : ∀ x, s x ∈ Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    intro x i _
    have := (AddCircle.measurableEquivIco (1 : ℝ) 0 (x i)).2
    simp only [zero_add, Set.mem_Ico] at this
    exact ⟨this.1, this.2.le⟩
  have hK : IsCompact (Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨?_, C, fun x => ?_⟩
  · have : g = (fun y => g (project y)) ∘ s := by funext x; simp [hs]
    rw [this]; exact hc.measurable.comp hsm
  · have := hC (s x) (hmem x); rwa [hs] at this

lemma fub {d : ℕ} (r : ℝ) (F : ℝ → Space d → ℝ) (g : Space d → ℝ)
    (hF : Integrable (fun z : ℝ × Space d => F z.1 z.2)
      ((volume.restrict (Set.Ioc 0 r)).prod volume))
    (hgm : Measurable g) (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    Integrable (fun x => (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x) ∧
    ∫ x, (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x =
      ∫ q in Set.Ioc 0 r, pairing (F q) (heat (r - q) g) := by
  set ρ : Measure (ℝ × Space d) := (volume.restrict (Set.Ioc 0 r)).prod volume with hρ
  set ν : Measure (Fin d → ℝ) := volume with hν
  have hae : ∀ᵐ w ∂ρ, w.1 < r := by
    have h1 : ∀ᵐ q ∂(volume.restrict (Set.Ioc 0 r)), q < r := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have : ∀ᵐ q ∂(volume : Measure ℝ), q ≠ r := by
        rw [ae_iff]; simp
      filter_upwards [this] with q hq hmem using lt_of_le_of_ne hmem.2 hq
    exact Measure.quasiMeasurePreserving_fst.ae h1
  have hpm := measurable_project (d := d)
  have hkm : Measurable fun z : (Fin d → ℝ) × (ℝ × Space d) => ker (r - z.2.1) z.1 := by
    unfold ker; fun_prop
  let Ψ0 : (Fin d → ℝ) × (ℝ × Space d) → ℝ := fun z => ker (r - z.2.1) z.1 * F z.2.1 z.2.2
  have hΨ0 : Integrable Ψ0 (ν.prod ρ) := by
    have hm : AEStronglyMeasurable Ψ0 (ν.prod ρ) :=
      hkm.aestronglyMeasurable.mul
        (hF.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    rw [integrable_prod_iff' hm]
    constructor
    · filter_upwards [hae] with w hw
      show Integrable (fun y => ker (r - w.1) y * F w.1 w.2) ν
      exact (ker_int (d := d) (sub_pos.2 hw)).1.mul_const _
    · refine hF.norm.congr ?_
      filter_upwards [hae] with w hw
      have hk := (ker_int (d := d) (sub_pos.2 hw)).2
      simp only [Ψ0, norm_mul, Real.norm_of_nonneg (ker_nonneg _ _)]
      rw [integral_mul_const, hk, one_mul]
  let Ψ2 : (Fin d → ℝ) × (ℝ × Space d) → ℝ := fun z => Ψ0 z * g (z.2.2 + project z.1)
  have hΨ2 : Integrable Ψ2 (ν.prod ρ) := by
    refine hΨ0.mul_bdd ?_ (ae_of_all _ fun z => hC _)
    exact (hgm.comp (measurable_snd.snd.add (hpm.comp measurable_fst))).aestronglyMeasurable
  let S : (Fin d → ℝ) × (ℝ × Space d) ≃ᵐ (Fin d → ℝ) × (ℝ × Space d) :=
    { toFun := fun z => (z.1, (z.2.1, z.2.2 - project z.1))
      invFun := fun z => (z.1, (z.2.1, z.2.2 + project z.1))
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      measurable_toFun := measurable_fst.prodMk (measurable_snd.fst.prodMk
        (measurable_snd.snd.sub (hpm.comp measurable_fst)))
      measurable_invFun := measurable_fst.prodMk (measurable_snd.fst.prodMk
        (measurable_snd.snd.add (hpm.comp measurable_fst))) }
  have hS : MeasurePreserving S (ν.prod ρ) (ν.prod ρ) := by
    refine MeasurePreserving.skew_product (f := id) (MeasurePreserving.id ν)
      (g := fun (y : Fin d → ℝ) (w : ℝ × Space d) => (w.1, w.2 - project y))
      ((measurable_snd.fst.prodMk (measurable_snd.snd.sub (hpm.comp measurable_fst))))
      (ae_of_all _ fun y => ?_)
    exact (MeasurePreserving.prod (MeasurePreserving.id _)
      (measurePreserving_sub_right (volume : Measure (Space d)) (project y))).map_eq
  let Φ : (Fin d → ℝ) × (ℝ × Space d) → ℝ := fun z =>
    ker (r - z.2.1) z.1 * F z.2.1 (z.2.2 - project z.1) * g z.2.2
  have hΦS : Φ = Ψ2 ∘ S := by
    funext z; simp [Φ, Ψ2, Ψ0, S]
  have hΦ : Integrable Φ (ν.prod ρ) := by
    rw [hΦS]; exact (hS.integrable_comp_emb S.measurableEmbedding).2 hΨ2
  have hΦΨ : ∫ z, Φ z ∂(ν.prod ρ) = ∫ z, Ψ2 z ∂(ν.prod ρ) := by
    rw [hΦS]; exact hS.integral_comp' Ψ2
  -- G side
  have hG1 : (fun w : ℝ × Space d => ∫ y, Φ (y, w) ∂ν) =ᵐ[ρ]
      fun w => heat (r - w.1) (F w.1) w.2 * g w.2 := by
    filter_upwards [hae] with w hw
    rw [heat_eq (sub_pos.2 hw), ← integral_mul_const]
  have hGint : Integrable (fun w : ℝ × Space d => heat (r - w.1) (F w.1) w.2 * g w.2) ρ :=
    hΦ.integral_prod_right.congr hG1
  have hGx : ∀ x, ∫ q in Set.Ioc 0 r, heat (r - q) (F q) x * g x =
      (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x := fun x => integral_mul_const _ _
  have hA : Integrable (fun x => (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x) := by
    have := hGint.integral_prod_right
    simp only [hGx] at this
    exact this
  have hGval : ∫ x, (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x = ∫ z, Φ z ∂(ν.prod ρ) := by
    rw [integral_prod_symm _ hΦ, integral_congr_ae hG1, integral_prod_symm _ hGint]
    simp only [hGx]
  -- pairing side
  have hP1 : (fun w : ℝ × Space d => ∫ y, Ψ2 (y, w) ∂ν) =ᵐ[ρ]
      fun w => F w.1 w.2 * heat (r - w.1) g w.2 := by
    filter_upwards [hae] with w hw
    have key : ∫ y, ker (r - w.1) y * g (w.2 + project y) ∂ν =
        ∫ y, ker (r - w.1) y * g (w.2 - project y) ∂ν := by
      rw [← integral_neg_eq_self (fun y => ker (r - w.1) y * g (w.2 + project y)) ν]
      simp [ker_neg, project_neg, sub_eq_add_neg]
    simp only [Ψ2, Ψ0]
    rw [heat_eq (sub_pos.2 hw), ← key, ← integral_const_mul]
    congr 1; funext y; ring
  have hPint : Integrable (fun w : ℝ × Space d => F w.1 w.2 * heat (r - w.1) g w.2) ρ :=
    hΨ2.integral_prod_right.congr hP1
  have hPval : ∫ z, Ψ2 z ∂(ν.prod ρ) = ∫ q in Set.Ioc 0 r, pairing (F q) (heat (r - q) g) := by
    rw [integral_prod_symm _ hΨ2, integral_congr_ae hP1, integral_prod _ hPint]
    rfl
  exact ⟨hA, by rw [hGval, hΦΨ, hPval]⟩

theorem sol : type_of% @OMA.S_mo_478744.main := by
  intro d r hr h H u X c φ F hH hX hF hu
  have hsplit : ∀ q y, splitCubic (u q y) (X q y) (c q) = F q y := by
    intro q y; simp only [F, φ, splitCubic, wickSquare, wickCube]; ring
  have h1 : ∀ x, φ r x = H x - (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) + X r x := by
    intro x
    have := hu x
    simp only [hsplit] at this
    simp only [φ]; rw [this]
  refine ⟨h1, fun g hg => ?_⟩
  obtain ⟨hgm, C, hC⟩ := test_meas_bdd hg
  have hF' : Integrable (fun z : ℝ × Space d => F z.1 z.2)
      ((volume.restrict (Set.Ioc 0 r)).prod volume) := by
    have := hF
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at this
    exact this
  obtain ⟨hGi, hGe⟩ := fub r F g hF' hgm C hC
  have hHg : Integrable (fun x => H x * g x) :=
    hH.1.mul_bdd hgm.aestronglyMeasurable (ae_of_all _ hC)
  have hXg : Integrable (fun x => X r x * g x) :=
    hX.mul_bdd hgm.aestronglyMeasurable (ae_of_all _ hC)
  have e1 : pairing (φ r) g = ∫ x, (H x * g x -
      (∫ q in Set.Ioc 0 r, heat (r - q) (F q) x) * g x + X r x * g x) := by
    unfold pairing; congr 1; funext x; rw [h1]; ring
  rw [e1, integral_add ?_ hXg, integral_sub hHg hGi, hGe, ← hH.2 g hg]
  · rfl
  · exact hHg.sub hGi

end OMA.P478744

theorem OMA.solution : type_of% @OMA.S_mo_478744.main := OMA.P478744.sol
