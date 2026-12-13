import OMAStatements.S_mo_93897
import Mathlib

open Filter Set MeasureTheory Topology
open scoped Pointwise symmDiff

namespace OMA.S_mo_93897.P

noncomputable def avg {G : Type*} [MeasurableSpace G] (μ : Measure G) (S : ℕ → Set G)
    (f : G → ℝ) (n : ℕ) : ℝ :=
  (μ.real (S n))⁻¹ * ∫ x in S n, f x ∂μ

lemma exists_lim (u : ℕ → ℝ) (C : ℝ) (hu : ∀ n, |u n| ≤ C) :
    ∃ L, Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 L) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
    (Ultrafilter.map u (hyperfilter ℕ)) (by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      exact univ_mem' (fun n => abs_le.mp (hu n)))
  refine ⟨x, ?_⟩
  rwa [Ultrafilter.coe_map] at hx

section
variable {G : Type*} [MeasurableSpace G] (μ : Measure G) (S : ℕ → Set G)
  (hS : ∀ n, MeasurableSet (S n) ∧ 0 < μ (S n) ∧ μ (S n) < ⊤)
include hS

lemma real_pos (n : ℕ) : 0 < μ.real (S n) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (ne_of_gt (hS n).2.1) (ne_of_lt (hS n).2.2)

lemma intOn {f : G → ℝ} (hf : boundedMeasurable f) (n : ℕ) : IntegrableOn f (S n) μ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact IntegrableOn.of_bound (hS n).2.2 hm.aestronglyMeasurable C (ae_of_all _ hC)

lemma avg_bound {f : G → ℝ} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) : |avg μ S f n| ≤ C := by
  have hp := real_pos μ S hS n
  have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S n) (hS n).2.2 (fun x _ => hC x)
  unfold avg
  rw [abs_mul, abs_inv, abs_of_pos hp]
  rw [Real.norm_eq_abs] at h
  rw [inv_mul_le_iff₀ hp]
  linarith

lemma lim_spec {f : G → ℝ} (hf : boundedMeasurable f) :
    Tendsto (avg μ S f) (hyperfilter ℕ : Filter ℕ)
      (𝓝 (limUnder (hyperfilter ℕ : Filter ℕ) (avg μ S f))) := by
  obtain ⟨-, C, hC⟩ := hf
  obtain ⟨L, hL⟩ := exists_lim _ C (avg_bound μ S hS hC)
  rw [hL.limUnder_eq]; exact hL

end

lemma translate {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (S : ℕ → Set G)
    (hS : ∀ n, MeasurableSet (S n) ∧ 0 < μ (S n) ∧ μ (S n) < ⊤)
    {f : G → ℝ} (hf : boundedMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (g : G) (n : ℕ) :
    |avg μ S (fun x => f (g * x)) n - avg μ S f n| ≤
      C * (μ.real ((g • S n) ∆ S n) / μ.real (S n)) := by
  have hp := real_pos μ S hS n
  have hA : MeasurableSet (g • S n) := (hS n).1.const_smul g
  have hB : MeasurableSet (S n) := (hS n).1
  have hμA : μ (g • S n) = μ (S n) := measure_smul μ g (S n)
  have hBf : μ (S n) ≠ ⊤ := ne_of_lt (hS n).2.2
  have hAf : μ (g • S n) ≠ ⊤ := by rw [hμA]; exact hBf
  have hcv : ∫ x in S n, f (g * x) ∂μ = ∫ y in g • S n, f y ∂μ := by
    have hmap : Measure.map (MeasurableEquiv.mulLeft g) μ = μ := by
      rw [MeasurableEquiv.coe_mulLeft]; exact (measurePreserving_mul_left μ g).map_eq
    have hpre : (MeasurableEquiv.mulLeft g) ⁻¹' (g • S n) = S n := by
      ext x
      rw [mem_preimage, MeasurableEquiv.coe_mulLeft]
      exact Set.smul_mem_smul_set_iff
    conv_rhs => rw [← hmap]
    rw [setIntegral_map_equiv, hpre]
    rfl
  have hfA : IntegrableOn f (g • S n) μ := by
    obtain ⟨hm, C', hC'⟩ := hf
    exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hAf) hm.aestronglyMeasurable C' (ae_of_all _ hC')
  have hfB : IntegrableOn f (S n) μ := intOn μ S hS hf n
  have e1 := integral_inter_add_sdiff hB hfA
  have e2 := integral_inter_add_sdiff hA hfB
  rw [inter_comm] at e2
  have b1 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := g • S n \ S n)
    (lt_of_le_of_lt (measure_mono sdiff_subset) (lt_top_iff_ne_top.mpr hAf)) (fun x _ => hC x)
  have b2 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S n \ g • S n)
    (lt_of_le_of_lt (measure_mono sdiff_subset) (hS n).2.2) (fun x _ => hC x)
  rw [Real.norm_eq_abs] at b1 b2
  have hsd := measureReal_symmDiff_eq (μ := μ) hA hB hAf hBf
  have key : |∫ y in g • S n, f y ∂μ - ∫ x in S n, f x ∂μ| ≤ C * μ.real ((g • S n) ∆ S n) := by
    rw [hsd, ← e1, ← e2]
    have : ∫ x in g • S n ∩ S n, f x ∂μ + ∫ x in g • S n \ S n, f x ∂μ -
        (∫ x in g • S n ∩ S n, f x ∂μ + ∫ x in S n \ g • S n, f x ∂μ) =
        ∫ x in g • S n \ S n, f x ∂μ - ∫ x in S n \ g • S n, f x ∂μ := by ring
    rw [this]
    calc _ ≤ |∫ x in g • S n \ S n, f x ∂μ| + |∫ x in S n \ g • S n, f x ∂μ| := abs_sub _ _
      _ ≤ _ := by linarith
  unfold avg
  rw [hcv, ← mul_sub, abs_mul, abs_inv, abs_of_pos hp]
  calc (μ.real (S n))⁻¹ * |∫ y in g • S n, f y ∂μ - ∫ x in S n, f x ∂μ|
      ≤ (μ.real (S n))⁻¹ * (C * μ.real ((g • S n) ∆ S n)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = C * (μ.real ((g • S n) ∆ S n) / μ.real (S n)) := by ring

end OMA.S_mo_93897.P

open OMA.S_mo_93897 OMA.S_mo_93897.P in
theorem OMA.solution : type_of% @OMA.S_mo_93897.main := by
  intro G _ _ _ μ _ S hS hF
  refine ⟨fun f => limUnder (hyperfilter ℕ : Filter ℕ) (avg μ S f), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Tendsto.limUnder_eq
    have : avg μ S 1 = fun _ => 1 := by
      funext n
      unfold avg
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (real_pos μ S hS n).ne'
    rw [this]; exact tendsto_const_nhds
  · intro f g hf hg
    apply Tendsto.limUnder_eq
    have : avg μ S (f + g) = fun n => avg μ S f n + avg μ S g n := by
      funext n
      unfold avg
      simp only [Pi.add_apply]
      rw [integral_add (intOn μ S hS hf n) (intOn μ S hS hg n)]
      ring
    rw [this]
    exact (lim_spec μ S hS hf).add (lim_spec μ S hS hg)
  · intro c f hf
    apply Tendsto.limUnder_eq
    have : avg μ S (c • f) = fun n => c * avg μ S f n := by
      funext n
      unfold avg
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul]
      ring
    rw [this]
    exact (lim_spec μ S hS hf).const_mul c
  · intro f hf hpos
    apply ge_of_tendsto' (lim_spec μ S hS hf)
    intro n
    unfold avg
    have := real_pos μ S hS n
    have : 0 ≤ ∫ x in S n, f x ∂μ := integral_nonneg hpos
    positivity
  · intro g f hf
    obtain ⟨hm, C, hC⟩ := hf
    apply Tendsto.limUnder_eq
    have hL := lim_spec μ S hS ⟨hm, C, hC⟩
    have hd : Tendsto (fun n => avg μ S (fun x => f (g * x)) n - avg μ S f n) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a := fun n => C * (μ.real ((g • S n) ∆ S n) / μ.real (S n)))
        (fun n => by rw [Real.norm_eq_abs]; exact translate μ S hS ⟨hm, C, hC⟩ hC g n)
      simpa using (hF g).const_mul C
    have hd' := hd.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
    have := hd'.add hL
    simpa using this
  · intro f g _ _ hfg
    have : avg μ S f = avg μ S g := by
      funext n
      unfold avg
      rw [integral_congr_ae (ae_restrict_of_ae hfg)]
    simp only [this]
