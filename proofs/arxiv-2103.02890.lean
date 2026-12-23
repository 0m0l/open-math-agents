import OMAStatements.S_arxiv_2103_02890
import Mathlib

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.Arxiv210302890

theorem zero_notMem_approach {n : ℕ} (ζ : OMA.S_arxiv_2103_02890.Sphere n) :
    (0 : OMA.S_arxiv_2103_02890.Space n) ∉ OMA.S_arxiv_2103_02890.approach ζ := by
  intro h
  have h2 := h.2
  simp at h2

theorem area_top_dirac {n : ℕ} (s : ℝ) (hs : 0 < s) (f : OMA.S_arxiv_2103_02890.Space n → ℂ)
    (ζ : OMA.S_arxiv_2103_02890.Sphere n) :
    OMA.S_arxiv_2103_02890.area
      ((⊤ : ℝ≥0∞) • Measure.dirac (0 : OMA.S_arxiv_2103_02890.Space n)) s f ζ = 0 := by
  unfold OMA.S_arxiv_2103_02890.area
  have h0 : ((⊤ : ℝ≥0∞) • Measure.dirac (0 : OMA.S_arxiv_2103_02890.Space n)).restrict
      (OMA.S_arxiv_2103_02890.approach ζ) = 0 := by
    rw [Measure.restrict_eq_zero]
    simp [Measure.dirac_apply, zero_notMem_approach ζ]
  rw [h0, lintegral_zero_measure, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hs)]

theorem normalize_apply_ne_top {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) :
    OMA.S_arxiv_2103_02890.normalize μ S ≠ ⊤ := by
  unfold OMA.S_arxiv_2103_02890.normalize
  rw [Measure.smul_apply, smul_eq_mul]
  by_cases h0 : μ Set.univ = 0
  · have hS : μ S = 0 := measure_mono_null (Set.subset_univ S) h0
    simp [hS]
  by_cases ht : μ Set.univ = ⊤
  · simp [ht]
  · have hle : μ S ≤ μ Set.univ := measure_mono (Set.subset_univ S)
    have h1 : (μ Set.univ)⁻¹ * μ S ≤ 1 := by
      calc (μ Set.univ)⁻¹ * μ S ≤ (μ Set.univ)⁻¹ * μ Set.univ := by gcongr
        _ = 1 := ENNReal.inv_mul_cancel h0 ht
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h1

end OMA.Arxiv210302890

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2103_02890.main) := by
  intro h
  have h1 := (h 1 0 1 1 1 1 ((⊤ : ℝ≥0∞) • Measure.dirac (0 : OMA.S_arxiv_2103_02890.Space 1))
    one_pos (by norm_num) one_pos one_pos one_pos one_pos).1 le_rfl le_rfl
  have hB : OMA.S_arxiv_2103_02890.areaBounded 0 1 1 1
      ((⊤ : ℝ≥0∞) • Measure.dirac (0 : OMA.S_arxiv_2103_02890.Space 1)) := by
    refine ⟨0, fun f _ => ?_⟩
    intro N _
    have ha : OMA.S_arxiv_2103_02890.area
        ((⊤ : ℝ≥0∞) • Measure.dirac (0 : OMA.S_arxiv_2103_02890.Space 1)) 1 f = fun _ => 0 :=
      funext fun ζ => OMA.Arxiv210302890.area_top_dirac 1 one_pos f ζ
    rw [ha]
    refine ⟨⟨aemeasurable_const, ?_⟩, ?_⟩
    · simp [OMA.S_arxiv_2103_02890.pIntegral]
    · simp [OMA.S_arxiv_2103_02890.pIntegral]
  obtain ⟨C, hC⟩ := h1.1 hB
  have hmem0 : (0 : OMA.S_arxiv_2103_02890.Space 1) ∈ OMA.S_arxiv_2103_02890.ball 1 := by
    simp [OMA.S_arxiv_2103_02890.ball]
  have ht : (0 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
  have hmem : (0 : OMA.S_arxiv_2103_02890.Space 1) ∈
      OMA.S_arxiv_2103_02890.bergmanBall (0 : OMA.S_arxiv_2103_02890.Space 1) 1 := by
    refine ⟨hmem0, ?_⟩
    simpa using ht
  have hρ : OMA.S_arxiv_2103_02890.rho 0
      ((⊤ : ℝ≥0∞) • Measure.dirac (0 : OMA.S_arxiv_2103_02890.Space 1)) 1 0 = ⊤ := by
    unfold OMA.S_arxiv_2103_02890.rho
    rw [ENNReal.div_eq_top]
    right
    refine ⟨?_, OMA.Arxiv210302890.normalize_apply_ne_top _ _⟩
    simp [Measure.dirac_apply_of_mem hmem]
  have h0 := hC 0 hmem0
  rw [hρ] at h0
  simp at h0
