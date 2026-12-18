import OMAStatements.S_mo_102369
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

namespace OMA.P_mo_102369

open OMA.S_mo_102369 MeasureTheory Filter

private lemma ae_tendsto_of_tsum_ne_top {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (I_mol : ℕ → ℝ) (I : ℝ) (ε δ : ℕ → ℝ)
    (hsum : (∑' i : ℕ, μ {ω | ε i < |X i ω - I_mol i|}) ≠ ⊤)
    (hε : Tendsto ε atTop (nhds 0))
    (hδ : Tendsto δ atTop (nhds 0))
    (hbias : ∀ i, |I_mol i - I| ≤ δ i) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) atTop (nhds I) := by
  have hae : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, ω ∉ {ω | ε i < |X i ω - I_mol i|} :=
    ae_eventually_notMem hsum
  filter_upwards [hae] with ω hω
  have hsum_zero : Tendsto (fun i => ε i + δ i) atTop (nhds 0) := by
    simpa using hε.add hδ
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1 : ∀ᶠ i in atTop, ε i + δ i < η :=
    hsum_zero.eventually (Iio_mem_nhds hη)
  have h2 : ∀ᶠ i in atTop, |X i ω - I_mol i| ≤ ε i := by
    filter_upwards [hω] with i hi
    exact le_of_not_gt hi
  have hboth := h1.and h2
  rw [eventually_atTop] at hboth
  rcases hboth with ⟨N, hN⟩
  refine ⟨N, fun i hi => ?_⟩
  rcases hN i hi with ⟨hηi, hXi⟩
  rw [Real.dist_eq]
  calc
    |X i ω - I| = |(X i ω - I_mol i) + (I_mol i - I)| := by ring_nf
    _ ≤ |X i ω - I_mol i| + |I_mol i - I| := abs_add_le _ _
    _ ≤ ε i + δ i := add_le_add hXi (hbias i)
    _ < η := hηi

private lemma ae_tendsto_of_inv_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (I_mol : ℕ → ℝ) (I : ℝ) (ε δ : ℕ → ℝ)
    (hbound : ∀ i : ℕ, μ {ω | ε i < |X i ω - I_mol i|} ≤ ENNReal.ofReal (((i + 1 : ℝ) ^ 2)⁻¹))
    (hε : Tendsto ε atTop (nhds 0))
    (hδ : Tendsto δ atTop (nhds 0))
    (hbias : ∀ i, |I_mol i - I| ≤ δ i) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) atTop (nhds I) := by
  apply ae_tendsto_of_tsum_ne_top μ X I_mol I ε δ _ hε hδ hbias
  have hs : Summable (fun i : ℕ => ((i + 1 : ℝ) ^ 2)⁻¹) := by
    have h0 : Summable (fun i : ℕ => ((i : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have h1 := h0.comp_injective Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ] using h1
  have hle : (∑' i : ℕ, μ {ω | ε i < |X i ω - I_mol i|}) ≤
      ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℝ) ^ 2)⁻¹) :=
    ENNReal.tsum_le_tsum hbound
  have hlt : (∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℝ) ^ 2)⁻¹)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  exact (lt_of_le_of_lt hle hlt).ne

end OMA.P_mo_102369

theorem OMA.solution : type_of% @OMA.S_mo_102369.main := by
  exact ⟨fun μ X I_mol I ε δ hsum hε hδ hbias =>
      OMA.P_mo_102369.ae_tendsto_of_tsum_ne_top μ X I_mol I ε δ hsum hε hδ hbias,
    fun μ X I_mol I ε δ hbound hε hδ hbias =>
      OMA.P_mo_102369.ae_tendsto_of_inv_sq μ X I_mol I ε δ hbound hε hδ hbias⟩
