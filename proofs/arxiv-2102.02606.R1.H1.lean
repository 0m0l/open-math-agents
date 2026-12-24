import OMAReductions.R_arxiv_2102_02606_R1
import Mathlib

open OMA.S_arxiv_2102_02606 MeasureTheory Filter
open scoped ENNReal Topology

private theorem siteMoment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {N : ℕ} (S : Finset (Fin N)) (f : ℝ → ℝ) :
    (∫ ω : Fin N → ℝ, ∏ i ∈ S, f (ω i) ∂Measure.pi (fun _ => μ)) =
      (∫ x, f x ∂μ) ^ S.card := by
  let g : (i : Fin N) → ℝ → ℝ := fun i x => if i ∈ S then f x else 1
  have e : ∀ ω : Fin N → ℝ, (∏ i ∈ S, f (ω i)) = ∏ i, g i (ω i) := by
    intro ω
    simp [g]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod g]
  have eg : ∀ i, (∫ x, g i x ∂μ) = if i ∈ S then ∫ x, f x ∂μ else 1 := by
    intro i
    by_cases h : i ∈ S <;> simp [g,h]
  simp_rw [eg]
  rw [← Finset.prod_filter]
  simp

private theorem goodSites {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hs : ∀ᵐ p ∂μ, p ∈ Set.Icc α (1 - α)) (N : ℕ) :
    ∀ᵐ ω ∂Measure.pi (fun _ : Fin N => μ), ∀ i, ω i ∈ Set.Icc α (1-α) := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin N => μ) i).quasiMeasurePreserving.ae hs

private theorem ratePos {α p : ℝ} (ha : 0 < α) (hp : p ∈ Set.Icc α (1 - α)) :
    0 < rateRatio p :=
  div_pos (by linarith [hp.2]) (ha.trans_le hp.1)

theorem OMA.solution : OMA.R_arxiv_2102_02606_R1.H1 := by
  intro μ α q hμ ha hs _ _ hm δ hδ m S
  have hlim := ENNReal.tendsto_ofReal
    (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hδ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))))
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  let ν := Measure.pi (fun _ : Fin N => μ)
  let f := fun (j : Fin (m N)) (ω : Fin N → ℝ) =>
    ∏ i ∈ S N j, Real.rpow (rateRatio (ω i)) q
  have hi : ∀ j, (∫ ω, f j ω ∂ν) = 1 := by
    intro j
    unfold f ν
    rw [siteMoment (S N j) (fun x => Real.rpow (rateRatio x) q), hm, one_pow]
  let F := fun ω => ∑ j, f j ω
  have ht : ∀ j, Integrable (f j) ν := fun j =>
    Integrable.of_integral_ne_zero ((hi j).symm ▸ one_ne_zero)
  have he : (∫ ω, F ω ∂ν) = (m N : ℝ) := by
    unfold F
    rw [integral_finsetSum _ (fun j _ => ht j)]
    simp [hi]
  have hp : 0 ≤ᵐ[ν] F := by
    filter_upwards [goodSites hs N] with ω hw
    exact Finset.sum_nonneg fun j _ => Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (ratePos ha (hw i)).le _
  change ν {ω | (m N : ℝ) * (N:ℝ) ^ δ < F ω} ≤ ENNReal.ofReal (((N:ℝ) ^ δ)⁻¹)
  by_cases hz : m N = 0
  · have hf : ∀ ω, F ω = 0 := by
      intro ω
      have : IsEmpty (Fin (m N)) := by rw [hz]; infer_instance
      exact Finset.sum_of_isEmpty _
    simp [hz,hf]
  have hmark := mul_meas_ge_le_integral_of_nonneg hp
    (integrable_finsetSum _ fun j _ => ht j) ((m N:ℝ) * (N:ℝ) ^ δ)
  rw [he] at hmark
  refine le_trans (measure_mono (fun ω hw => show (m N : ℝ) * (N:ℝ) ^ δ ≤ F ω from (show (m N : ℝ) * (N:ℝ) ^ δ < F ω from hw).le) :
    ν {ω | (m N : ℝ) * (N:ℝ) ^ δ < F ω} ≤ ν {ω | (m N : ℝ) * (N:ℝ) ^ δ ≤ F ω}) ?_
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc] at hmark
  have hmpos : 0 < (m N:ℝ) := by positivity
  have hle := (mul_le_mul_iff_right₀ hmpos).mp (hmark.trans_eq (mul_one _).symm)
  rw [← one_div, le_div_iff₀' (by positivity : 0 < (N:ℝ)^δ)]
  exact hle
