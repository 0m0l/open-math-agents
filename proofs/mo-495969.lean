import OMAStatements.S_mo_495969
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Filter Set Topology
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform

namespace OMA.Mo495969

open OMA.S_mo_495969

/-! ### Section 1: Basic energy algebra, isometries, and radial integrability -/

lemma normalization_pos {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < normalization n s := by
  unfold normalization
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < Real.Gamma ((n : ℝ) / 2 + s) :=
    Real.Gamma_pos_of_pos (by positivity)
  have h3 : (0 : ℝ) < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have h4 : (0 : ℝ) < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (by linarith)
  positivity

noncomputable def gagliardo {n : ℕ} (s : ℝ) (u : Space n → ℝ) : ℝ :=
  ∫ xy : Space n × Space n,
    (u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) ∂(volume.prod volume)

lemma gagliardo_nonneg {n : ℕ} (s : ℝ) (u : Space n → ℝ) : 0 ≤ gagliardo s u := by
  unfold gagliardo
  apply integral_nonneg
  intro xy
  positivity

lemma energy_self_eq {n : ℕ} (s : ℝ) (u : Space n → ℝ) :
    energy s u u = normalization n s / 2 * gagliardo s u := by
  unfold energy gagliardo
  congr 1
  apply integral_congr_ae
  filter_upwards with xy
  ring

lemma energy_nonneg {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (u : Space n → ℝ) :
    0 ≤ energy s u u := by
  rw [energy_self_eq]
  exact mul_nonneg (div_nonneg (normalization_pos hs0 hs1).le (by norm_num)) (gagliardo_nonneg s u)

lemma hasEnergy_zero {n : ℕ} (s : ℝ) : HasEnergy s (0 : Space n → ℝ) := by
  refine ⟨MemLp.zero, ?_⟩
  simp

lemma hasEnergy_smul {n : ℕ} {s : ℝ} (c : ℝ) {u : Space n → ℝ} (hu : HasEnergy s u) :
    HasEnergy s (c • u) := by
  refine ⟨hu.1.const_smul c, ?_⟩
  have h : (fun xy : Space n × Space n =>
      ((c • u) xy.1 - (c • u) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) =
      fun xy => c ^ 2 * ((u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) := by
    ext xy
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact hu.2.const_mul (c ^ 2)

lemma hasEnergy_add {n : ℕ} {s : ℝ} {u v : Space n → ℝ}
    (hu : HasEnergy s u) (hv : HasEnergy s v) : HasEnergy s (u + v) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun xy : Space n × Space n =>
        ((u + v) xy.1 - (u + v) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
      (volume.prod volume) := by
    have h1 := hu.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
    have h2 := hu.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
    have h3 := hv.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
    have h4 := hv.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
    have hnum : AEStronglyMeasurable
        (fun xy : Space n × Space n => ((u + v) xy.1 - (u + v) xy.2) ^ 2)
        (volume.prod volume) := ((h1.add h3).sub (h2.add h4)).pow 2
    have hden : Measurable (fun xy : Space n × Space n =>
        (‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹) :=
      (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _).inv
    convert hnum.mul hden.aestronglyMeasurable using 1
    ext xy; simp [div_eq_mul_inv]
  refine ((hu.2.add hv.2).const_mul 2).mono' hmeas ?_
  filter_upwards with xy
  have hd : 0 ≤ ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hd)]
  have hsq : ((u xy.1 + v xy.1) - (u xy.2 + v xy.2)) ^ 2 ≤
      2 * ((u xy.1 - u xy.2) ^ 2 + (v xy.1 - v xy.2) ^ 2) := by
    have : 0 ≤ ((u xy.1 - u xy.2) - (v xy.1 - v xy.2)) ^ 2 := sq_nonneg _
    nlinarith
  calc ((u + v) xy.1 - (u + v) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
      = ((u xy.1 + v xy.1) - (u xy.2 + v xy.2)) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) := rfl
    _ ≤ (2 * ((u xy.1 - u xy.2) ^ 2 + (v xy.1 - v xy.2) ^ 2)) /
          ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) := div_le_div_of_nonneg_right hsq hd
    _ = 2 * ((u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) +
          (v xy.1 - v xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) := by ring

lemma hasEnergy_sub {n : ℕ} {s : ℝ} {u v : Space n → ℝ}
    (hu : HasEnergy s u) (hv : HasEnergy s v) : HasEnergy s (u - v) := by
  have : u - v = u + (-1 : ℝ) • v := by ext x; simp [sub_eq_add_neg]
  rw [this]
  exact hasEnergy_add hu (hasEnergy_smul (-1) hv)

lemma hasEnergy_congr_ae {n : ℕ} {s : ℝ} {u v : Space n → ℝ}
    (hu : HasEnergy s u) (h : u =ᵐ[volume] v) : HasEnergy s v := by
  refine ⟨hu.1.ae_eq h, ?_⟩
  refine hu.2.congr ?_
  have h1 : (fun xy : Space n × Space n => u xy.1) =ᵐ[volume.prod volume]
      fun xy => v xy.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n)))).ae_eq_comp h
  have h2 : (fun xy : Space n × Space n => u xy.2) =ᵐ[volume.prod volume]
      fun xy => v xy.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n)))).ae_eq_comp h
  filter_upwards [h1, h2] with xy hxy1 hxy2
  simp only [hxy1, hxy2]

lemma energy_integrable {n : ℕ} {s : ℝ} {u v : Space n → ℝ}
    (hu : HasEnergy s u) (hv : HasEnergy s v) :
    Integrable (fun xy : Space n × Space n =>
      ((u xy.1 - u xy.2) * (v xy.1 - v xy.2)) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
      (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun xy : Space n × Space n =>
        ((u xy.1 - u xy.2) * (v xy.1 - v xy.2)) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
      (volume.prod volume) := by
    have h1 := hu.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
    have h2 := hu.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
    have h3 := hv.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
    have h4 := hv.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
    have hnum : AEStronglyMeasurable
        (fun xy : Space n × Space n => (u xy.1 - u xy.2) * (v xy.1 - v xy.2))
        (volume.prod volume) := (h1.sub h2).mul (h3.sub h4)
    have hden : Measurable (fun xy : Space n × Space n =>
        (‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹) :=
      (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _).inv
    convert hnum.mul hden.aestronglyMeasurable using 1
    ext xy; simp [div_eq_mul_inv]
  refine ((hu.2.add hv.2).const_mul (1 / 2 : ℝ)).mono' hmeas ?_
  filter_upwards with xy
  have hd : 0 ≤ ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hd]
  have hab : |(u xy.1 - u xy.2) * (v xy.1 - v xy.2)| ≤
      (1 / 2 : ℝ) * ((u xy.1 - u xy.2) ^ 2 + (v xy.1 - v xy.2) ^ 2) := by
    rw [abs_mul]
    have : 0 ≤ (|u xy.1 - u xy.2| - |v xy.1 - v xy.2|) ^ 2 := sq_nonneg _
    have h1 : |u xy.1 - u xy.2| ^ 2 = (u xy.1 - u xy.2) ^ 2 := sq_abs _
    have h2 : |v xy.1 - v xy.2| ^ 2 = (v xy.1 - v xy.2) ^ 2 := sq_abs _
    nlinarith
  calc |(u xy.1 - u xy.2) * (v xy.1 - v xy.2)| / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
      ≤ ((1 / 2 : ℝ) * ((u xy.1 - u xy.2) ^ 2 + (v xy.1 - v xy.2) ^ 2)) /
          ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) := div_le_div_of_nonneg_right hab hd
    _ = 1 / 2 * ((u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) +
          (v xy.1 - v xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) := by ring

lemma energy_symm {n : ℕ} (s : ℝ) (u v : Space n → ℝ) : energy s u v = energy s v u := by
  unfold energy
  congr 1
  apply integral_congr_ae
  filter_upwards with xy
  ring

lemma energy_add_left {n : ℕ} {s : ℝ} {u₁ u₂ v : Space n → ℝ}
    (hu₁ : HasEnergy s u₁) (hu₂ : HasEnergy s u₂) (hv : HasEnergy s v) :
    energy s (u₁ + u₂) v = energy s u₁ v + energy s u₂ v := by
  unfold energy
  rw [← mul_add, ← integral_add (energy_integrable hu₁ hv) (energy_integrable hu₂ hv)]
  congr 1
  apply integral_congr_ae
  filter_upwards with xy
  simp only [Pi.add_apply]
  ring

lemma energy_add_right {n : ℕ} {s : ℝ} {u v₁ v₂ : Space n → ℝ}
    (hu : HasEnergy s u) (hv₁ : HasEnergy s v₁) (hv₂ : HasEnergy s v₂) :
    energy s u (v₁ + v₂) = energy s u v₁ + energy s u v₂ := by
  rw [energy_symm, energy_add_left hv₁ hv₂ hu, energy_symm, energy_symm s v₂ u]

lemma energy_smul_left {n : ℕ} (s c : ℝ) (u v : Space n → ℝ) :
    energy s (c • u) v = c * energy s u v := by
  unfold energy
  have h : (fun xy : Space n × Space n =>
      (((c • u) xy.1 - (c • u) xy.2) * (v xy.1 - v xy.2)) /
        ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) =
      fun xy => c * (((u xy.1 - u xy.2) * (v xy.1 - v xy.2)) /
        ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) := by
    ext xy; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [h, integral_const_mul]
  ring

lemma energy_smul_right {n : ℕ} (s c : ℝ) (u v : Space n → ℝ) :
    energy s u (c • v) = c * energy s u v := by
  rw [energy_symm, energy_smul_left, energy_symm]

lemma energy_sub_left {n : ℕ} {s : ℝ} {u₁ u₂ v : Space n → ℝ}
    (hu₁ : HasEnergy s u₁) (hu₂ : HasEnergy s u₂) (hv : HasEnergy s v) :
    energy s (u₁ - u₂) v = energy s u₁ v - energy s u₂ v := by
  have : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by ext x; simp [sub_eq_add_neg]
  rw [this, energy_add_left hu₁ (hasEnergy_smul (-1) hu₂) hv, energy_smul_left]
  ring

lemma energy_sub_right {n : ℕ} {s : ℝ} {u v₁ v₂ : Space n → ℝ}
    (hu : HasEnergy s u) (hv₁ : HasEnergy s v₁) (hv₂ : HasEnergy s v₂) :
    energy s u (v₁ - v₂) = energy s u v₁ - energy s u v₂ := by
  rw [energy_symm, energy_sub_left hv₁ hv₂ hu, energy_symm, energy_symm s v₂ u]

lemma energy_congr_ae {n : ℕ} {s : ℝ} {u₁ u₂ v₁ v₂ : Space n → ℝ}
    (hu : u₁ =ᵐ[volume] u₂) (hv : v₁ =ᵐ[volume] v₂) :
    energy s u₁ v₁ = energy s u₂ v₂ := by
  unfold energy
  congr 1
  apply integral_congr_ae
  have hu1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n)))).ae_eq_comp hu
  have hu2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n)))).ae_eq_comp hu
  have hv1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n)))).ae_eq_comp hv
  have hv2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n)))).ae_eq_comp hv
  filter_upwards [hu1, hu2, hv1, hv2] with xy h1 h2 h3 h4
  dsimp only [Function.comp_apply] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

lemma energy_cauchy_schwarz {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u v : Space n → ℝ} (hu : HasEnergy s u) (hv : HasEnergy s v) :
    |energy s u v| ≤ Real.sqrt (energy s u u) * Real.sqrt (energy s v v) := by
  have hq : ∀ t : ℝ, 0 ≤ energy s (u + t • v) (u + t • v) := fun t => energy_nonneg hs0 hs1 _
  have hexp : ∀ t : ℝ, energy s (u + t • v) (u + t • v) =
      energy s u u + 2 * t * energy s u v + t ^ 2 * energy s v v := by
    intro t
    rw [energy_add_left hu (hasEnergy_smul t hv) (hasEnergy_add hu (hasEnergy_smul t hv)),
      energy_add_right hu hu (hasEnergy_smul t hv),
      energy_add_right (hasEnergy_smul t hv) hu (hasEnergy_smul t hv),
      energy_smul_left, energy_smul_right, energy_smul_left, energy_smul_right,
      energy_symm s v u]
    ring
  have hdisc : energy s u v ^ 2 ≤ energy s u u * energy s v v := by
    by_cases hv0 : energy s v v = 0
    · rw [hv0, mul_zero]
      by_contra hne
      push Not at hne
      have hb : energy s u v ≠ 0 := by intro h0; rw [h0] at hne; norm_num at hne
      have h1 := hq (-(energy s u u + 1) / (2 * energy s u v))
      rw [hexp, hv0] at h1
      have h2 : energy s u u + 2 * (-(energy s u u + 1) / (2 * energy s u v)) * energy s u v +
          (-(energy s u u + 1) / (2 * energy s u v)) ^ 2 * 0 = -1 := by
        field_simp [hb]; ring
      linarith
    · have hvpos : 0 < energy s v v := lt_of_le_of_ne (energy_nonneg hs0 hs1 v) (Ne.symm hv0)
      have h1 := hq (-energy s u v / energy s v v)
      rw [hexp] at h1
      have h2 : energy s u u + 2 * (-energy s u v / energy s v v) * energy s u v +
          (-energy s u v / energy s v v) ^ 2 * energy s v v =
          (energy s u u * energy s v v - energy s u v ^ 2) / energy s v v := by
        field_simp [hvpos.ne']; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨_, h1⟩
      · linarith
      · linarith
  have hsq : |energy s u v| ≤ Real.sqrt (energy s u u * energy s v v) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdisc
  rwa [Real.sqrt_mul (energy_nonneg hs0 hs1 u)] at hsq

lemma hasEnergy_comp_linearIsometryEquiv {n : ℕ} {s : ℝ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) {u : Space n → ℝ} (hu : HasEnergy s u) :
    HasEnergy s (u ∘ e) := by
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hmp2 : MeasurePreserving (Prod.map e e) (volume.prod volume) (volume.prod volume) :=
    hmp.prod hmp
  refine ⟨hu.1.comp_measurePreserving hmp, ?_⟩
  have heq : (fun xy : Space n × Space n =>
      ((u ∘ e) xy.1 - (u ∘ e) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) =
      (fun xy : Space n × Space n =>
        (u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) ∘ Prod.map e e := by
    ext ⟨x, y⟩
    simp only [Function.comp_apply, Prod.map_apply]
    have hnorm : ‖e x - e y‖ = ‖x - y‖ := by rw [← map_sub, e.norm_map]
    rw [hnorm]
  rw [heq]
  exact (hmp2.integrable_comp_emb (e.toHomeomorph.prodCongr e.toHomeomorph).measurableEmbedding).mpr hu.2

lemma energy_comp_linearIsometryEquiv {n : ℕ} (s : ℝ)
    (e : Space n ≃ₗᵢ[ℝ] Space n) (u v : Space n → ℝ) :
    energy s (u ∘ e) (v ∘ e) = energy s u v := by
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hmp2 : MeasurePreserving (Prod.map e e) (volume.prod volume) (volume.prod volume) :=
    hmp.prod hmp
  unfold energy
  congr 1
  have heq : (fun xy : Space n × Space n =>
      (((u ∘ e) xy.1 - (u ∘ e) xy.2) * ((v ∘ e) xy.1 - (v ∘ e) xy.2)) /
        ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) =
      (fun xy : Space n × Space n =>
        ((u xy.1 - u xy.2) * (v xy.1 - v xy.2)) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) ∘
        Prod.map e e := by
    ext ⟨x, y⟩
    simp only [Function.comp_apply, Prod.map_apply]
    have hnorm : ‖e x - e y‖ = ‖x - y‖ := by rw [← map_sub, e.norm_map]
    rw [hnorm]
  rw [heq]
  exact hmp2.integral_comp (e.toHomeomorph.prodCongr e.toHomeomorph).measurableEmbedding
    (fun xy : Space n × Space n =>
      ((u xy.1 - u xy.2) * (v xy.1 - v xy.2)) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))

lemma hasEnergy_comp_add_right {n : ℕ} {s : ℝ} (h : Space n) {u : Space n → ℝ}
    (hu : HasEnergy s u) : HasEnergy s (fun x => u (x + h)) := by
  have hmp : MeasurePreserving (· + h) volume volume := measurePreserving_add_right volume h
  have hmp2 : MeasurePreserving (Prod.map (· + h) (· + h)) (volume.prod volume) (volume.prod volume) :=
    hmp.prod hmp
  refine ⟨hu.1.comp_measurePreserving hmp, ?_⟩
  have heq : (fun xy : Space n × Space n =>
      (u (xy.1 + h) - u (xy.2 + h)) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) =
      (fun xy : Space n × Space n =>
        (u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) ∘
        Prod.map (· + h) (· + h) := by
    ext ⟨x, y⟩
    simp only [Function.comp_apply, Prod.map_apply, add_sub_add_right_eq_sub]
  rw [heq]
  have hemb : MeasurableEmbedding (Prod.map (· + h) (· + h) : Space n × Space n → Space n × Space n) :=
    ((Homeomorph.addRight h).prodCongr (Homeomorph.addRight h)).measurableEmbedding
  exact (hmp2.integrable_comp_emb hemb).mpr hu.2

lemma energy_comp_add_right {n : ℕ} (s : ℝ) (h : Space n) (u v : Space n → ℝ) :
    energy s (fun x => u (x + h)) (fun x => v (x + h)) = energy s u v := by
  have hmp : MeasurePreserving (· + h) volume volume := measurePreserving_add_right volume h
  have hmp2 : MeasurePreserving (Prod.map (· + h) (· + h)) (volume.prod volume) (volume.prod volume) :=
    hmp.prod hmp
  unfold energy
  congr 1
  have heq : (fun xy : Space n × Space n =>
      ((u (xy.1 + h) - u (xy.2 + h)) * (v (xy.1 + h) - v (xy.2 + h))) /
        ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) =
      (fun xy : Space n × Space n =>
        ((u xy.1 - u xy.2) * (v xy.1 - v xy.2)) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) ∘
        Prod.map (· + h) (· + h) := by
    ext ⟨x, y⟩
    simp only [Function.comp_apply, Prod.map_apply, add_sub_add_right_eq_sub]
  rw [heq]
  have hemb : MeasurableEmbedding (Prod.map (· + h) (· + h) : Space n × Space n → Space n × Space n) :=
    ((Homeomorph.addRight h).prodCongr (Homeomorph.addRight h)).measurableEmbedding
  exact hmp2.integral_comp hemb (fun xy : Space n × Space n =>
    ((u xy.1 - u xy.2) * (v xy.1 - v xy.2)) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))

/-- Volume of a ball in `Space n`. -/
lemma volume_ball_space {n : ℕ} (hn : 0 < n) (x : Space n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal r ^ n * volume (Metric.ball (0 : Space n) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Space n) := inferInstance
  have h := Measure.addHaar_ball (volume : Measure (Space n)) x hr
  have hdim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  rw [h, ENNReal.ofReal_pow hr, hdim]

lemma volume_unitBall_pos {n : ℕ} : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Space n) 1) :=
  Metric.measure_ball_pos volume 0 zero_lt_one

lemma volume_unitBall_ne_top {n : ℕ} : volume (Metric.ball (0 : Space n) 1) ≠ ⊤ :=
  (measure_ball_lt_top (x := (0 : Space n)) (r := 1)).ne

lemma volume_unitBall_toReal_pos {n : ℕ} :
    0 < (volume (Metric.ball (0 : Space n) 1)).toReal :=
  ENNReal.toReal_pos volume_unitBall_pos.ne' volume_unitBall_ne_top

lemma volume_ball_toReal {n : ℕ} (hn : 0 < n) (x : Space n) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball x r)).toReal = r ^ n * (volume (Metric.ball (0 : Space n) 1)).toReal := by
  rw [volume_ball_space hn x hr, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]

/-- Dyadic-shell integrability of `‖x‖ ^ α` on a ball `Metric.ball 0 R` when `-(n : ℝ) < α`. -/
lemma integrableOn_norm_rpow_ball {n : ℕ} (hn : 0 < n) {α R : ℝ}
    (hα : -(n : ℝ) < α) (hR : 0 < R) :
    IntegrableOn (fun x : Space n => ‖x‖ ^ α) (Metric.ball 0 R) volume := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Space n) := inferInstance
  have hmeas : AEStronglyMeasurable (fun x : Space n => ‖x‖ ^ α)
      (volume.restrict (Metric.ball 0 R)) :=
    (continuous_norm.measurable.pow_const α).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hnn : ∀ x : Space n, ‖‖x‖ ^ α‖ₑ = ENNReal.ofReal (‖x‖ ^ α) := fun x => by
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) α)]
  simp_rw [hnn]
  let A : ℕ → Set (Space n) := fun k =>
    {x | R / (2 : ℝ) ^ (k + 1) ≤ ‖x‖ ∧ ‖x‖ < R / (2 : ℝ) ^ k}
  have hsub : Metric.ball (0 : Space n) R \ {0} ⊆ ⋃ k : ℕ, A k := by
    intro x ⟨hxB, hx0⟩
    rw [Metric.mem_ball, dist_zero_right] at hxB
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hgt : 1 < R / ‖x‖ := (one_lt_div hpos).mpr hxB
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log (R / ‖x‖) / Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2m : R / ‖x‖ < (2 : ℝ) ^ m := by
      have h1 : Real.log (R / ‖x‖) < (m : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hm
      have h2 : Real.log (R / ‖x‖) < Real.log ((2 : ℝ) ^ m) := by
        simpa [Real.log_pow] using h1
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h2
    have hex : ∃ k : ℕ, R / (2 : ℝ) ^ (k + 1) ≤ ‖x‖ := by
      refine ⟨m, ?_⟩
      have hlt : R / (2 : ℝ) ^ m < ‖x‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp h2m
        linarith
      have hle : R / (2 : ℝ) ^ (m + 1) ≤ R / (2 : ℝ) ^ m := by
        apply div_le_div_of_nonneg_left hR.le (by positivity)
        have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
        exact this
      linarith
    classical
    let k := Nat.find hex
    have hk : R / (2 : ℝ) ^ (k + 1) ≤ ‖x‖ := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨k, hk, ?_⟩
    rcases hkeq : k with _ | j
    · simpa using hxB
    · have hj : ¬ R / (2 : ℝ) ^ (j + 1) ≤ ‖x‖ :=
        Nat.find_min hex (m := j) (by omega)
      exact lt_of_not_ge hj
  have hzero : volume ({0} : Set (Space n)) = 0 := measure_singleton 0
  have hle1 : ∫⁻ x in Metric.ball (0 : Space n) R, ENNReal.ofReal (‖x‖ ^ α) ≤
      ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ α) := by
    have hdiff_eq : volume.restrict (Metric.ball (0 : Space n) R \ {0}) =
        volume.restrict (Metric.ball (0 : Space n) R) := by
      apply Measure.restrict_congr_set
      exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right hzero)
    calc ∫⁻ x in Metric.ball (0 : Space n) R, ENNReal.ofReal (‖x‖ ^ α)
        = ∫⁻ x in Metric.ball (0 : Space n) R \ {0}, ENNReal.ofReal (‖x‖ ^ α) := by
          rw [hdiff_eq]
      _ ≤ ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (‖x‖ ^ α) :=
          lintegral_mono_set hsub
      _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ α) :=
          lintegral_iUnion_le _ _
  let q : ℝ := (2 : ℝ) ^ (-((n : ℝ) + α))
  have hq_nonneg : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq_lt_one : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C : ℝ := R ^ α * max 1 ((2 : ℝ) ^ (-α)) * R ^ n
  have hC_nonneg : 0 ≤ C := by positivity
  have hterm : ∀ k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ α) ≤
      ENNReal.ofReal C * volume (Metric.ball (0 : Space n) 1) * (ENNReal.ofReal q) ^ k := by
    intro k
    have hbound : ∀ x ∈ A k, ‖x‖ ^ α ≤ R ^ α * max 1 ((2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k := by
      intro x ⟨hlo, hhi⟩
      have hpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hlo
      have hpow : (2 : ℝ) ^ (-(k : ℝ) * α) = ((2 : ℝ) ^ (-α)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      by_cases hα0 : 0 ≤ α
      · calc ‖x‖ ^ α ≤ (R / (2 : ℝ) ^ k) ^ α := Real.rpow_le_rpow hpos.le hhi.le hα0
          _ = R ^ α * ((2 : ℝ) ^ k) ^ (-α) := by
              rw [div_eq_mul_inv, Real.mul_rpow hR.le (by positivity), Real.inv_rpow (by positivity),
                Real.rpow_neg (by positivity)]
          _ = R ^ α * ((2 : ℝ) ^ (-α)) ^ k := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 2; ring
          _ ≤ R ^ α * max 1 ((2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k := by
              have h1 : 1 ≤ max 1 ((2 : ℝ) ^ (-α)) := le_max_left _ _
              have h2 : 0 ≤ R ^ α := Real.rpow_nonneg hR.le _
              have h3 : 0 ≤ ((2 : ℝ) ^ (-α)) ^ k := by positivity
              have h4 : R ^ α * 1 ≤ R ^ α * max 1 ((2 : ℝ) ^ (-α)) :=
                mul_le_mul_of_nonneg_left h1 h2
              simpa [mul_one] using mul_le_mul_of_nonneg_right h4 h3
      · push Not at hα0
        calc ‖x‖ ^ α ≤ (R / (2 : ℝ) ^ (k + 1)) ^ α :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hlo hα0.le
          _ = R ^ α * ((2 : ℝ) ^ (k + 1)) ^ (-α) := by
              rw [div_eq_mul_inv, Real.mul_rpow hR.le (by positivity), Real.inv_rpow (by positivity),
                Real.rpow_neg (by positivity)]
          _ = R ^ α * (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ k := by
              rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
              have : ((2 : ℝ) ^ k) ^ (-α) = ((2 : ℝ) ^ (-α)) ^ k := by
                rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
                  ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k, ← Real.rpow_mul (by norm_num)]
                congr 1; ring
              rw [this]; ring
          _ ≤ R ^ α * max 1 ((2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k := by
              have h1 : (2 : ℝ) ^ (-α) ≤ max 1 ((2 : ℝ) ^ (-α)) := le_max_right _ _
              have h2 : 0 ≤ R ^ α := Real.rpow_nonneg hR.le _
              have h3 : 0 ≤ ((2 : ℝ) ^ (-α)) ^ k := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h3
    have hAsub : A k ⊆ Metric.ball (0 : Space n) (R / (2 : ℝ) ^ k) := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      exact hx.2
    calc ∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ α)
        ≤ ∫⁻ _ in A k, ENNReal.ofReal (R ^ α * max 1 ((2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k) := by
          apply setLIntegral_mono_ae (by fun_prop)
          filter_upwards with x hx
          exact ENNReal.ofReal_le_ofReal (hbound x hx)
      _ = ENNReal.ofReal (R ^ α * max 1 ((2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k) * volume (A k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (R ^ α * max 1 ((2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k) *
            volume (Metric.ball (0 : Space n) (R / (2 : ℝ) ^ k)) := by
          gcongr
      _ = ENNReal.ofReal C * volume (Metric.ball (0 : Space n) 1) * (ENNReal.ofReal q) ^ k := by
          rw [volume_ball_space hn 0 (by positivity)]
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hq_nonneg]
          have heq : R ^ α * max 1 ((2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ k *
              (R / (2 : ℝ) ^ k) ^ n = C * q ^ k := by
            have hqpow : q ^ k = ((2 : ℝ) ^ (-α)) ^ k * ((2 : ℝ) ^ k)⁻¹ ^ n := by
              change ((2 : ℝ) ^ (-((n : ℝ) + α))) ^ k = _
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ (-α)), ← Real.rpow_mul (by norm_num),
                inv_pow, ← pow_mul, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num),
                ← Real.rpow_add (by norm_num)]
              congr 1; push_cast; ring
            rw [div_eq_mul_inv, mul_pow, hqpow]
            dsimp only [C]; ring
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), heq,
            ENNReal.ofReal_mul hC_nonneg]
          ring
  calc ∫⁻ x in Metric.ball (0 : Space n) R, ENNReal.ofReal (‖x‖ ^ α)
      ≤ ∑' k : ℕ, (ENNReal.ofReal C * volume (Metric.ball (0 : Space n) 1) * (ENNReal.ofReal q) ^ k) :=
        hle1.trans (ENNReal.tsum_le_tsum hterm)
    _ = ENNReal.ofReal C * volume (Metric.ball (0 : Space n) 1) * ∑' k : ℕ, (ENNReal.ofReal q) ^ k := by
        rw [ENNReal.tsum_mul_left]
    _ < ⊤ := by
        apply ENNReal.mul_lt_top
        · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_ball_lt_top)
        · rw [ENNReal.tsum_geometric]
          exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hq_lt_one))

/-- Dyadic-shell integrability of `‖x‖ ^ α` outside a ball when `α < -(n : ℝ)`. -/
lemma integrableOn_norm_rpow_compl_ball {n : ℕ} (hn : 0 < n) {α R : ℝ}
    (hα : α < -(n : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun x : Space n => ‖x‖ ^ α) (Metric.ball 0 R)ᶜ volume := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Space n) := inferInstance
  have hmeas : AEStronglyMeasurable (fun x : Space n => ‖x‖ ^ α)
      (volume.restrict (Metric.ball 0 R)ᶜ) :=
    (continuous_norm.measurable.pow_const α).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hnn : ∀ x : Space n, ‖‖x‖ ^ α‖ₑ = ENNReal.ofReal (‖x‖ ^ α) := fun x => by
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg x) α)]
  simp_rw [hnn]
  let B : ℕ → Set (Space n) := fun k =>
    {x | R * (2 : ℝ) ^ k ≤ ‖x‖ ∧ ‖x‖ < R * (2 : ℝ) ^ (k + 1)}
  have hsub : (Metric.ball (0 : Space n) R)ᶜ ⊆ ⋃ k : ℕ, B k := by
    intro x hx
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    have hge1 : 1 ≤ ‖x‖ / R := (one_le_div hR).mpr hx
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log (‖x‖ / R) / Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2m : ‖x‖ / R < (2 : ℝ) ^ m := by
      have h1 : Real.log (‖x‖ / R) < (m : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hm
      have h2 : Real.log (‖x‖ / R) < Real.log ((2 : ℝ) ^ m) := by
        simpa [Real.log_pow] using h1
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h2
    have hex : ∃ k : ℕ, ‖x‖ < R * (2 : ℝ) ^ (k + 1) := by
      refine ⟨m, ?_⟩
      have h1 : ‖x‖ < R * (2 : ℝ) ^ m := by
        have := (div_lt_iff₀ hR).mp h2m; linarith
      have h2 : R * (2 : ℝ) ^ m ≤ R * (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
      linarith
    classical
    let k := Nat.find hex
    refine mem_iUnion.mpr ⟨k, ?_, Nat.find_spec hex⟩
    rcases hkeq : k with _ | j
    · simpa using hx
    · have hj : ¬ ‖x‖ < R * (2 : ℝ) ^ (j + 1) :=
        Nat.find_min hex (m := j) (by omega)
      exact le_of_not_gt hj
  have hα_neg : α < 0 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    linarith
  let q : ℝ := (2 : ℝ) ^ ((n : ℝ) + α)
  have hq_nonneg : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq_lt_one : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C : ℝ := R ^ α * (2 * R) ^ n
  have hC_nonneg : 0 ≤ C := by positivity
  have hterm : ∀ k : ℕ, ∫⁻ x in B k, ENNReal.ofReal (‖x‖ ^ α) ≤
      ENNReal.ofReal C * volume (Metric.ball (0 : Space n) 1) * (ENNReal.ofReal q) ^ k := by
    intro k
    have hbound : ∀ x ∈ B k, ‖x‖ ^ α ≤ R ^ α * ((2 : ℝ) ^ α) ^ k := by
      intro x ⟨hlo, _⟩
      calc ‖x‖ ^ α ≤ (R * (2 : ℝ) ^ k) ^ α :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlo hα_neg.le
        _ = R ^ α * ((2 : ℝ) ^ k) ^ α := Real.mul_rpow hR.le (by positivity)
        _ = R ^ α * ((2 : ℝ) ^ α) ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 2; ring
    have hBsub : B k ⊆ Metric.ball (0 : Space n) (R * (2 : ℝ) ^ (k + 1)) := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      exact hx.2
    calc ∫⁻ x in B k, ENNReal.ofReal (‖x‖ ^ α)
        ≤ ∫⁻ _ in B k, ENNReal.ofReal (R ^ α * ((2 : ℝ) ^ α) ^ k) := by
          apply setLIntegral_mono_ae (by fun_prop)
          filter_upwards with x hx
          exact ENNReal.ofReal_le_ofReal (hbound x hx)
      _ = ENNReal.ofReal (R ^ α * ((2 : ℝ) ^ α) ^ k) * volume (B k) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (R ^ α * ((2 : ℝ) ^ α) ^ k) *
            volume (Metric.ball (0 : Space n) (R * (2 : ℝ) ^ (k + 1))) := by
          gcongr
      _ = ENNReal.ofReal C * volume (Metric.ball (0 : Space n) 1) * (ENNReal.ofReal q) ^ k := by
          rw [volume_ball_space hn 0 (by positivity)]
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hq_nonneg]
          have heq : R ^ α * ((2 : ℝ) ^ α) ^ k * (R * (2 : ℝ) ^ (k + 1)) ^ n = C * q ^ k := by
            have hqpow : q ^ k = ((2 : ℝ) ^ α) ^ k * ((2 : ℝ) ^ k) ^ n := by
              change ((2 : ℝ) ^ ((n : ℝ) + α)) ^ k = _
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ α), ← Real.rpow_mul (by norm_num),
                ← pow_mul, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num)]
              congr 1; push_cast; ring
            have h2 : (R * (2 : ℝ) ^ (k + 1)) ^ n = (2 * R) ^ n * ((2 : ℝ) ^ k) ^ n := by
              rw [pow_succ]; ring
            rw [h2, hqpow]; dsimp only [C]; ring
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), heq,
            ENNReal.ofReal_mul hC_nonneg]
          ring
  calc ∫⁻ x in (Metric.ball (0 : Space n) R)ᶜ, ENNReal.ofReal (‖x‖ ^ α)
      ≤ ∫⁻ x in ⋃ k : ℕ, B k, ENNReal.ofReal (‖x‖ ^ α) := lintegral_mono_set hsub
    _ ≤ ∑' k : ℕ, ∫⁻ x in B k, ENNReal.ofReal (‖x‖ ^ α) := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal C * volume (Metric.ball (0 : Space n) 1) * (ENNReal.ofReal q) ^ k) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal C * volume (Metric.ball (0 : Space n) 1) * ∑' k : ℕ, (ENNReal.ofReal q) ^ k := by
        rw [ENNReal.tsum_mul_left]
    _ < ⊤ := by
        apply ENNReal.mul_lt_top
        · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
        · rw [ENNReal.tsum_geometric]
          exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hq_lt_one))

/-- Smooth compactly supported functions have finite fractional energy. -/
lemma hasEnergy_of_contDiff_hasCompactSupport {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {φ : Space n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) : HasEnergy s φ := by
  refine ⟨hφ.continuous.memLp_of_hasCompactSupport hsupp, ?_⟩
  -- φ is Lipschitz and bounded with compact support
  have hdiff : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Space n, |φ x - φ y| ≤ L * ‖x - y‖ := by
    have hcont_df : Continuous (fun x => ‖fderiv ℝ φ x‖) :=
      (hdiff.continuous_fderiv (by simp)).norm
    have hsupp_df : HasCompactSupport (fun x => ‖fderiv ℝ φ x‖) := by
      refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
      contrapose! hx
      have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
      have hnhds : (tsupport φ)ᶜ ∈ 𝓝 x := hopen.mem_nhds hx
      have h0 : φ =ᶠ[𝓝 x] 0 := Filter.mem_of_superset hnhds fun y hy =>
        Function.notMem_support.mp (fun hys => hy (subset_tsupport φ hys))
      have hfd : fderiv ℝ φ x = fderiv ℝ (0 : Space n → ℝ) x := h0.fderiv_eq
      simp [hfd]
    obtain ⟨L, hL⟩ := hsupp_df.exists_bound_of_continuous hcont_df
    refine ⟨max L 0, le_max_right _ _, fun x y => ?_⟩
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := φ) (s := univ) (fun z _ => (hdiff.differentiable (by simp)).differentiableAt)
      (fun z _ => by
        have hz := hL z
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hz
        exact hz.trans (le_max_left L 0)) convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using hmv
  obtain ⟨L, hL0, hL⟩ := hlip
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  -- Change variables (x, y) ↦ (x, x + z) via Tonelli!
  let F : Space n × Space n → ℝ := fun xy =>
    (φ xy.1 - φ xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
  have hmeasF : AEStronglyMeasurable F (volume.prod volume) := by
    have h1 : Measurable (fun xy : Space n × Space n => (φ xy.1 - φ xy.2) ^ 2) :=
      (((hφ.continuous.comp continuous_fst).sub (hφ.continuous.comp continuous_snd)).pow 2).measurable
    have h2 : Measurable (fun xy : Space n × Space n => ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) :=
      ((continuous_fst.sub continuous_snd).norm.measurable).pow_const _
    exact (h1.div h2).aestronglyMeasurable
  -- Bound F(x, y) by g(x, y - x) where g(x, z) is integrable!
  -- Actually simpler: obtain ball R containing tsupport φ; if x ∉ ball 0 R and y ∉ ball 0 R, F(x, y) = 0!
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ tsupport φ ⊆ Metric.ball (0 : Space n) R := by
    obtain ⟨r, hr⟩ := hsupp.isBounded.subset_ball (0 : Space n)
    refine ⟨max r 1, le_max_right _ _, hr.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  -- For any x, y: F(x, y) ≤ 1_{B(0, R)}(x) * H(y - x) + 1_{B(0, R)}(y) * H(x - y),
  -- where H(z) = L^2 * ‖z‖^(2 - n - 2s) on ball 0 1, and (2*max M 0)^2 * ‖z‖^(-(n+2s)) outside ball 0 1!
  let H : Space n → ℝ := fun z =>
    if ‖z‖ < 1 then L ^ 2 * ‖z‖ ^ (2 - (n : ℝ) - 2 * s)
    else (2 * max M 0) ^ 2 * ‖z‖ ^ (-((n : ℝ) + 2 * s))
  have hH_int : Integrable H volume := by
    have h1 : IntegrableOn (fun z : Space n => L ^ 2 * ‖z‖ ^ (2 - (n : ℝ) - 2 * s))
        (Metric.ball 0 1) volume :=
      (integrableOn_norm_rpow_ball hn (by linarith) zero_lt_one).const_mul (L ^ 2)
    have h2 : IntegrableOn (fun z : Space n => (2 * max M 0) ^ 2 * ‖z‖ ^ (-((n : ℝ) + 2 * s)))
        (Metric.ball 0 1)ᶜ volume :=
      (integrableOn_norm_rpow_compl_ball hn (by linarith) zero_lt_one).const_mul _
    have hcomb : Integrable (Set.indicator (Metric.ball (0 : Space n) 1)
        (fun z => L ^ 2 * ‖z‖ ^ (2 - (n : ℝ) - 2 * s)) +
        Set.indicator (Metric.ball (0 : Space n) 1)ᶜ
        (fun z => (2 * max M 0) ^ 2 * ‖z‖ ^ (-((n : ℝ) + 2 * s)))) volume :=
      (h1.integrable_indicator measurableSet_ball).add
        (h2.integrable_indicator measurableSet_ball.compl)
    refine hcomb.congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, H]
    by_cases hz : ‖z‖ < 1
    · have hmem : z ∈ Metric.ball (0 : Space n) 1 := by simpa using hz
      simp [hmem, hz]
    · have hmem : z ∉ Metric.ball (0 : Space n) 1 := by simpa using hz
      simp [hmem, hz]
  have hF_le : ∀ x y : Space n, x ≠ y →
      F (x, y) ≤ (Set.indicator (Metric.ball (0 : Space n) R) (fun _ => (1 : ℝ)) x) * H (x - y) +
        (Set.indicator (Metric.ball (0 : Space n) R) (fun _ => (1 : ℝ)) y) * H (y - x) := by
    intro x y hxy
    have hH_nonneg : ∀ z : Space n, 0 ≤ H z := fun z => by
      dsimp only [H]; split_ifs <;> positivity
    have hH_bound : F (x, y) ≤ H (x - y) := by
      dsimp only [F, H]
      have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
      split_ifs with hz
      · have h1 : (φ x - φ y) ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
          have := hL x y
          rw [← sq_abs (φ x - φ y)]
          nlinarith [abs_nonneg (φ x - φ y)]
        have h2 : (L ^ 2 * ‖x - y‖ ^ 2) / ‖x - y‖ ^ ((n : ℝ) + 2 * s) =
            L ^ 2 * ‖x - y‖ ^ (2 - (n : ℝ) - 2 * s) := by
          rw [mul_div_assoc, ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_sub hpos]
          congr 2; push_cast; ring
        rw [← h2]
        exact div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
      · have h1 : (φ x - φ y) ^ 2 ≤ (2 * max M 0) ^ 2 := by
          have hxM : |φ x| ≤ max M 0 :=
            (Real.norm_eq_abs (φ x) ▸ hM x).trans (le_max_left _ _)
          have hyM : |φ y| ≤ max M 0 :=
            (Real.norm_eq_abs (φ y) ▸ hM y).trans (le_max_left _ _)
          have habs : |φ x - φ y| ≤ 2 * max M 0 := by
            calc |φ x - φ y| ≤ |φ x| + |φ y| := abs_sub _ _
              _ ≤ 2 * max M 0 := by linarith
          rw [← sq_abs (φ x - φ y)]
          nlinarith [abs_nonneg (φ x - φ y)]
        have h2 : (2 * max M 0) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) =
            (2 * max M 0) ^ 2 * ‖x - y‖ ^ (-((n : ℝ) + 2 * s)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
        rw [← h2]
        exact div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
    have hH_symm : H (y - x) = H (x - y) := by
      dsimp only [H]; rw [norm_sub_rev]
    by_cases hxR : x ∈ Metric.ball (0 : Space n) R
    · simp only [Set.indicator_of_mem hxR, one_mul]
      have hnn : 0 ≤ Set.indicator (Metric.ball (0 : Space n) R) (fun _ => (1 : ℝ)) y * H (y - x) :=
        mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (hH_nonneg _)
      linarith
    · by_cases hyR : y ∈ Metric.ball (0 : Space n) R
      · simp only [Set.indicator_of_notMem hxR, Set.indicator_of_mem hyR, zero_mul, one_mul,
          zero_add, hH_symm]
        exact hH_bound
      · have hfx : φ x = 0 := Function.notMem_support.mp fun h => hxR (hR (subset_tsupport φ h))
        have hfy : φ y = 0 := Function.notMem_support.mp fun h => hyR (hR (subset_tsupport φ h))
        simp [F, hfx, hfy, hxR, hyR]
  have hI1 : Integrable (fun xy : Space n × Space n =>
      Set.indicator (Metric.ball (0 : Space n) R) (fun _ => (1 : ℝ)) xy.1 * H (xy.1 - xy.2))
      (volume.prod volume) := by
    have h1 : Integrable (Set.indicator (Metric.ball (0 : Space n) R) (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hprod := h1.mul_prod hH_int
    let e_sub : Space n × Space n ≃ₜ Space n × Space n :=
      { toFun := fun xy => (xy.1, xy.1 - xy.2)
        invFun := fun xy => (xy.1, xy.1 - xy.2)
        left_inv := fun ⟨x, y⟩ => by simp
        right_inv := fun ⟨x, y⟩ => by simp
        continuous_toFun := continuous_fst.prodMk (continuous_fst.sub continuous_snd)
        continuous_invFun := continuous_fst.prodMk (continuous_fst.sub continuous_snd) }
    have hmp : MeasurePreserving e_sub (volume.prod volume) (volume.prod volume) := by
      refine ⟨e_sub.continuous.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e_sub.continuous.measurable hs, Measure.prod_apply hs,
        Measure.prod_apply (e_sub.continuous.measurable hs)]
      congr 1; ext x
      have hsec : Prod.mk x ⁻¹' (e_sub ⁻¹' s) = (fun y => x - y) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
      rw [hsec]
      have hmp_sub : MeasurePreserving (fun y : Space n => x - y) volume volume := by
        have h1 : (fun y : Space n => x - y) = (fun y => x + y) ∘ (fun y => -y) := by
          ext y; simp [sub_eq_add_neg]
        rw [h1]
        exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      exact hmp_sub.measure_preimage (hs.preimage measurable_prodMk_left).nullMeasurableSet
    exact (hmp.integrable_comp_emb e_sub.measurableEmbedding).mpr hprod
  have hI2 : Integrable (fun xy : Space n × Space n =>
      Set.indicator (Metric.ball (0 : Space n) R) (fun _ => (1 : ℝ)) xy.2 * H (xy.2 - xy.1))
      (volume.prod volume) := by
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      (Homeomorph.prodComm (Space n) (Space n)).measurableEmbedding).mpr hI1
  refine (hI1.add hI2).mono' hmeasF ?_
  have hdiag : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume), xy.1 ≠ xy.2 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nontrivial (Space n) := inferInstance
    rw [ae_iff]
    have heq : {xy : Space n × Space n | ¬ xy.1 ≠ xy.2} = {xy | xy.2 = xy.1} := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [heq, Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_fst)]
    have h0 : ∀ x : Space n, volume (Prod.mk x ⁻¹' {xy : Space n × Space n | xy.2 = xy.1}) = 0 := by
      intro x
      change volume {y : Space n | y = x} = 0
      exact measure_singleton x
    simp_rw [h0]
    simp
  filter_upwards [hdiag] with xy hxy
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
  exact hF_le xy.1 xy.2 hxy

/-! ### Section 2: Fractional Sobolev embedding via iterated ball-average bootstrap -/

/-- One bootstrap step: `HasEnergy s u` and `MemLp u q` implies `MemLp u (2 + (2*s/n)*q)`
with an explicit homogeneous bound. -/
lemma memLp_bootstrap_step {n : ℕ} (hn : 0 < n) {s q : ℝ}
    (hs0 : 0 < s) (hq : 2 ≤ q) {u : Space n → ℝ}
    (hu : HasEnergy s u) (huq : Integrable (fun x => |u x| ^ q) volume) :
    let q' : ℝ := 2 + (2 * s / (n : ℝ)) * q
    let B1 : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal
    Integrable (fun x => |u x| ^ q') volume ∧
      (∫ x, |u x| ^ q') ^ (1 / q') ≤
        (B1 ^ (-(1 / q)) + B1 ^ (-(1 / 2 : ℝ))) *
          ((∫ x, |u x| ^ q) ^ (1 / q) + Real.sqrt (gagliardo s u)) := by
  intro q' B1
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_pos : 0 < q := by linarith
  have hq'_pos : 0 < q' := by dsimp only [q']; positivity
  have hB1_pos : 0 < B1 := volume_unitBall_toReal_pos
  let Iq : ℝ := ∫ y, |u y| ^ q
  have hIq_nn : 0 ≤ Iq := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  let Gu : Space n → ℝ := fun x =>
    ∫ y, (u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)
  have hGu_int : Integrable Gu volume := hu.2.integral_prod_left
  have hGu_ae : ∀ᵐ x ∂volume, Integrable
      (fun y => (u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) volume :=
    hu.2.prod_right_ae
  have hGu_nn : ∀ x, 0 ≤ Gu x := fun x =>
    integral_nonneg fun y => div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hGu_sum : ∫ x, Gu x = gagliardo s u := by
    unfold gagliardo
    exact (integral_prod _ hu.2).symm
  -- Pointwise ball-average bound for any x with integrable slice
  have hpt : ∀ x : Space n,
      Integrable (fun y => (u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) volume →
      ∀ r : ℝ, 0 < r →
        |u x| ≤ B1 ^ (-(1 / q)) * r ^ (-(n : ℝ) / q) * Iq ^ (1 / q) +
          B1 ^ (-(1 / 2 : ℝ)) * r ^ s * Real.sqrt (Gu x) := by
    intro x hx_int r hr
    have hvol_pos : 0 < (volume (Metric.ball x r)).toReal := by
      rw [volume_ball_toReal hn x hr.le]; positivity
    have hvol_eq : (volume (Metric.ball x r)).toReal = r ^ n * B1 :=
      volume_ball_toReal hn x hr.le
    -- Integrability of |u y| on ball x r via Young's inequality: |u y| ≤ |u y|^q + 1
    have hu_int_ball : IntegrableOn (fun y => |u y|) (Metric.ball x r) volume := by
      have h1 : IntegrableOn (fun y => |u y| ^ q + 1) (Metric.ball x r) volume :=
        huq.integrableOn.add (integrableOn_const (hs := measure_ball_lt_top.ne))
      refine h1.mono' hu.1.aestronglyMeasurable.norm.restrict (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      by_cases hy : |u y| ≤ 1
      · linarith [Real.rpow_nonneg (abs_nonneg (u y)) q]
      · push Not at hy
        have : |u y| ^ (1 : ℝ) ≤ |u y| ^ q :=
          Real.rpow_le_rpow_of_exponent_le hy.le (by linarith)
        rw [Real.rpow_one] at this; linarith
    -- Integrability of |u x - u y| on ball x r
    have hdiff_int_ball : IntegrableOn (fun y => |u x - u y|) (Metric.ball x r) volume := by
      have hconst : IntegrableOn (fun _ : Space n => |u x|) (Metric.ball x r) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      refine (hconst.add hu_int_ball).mono'
        ((aestronglyMeasurable_const.sub hu.1.aestronglyMeasurable).norm.restrict)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact abs_sub (u x) (u y)
    -- Bound 1: (1/|B|) ∫_B |u y| ≤ (Iq / |B|)^(1/q)
    have hB_u : (∫ y in Metric.ball x r, |u y|) / (volume (Metric.ball x r)).toReal ≤
        B1 ^ (-(1 / q)) * r ^ (-(n : ℝ) / q) * Iq ^ (1 / q) := by
      have hkey : ∀ t : ℝ, 0 < t →
          (∫ y in Metric.ball x r, |u y|) / (volume (Metric.ball x r)).toReal ≤
            Iq / (q * (volume (Metric.ball x r)).toReal * t ^ (q - 1)) + (q - 1) / q * t := by
        intro t ht
        have hpw : ∀ y, |u y| ≤ |u y| ^ q / (q * t ^ (q - 1)) + (q - 1) / q * t := by
          intro y
          have h1 : |u y| = (|u y| / t ^ ((q - 1) / q)) * t ^ ((q - 1) / q) := by
            field_simp [(Real.rpow_pos_of_pos ht _).ne']
          have ha : 0 ≤ |u y| / t ^ ((q - 1) / q) := by positivity
          have hb : 0 ≤ t ^ ((q - 1) / q) := by positivity
          have h2 := Real.geom_mean_le_arith_mean2_weighted
            (by positivity : (0 : ℝ) ≤ 1 / q)
            (div_nonneg (by linarith : (0 : ℝ) ≤ q - 1) hq_pos.le)
            (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb (q / (q - 1)))
            (by field_simp [hq_pos.ne']; ring)
          have hA : (|u y| / t ^ ((q - 1) / q)) ^ q = |u y| ^ q / t ^ (q - 1) := by
            rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg ht.le _),
              ← Real.rpow_mul ht.le]
            congr 2; field_simp [hq_pos.ne']
          have hB : (t ^ ((q - 1) / q)) ^ (q / (q - 1)) = t := by
            rw [← Real.rpow_mul ht.le]
            have hqne : q - 1 ≠ 0 := by linarith
            have : (q - 1) / q * (q / (q - 1)) = 1 := by field_simp [hq_pos.ne', hqne]
            rw [this, Real.rpow_one]
          have hL' : ((|u y| / t ^ ((q - 1) / q)) ^ q) ^ (1 / q) = |u y| / t ^ ((q - 1) / q) := by
            rw [← Real.rpow_mul ha, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
          have hR' : ((t ^ ((q - 1) / q)) ^ (q / (q - 1))) ^ ((q - 1) / q) = t ^ ((q - 1) / q) := by
            rw [← Real.rpow_mul hb]
            have hqne : q - 1 ≠ 0 := by linarith
            have : q / (q - 1) * ((q - 1) / q) = 1 := by field_simp [hq_pos.ne', hqne]
            rw [this, Real.rpow_one]
          rw [hL', hR', hA, hB] at h2
          linarith [h1, show 1 / q * (|u y| ^ q / t ^ (q - 1)) = |u y| ^ q / (q * t ^ (q - 1)) by ring]
        have hint_rhs : IntegrableOn (fun y => |u y| ^ q / (q * t ^ (q - 1)) + (q - 1) / q * t)
            (Metric.ball x r) volume :=
          (huq.integrableOn.div_const _).add (integrableOn_const (hs := measure_ball_lt_top.ne))
        have hint_le : ∫ y in Metric.ball x r, |u y| ≤
            (∫ y in Metric.ball x r, |u y| ^ q) / (q * t ^ (q - 1)) +
              (volume (Metric.ball x r)).toReal * ((q - 1) / q * t) := by
          calc ∫ y in Metric.ball x r, |u y|
              ≤ ∫ y in Metric.ball x r, (|u y| ^ q / (q * t ^ (q - 1)) + (q - 1) / q * t) :=
                integral_mono hu_int_ball hint_rhs hpw
            _ = (∫ y in Metric.ball x r, |u y| ^ q / (q * t ^ (q - 1))) +
                  ∫ _ in Metric.ball x r, ((q - 1) / q * t) :=
                integral_add (huq.integrableOn.div_const _) (integrableOn_const (hs := measure_ball_lt_top.ne))
            _ = (∫ y in Metric.ball x r, |u y| ^ q) / (q * t ^ (q - 1)) +
                  (volume (Metric.ball x r)).toReal * ((q - 1) / q * t) := by
                rw [integral_div, setIntegral_const, smul_eq_mul, Measure.real_def]
        have hball_le : ∫ y in Metric.ball x r, |u y| ^ q ≤ Iq :=
          setIntegral_le_integral huq (ae_of_all _ fun y => Real.rpow_nonneg (abs_nonneg _) _)
        have h1 : ∫ y in Metric.ball x r, |u y| ≤
            Iq / (q * t ^ (q - 1)) + (volume (Metric.ball x r)).toReal * ((q - 1) / q * t) := by
          have : (∫ y in Metric.ball x r, |u y| ^ q) / (q * t ^ (q - 1)) ≤ Iq / (q * t ^ (q - 1)) :=
            div_le_div_of_nonneg_right hball_le (by positivity)
          linarith
        rw [div_le_iff₀ hvol_pos]
        have h2 : (Iq / (q * (volume (Metric.ball x r)).toReal * t ^ (q - 1)) + (q - 1) / q * t) *
            (volume (Metric.ball x r)).toReal =
            Iq / (q * t ^ (q - 1)) + (volume (Metric.ball x r)).toReal * ((q - 1) / q * t) := by
          field_simp [hvol_pos.ne']
        linarith
      by_cases hIq0 : Iq = 0
      · rw [hIq0, Real.zero_rpow (by positivity), mul_zero]
        by_contra hlt
        push Not at hlt
        set L := (∫ y in Metric.ball x r, |u y|) / (volume (Metric.ball x r)).toReal
        have ht : 0 < L / 2 := by linarith
        have h1 := hkey (L / 2) ht
        rw [hIq0, zero_div, zero_add] at h1
        have h2 : (q - 1) / q * (L / 2) < L := by
          have : (q - 1) / q < 1 := by rw [div_lt_one hq_pos]; linarith
          nlinarith
        linarith
      · have hIq_pos : 0 < Iq := lt_of_le_of_ne hIq_nn (Ne.symm hIq0)
        let t := (Iq / (volume (Metric.ball x r)).toReal) ^ (1 / q)
        have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hIq_pos hvol_pos) _
        have h1 := hkey t ht_pos
        have ht_pow : t ^ (q - 1) = (Iq / (volume (Metric.ball x r)).toReal) ^ ((q - 1) / q) := by
          dsimp only [t]
          rw [← Real.rpow_mul (div_pos hIq_pos hvol_pos).le]
          congr 1; ring
        have hsimp : Iq / (q * (volume (Metric.ball x r)).toReal * t ^ (q - 1)) + (q - 1) / q * t = t := by
          have hdiv : Iq / (q * (volume (Metric.ball x r)).toReal * t ^ (q - 1)) = (1 / q) * t := by
            have hA : (Iq / (volume (Metric.ball x r)).toReal) = t * t ^ (q - 1) := by
              symm; rw [ht_pow]; dsimp only [t]
              rw [← Real.rpow_add (div_pos hIq_pos hvol_pos)]
              have : 1 / q + (q - 1) / q = 1 := by field_simp [hq_pos.ne']; ring
              rw [this, Real.rpow_one]
            calc Iq / (q * (volume (Metric.ball x r)).toReal * t ^ (q - 1))
                = (Iq / (volume (Metric.ball x r)).toReal) / (q * t ^ (q - 1)) := by ring
              _ = (t * t ^ (q - 1)) / (q * t ^ (q - 1)) := by rw [hA]
              _ = (1 / q) * t := by
                  have hne : t ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
                  field_simp [hq_pos.ne', hne]
          rw [hdiv]; field_simp [hq_pos.ne']; ring
        rw [hsimp] at h1
        refine h1.trans_eq ?_
        dsimp only [t]
        rw [hvol_eq, Real.div_rpow hIq_pos.le (by positivity),
          Real.mul_rpow (by positivity) hB1_pos.le,
          ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le,
          div_eq_mul_inv, mul_inv,
          ← Real.rpow_neg (by positivity), ← Real.rpow_neg hB1_pos.le]
        have he1 : -(n * (1 / q)) = -(n : ℝ) / q := by ring
        rw [he1]; ring
    -- Bound 2: (1/|B|) ∫_B |u x - u y| ≤ B1^(-1/2) * r^s * √(Gu x)
    have hB_diff : (∫ y in Metric.ball x r, |u x - u y|) / (volume (Metric.ball x r)).toReal ≤
        B1 ^ (-(1 / 2 : ℝ)) * r ^ s * Real.sqrt (Gu x) := by
      have hsq_int : IntegrableOn (fun y => (u x - u y) ^ 2) (Metric.ball x r) volume := by
        have hdom : IntegrableOn
            (fun y => r ^ ((n : ℝ) + 2 * s) * ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)))
            (Metric.ball x r) volume := hx_int.integrableOn.const_mul _
        refine hdom.mono' (((aestronglyMeasurable_const.sub hu.1.aestronglyMeasurable).pow 2).restrict) ?_
        have hne : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), y ≠ x := by
          have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          have : Nontrivial (Space n) := inferInstance
          rw [ae_restrict_iff' measurableSet_ball]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy _
          exact hy
        filter_upwards [hne, ae_restrict_mem measurableSet_ball] with y hyx hyB
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hdist : ‖x - y‖ < r := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hyB; exact hyB
        have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hyx.symm
        have hpow : ‖x - y‖ ^ ((n : ℝ) + 2 * s) ≤ r ^ ((n : ℝ) + 2 * s) :=
          Real.rpow_le_rpow hpos.le hdist.le (by positivity)
        have hden_pos : 0 < ‖x - y‖ ^ ((n : ℝ) + 2 * s) := Real.rpow_pos_of_pos hpos _
        calc (u x - u y) ^ 2
            = ‖x - y‖ ^ ((n : ℝ) + 2 * s) * ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
              field_simp [hden_pos.ne']
          _ ≤ r ^ ((n : ℝ) + 2 * s) * ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
              gcongr
      have hsq_le : ∫ y in Metric.ball x r, (u x - u y) ^ 2 ≤ r ^ ((n : ℝ) + 2 * s) * Gu x := by
        have hdom : IntegrableOn
            (fun y => r ^ ((n : ℝ) + 2 * s) * ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)))
            (Metric.ball x r) volume := hx_int.integrableOn.const_mul _
        calc ∫ y in Metric.ball x r, (u x - u y) ^ 2
            ≤ ∫ y in Metric.ball x r,
                r ^ ((n : ℝ) + 2 * s) * ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
              apply integral_mono_ae hsq_int hdom
              have hne : ∀ᵐ y ∂(volume.restrict (Metric.ball x r)), y ≠ x := by
                have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
                have : Nontrivial (Space n) := inferInstance
                rw [ae_restrict_iff' measurableSet_ball]
                filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy _
                exact hy
              filter_upwards [hne, ae_restrict_mem measurableSet_ball] with y hyx hyB
              have hdist : ‖x - y‖ < r := by
                rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hyB; exact hyB
              have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hyx.symm
              have hpow : ‖x - y‖ ^ ((n : ℝ) + 2 * s) ≤ r ^ ((n : ℝ) + 2 * s) :=
                Real.rpow_le_rpow hpos.le hdist.le (by positivity)
              have hden_pos : 0 < ‖x - y‖ ^ ((n : ℝ) + 2 * s) := Real.rpow_pos_of_pos hpos _
              calc (u x - u y) ^ 2
                  = ‖x - y‖ ^ ((n : ℝ) + 2 * s) * ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
                    field_simp [hden_pos.ne']
                _ ≤ r ^ ((n : ℝ) + 2 * s) * ((u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) := by
                    gcongr
          _ = r ^ ((n : ℝ) + 2 * s) *
                ∫ y in Metric.ball x r, (u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s) :=
              integral_const_mul _ _
          _ ≤ r ^ ((n : ℝ) + 2 * s) * Gu x := by
              gcongr
              exact setIntegral_le_integral hx_int
                (ae_of_all _ fun y => div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      have hkey2 : ∀ t : ℝ, 0 < t →
          (∫ y in Metric.ball x r, |u x - u y|) / (volume (Metric.ball x r)).toReal ≤
            r ^ (2 * s) * Gu x / (2 * B1 * t) + t / 2 := by
        intro t ht
        have hpw : ∀ y, |u x - u y| ≤ (u x - u y) ^ 2 / (2 * t) + t / 2 := fun y => by
          have : 0 ≤ (|u x - u y| - t) ^ 2 := sq_nonneg _
          have hsq : |u x - u y| ^ 2 = (u x - u y) ^ 2 := sq_abs _
          have h2 : (u x - u y) ^ 2 / (2 * t) + t / 2 = ((u x - u y) ^ 2 + t ^ 2) / (2 * t) := by
            field_simp [ht.ne']
          rw [h2, le_div_iff₀ (by positivity)]
          nlinarith
        have h1 : ∫ y in Metric.ball x r, |u x - u y| ≤
            (∫ y in Metric.ball x r, (u x - u y) ^ 2) / (2 * t) +
              (volume (Metric.ball x r)).toReal * (t / 2) := by
          calc ∫ y in Metric.ball x r, |u x - u y|
              ≤ ∫ y in Metric.ball x r, ((u x - u y) ^ 2 / (2 * t) + t / 2) :=
                integral_mono hdiff_int_ball
                  ((hsq_int.div_const _).add (integrableOn_const (hs := measure_ball_lt_top.ne))) hpw
            _ = (∫ y in Metric.ball x r, (u x - u y) ^ 2) / (2 * t) +
                  (volume (Metric.ball x r)).toReal * (t / 2) := by
                rw [integral_add (hsq_int.div_const _) (integrableOn_const (hs := measure_ball_lt_top.ne)),
                  integral_div, setIntegral_const, smul_eq_mul, Measure.real_def]
        have h2 : ∫ y in Metric.ball x r, |u x - u y| ≤
            r ^ ((n : ℝ) + 2 * s) * Gu x / (2 * t) + (volume (Metric.ball x r)).toReal * (t / 2) := by
          have : (∫ y in Metric.ball x r, (u x - u y) ^ 2) / (2 * t) ≤
              r ^ ((n : ℝ) + 2 * s) * Gu x / (2 * t) :=
            div_le_div_of_nonneg_right hsq_le (by positivity)
          linarith
        rw [div_le_iff₀ hvol_pos]
        have hpow_split : r ^ ((n : ℝ) + 2 * s) = r ^ n * r ^ (2 * s) := by
          rw [Real.rpow_add hr, Real.rpow_natCast]
        have h3 : (r ^ (2 * s) * Gu x / (2 * B1 * t) + t / 2) * (volume (Metric.ball x r)).toReal =
            r ^ ((n : ℝ) + 2 * s) * Gu x / (2 * t) + (volume (Metric.ball x r)).toReal * (t / 2) := by
          rw [hvol_eq, hpow_split]
          field_simp [hB1_pos.ne', ht.ne']
        linarith
      by_cases hG0 : Gu x = 0
      · rw [hG0, Real.sqrt_zero, mul_zero]
        by_contra hlt
        push Not at hlt
        set L := (∫ y in Metric.ball x r, |u x - u y|) / (volume (Metric.ball x r)).toReal
        have h1 := hkey2 L hlt
        rw [hG0, mul_zero, zero_div, zero_add] at h1
        linarith
      · have hGpos : 0 < Gu x := lt_of_le_of_ne (hGu_nn x) (Ne.symm hG0)
        let t := Real.sqrt (r ^ (2 * s) * Gu x / B1)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
        have h1 := hkey2 t ht_pos
        have ht_sq : t ^ 2 = r ^ (2 * s) * Gu x / B1 := Real.sq_sqrt (by positivity)
        have hsimp : r ^ (2 * s) * Gu x / (2 * B1 * t) + t / 2 = t := by
          have : r ^ (2 * s) * Gu x / (2 * B1 * t) = t / 2 := by
            have hA : r ^ (2 * s) * Gu x = B1 * t ^ 2 := by
              rw [ht_sq]; field_simp [hB1_pos.ne']
            rw [hA]; field_simp [hB1_pos.ne', ht_pos.ne']
          linarith
        rw [hsimp] at h1
        refine h1.trans_eq ?_
        dsimp only [t]
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Real.rpow_nonneg hr.le _)]
        have hsr : Real.sqrt (r ^ (2 * s)) = r ^ s := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]; congr 1; ring
        have hsB : (Real.sqrt B1)⁻¹ = B1 ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hB1_pos.le]
        rw [hsr, div_eq_mul_inv, hsB]; ring
    -- Combine Bound 1 and Bound 2
    have hcomb : |u x| ≤ (∫ y in Metric.ball x r, |u x - u y|) / (volume (Metric.ball x r)).toReal +
        (∫ y in Metric.ball x r, |u y|) / (volume (Metric.ball x r)).toReal := by
      have h1 : (volume (Metric.ball x r)).toReal * |u x| ≤
          (∫ y in Metric.ball x r, |u x - u y|) + ∫ y in Metric.ball x r, |u y| := by
        calc (volume (Metric.ball x r)).toReal * |u x|
            = ∫ _ in Metric.ball x r, |u x| := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
          _ ≤ ∫ y in Metric.ball x r, (|u x - u y| + |u y|) := by
              apply integral_mono (integrableOn_const (C := |u x|) (hs := measure_ball_lt_top.ne))
                (hdiff_int_ball.add hu_int_ball)
              intro y
              have := abs_add_le (u x - u y) (u y)
              simpa [sub_add_cancel] using this
          _ = (∫ y in Metric.ball x r, |u x - u y|) + ∫ y in Metric.ball x r, |u y| :=
              integral_add hdiff_int_ball hu_int_ball
      rw [← add_div, le_div_iff₀ hvol_pos]
      linarith
    linarith
  -- Now optimize r > 0 pointwise to bound |u x|^q' ≤ K * Iq^(2*s/n) * Gu x!
  let K0 : ℝ := B1 ^ (-(1 / q)) + B1 ^ (-(1 / 2 : ℝ))
  have hK0_pos : 0 < K0 := by
    dsimp only [K0]
    exact add_pos (Real.rpow_pos_of_pos hB1_pos _) (Real.rpow_pos_of_pos hB1_pos _)
  have hpt_q' : ∀ x : Space n,
      Integrable (fun y => (u x - u y) ^ 2 / ‖x - y‖ ^ ((n : ℝ) + 2 * s)) volume →
      |u x| ^ q' ≤ K0 ^ q' * Iq ^ (2 * s / (n : ℝ)) * Gu x := by
    intro x hx_int
    by_cases hIq0 : Iq = 0
    · have hux0 : |u x| = 0 := by
        by_contra hne
        have hpos : 0 < |u x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        -- Take r → 0+ in hpt!
        have h1 : ∀ r : ℝ, 0 < r → |u x| ≤ B1 ^ (-(1 / 2 : ℝ)) * r ^ s * Real.sqrt (Gu x) := by
          intro r hr
          have := hpt x hx_int r hr
          rw [hIq0, Real.zero_rpow (by positivity), mul_zero, zero_add] at this
          exact this
        by_cases hG0 : Gu x = 0
        · have := h1 1 zero_lt_one; rw [hG0, Real.sqrt_zero, mul_zero] at this; linarith
        · have hGpos : 0 < Gu x := lt_of_le_of_ne (hGu_nn x) (Ne.symm hG0)
          let r := (|u x| / (2 * B1 ^ (-(1 / 2 : ℝ)) * Real.sqrt (Gu x))) ^ (1 / s)
          have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
          have h2 := h1 r hr_pos
          have hrs : r ^ s = |u x| / (2 * B1 ^ (-(1 / 2 : ℝ)) * Real.sqrt (Gu x)) := by
            dsimp only [r]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs0.ne', Real.rpow_one]
          rw [hrs] at h2
          have hne2 : B1 ^ (-(1 / 2 : ℝ)) * Real.sqrt (Gu x) ≠ 0 := by positivity
          have h3 : B1 ^ (-(1 / 2 : ℝ)) * (|u x| / (2 * B1 ^ (-(1 / 2 : ℝ)) * Real.sqrt (Gu x))) *
              Real.sqrt (Gu x) = |u x| / 2 := by field_simp [hne2]
          linarith
      rw [hux0, Real.zero_rpow hq'_pos.ne']
      positivity
    · have hIq_pos : 0 < Iq := lt_of_le_of_ne hIq_nn (Ne.symm hIq0)
      by_cases hG0 : Gu x = 0
      · have hux0 : |u x| = 0 := by
          by_contra hne
          have hpos : 0 < |u x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
          have h1 : ∀ r : ℝ, 0 < r → |u x| ≤ B1 ^ (-(1 / q)) * r ^ (-(n : ℝ) / q) * Iq ^ (1 / q) := by
            intro r hr
            have := hpt x hx_int r hr
            rw [hG0, Real.sqrt_zero, mul_zero, add_zero] at this
            exact this
          let r := (2 * B1 ^ (-(1 / q)) * Iq ^ (1 / q) / |u x|) ^ (q / (n : ℝ))
          have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
          have h2 := h1 r hr_pos
          have hrp : r ^ (-(n : ℝ) / q) = (2 * B1 ^ (-(1 / q)) * Iq ^ (1 / q) / |u x|)⁻¹ := by
            dsimp only [r]
            rw [← Real.rpow_mul (by positivity)]
            have he : q / (n : ℝ) * (-(n : ℝ) / q) = -1 := by field_simp [hnR.ne', hq_pos.ne']
            rw [he, Real.rpow_neg_one]
          rw [hrp] at h2
          have hne2 : B1 ^ (-(1 / q)) * Iq ^ (1 / q) ≠ 0 := by positivity
          have h3 : B1 ^ (-(1 / q)) * (2 * B1 ^ (-(1 / q)) * Iq ^ (1 / q) / |u x|)⁻¹ * Iq ^ (1 / q) =
              |u x| / 2 := by field_simp [hne2, hpos.ne']
          linarith
        rw [hux0, Real.zero_rpow hq'_pos.ne']
        positivity
      · have hGpos : 0 < Gu x := lt_of_le_of_ne (hGu_nn x) (Ne.symm hG0)
        let α : ℝ := (n : ℝ) / q + s
        have hα_pos : 0 < α := by dsimp only [α]; positivity
        let r : ℝ := (Iq ^ (1 / q) / Real.sqrt (Gu x)) ^ (1 / α)
        have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
        have h1 := hpt x hx_int r hr_pos
        have hcommon : r ^ (-(n : ℝ) / q) * Iq ^ (1 / q) =
            Iq ^ (s / ((n : ℝ) + s * q)) * (Gu x) ^ ((n : ℝ) / (2 * ((n : ℝ) + s * q))) := by
          dsimp only [r]
          rw [← Real.rpow_mul (by positivity),
            Real.div_rpow (Real.rpow_nonneg hIq_pos.le _) (Real.sqrt_nonneg _),
            ← Real.rpow_mul hIq_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hGpos.le,
            div_eq_mul_inv, mul_right_comm, ← Real.rpow_add hIq_pos,
            ← Real.rpow_neg hGpos.le]
          congr 1
          · congr 1; dsimp only [α]; field_simp [hq_pos.ne', hα_pos.ne', (by positivity : (n : ℝ) + s * q ≠ 0)]; ring
          · congr 1; dsimp only [α]; field_simp [hq_pos.ne', hα_pos.ne', (by positivity : (n : ℝ) + s * q ≠ 0)]
        have hcommon2 : r ^ s * Real.sqrt (Gu x) =
            Iq ^ (s / ((n : ℝ) + s * q)) * (Gu x) ^ ((n : ℝ) / (2 * ((n : ℝ) + s * q))) := by
          dsimp only [r]
          rw [← Real.rpow_mul (by positivity),
            Real.div_rpow (Real.rpow_nonneg hIq_pos.le _) (Real.sqrt_nonneg _),
            ← Real.rpow_mul hIq_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hGpos.le,
            div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hGpos.le, ← Real.rpow_add hGpos]
          congr 1
          · congr 1; dsimp only [α]; field_simp [hq_pos.ne', hα_pos.ne', (by positivity : (n : ℝ) + s * q ≠ 0)]
          · congr 1; dsimp only [α]; field_simp [hq_pos.ne', hα_pos.ne', (by positivity : (n : ℝ) + s * q ≠ 0)]; ring
        rw [mul_assoc (B1 ^ (-(1 / q))), hcommon, mul_assoc (B1 ^ (-(1 / 2 : ℝ))), hcommon2,
          ← add_mul] at h1
        have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hq'_pos.le
        refine h2.trans_eq ?_
        rw [Real.mul_rpow hK0_pos.le (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hIq_pos.le _) (Real.rpow_nonneg hGpos.le _),
          ← Real.rpow_mul hIq_pos.le, ← Real.rpow_mul hGpos.le]
        have he1 : s / ((n : ℝ) + s * q) * q' = 2 * s / (n : ℝ) := by
          dsimp only [q']; field_simp [hnR.ne', (by positivity : (n : ℝ) + s * q ≠ 0)]
        have he2 : (n : ℝ) / (2 * ((n : ℝ) + s * q)) * q' = 1 := by
          dsimp only [q']; field_simp [hnR.ne', (by positivity : (n : ℝ) + s * q ≠ 0)]
        rw [he1, he2, Real.rpow_one, mul_assoc]
  -- Integrability of |u|^q' from hpt_q' and hGu_int!
  have hmeas_q' : AEStronglyMeasurable (fun x => |u x| ^ q') volume :=
    (hu.1.aestronglyMeasurable.norm.aemeasurable.pow_const q').aestronglyMeasurable
  have huq'_int : Integrable (fun x => |u x| ^ q') volume := by
    refine (hGu_int.const_mul (K0 ^ q' * Iq ^ (2 * s / (n : ℝ)))).mono' hmeas_q' ?_
    filter_upwards [hGu_ae] with x hx_int
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact (hpt_q' x hx_int).trans_eq (by ring)
  refine ⟨huq'_int, ?_⟩
  have hint_le : ∫ x, |u x| ^ q' ≤ K0 ^ q' * Iq ^ (2 * s / (n : ℝ)) * gagliardo s u := by
    rw [← hGu_sum, ← integral_const_mul]
    exact integral_mono_ae huq'_int (hGu_int.const_mul _) (hGu_ae.mono fun x hx => (hpt_q' x hx).trans_eq (by ring))
  have hroot := Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
    hint_le (by positivity : 0 ≤ 1 / q')
  refine hroot.trans ?_
  rw [Real.mul_rpow (by positivity) (gagliardo_nonneg s u),
    Real.mul_rpow (Real.rpow_nonneg hK0_pos.le _) (Real.rpow_nonneg hIq_nn _),
    ← Real.rpow_mul hK0_pos.le, mul_one_div_cancel hq'_pos.ne', Real.rpow_one]
  rw [mul_assoc]
  gcongr
  -- Show Iq^((2*s/n)/q') * (gagliardo s u)^(1/q') ≤ Iq^(1/q) + √(gagliardo s u)
  let θ : ℝ := (2 * s / (n : ℝ)) * q / q'
  have hθ0 : 0 ≤ θ := by dsimp only [θ]; positivity
  have h1θ : 1 - θ = 2 / q' := by
    dsimp only [θ, q']; field_simp [hq'_pos.ne', hnR.ne']; ring
  have h1θ0 : 0 ≤ 1 - θ := by rw [h1θ]; positivity
  have hrewrite : (Iq ^ (2 * s / (n : ℝ))) ^ (1 / q') * (gagliardo s u) ^ (1 / q') =
      (Iq ^ (1 / q)) ^ θ * (Real.sqrt (gagliardo s u)) ^ (1 - θ) := by
    rw [← Real.rpow_mul hIq_nn, ← Real.rpow_mul hIq_nn, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (gagliardo_nonneg s u), h1θ]
    congr 1
    · congr 1; dsimp only [θ]; field_simp [hq_pos.ne', hq'_pos.ne']
    · congr 1; ring
  change (Iq ^ (2 * s / (n : ℝ))) ^ (1 / q') * (gagliardo s u) ^ (1 / q') ≤ _
  rw [hrewrite]
  have hgm := Real.geom_mean_le_arith_mean2_weighted hθ0 h1θ0
    (Real.rpow_nonneg hIq_nn (1 / q)) (Real.sqrt_nonneg (gagliardo s u)) (by ring)
  have hle1 : θ * Iq ^ (1 / q) ≤ Iq ^ (1 / q) := by
    have hθ1 : θ ≤ 1 := by linarith
    nlinarith [Real.rpow_nonneg hIq_nn (1 / q)]
  have hle2 : (1 - θ) * Real.sqrt (gagliardo s u) ≤ Real.sqrt (gagliardo s u) := by
    nlinarith [Real.sqrt_nonneg (gagliardo s u)]
  linarith

/-- Iterated Sobolev exponents `q_k` converging monotonically up to `2n / (n - 2s)`. -/
noncomputable def sobolevExp (n : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => 2
  | k + 1 => 2 + (2 * s / (n : ℝ)) * sobolevExp n s k

lemma sobolevExp_ge_two {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (k : ℕ) :
    2 ≤ sobolevExp n s k := by
  induction k with
  | zero => simp [sobolevExp]
  | succ k ih =>
    simp only [sobolevExp]
    have : 0 ≤ (2 * s / (n : ℝ)) * sobolevExp n s k := by positivity
    linarith

lemma sobolevExp_formula {n : ℕ} {s : ℝ} (h2sn : 2 * s < (n : ℝ)) (hn : 0 < n) (k : ℕ) :
    sobolevExp n s k =
      2 * (n : ℝ) / ((n : ℝ) - 2 * s) * (1 - (2 * s / (n : ℝ)) ^ (k + 1)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd : (n : ℝ) - 2 * s ≠ 0 := by linarith
  induction k with
  | zero =>
    simp only [sobolevExp, zero_add, pow_one]
    field_simp [hnR.ne', hd]
  | succ k ih =>
    simp only [sobolevExp, ih, pow_succ]
    field_simp [hnR.ne', hd]; ring

lemma exists_sobolevExp_ge {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (h2sn : 2 * s < (n : ℝ)) (hr : r < 2 * (n : ℝ) / ((n : ℝ) - 2 * s)) :
    ∃ k : ℕ, r ≤ sobolevExp n s k := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα0 : 0 ≤ 2 * s / (n : ℝ) := by positivity
  have hα1 : 2 * s / (n : ℝ) < 1 := (div_lt_one hnR).mpr h2sn
  have hlim : Tendsto (fun k : ℕ => sobolevExp n s k) atTop
      (𝓝 (2 * (n : ℝ) / ((n : ℝ) - 2 * s))) := by
    have h1 : Tendsto (fun k : ℕ => (2 * s / (n : ℝ)) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k : ℕ => (2 * (n : ℝ) / ((n : ℝ) - 2 * s)) *
        (1 - (2 * s / (n : ℝ)) ^ (k + 1))) atTop (𝓝 (2 * (n : ℝ) / ((n : ℝ) - 2 * s) * (1 - 0))) :=
      (tendsto_const_nhds.sub h1).const_mul (2 * (n : ℝ) / ((n : ℝ) - 2 * s))
    rw [sub_zero, mul_one] at h2
    exact h2.congr fun k => (sobolevExp_formula h2sn hn k).symm
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hlim).1 r hr).exists
  exact ⟨k, hk.le⟩

/-- Iterated fractional Sobolev embedding: for every `k : ℕ`, there is a constant `C` independent
of `u` such that `‖u‖_{L^{q_k}} ≤ C * (‖u‖_{L^2} + √(gagliardo s u))`. -/
lemma memLp_sobolevExp {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Space n → ℝ, HasEnergy s u →
      Integrable (fun x => |u x| ^ sobolevExp n s k) volume ∧
      (∫ x, |u x| ^ sobolevExp n s k) ^ (1 / sobolevExp n s k) ≤
        C * (Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u)) := by
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun u hu => ?_⟩
    simp only [sobolevExp]
    have h2 : Integrable (fun x => |u x| ^ (2 : ℝ)) volume :=
      hu.1.integrable_sq.congr (ae_of_all _ fun x => by simp)
    refine ⟨h2, ?_⟩
    have heq : (fun x => |u x| ^ (2 : ℝ)) = fun x => (u x) ^ 2 := by
      ext x; rw [Real.rpow_two, sq_abs]
    rw [heq, one_mul, ← Real.sqrt_eq_rpow]
    linarith [Real.sqrt_nonneg (gagliardo s u)]
  | succ k ih =>
    obtain ⟨Ck, hCk_pos, hCk⟩ := ih
    let q := sobolevExp n s k
    let B1 := (volume (Metric.ball (0 : Space n) 1)).toReal
    let K0 := B1 ^ (-(1 / q)) + B1 ^ (-(1 / 2 : ℝ))
    have hB1_pos : 0 < B1 := volume_unitBall_toReal_pos
    have hK0_pos : 0 < K0 := add_pos (Real.rpow_pos_of_pos hB1_pos _) (Real.rpow_pos_of_pos hB1_pos _)
    refine ⟨K0 * (Ck + 1), by positivity, fun u hu => ?_⟩
    obtain ⟨huq, hbd⟩ := hCk u hu
    obtain ⟨huq', hstep⟩ := memLp_bootstrap_step hn hs0 (sobolevExp_ge_two hn hs0 k) hu huq
    refine ⟨huq', ?_⟩
    have h1 : (∫ x, |u x| ^ q) ^ (1 / q) + Real.sqrt (gagliardo s u) ≤
        (Ck + 1) * (Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u)) := by
      have hsq : 0 ≤ Real.sqrt (∫ x, (u x) ^ 2) := Real.sqrt_nonneg _
      have hg : 0 ≤ Real.sqrt (gagliardo s u) := Real.sqrt_nonneg _
      nlinarith
    calc (∫ x, |u x| ^ sobolevExp n s (k + 1)) ^ (1 / sobolevExp n s (k + 1))
        ≤ K0 * ((∫ x, |u x| ^ q) ^ (1 / q) + Real.sqrt (gagliardo s u)) := hstep
      _ ≤ K0 * ((Ck + 1) * (Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u))) :=
          mul_le_mul_of_nonneg_left h1 hK0_pos.le
      _ = (K0 * (Ck + 1)) * (Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u)) := by ring

/-- Full subcritical fractional Sobolev embedding `H^s(ℝ^n) ↪ L^r(ℝ^n)` for `2 ≤ r < 2n/(n-2s)`. -/
lemma fractional_sobolev {n : ℕ} (hn : 0 < n) {s r : ℝ}
    (hs0 : 0 < s) (h2sn : 2 * s < (n : ℝ)) (hr2 : 2 ≤ r)
    (hr : r < 2 * (n : ℝ) / ((n : ℝ) - 2 * s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Space n → ℝ, HasEnergy s u →
      Integrable (fun x => |u x| ^ r) volume ∧
      (∫ x, |u x| ^ r) ^ (1 / r) ≤
        C * (Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u)) := by
  obtain ⟨k, hk⟩ := exists_sobolevExp_ge hn hs0 h2sn hr
  obtain ⟨Ck, hCk_pos, hCk⟩ := memLp_sobolevExp hn hs0 k
  let q := sobolevExp n s k
  have hr_pos : 0 < r := by linarith
  by_cases heq : r = q
  · subst heq; exact ⟨Ck, hCk_pos, hCk⟩
  · have hlt : r < q := lt_of_le_of_ne hk heq
    have hq2 : 2 < q := lt_of_le_of_lt hr2 hlt
    -- Interpolate |u x|^r = (|u x|^2)^(1-θ) * (|u x|^q)^θ with θ = (r - 2)/(q - 2) ∈ [0, 1]
    let θ : ℝ := (r - 2) / (q - 2)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h1θ0 : 0 ≤ 1 - θ := by linarith
    have hexp : 2 * (1 - θ) + q * θ = r := by
      dsimp only [θ]; field_simp [(by linarith : q - 2 ≠ 0)]; ring
    refine ⟨Ck + 1, by positivity, fun u hu => ?_⟩
    obtain ⟨huq, hbdq⟩ := hCk u hu
    have hu2 : Integrable (fun x => |u x| ^ (2 : ℝ)) volume := by
      exact hu.1.integrable_sq.congr (ae_of_all _ fun x => by simp)
    have hmeas : AEStronglyMeasurable (fun x => |u x| ^ r) volume :=
      (hu.1.aestronglyMeasurable.norm.aemeasurable.pow_const r).aestronglyMeasurable
    have hur : Integrable (fun x => |u x| ^ r) volume := by
      refine (hu2.add huq).mono' hmeas (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      by_cases hx : |u x| ≤ 1
      · have h1 : |u x| ^ r ≤ |u x| ^ (2 : ℝ) := by
          by_cases h0 : |u x| = 0
          · rw [h0, Real.zero_rpow hr_pos.ne', Real.zero_rpow (by norm_num)]
          · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) hx hr2
        have hqnn : 0 ≤ |u x| ^ sobolevExp n s k := Real.rpow_nonneg (abs_nonneg _) _
        change |u x| ^ r ≤ |u x| ^ (2 : ℝ) + |u x| ^ sobolevExp n s k
        linarith
      · push Not at hx
        have h1 : |u x| ^ r ≤ |u x| ^ sobolevExp n s k :=
          Real.rpow_le_rpow_of_exponent_le hx.le hk
        have h2nn : 0 ≤ |u x| ^ (2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
        change |u x| ^ r ≤ |u x| ^ (2 : ℝ) + |u x| ^ sobolevExp n s k
        linarith
    refine ⟨hur, ?_⟩
    -- Homogeneous bound via Young's inequality on normalized functions!
    let A : ℝ := Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u)
    have hA_nn : 0 ≤ A := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    by_cases hA0 : A = 0
    · have h20 : ∫ x, (u x) ^ 2 = 0 := by
        have hsq : Real.sqrt (∫ x, (u x) ^ 2) = 0 := by
          have h1 := Real.sqrt_nonneg (∫ x, (u x) ^ 2)
          have h2 := Real.sqrt_nonneg (gagliardo s u)
          linarith
        exact (Real.sqrt_eq_zero (integral_nonneg fun x => sq_nonneg _)).mp hsq
      have hu0 : u =ᵐ[volume] 0 := by
        have hsq_int : Integrable (fun x => (u x) ^ 2) volume :=
          hu2.congr (ae_of_all _ fun x => by dsimp only; rw [Real.rpow_two, sq_abs])
        have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (u x)) hsq_int).mp h20
        filter_upwards [hae] with x hx
        exact sq_eq_zero_iff.mp hx
      have hr0 : ∫ x, |u x| ^ r = 0 := by
        have : (fun x => |u x| ^ r) =ᵐ[volume] fun _ => (0 : ℝ) := by
          filter_upwards [hu0] with x hx; simp [hx, Real.zero_rpow hr_pos.ne']
        rw [integral_congr_ae this, integral_zero]
      rw [hr0, Real.zero_rpow (by positivity)]
      positivity
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      let B : ℝ := (Ck + 1) * A
      have hB_pos : 0 < B := mul_pos (by positivity) hA_pos
      -- Show ∫ (|u x| / B)^r ≤ 1, which implies (∫ |u x|^r)^(1/r) ≤ B!
      have hdiv_le : ∫ x, |u x| ^ r / B ^ r ≤ 1 := by
        have hpw : ∀ x, |u x| ^ r / B ^ r ≤
            (1 - θ) * (|u x| ^ (2 : ℝ) / B ^ (2 : ℝ)) + θ * (|u x| ^ q / B ^ q) := by
          intro x
          have h1 : |u x| ^ r / B ^ r = (|u x| / B) ^ r :=
            (Real.div_rpow (abs_nonneg _) hB_pos.le r).symm
          have h2 : |u x| ^ (2 : ℝ) / B ^ (2 : ℝ) = (|u x| / B) ^ (2 : ℝ) :=
            (Real.div_rpow (abs_nonneg _) hB_pos.le 2).symm
          have h3 : |u x| ^ q / B ^ q = (|u x| / B) ^ q :=
            (Real.div_rpow (abs_nonneg _) hB_pos.le q).symm
          rw [h1, h2, h3]
          have ht : 0 ≤ |u x| / B := div_nonneg (abs_nonneg _) hB_pos.le
          have hgm := Real.geom_mean_le_arith_mean2_weighted h1θ0 hθ0
            (Real.rpow_nonneg ht 2) (Real.rpow_nonneg ht q) (by ring)
          refine (le_of_eq ?_).trans hgm
          rw [← Real.rpow_mul ht, ← Real.rpow_mul ht, ← Real.rpow_add' ht (by linarith)]
          rw [hexp]
        have hint_le : ∫ x, |u x| ^ r / B ^ r ≤
            (1 - θ) * ((∫ x, |u x| ^ (2 : ℝ)) / B ^ (2 : ℝ)) +
              θ * ((∫ x, |u x| ^ q) / B ^ q) := by
          calc ∫ x, |u x| ^ r / B ^ r
              ≤ ∫ x, ((1 - θ) * (|u x| ^ (2 : ℝ) / B ^ (2 : ℝ)) + θ * (|u x| ^ q / B ^ q)) :=
                integral_mono (hur.div_const _)
                  (((hu2.div_const _).const_mul _).add ((huq.div_const _).const_mul _)) hpw
            _ = (1 - θ) * ((∫ x, |u x| ^ (2 : ℝ)) / B ^ (2 : ℝ)) +
                  θ * ((∫ x, |u x| ^ q) / B ^ q) := by
                rw [integral_add ((hu2.div_const _).const_mul _) ((huq.div_const _).const_mul _),
                  integral_const_mul, integral_const_mul, integral_div, integral_div]
        have hI2_le : (∫ x, |u x| ^ (2 : ℝ)) / B ^ (2 : ℝ) ≤ 1 := by
          rw [div_le_one (Real.rpow_pos_of_pos hB_pos _)]
          have heq2 : (∫ x, |u x| ^ (2 : ℝ)) = ∫ x, (u x) ^ 2 := by
            congr 1; ext x; rw [Real.rpow_two, sq_abs]
          rw [heq2, Real.rpow_two]
          have h1 : Real.sqrt (∫ x, (u x) ^ 2) ≤ B := by
            dsimp only [B, A]; nlinarith [Real.sqrt_nonneg (gagliardo s u), Real.sqrt_nonneg (∫ x, (u x) ^ 2)]
          have h2 : Real.sqrt (∫ x, (u x) ^ 2) ^ 2 ≤ B ^ 2 := by nlinarith [Real.sqrt_nonneg (∫ x, (u x) ^ 2)]
          rwa [Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)] at h2
        have hIq_le : (∫ x, |u x| ^ q) / B ^ q ≤ 1 := by
          rw [div_le_one (Real.rpow_pos_of_pos hB_pos _)]
          have h1 : (∫ x, |u x| ^ q) ^ (1 / q) ≤ B := by
            refine hbdq.trans ?_
            dsimp only [B, A]; nlinarith
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _) h1 (by linarith : 0 ≤ q)
          rw [← Real.rpow_mul (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one] at h2
          exact h2
        nlinarith
      rw [integral_div, div_le_one (Real.rpow_pos_of_pos hB_pos _)] at hdiv_le
      have hroot := Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)
        hdiv_le (by positivity : 0 ≤ 1 / r)
      rw [← Real.rpow_mul hB_pos.le, mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hroot
      exact hroot

/-! ### Section 2B: Integrability, bilinearity, and continuity of `linearized` -/

lemma integrable_mul_of_memLp2 {n : ℕ} {u v : Space n → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => u x * v x) volume := by
  have hmeas : AEStronglyMeasurable (fun x => u x * v x) volume :=
    hu.aestronglyMeasurable.mul hv.aestronglyMeasurable
  refine ((hu.integrable_sq.add hv.integrable_sq).const_mul (1 / 2 : ℝ)).mono' hmeas
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have : 0 ≤ (|u x| - |v x|) ^ 2 := sq_nonneg _
  have h1 : |u x| ^ 2 = (u x) ^ 2 := sq_abs _
  have h2 : |v x| ^ 2 = (v x) ^ 2 := sq_abs _
  change |u x| * |v x| ≤ 1 / 2 * ((u x) ^ 2 + (v x) ^ 2)
  nlinarith

lemma abs_integral_mul_le_l2 {n : ℕ} {u v : Space n → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    |∫ x, u x * v x| ≤ Real.sqrt (∫ x, (u x) ^ 2) * Real.sqrt (∫ x, (v x) ^ 2) := by
  have hint := integrable_mul_of_memLp2 hu hv
  have hq : ∀ t : ℝ, 0 ≤ ∫ x, (u x + t * v x) ^ 2 := fun t => integral_nonneg fun x => sq_nonneg _
  have hexp : ∀ t : ℝ, ∫ x, (u x + t * v x) ^ 2 =
      (∫ x, (u x) ^ 2) + 2 * t * (∫ x, u x * v x) + t ^ 2 * (∫ x, (v x) ^ 2) := by
    intro t
    have h1 : (fun x => (u x + t * v x) ^ 2) =
        fun x => (u x) ^ 2 + (2 * t) * (u x * v x) + t ^ 2 * (v x) ^ 2 := by
      ext x; ring
    have h12 : Integrable (fun x => (u x) ^ 2 + (2 * t) * (u x * v x)) volume :=
      hu.integrable_sq.add (hint.const_mul _)
    rw [h1, integral_add h12 (hv.integrable_sq.const_mul _),
      integral_add hu.integrable_sq (hint.const_mul _), integral_const_mul, integral_const_mul]
  have hdisc : (∫ x, u x * v x) ^ 2 ≤ (∫ x, (u x) ^ 2) * (∫ x, (v x) ^ 2) := by
    by_cases hv0 : ∫ x, (v x) ^ 2 = 0
    · rw [hv0, mul_zero]
      by_contra hne
      push Not at hne
      have hb : ∫ x, u x * v x ≠ 0 := by intro h0; rw [h0] at hne; norm_num at hne
      have h1 := hq (-((∫ x, (u x) ^ 2) + 1) / (2 * (∫ x, u x * v x)))
      rw [hexp, hv0] at h1
      have h2 : (∫ x, (u x) ^ 2) +
          2 * (-((∫ x, (u x) ^ 2) + 1) / (2 * (∫ x, u x * v x))) * (∫ x, u x * v x) +
          (-((∫ x, (u x) ^ 2) + 1) / (2 * (∫ x, u x * v x))) ^ 2 * 0 = -1 := by
        field_simp [hb]; ring
      linarith
    · have hvpos : 0 < ∫ x, (v x) ^ 2 :=
        lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) (Ne.symm hv0)
      have h1 := hq (-(∫ x, u x * v x) / (∫ x, (v x) ^ 2))
      rw [hexp] at h1
      have h2 : (∫ x, (u x) ^ 2) +
          2 * (-(∫ x, u x * v x) / (∫ x, (v x) ^ 2)) * (∫ x, u x * v x) +
          (-(∫ x, u x * v x) / (∫ x, (v x) ^ 2)) ^ 2 * (∫ x, (v x) ^ 2) =
          ((∫ x, (u x) ^ 2) * (∫ x, (v x) ^ 2) - (∫ x, u x * v x) ^ 2) / (∫ x, (v x) ^ 2) := by
        field_simp [hvpos.ne']; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨h1, _⟩ | ⟨_, h1⟩ <;> linarith
  have hsq : |∫ x, u x * v x| ≤ Real.sqrt ((∫ x, (u x) ^ 2) * (∫ x, (v x) ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdisc
  rwa [Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)] at hsq

/-- Three-factor Hölder bound `∫ |f|^(p-1) |u| |v| ≤ ‖f‖_{p+1}^(p-1) ‖u‖_{p+1} ‖v‖_{p+1}`
proved purely via Young's inequality. -/
lemma integrable_rpow_mul_mul_bound {n : ℕ} {p : ℝ} (hp1 : 1 < p)
    {f u v : Space n → ℝ}
    (hf_m : AEStronglyMeasurable f volume) (hu_m : AEStronglyMeasurable u volume)
    (hv_m : AEStronglyMeasurable v volume)
    (hf : Integrable (fun x => |f x| ^ (p + 1)) volume)
    (hu : Integrable (fun x => |u x| ^ (p + 1)) volume)
    (hv : Integrable (fun x => |v x| ^ (p + 1)) volume) :
    Integrable (fun x => |f x| ^ (p - 1) * |u x| * |v x|) volume ∧
      ∫ x, |f x| ^ (p - 1) * |u x| * |v x| ≤
        (∫ x, |f x| ^ (p + 1)) ^ ((p - 1) / (p + 1)) *
        (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) *
        (∫ x, |v x| ^ (p + 1)) ^ (1 / (p + 1)) := by
  have hp1_pos : 0 < p + 1 := by linarith
  have hpm1_pos : 0 < p - 1 := by linarith
  -- Pointwise 3-term Young inequality: a^((p-1)/(p+1)) * b^(1/(p+1)) * c^(1/(p+1)) ≤ ...
  have hyoung3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      a ^ ((p - 1) / (p + 1)) * b ^ (1 / (p + 1)) * c ^ (1 / (p + 1)) ≤
        (p - 1) / (p + 1) * a + 1 / (p + 1) * b + 1 / (p + 1) * c := by
    intro a b c ha hb hc
    have hbc : b ^ (1 / (2 : ℝ)) * c ^ (1 / (2 : ℝ)) ≤ (b + c) / 2 := by
      have := Real.geom_mean_le_arith_mean2_weighted
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) hb hc (by norm_num)
      linarith
    have hbc2 : b ^ (1 / (p + 1)) * c ^ (1 / (p + 1)) ≤ ((b + c) / 2) ^ (2 / (p + 1)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hbc (by positivity : (0 : ℝ) ≤ 2 / (p + 1))
      refine (le_of_eq ?_).trans h1
      rw [Real.mul_rpow (Real.rpow_nonneg hb _) (Real.rpow_nonneg hc _),
        ← Real.rpow_mul hb, ← Real.rpow_mul hc]
      congr 1 <;> (congr 1; ring)
    have h2 := Real.geom_mean_le_arith_mean2_weighted
      (div_nonneg hpm1_pos.le hp1_pos.le) (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp1_pos.le)
      ha (by positivity : (0 : ℝ) ≤ (b + c) / 2) (by field_simp [hp1_pos.ne']; ring)
    calc a ^ ((p - 1) / (p + 1)) * b ^ (1 / (p + 1)) * c ^ (1 / (p + 1))
        = a ^ ((p - 1) / (p + 1)) * (b ^ (1 / (p + 1)) * c ^ (1 / (p + 1))) := by ring
      _ ≤ a ^ ((p - 1) / (p + 1)) * ((b + c) / 2) ^ (2 / (p + 1)) :=
          mul_le_mul_of_nonneg_left hbc2 (Real.rpow_nonneg ha _)
      _ ≤ (p - 1) / (p + 1) * a + 2 / (p + 1) * ((b + c) / 2) := h2
      _ = (p - 1) / (p + 1) * a + 1 / (p + 1) * b + 1 / (p + 1) * c := by ring
  have hmeas : AEStronglyMeasurable (fun x => |f x| ^ (p - 1) * |u x| * |v x|) volume :=
    ((hf_m.norm.aemeasurable.pow_const (p - 1)).aestronglyMeasurable.mul hu_m.norm).mul hv_m.norm
  have hpw1 : ∀ x, |f x| ^ (p - 1) * |u x| * |v x| ≤
      (p - 1) / (p + 1) * |f x| ^ (p + 1) + 1 / (p + 1) * |u x| ^ (p + 1) +
        1 / (p + 1) * |v x| ^ (p + 1) := by
    intro x
    have h := hyoung3 (|f x| ^ (p + 1)) (|u x| ^ (p + 1)) (|v x| ^ (p + 1))
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
    have h1 : (|f x| ^ (p + 1)) ^ ((p - 1) / (p + 1)) = |f x| ^ (p - 1) := by
      rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp [hp1_pos.ne']
    have h2 : (|u x| ^ (p + 1)) ^ (1 / (p + 1)) = |u x| := by
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
    have h3 : (|v x| ^ (p + 1)) ^ (1 / (p + 1)) = |v x| := by
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp1_pos.ne', Real.rpow_one]
    rwa [h1, h2, h3] at h
  have hint : Integrable (fun x => |f x| ^ (p - 1) * |u x| * |v x|) volume := by
    have hdom := ((hf.const_mul ((p - 1) / (p + 1))).add (hu.const_mul (1 / (p + 1)))).add
      (hv.const_mul (1 / (p + 1)))
    refine hdom.mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpw1 x
  refine ⟨hint, ?_⟩
  let If := ∫ x, |f x| ^ (p + 1)
  let Iu := ∫ x, |u x| ^ (p + 1)
  let Iv := ∫ x, |v x| ^ (p + 1)
  have hIf_nn : 0 ≤ If := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hIu_nn : 0 ≤ Iu := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hIv_nn : 0 ≤ Iv := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  by_cases hzero : If = 0 ∨ Iu = 0 ∨ Iv = 0
  · have hae0 : (fun x => |f x| ^ (p - 1) * |u x| * |v x|) =ᵐ[volume] fun _ => (0 : ℝ) := by
      rcases hzero with h0 | h0 | h0
      · have h := (integral_eq_zero_iff_of_nonneg
            (fun x => Real.rpow_nonneg (abs_nonneg (f x)) (p + 1)) hf).mp h0
        filter_upwards [h] with x hx
        have hfx : |f x| = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _).ne' hx
        simp [hfx, Real.zero_rpow hpm1_pos.ne']
      · have h := (integral_eq_zero_iff_of_nonneg
            (fun x => Real.rpow_nonneg (abs_nonneg (u x)) (p + 1)) hu).mp h0
        filter_upwards [h] with x hx
        have hux : |u x| = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _).ne' hx
        simp [hux]
      · have h := (integral_eq_zero_iff_of_nonneg
            (fun x => Real.rpow_nonneg (abs_nonneg (v x)) (p + 1)) hv).mp h0
        filter_upwards [h] with x hx
        have hvx : |v x| = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _).ne' hx
        simp [hvx]
    rw [integral_congr_ae hae0, integral_zero]
    positivity
  · push Not at hzero
    obtain ⟨hIf0, hIu0, hIv0⟩ := hzero
    have hIf_pos : 0 < If := lt_of_le_of_ne hIf_nn (Ne.symm hIf0)
    have hIu_pos : 0 < Iu := lt_of_le_of_ne hIu_nn (Ne.symm hIu0)
    have hIv_pos : 0 < Iv := lt_of_le_of_ne hIv_nn (Ne.symm hIv0)
    let D : ℝ := If ^ ((p - 1) / (p + 1)) * Iu ^ (1 / (p + 1)) * Iv ^ (1 / (p + 1))
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hpw_norm : ∀ x, |f x| ^ (p - 1) * |u x| * |v x| / D ≤
        (p - 1) / (p + 1) * (|f x| ^ (p + 1) / If) +
        1 / (p + 1) * (|u x| ^ (p + 1) / Iu) +
        1 / (p + 1) * (|v x| ^ (p + 1) / Iv) := by
      intro x
      have h := hyoung3 (|f x| ^ (p + 1) / If) (|u x| ^ (p + 1) / Iu) (|v x| ^ (p + 1) / Iv)
        (by positivity) (by positivity) (by positivity)
      refine (le_of_eq ?_).trans h
      rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hIf_pos.le,
        Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hIu_pos.le,
        Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hIv_pos.le,
        ← Real.rpow_mul (abs_nonneg (f x)), ← Real.rpow_mul (abs_nonneg (u x)),
        ← Real.rpow_mul (abs_nonneg (v x))]
      have e1 : (p + 1) * ((p - 1) / (p + 1)) = p - 1 := by field_simp [hp1_pos.ne']
      have e2 : (p + 1) * (1 / (p + 1)) = 1 := by field_simp [hp1_pos.ne']
      rw [e1, e2, Real.rpow_one, Real.rpow_one]
      dsimp only [D]; ring
    have hint_le : (∫ x, |f x| ^ (p - 1) * |u x| * |v x|) / D ≤ 1 := by
      rw [← integral_div]
      calc ∫ x, |f x| ^ (p - 1) * |u x| * |v x| / D
          ≤ ∫ x, ((p - 1) / (p + 1) * (|f x| ^ (p + 1) / If) +
              1 / (p + 1) * (|u x| ^ (p + 1) / Iu) +
              1 / (p + 1) * (|v x| ^ (p + 1) / Iv)) :=
            integral_mono (hint.div_const D)
              ((((hf.div_const If).const_mul _).add ((hu.div_const Iu).const_mul _)).add
                ((hv.div_const Iv).const_mul _)) hpw_norm
        _ = (p - 1) / (p + 1) * (If / If) + 1 / (p + 1) * (Iu / Iu) + 1 / (p + 1) * (Iv / Iv) := by
            have hA1 : Integrable (fun x => (p - 1) / (p + 1) * (|f x| ^ (p + 1) / If)) volume :=
              (hf.div_const If).const_mul _
            have hA2 : Integrable (fun x => 1 / (p + 1) * (|u x| ^ (p + 1) / Iu)) volume :=
              (hu.div_const Iu).const_mul _
            have hA3 : Integrable (fun x => 1 / (p + 1) * (|v x| ^ (p + 1) / Iv)) volume :=
              (hv.div_const Iv).const_mul _
            have hA12 : Integrable (fun x => (p - 1) / (p + 1) * (|f x| ^ (p + 1) / If) +
                1 / (p + 1) * (|u x| ^ (p + 1) / Iu)) volume := hA1.add hA2
            rw [integral_add hA12 hA3, integral_add hA1 hA2,
              integral_const_mul, integral_const_mul, integral_const_mul,
              integral_div, integral_div, integral_div]
        _ = 1 := by
            rw [div_self hIf_pos.ne', div_self hIu_pos.ne', div_self hIv_pos.ne']
            field_simp [hp1_pos.ne']; ring
    exact (div_le_one hD_pos).mp hint_le

lemma p_add_one_lt_critical {n : ℕ} {s p : ℝ} (h2sn : 2 * s < (n : ℝ))
    (hp : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s)) :
    p + 1 < 2 * (n : ℝ) / ((n : ℝ) - 2 * s) := by
  have hd : 0 < (n : ℝ) - 2 * s := by linarith
  have h1 : ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s) + 1 = 2 * (n : ℝ) / ((n : ℝ) - 2 * s) := by
    field_simp [hd.ne']; ring
  linarith

lemma linearized_integrand_integrable {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q u v : Space n → ℝ} (hQ : HasEnergy s Q) (hQpos : ∀ x, 0 ≤ Q x)
    (hu : HasEnergy s u) (hv : HasEnergy s v) :
    Integrable (fun x => (1 - p * Q x ^ (p - 1)) * u x * v x) volume := by
  obtain ⟨C, _, hC⟩ := fractional_sobolev hn hs0 h2sn (by linarith : (2 : ℝ) ≤ p + 1)
    (p_add_one_lt_critical h2sn hp2)
  have hQ_lp := (hC Q hQ).1
  have hu_lp := (hC u hu).1
  have hv_lp := (hC v hv).1
  have huv := integrable_mul_of_memLp2 hu.1 hv.1
  have hpot := (integrable_rpow_mul_mul_bound hp1 hQ.1.aestronglyMeasurable
    hu.1.aestronglyMeasurable hv.1.aestronglyMeasurable hQ_lp hu_lp hv_lp).1
  have hmeas : AEStronglyMeasurable (fun x => (1 - p * Q x ^ (p - 1)) * u x * v x) volume :=
    ((aestronglyMeasurable_const.sub
      ((hQ.1.aestronglyMeasurable.aemeasurable.pow_const (p - 1)).aestronglyMeasurable.const_mul p)).mul
      hu.1.aestronglyMeasurable).mul hv.1.aestronglyMeasurable
  refine (huv.norm.add (hpot.const_mul p)).mono' hmeas (ae_of_all _ fun x => ?_)
  have hQx : |Q x| = Q x := abs_of_nonneg (hQpos x)
  rw [Real.norm_eq_abs, show (1 - p * Q x ^ (p - 1)) * u x * v x =
      u x * v x - p * (Q x ^ (p - 1) * u x * v x) by ring]
  calc |u x * v x - p * (Q x ^ (p - 1) * u x * v x)|
      ≤ |u x * v x| + |p * (Q x ^ (p - 1) * u x * v x)| := abs_sub _ _
    _ = ‖u x * v x‖ + p * (|Q x| ^ (p - 1) * |u x| * |v x|) := by
        rw [Real.norm_eq_abs, abs_mul p, abs_of_pos (by linarith : 0 < p),
          abs_mul (Q x ^ (p - 1) * u x), abs_mul (Q x ^ (p - 1)),
          abs_of_nonneg (Real.rpow_nonneg (hQpos x) _), hQx]

lemma linearized_symm {n : ℕ} (s p : ℝ) (Q u v : Space n → ℝ) :
    linearized s p Q u v = linearized s p Q v u := by
  unfold linearized
  rw [energy_symm]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma linearized_add_left {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q u₁ u₂ v : Space n → ℝ} (hQ : HasEnergy s Q) (hQpos : ∀ x, 0 ≤ Q x)
    (hu₁ : HasEnergy s u₁) (hu₂ : HasEnergy s u₂) (hv : HasEnergy s v) :
    linearized s p Q (u₁ + u₂) v = linearized s p Q u₁ v + linearized s p Q u₂ v := by
  unfold linearized
  rw [energy_add_left hu₁ hu₂ hv]
  have h1 := linearized_integrand_integrable hn hs0 h2sn hp1 hp2 hQ hQpos hu₁ hv
  have h2 := linearized_integrand_integrable hn hs0 h2sn hp1 hp2 hQ hQpos hu₂ hv
  have heq : (fun x => (1 - p * Q x ^ (p - 1)) * (u₁ + u₂) x * v x) =
      fun x => (1 - p * Q x ^ (p - 1)) * u₁ x * v x + (1 - p * Q x ^ (p - 1)) * u₂ x * v x := by
    ext x; simp only [Pi.add_apply]; ring
  rw [heq, integral_add h1 h2]
  ring

lemma linearized_add_right {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q u v₁ v₂ : Space n → ℝ} (hQ : HasEnergy s Q) (hQpos : ∀ x, 0 ≤ Q x)
    (hu : HasEnergy s u) (hv₁ : HasEnergy s v₁) (hv₂ : HasEnergy s v₂) :
    linearized s p Q u (v₁ + v₂) = linearized s p Q u v₁ + linearized s p Q u v₂ := by
  rw [linearized_symm, linearized_add_left hn hs0 h2sn hp1 hp2 hQ hQpos hv₁ hv₂ hu,
    linearized_symm, linearized_symm s p Q v₂ u]

lemma linearized_smul_left {n : ℕ} (s p c : ℝ) (Q u v : Space n → ℝ) :
    linearized s p Q (c • u) v = c * linearized s p Q u v := by
  unfold linearized
  rw [energy_smul_left]
  have heq : (fun x => (1 - p * Q x ^ (p - 1)) * (c • u) x * v x) =
      fun x => c * ((1 - p * Q x ^ (p - 1)) * u x * v x) := by
    ext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq, integral_const_mul]
  ring

lemma linearized_smul_right {n : ℕ} (s p c : ℝ) (Q u v : Space n → ℝ) :
    linearized s p Q u (c • v) = c * linearized s p Q u v := by
  rw [linearized_symm, linearized_smul_left, linearized_symm]

lemma linearized_sub_left {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q u₁ u₂ v : Space n → ℝ} (hQ : HasEnergy s Q) (hQpos : ∀ x, 0 ≤ Q x)
    (hu₁ : HasEnergy s u₁) (hu₂ : HasEnergy s u₂) (hv : HasEnergy s v) :
    linearized s p Q (u₁ - u₂) v = linearized s p Q u₁ v - linearized s p Q u₂ v := by
  have : u₁ - u₂ = u₁ + (-1 : ℝ) • u₂ := by ext x; simp [sub_eq_add_neg]
  rw [this, linearized_add_left hn hs0 h2sn hp1 hp2 hQ hQpos hu₁ (hasEnergy_smul (-1) hu₂) hv,
    linearized_smul_left]
  ring

lemma linearized_sub_right {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q u v₁ v₂ : Space n → ℝ} (hQ : HasEnergy s Q) (hQpos : ∀ x, 0 ≤ Q x)
    (hu : HasEnergy s u) (hv₁ : HasEnergy s v₁) (hv₂ : HasEnergy s v₂) :
    linearized s p Q u (v₁ - v₂) = linearized s p Q u v₁ - linearized s p Q u v₂ := by
  rw [linearized_symm, linearized_sub_left hn hs0 h2sn hp1 hp2 hQ hQpos hv₁ hv₂ hu,
    linearized_symm, linearized_symm s p Q v₂ u]

lemma linearized_congr_ae {n : ℕ} (s p : ℝ) (Q : Space n → ℝ) {u₁ u₂ v₁ v₂ : Space n → ℝ}
    (hu : u₁ =ᵐ[volume] u₂) (hv : v₁ =ᵐ[volume] v₂) :
    linearized s p Q u₁ v₁ = linearized s p Q u₂ v₂ := by
  unfold linearized
  rw [energy_congr_ae hu hv]
  congr 1
  apply integral_congr_ae
  filter_upwards [hu, hv] with x h1 h2
  rw [h1, h2]

lemma linearized_comp_linearIsometryEquiv {n : ℕ} (s p : ℝ) {Q : Space n → ℝ}
    (e : Space n ≃ₗᵢ[ℝ] Space n) (hQ_inv : ∀ x, Q (e x) = Q x) (u v : Space n → ℝ) :
    linearized s p Q (u ∘ e) (v ∘ e) = linearized s p Q u v := by
  unfold linearized
  rw [energy_comp_linearIsometryEquiv]
  congr 1
  have heq : (fun x => (1 - p * Q x ^ (p - 1)) * (u ∘ e) x * (v ∘ e) x) =
      (fun x => (1 - p * Q x ^ (p - 1)) * u x * v x) ∘ e := by
    ext x; simp only [Function.comp_apply, hQ_inv]
  rw [heq]
  exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun x => (1 - p * Q x ^ (p - 1)) * u x * v x)

/-- Continuity bound for `linearized s p Q` in the `H^s` norm. -/
lemma linearized_abs_le {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : HasEnergy s Q) (hQpos : ∀ x, 0 ≤ Q x) :
    ∃ M : ℝ, 0 < M ∧ ∀ u v : Space n → ℝ, HasEnergy s u → HasEnergy s v →
      |linearized s p Q u v| ≤
        M * (Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u)) *
            (Real.sqrt (∫ x, (v x) ^ 2) + Real.sqrt (gagliardo s v)) := by
  obtain ⟨C, hC_pos, hC⟩ := fractional_sobolev hn hs0 h2sn (by linarith : (2 : ℝ) ≤ p + 1)
    (p_add_one_lt_critical h2sn hp2)
  have hQ_lp := (hC Q hQ).1
  let c0 := normalization n s / 2
  have hc0_pos : 0 < c0 := div_pos (normalization_pos hs0 hs1) two_pos
  let IQ := (∫ x, |Q x| ^ (p + 1)) ^ ((p - 1) / (p + 1))
  have hIQ_nn : 0 ≤ IQ := Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _
  refine ⟨c0 + 1 + p * IQ * C ^ 2, by positivity, fun u v hu hv => ?_⟩
  have hE : |energy s u v| ≤ c0 * Real.sqrt (gagliardo s u) * Real.sqrt (gagliardo s v) := by
    have hcs := energy_cauchy_schwarz hs0 hs1 hu hv
    rw [energy_self_eq, energy_self_eq, Real.sqrt_mul hc0_pos.le, Real.sqrt_mul hc0_pos.le] at hcs
    have hsq : Real.sqrt c0 * Real.sqrt c0 = c0 := Real.mul_self_sqrt hc0_pos.le
    calc |energy s u v| ≤ (Real.sqrt c0 * Real.sqrt (gagliardo s u)) *
            (Real.sqrt c0 * Real.sqrt (gagliardo s v)) := hcs
      _ = (Real.sqrt c0 * Real.sqrt c0) * Real.sqrt (gagliardo s u) * Real.sqrt (gagliardo s v) := by ring
      _ = c0 * Real.sqrt (gagliardo s u) * Real.sqrt (gagliardo s v) := by rw [hsq]
  have hu_lp := hC u hu
  have hv_lp := hC v hv
  have hpot := integrable_rpow_mul_mul_bound hp1 hQ.1.aestronglyMeasurable
    hu.1.aestronglyMeasurable hv.1.aestronglyMeasurable hQ_lp hu_lp.1 hv_lp.1
  have huv := integrable_mul_of_memLp2 hu.1 hv.1
  have hI_split : ∫ x, (1 - p * Q x ^ (p - 1)) * u x * v x =
      (∫ x, u x * v x) - p * ∫ x, Q x ^ (p - 1) * u x * v x := by
    have hpot_s : Integrable (fun x => Q x ^ (p - 1) * u x * v x) volume := by
      refine hpot.1.mono' (((hQ.1.aestronglyMeasurable.aemeasurable.pow_const (p - 1)).aestronglyMeasurable.mul
        hu.1.aestronglyMeasurable).mul hv.1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hQpos x) _),
        abs_of_nonneg (hQpos x)]
    have heq : (fun x => (1 - p * Q x ^ (p - 1)) * u x * v x) =
        fun x => u x * v x - p * (Q x ^ (p - 1) * u x * v x) := by ext x; ring
    rw [heq, integral_sub huv (hpot_s.const_mul p), integral_const_mul]
  have hI_pot_abs : |∫ x, Q x ^ (p - 1) * u x * v x| ≤
      IQ * (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) * (∫ x, |v x| ^ (p + 1)) ^ (1 / (p + 1)) := by
    calc |∫ x, Q x ^ (p - 1) * u x * v x|
        ≤ ∫ x, |Q x ^ (p - 1) * u x * v x| := abs_integral_le_integral_abs
      _ = ∫ x, |Q x| ^ (p - 1) * |u x| * |v x| := by
          congr 1; ext x
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hQpos x) _), abs_of_nonneg (hQpos x)]
      _ ≤ IQ * (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) * (∫ x, |v x| ^ (p + 1)) ^ (1 / (p + 1)) :=
          hpot.2
  let Nu := Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u)
  let Nv := Real.sqrt (∫ x, (v x) ^ 2) + Real.sqrt (gagliardo s v)
  have hNu_nn : 0 ≤ Nu := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hNv_nn : 0 ≤ Nv := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 : Real.sqrt (gagliardo s u) * Real.sqrt (gagliardo s v) ≤ Nu * Nv := by
    dsimp only [Nu, Nv]
    nlinarith [Real.sqrt_nonneg (∫ x, (u x) ^ 2), Real.sqrt_nonneg (∫ x, (v x) ^ 2),
      Real.sqrt_nonneg (gagliardo s u), Real.sqrt_nonneg (gagliardo s v)]
  have h2 : |∫ x, u x * v x| ≤ Nu * Nv := by
    refine (abs_integral_mul_le_l2 hu.1 hv.1).trans ?_
    dsimp only [Nu, Nv]
    nlinarith [Real.sqrt_nonneg (∫ x, (u x) ^ 2), Real.sqrt_nonneg (∫ x, (v x) ^ 2),
      Real.sqrt_nonneg (gagliardo s u), Real.sqrt_nonneg (gagliardo s v)]
  have h3 : (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) * (∫ x, |v x| ^ (p + 1)) ^ (1 / (p + 1)) ≤
      C ^ 2 * (Nu * Nv) := by
    have ha := hu_lp.2
    have hb := hv_lp.2
    have han : 0 ≤ (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) :=
      Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _
    have hbn : 0 ≤ (∫ x, |v x| ^ (p + 1)) ^ (1 / (p + 1)) :=
      Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _
    calc (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) * (∫ x, |v x| ^ (p + 1)) ^ (1 / (p + 1))
        ≤ (C * Nu) * (C * Nv) := mul_le_mul ha hb hbn (by positivity)
      _ = C ^ 2 * (Nu * Nv) := by ring
  unfold linearized
  rw [hI_split]
  calc |energy s u v + ((∫ x, u x * v x) - p * ∫ x, Q x ^ (p - 1) * u x * v x)|
      ≤ |energy s u v| + |(∫ x, u x * v x) - p * ∫ x, Q x ^ (p - 1) * u x * v x| := abs_add_le _ _
    _ ≤ |energy s u v| + (|∫ x, u x * v x| + |p * ∫ x, Q x ^ (p - 1) * u x * v x|) := by
        linarith [abs_sub (∫ x, u x * v x) (p * ∫ x, Q x ^ (p - 1) * u x * v x)]
    _ = |energy s u v| + |∫ x, u x * v x| + p * |∫ x, Q x ^ (p - 1) * u x * v x| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < p)]; ring
    _ ≤ c0 * (Nu * Nv) + Nu * Nv + p * (IQ * (C ^ 2 * (Nu * Nv))) := by
        have hE' : |energy s u v| ≤ c0 * (Nu * Nv) := hE.trans (by nlinarith)
        have hP' : p * |∫ x, Q x ^ (p - 1) * u x * v x| ≤ p * (IQ * (C ^ 2 * (Nu * Nv))) := by
          have : |∫ x, Q x ^ (p - 1) * u x * v x| ≤ IQ * (C ^ 2 * (Nu * Nv)) := by
            calc |∫ x, Q x ^ (p - 1) * u x * v x|
                ≤ IQ * ((∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) *
                    (∫ x, |v x| ^ (p + 1)) ^ (1 / (p + 1))) := by linarith
              _ ≤ IQ * (C ^ 2 * (Nu * Nv)) := mul_le_mul_of_nonneg_left h3 hIQ_nn
          exact mul_le_mul_of_nonneg_left this (by linarith)
        linarith
    _ = (c0 + 1 + p * IQ * C ^ 2) * Nu * Nv := by ring

/-! ### Section 3: Density of `C_c^∞` in `H^s` and weak-form extensions -/

/-- Translation continuity in `L^2` on any finite-dimensional real normed space with a regular
right-translation-invariant locally finite Borel measure. -/
lemma tendsto_l2_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddRightInvariant] [μ.Regular] [IsLocallyFiniteMeasure μ]
    {F : E → ℝ} (hF : MemLp F 2 μ) :
    Tendsto (fun h : E => ∫ x, (F (x - h) - F x) ^ 2 ∂μ) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  have hδ_pos : 0 < Real.sqrt (ε / 12) := Real.sqrt_pos.mpr (by linarith)
  have hδ_ne : ENNReal.ofReal (Real.sqrt (ε / 12)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_lp⟩ :=
    hF.exists_hasCompactSupport_eLpNorm_sub_le (by simp : (2 : ℝ≥0∞) ≠ ⊤) hδ_ne
  -- Convert eLpNorm (F - g) 2 μ ≤ ofReal √(ε/12) to ∫ (F x - g x)^2 ∂μ ≤ ε / 12
  have hFg_sq : ∫ x, (F x - g x) ^ 2 ∂μ ≤ ε / 12 := by
    have hdiff_lp : MemLp (F - g) 2 μ := hF.sub hg_lp
    have h1 : (∫⁻ x, ENNReal.ofReal ((F x - g x) ^ 2) ∂μ) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal (Real.sqrt (ε / 12)) := by
      have heq : eLpNorm (F - g) 2 μ =
          (∫⁻ x, ENNReal.ofReal ((F x - g x) ^ 2) ∂μ) ^ (1 / (2 : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; apply lintegral_congr; intro x
        rw [Pi.sub_apply, Real.enorm_eq_ofReal_abs, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rwa [← heq]
    have h2 : ∫⁻ x, ENNReal.ofReal ((F x - g x) ^ 2) ∂μ ≤ ENNReal.ofReal (ε / 12) := by
      have hpow := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow hδ_pos.le,
        Real.sq_sqrt (by linarith : (0 : ℝ) ≤ ε / 12)] at hpow
      exact hpow
    have h3 : (∫⁻ x, ENNReal.ofReal ((F x - g x) ^ 2) ∂μ).toReal ≤ ε / 12 := by
      calc (∫⁻ x, ENNReal.ofReal ((F x - g x) ^ 2) ∂μ).toReal
          ≤ (ENNReal.ofReal (ε / 12)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h2
        _ = ε / 12 := ENNReal.toReal_ofReal (by linarith)
    have hdiff_sq : Integrable (fun x => (F x - g x) ^ 2) μ := hdiff_lp.integrable_sq
    rwa [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      hdiff_sq.aestronglyMeasurable] at h3
  -- Compact ball containing tsupport g and its 1-neighborhood
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_ball (0 : E)
  let K : Set E := Metric.closedBall (0 : E) (max R 0 + 1)
  have hK_meas : μ K < ⊤ := isCompact_closedBall (0 : E) (max R 0 + 1) |>.measure_lt_top
  let M_K : ℝ := (μ K).toReal + 1
  have hMK_pos : 0 < M_K := by dsimp only [M_K]; positivity
  let η : ℝ := Real.sqrt (ε / (12 * M_K))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨r, hr_pos, hr⟩ := huc η hη_pos
  refine ⟨min r 1, lt_min hr_pos zero_lt_one, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hhr : ‖h‖ < r := lt_of_lt_of_le hh (min_le_left _ _)
  have hh1 : ‖h‖ < 1 := lt_of_lt_of_le hh (min_le_right _ _)
  have hnn : 0 ≤ ∫ x, (F (x - h) - F x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [dist_zero_right, Real.norm_of_nonneg hnn]
  -- Bound ∫ (g(x - h) - g x)^2 ≤ η^2 * (μ K).toReal < ε / 12
  have hg_shift_sq : ∫ x, (g (x - h) - g x) ^ 2 ∂μ ≤ ε / 12 := by
    have h_ind : Integrable (Set.indicator K (fun _ : E => η ^ 2)) μ :=
      (integrableOn_const (hs := hK_meas.ne)).integrable_indicator measurableSet_closedBall
    have hg_h : MemLp (fun x => g (x - h)) 2 μ :=
      hg_lp.comp_measurePreserving (measurePreserving_sub_right μ h)
    have hle : ∫ x, (g (x - h) - g x) ^ 2 ∂μ ≤ ∫ x, Set.indicator K (fun _ : E => η ^ 2) x ∂μ := by
      apply integral_mono (hg_h.sub hg_lp).integrable_sq h_ind
      intro x
      dsimp only [Pi.sub_apply]
      by_cases hxK : x ∈ K
      · rw [Set.indicator_of_mem hxK]
        have hdist : dist (x - h) x < r := by simpa [dist_eq_norm] using hhr
        have h1 : |g (x - h) - g x| ≤ η := by
          have := hr hdist
          simpa [Real.dist_eq] using this.le
        rw [← sq_abs (g (x - h) - g x)]
        nlinarith [abs_nonneg (g (x - h) - g x)]
      · rw [Set.indicator_of_notMem hxK]
        have hx_gt : max R 0 + 1 < ‖x‖ := by
          simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hxK
        have hxg0 : g x = 0 := by
          apply Function.notMem_support.mp
          intro hs
          have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR (subset_tsupport g hs)
          linarith [le_max_left R 0]
        have hxgh0 : g (x - h) = 0 := by
          apply Function.notMem_support.mp
          intro hs
          have hxR : ‖x - h‖ < R := by
            simpa [Metric.mem_ball, dist_zero_right] using hR (subset_tsupport g hs)
          have htri : ‖x‖ ≤ ‖x - h‖ + ‖h‖ := by simpa [sub_add_cancel] using norm_add_le (x - h) h
          linarith [le_max_left R 0]
        simp [hxg0, hxgh0]
    refine hle.trans ?_
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, Measure.real_def]
    have hη_sq : η ^ 2 = ε / (12 * M_K) := Real.sq_sqrt (by positivity)
    rw [hη_sq]
    have h1 : (μ K).toReal ≤ M_K := by dsimp only [M_K]; linarith
    calc (μ K).toReal * (ε / (12 * M_K)) ≤ M_K * (ε / (12 * M_K)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε / 12 := by field_simp [hMK_pos.ne']
  -- Combine via (a + b + c)^2 ≤ 3(a^2 + b^2 + c^2)
  have hFh : MemLp (fun x => F (x - h)) 2 μ :=
    hF.comp_measurePreserving (measurePreserving_sub_right μ h)
  have hgh : MemLp (fun x => g (x - h)) 2 μ :=
    hg_lp.comp_measurePreserving (measurePreserving_sub_right μ h)
  have h1 : Integrable (fun x => (F (x - h) - g (x - h)) ^ 2) μ := (hFh.sub hgh).integrable_sq
  have h2 : Integrable (fun x => (g (x - h) - g x) ^ 2) μ := (hgh.sub hg_lp).integrable_sq
  have h3 : Integrable (fun x => (g x - F x) ^ 2) μ := (hg_lp.sub hF).integrable_sq
  have hle3 : ∫ x, (F (x - h) - F x) ^ 2 ∂μ ≤
      3 * ((∫ x, (F (x - h) - g (x - h)) ^ 2 ∂μ) + (∫ x, (g (x - h) - g x) ^ 2 ∂μ) +
        (∫ x, (g x - F x) ^ 2 ∂μ)) := by
    have h12 : Integrable (fun x => (F (x - h) - g (x - h)) ^ 2 + (g (x - h) - g x) ^ 2) μ :=
      h1.add h2
    have h123 : Integrable (fun x => 3 * ((F (x - h) - g (x - h)) ^ 2 +
        (g (x - h) - g x) ^ 2 + (g x - F x) ^ 2)) μ := (h12.add h3).const_mul 3
    calc ∫ x, (F (x - h) - F x) ^ 2 ∂μ
        ≤ ∫ x, 3 * ((F (x - h) - g (x - h)) ^ 2 + (g (x - h) - g x) ^ 2 + (g x - F x) ^ 2) ∂μ := by
          apply integral_mono (hFh.sub hF).integrable_sq h123
          intro x
          dsimp only [Pi.sub_apply]
          set a := F (x - h) - g (x - h)
          set b := g (x - h) - g x
          set c := g x - F x
          have habc : F (x - h) - F x = a + b + c := by dsimp only [a, b, c]; ring
          rw [habc]
          have : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
          nlinarith
      _ = 3 * ((∫ x, (F (x - h) - g (x - h)) ^ 2 ∂μ) + (∫ x, (g (x - h) - g x) ^ 2 ∂μ) +
            (∫ x, (g x - F x) ^ 2 ∂μ)) := by
          rw [integral_const_mul, integral_add h12 h3, integral_add h1 h2]
  have hshift_eq : ∫ x, (F (x - h) - g (x - h)) ^ 2 ∂μ = ∫ x, (F x - g x) ^ 2 ∂μ := by
    exact (measurePreserving_sub_right μ h).integral_comp
      (Homeomorph.subRight h).measurableEmbedding (fun x => (F x - g x) ^ 2)
  have hrev_eq : ∫ x, (g x - F x) ^ 2 ∂μ = ∫ x, (F x - g x) ^ 2 ∂μ := by
    congr 1; ext x; ring
  rw [hshift_eq, hrev_eq] at hle3
  linarith

/-- Helper cutoff bump on `Space n` with `rIn = 1`, `rOut = 2`, abstracted at top level
to prevent `whnf` unfolding inside proofs. -/
noncomputable def unitBump (n : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

lemma unitBump_lip (n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Space n, |unitBump n x - unitBump n y| ≤ L * ‖x - y‖ := by
  have hdiff : ContDiff ℝ 1 (unitBump n : Space n → ℝ) :=
    (unitBump n).contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hcont_df : Continuous (fun x => ‖fderiv ℝ (unitBump n : Space n → ℝ) x‖) :=
    (hdiff.continuous_fderiv (by simp)).norm
  have hsupp_df : HasCompactSupport (fun x => ‖fderiv ℝ (unitBump n : Space n → ℝ) x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (unitBump n).hasCompactSupport.isCompact fun x hx => ?_
    contrapose! hx
    have hopen : IsOpen (tsupport (unitBump n : Space n → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
    have h0 : (unitBump n : Space n → ℝ) =ᶠ[𝓝 x] 0 :=
      Filter.mem_of_superset (hopen.mem_nhds hx) fun y hy =>
        Function.notMem_support.mp fun hys => hy (subset_tsupport _ hys)
    have hfd : fderiv ℝ (unitBump n : Space n → ℝ) x = fderiv ℝ (0 : Space n → ℝ) x := h0.fderiv_eq
    simp [hfd]
  obtain ⟨L, hL⟩ := hsupp_df.exists_bound_of_continuous hcont_df
  refine ⟨max L 0, le_max_right _ _, fun x y => ?_⟩
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := (unitBump n : Space n → ℝ)) (s := univ)
    (fun z _ => (hdiff.differentiable (by simp)).differentiableAt)
    (fun z _ => by
      have hz := hL z; rw [Real.norm_of_nonneg (norm_nonneg _)] at hz
      exact hz.trans (le_max_left L 0)) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using hmv

/-- Step 3a: Cutoff approximation of `u ∈ H^s` by compactly supported `w ∈ H^s`. -/
lemma exists_compact_approx_hasEnergy {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : Space n → ℝ} (hu : HasEnergy s u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Space n → ℝ, HasEnergy s w ∧ HasCompactSupport w ∧
      (∫ x, (w x - u x) ^ 2) < ε ∧ gagliardo s (w - u) < ε := by
  obtain ⟨L, hL0, hL⟩ := unitBump_lip n
  let χ : ℕ → Space n → ℝ := fun m x => unitBump n (((m + 1 : ℕ) : ℝ)⁻¹ • x)
  have hχ_cont : ∀ m, Continuous (χ m) := fun m =>
    (unitBump n).continuous.comp (continuous_const_smul (((m + 1 : ℕ) : ℝ)⁻¹))
  have hχ_01 : ∀ m x, 0 ≤ χ m x ∧ χ m x ≤ 1 := fun m x =>
    ⟨(unitBump n).nonneg, (unitBump n).le_one⟩
  have hχ_one : ∀ m (x : Space n), ‖x‖ ≤ ((m + 1 : ℕ) : ℝ) → χ m x = 1 := by
    intro m x hx
    dsimp only [χ]
    apply (unitBump n).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hrIn : (unitBump n).rIn = 1 := rfl
    rw [hrIn, inv_mul_le_iff₀ hm_pos, mul_one]; exact hx
  have hχ_zero : ∀ m (x : Space n), 2 * ((m + 1 : ℕ) : ℝ) ≤ ‖x‖ → χ m x = 0 := by
    intro m x hx
    dsimp only [χ]
    apply (unitBump n).zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hrOut : (unitBump n).rOut = 2 := rfl
    rw [hrOut, le_inv_mul_iff₀ hm_pos]
    linarith
  have hχ_lip : ∀ m (x y : Space n), |χ m x - χ m y| ≤ (L / ((m + 1 : ℕ) : ℝ)) * ‖x - y‖ := by
    intro m x y
    dsimp only [χ]
    have h1 := hL (((m + 1 : ℕ) : ℝ)⁻¹ • x) (((m + 1 : ℕ) : ℝ)⁻¹ • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    simpa [div_eq_mul_inv, mul_assoc] using h1
  -- Term 1: ∫ (1 - χ m x)^2 * (u x)^2 → 0 by DCT
  have hlim_l2 : Tendsto (fun m : ℕ => ∫ x, (1 - χ m x) ^ 2 * (u x) ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Space n, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => (u x) ^ 2) ?_ hu.1.integrable_sq ?_ ?_
    · intro m
      exact ((continuous_const.sub (hχ_cont m)).pow 2).aestronglyMeasurable.mul
        hu.1.integrable_sq.aestronglyMeasurable
    · intro m; filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have h1 : (1 - χ m x) ^ 2 ≤ 1 := by
        have := hχ_01 m x; nlinarith
      nlinarith [sq_nonneg (u x)]
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_ge ‖x‖
      filter_upwards [Filter.eventually_ge_atTop M] with m hm
      have hle : ‖x‖ ≤ ((m + 1 : ℕ) : ℝ) := by
        have : (M : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (hm.trans (Nat.le_succ m))
        linarith
      simp [hχ_one m x hle]
  -- Term 2a: ∫∫ (1 - χ m xy.1)^2 * (u xy.1 - u xy.2)^2 / ‖xy.1 - xy.2‖^(n+2s) → 0 by DCT
  have hlim_g1 : Tendsto (fun m : ℕ => ∫ xy : Space n × Space n,
      (1 - χ m xy.1) ^ 2 * ((u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
      ∂(volume.prod volume)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Space n × Space n, (0 : ℝ) ∂(volume.prod volume) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun xy : Space n × Space n => (u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
      ?_ hu.2 ?_ ?_
    · intro m
      exact ((continuous_const.sub ((hχ_cont m).comp continuous_fst)).pow 2).aestronglyMeasurable.mul
        hu.2.aestronglyMeasurable
    · intro m; filter_upwards with xy
      have hd : 0 ≤ (u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) :=
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hd)]
      have h1 : (1 - χ m xy.1) ^ 2 ≤ 1 := by have := hχ_01 m xy.1; nlinarith
      nlinarith
    · filter_upwards with xy
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_ge ‖xy.1‖
      filter_upwards [Filter.eventually_ge_atTop M] with m hm
      have hle : ‖xy.1‖ ≤ ((m + 1 : ℕ) : ℝ) := by
        have : (M : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast (hm.trans (Nat.le_succ m))
        linarith
      simp [hχ_one m xy.1 hle]
  -- Term 2b: uniform kernel bound for (χ m y - χ m x)^2 * u(y)^2 / ‖x - y‖^(n+2s)
  let I_in : ℝ := ∫ z in Metric.ball (0 : Space n) 1, ‖z‖ ^ (2 - (n : ℝ) - 2 * s)
  let I_out : ℝ := ∫ z in (Metric.ball (0 : Space n) 1)ᶜ, ‖z‖ ^ (-((n : ℝ) + 2 * s))
  let C_ker : ℝ := L ^ 2 * I_in + I_out
  have hI_in_int : IntegrableOn (fun z : Space n => ‖z‖ ^ (2 - (n : ℝ) - 2 * s)) (Metric.ball 0 1) volume :=
    integrableOn_norm_rpow_ball hn (by linarith) zero_lt_one
  have hI_out_int : IntegrableOn (fun z : Space n => ‖z‖ ^ (-((n : ℝ) + 2 * s))) (Metric.ball 0 1)ᶜ volume :=
    integrableOn_norm_rpow_compl_ball hn (by linarith) zero_lt_one
  have hCker_nn : 0 ≤ C_ker := by
    have h1 : 0 ≤ I_in := setIntegral_nonneg measurableSet_ball fun z _ => Real.rpow_nonneg (norm_nonneg _) _
    have h2 : 0 ≤ I_out := setIntegral_nonneg measurableSet_ball.compl fun z _ => Real.rpow_nonneg (norm_nonneg _) _
    dsimp only [C_ker]; positivity
  -- Kernel H_m(z) = if ‖z‖ < R then (L/R)^2 ‖z‖^(2-n-2s) else ‖z‖^(-(n+2s)) has integral = R^(-2s) * C_ker!
  have hker_bound : ∀ m : ℕ,
      let R : ℝ := ((m + 1 : ℕ) : ℝ)
      let Hm : Space n → ℝ := fun z =>
        if ‖z‖ < R then (L / R) ^ 2 * ‖z‖ ^ (2 - (n : ℝ) - 2 * s)
        else ‖z‖ ^ (-((n : ℝ) + 2 * s))
      Integrable Hm volume ∧ ∫ z, Hm z = R ^ (-(2 * s)) * C_ker := by
    intro m R Hm
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have h1 : IntegrableOn (fun z : Space n => (L / R) ^ 2 * ‖z‖ ^ (2 - (n : ℝ) - 2 * s))
        (Metric.ball 0 R) volume :=
      (integrableOn_norm_rpow_ball hn (by linarith) hR_pos).const_mul _
    have h2 : IntegrableOn (fun z : Space n => ‖z‖ ^ (-((n : ℝ) + 2 * s)))
        (Metric.ball 0 R)ᶜ volume :=
      integrableOn_norm_rpow_compl_ball hn (by linarith) hR_pos
    have hHm_eq : Hm = fun z =>
        Set.indicator (Metric.ball (0 : Space n) R)
          (fun z => (L / R) ^ 2 * ‖z‖ ^ (2 - (n : ℝ) - 2 * s)) z +
        Set.indicator (Metric.ball (0 : Space n) R)ᶜ
          (fun z => ‖z‖ ^ (-((n : ℝ) + 2 * s))) z := by
      ext z; dsimp only [Hm]
      by_cases hz : ‖z‖ < R
      · have hmem : z ∈ Metric.ball (0 : Space n) R := by simpa using hz
        simp [hmem, hz]
      · have hmem : z ∉ Metric.ball (0 : Space n) R := by simpa using hz
        simp [hmem, hz]
    have hHm_int : Integrable Hm volume := by
      rw [hHm_eq]
      exact (h1.integrable_indicator measurableSet_ball).add
        (h2.integrable_indicator measurableSet_ball.compl)
    refine ⟨hHm_int, ?_⟩
    rw [hHm_eq, integral_add (h1.integrable_indicator measurableSet_ball)
        (h2.integrable_indicator measurableSet_ball.compl),
      integral_indicator measurableSet_ball, integral_indicator measurableSet_ball.compl,
      integral_const_mul]
    -- Scale both integrals by z = R • w via Measure.integral_comp_smul!
    have hscale_in : ∫ z in Metric.ball (0 : Space n) R, ‖z‖ ^ (2 - (n : ℝ) - 2 * s) =
        R ^ (2 - 2 * s) * I_in := by
      have hball : Metric.ball (0 : Space n) R = (R • ·) '' Metric.ball (0 : Space n) 1 := by
        ext z; simp only [Metric.mem_ball, dist_zero_right, mem_image]
        constructor
        · intro hz; refine ⟨R⁻¹ • z, ?_, smul_inv_smul₀ hR_pos.ne' z⟩
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_lt_iff₀ hR_pos, mul_one]
          exact hz
        · rintro ⟨w, hw, rfl⟩
          rw [norm_smul, Real.norm_of_nonneg hR_pos.le]; nlinarith
      have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
      have hsc := Measure.integral_comp_smul (volume : Measure (Space n)) (fun z : Space n =>
        Set.indicator (Metric.ball (0 : Space n) R) (fun z => ‖z‖ ^ (2 - (n : ℝ) - 2 * s)) z) R
      rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos hR_pos n))] at hsc
      -- hsc : ∫ x, f (R • x) = (R^n)⁻¹ • ∫ x, f x
      have h_ind_eq : (fun w : Space n =>
          Set.indicator (Metric.ball (0 : Space n) R) (fun z => ‖z‖ ^ (2 - (n : ℝ) - 2 * s)) (R • w)) =
          fun w => R ^ (2 - (n : ℝ) - 2 * s) *
            Set.indicator (Metric.ball (0 : Space n) 1) (fun z => ‖z‖ ^ (2 - (n : ℝ) - 2 * s)) w := by
        ext w
        have hmem : R • w ∈ Metric.ball (0 : Space n) R ↔ w ∈ Metric.ball (0 : Space n) 1 := by
          simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_pos.le]
          constructor <;> intro h <;> nlinarith
        by_cases hw : w ∈ Metric.ball (0 : Space n) 1
        · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw,
            norm_smul, Real.norm_of_nonneg hR_pos.le, Real.mul_rpow hR_pos.le (norm_nonneg w)]
        · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw, mul_zero]
      rw [h_ind_eq, integral_const_mul, integral_indicator measurableSet_ball,
        integral_indicator measurableSet_ball, smul_eq_mul] at hsc
      have hRn_ne : (R ^ n) ≠ 0 := pow_ne_zero n hR_pos.ne'
      have hmul : R ^ n * (R ^ (2 - (n : ℝ) - 2 * s) * I_in) =
          ∫ z in Metric.ball (0 : Space n) R, ‖z‖ ^ (2 - (n : ℝ) - 2 * s) := by
        rw [hsc]; field_simp [hRn_ne]
      rw [← hmul, ← mul_assoc, ← Real.rpow_natCast R n, ← Real.rpow_add hR_pos]
      congr 2; ring
    have hscale_out : ∫ z in (Metric.ball (0 : Space n) R)ᶜ, ‖z‖ ^ (-((n : ℝ) + 2 * s)) =
        R ^ (-(2 * s)) * I_out := by
      have hfin : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
      have hsc := Measure.integral_comp_smul (volume : Measure (Space n)) (fun z : Space n =>
        Set.indicator (Metric.ball (0 : Space n) R)ᶜ (fun z => ‖z‖ ^ (-((n : ℝ) + 2 * s))) z) R
      rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos hR_pos n))] at hsc
      have h_ind_eq : (fun w : Space n =>
          Set.indicator (Metric.ball (0 : Space n) R)ᶜ (fun z => ‖z‖ ^ (-((n : ℝ) + 2 * s))) (R • w)) =
          fun w => R ^ (-((n : ℝ) + 2 * s)) *
            Set.indicator (Metric.ball (0 : Space n) 1)ᶜ (fun z => ‖z‖ ^ (-((n : ℝ) + 2 * s))) w := by
        ext w
        have hmem : R • w ∈ (Metric.ball (0 : Space n) R)ᶜ ↔ w ∈ (Metric.ball (0 : Space n) 1)ᶜ := by
          simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_pos.le]
          constructor <;> intro h h' <;> apply h <;> nlinarith
        by_cases hw : w ∈ (Metric.ball (0 : Space n) 1)ᶜ
        · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw,
            norm_smul, Real.norm_of_nonneg hR_pos.le, Real.mul_rpow hR_pos.le (norm_nonneg w)]
        · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw, mul_zero]
      rw [h_ind_eq, integral_const_mul, integral_indicator measurableSet_ball.compl,
        integral_indicator measurableSet_ball.compl, smul_eq_mul] at hsc
      have hRn_ne : (R ^ n) ≠ 0 := pow_ne_zero n hR_pos.ne'
      have hmul : R ^ n * (R ^ (-((n : ℝ) + 2 * s)) * I_out) =
          ∫ z in (Metric.ball (0 : Space n) R)ᶜ, ‖z‖ ^ (-((n : ℝ) + 2 * s)) := by
        rw [hsc]; field_simp [hRn_ne]
      rw [← hmul, ← mul_assoc, ← Real.rpow_natCast R n, ← Real.rpow_add hR_pos]
      congr 2; ring
    rw [hscale_in, hscale_out]
    have hpow : (L / R) ^ 2 * (R ^ (2 - 2 * s) * I_in) = R ^ (-(2 * s)) * (L ^ 2 * I_in) := by
      have hR2 : R ^ (2 - 2 * s) / R ^ (2 : ℕ) = R ^ (-(2 * s)) := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_sub hR_pos]; congr 1; push_cast; ring
      calc (L / R) ^ 2 * (R ^ (2 - 2 * s) * I_in)
          = (R ^ (2 - 2 * s) / R ^ (2 : ℕ)) * (L ^ 2 * I_in) := by ring
        _ = R ^ (-(2 * s)) * (L ^ 2 * I_in) := by rw [hR2]
    rw [hpow]; dsimp only [C_ker]; ring
  -- Choose m large enough so that both L^2 error and Gagliardo error are < ε!
  have hlim_pow : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ)) ^ (-(2 * s)) * C_ker * (∫ y, (u y) ^ 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ)) ^ (-(2 * s))) atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * s)).comp ?_
      exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using (h1.mul_const C_ker).mul_const (∫ y, (u y) ^ 2)
  have hev1 := (tendsto_order.mp hlim_l2).2 ε hε
  have hev2 := (tendsto_order.mp hlim_g1).2 (ε / 4) (by linarith)
  have hev3 := (tendsto_order.mp hlim_pow).2 (ε / 4) (by linarith)
  obtain ⟨m, hm1, hm2, hm3⟩ := (hev1.and (hev2.and hev3)).exists
  let R : ℝ := ((m + 1 : ℕ) : ℝ)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let w : Space n → ℝ := fun x => χ m x * u x
  -- Show HasEnergy s (w - u), hence HasEnergy s w!
  let Hm : Space n → ℝ := fun z =>
    if ‖z‖ < R then (L / R) ^ 2 * ‖z‖ ^ (2 - (n : ℝ) - 2 * s)
    else ‖z‖ ^ (-((n : ℝ) + 2 * s))
  obtain ⟨hHm_int, hHm_eq⟩ := hker_bound m
  have hdom2_int : Integrable (fun xy : Space n × Space n => Hm (xy.1 - xy.2) * (u xy.2) ^ 2)
      (volume.prod volume) := by
    let e_sub : Space n × Space n ≃ₜ Space n × Space n :=
      { toFun := fun xy => (xy.1 - xy.2, xy.2)
        invFun := fun xy => (xy.1 + xy.2, xy.2)
        left_inv := fun ⟨x, y⟩ => by simp
        right_inv := fun ⟨x, y⟩ => by simp
        continuous_toFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd
        continuous_invFun := (continuous_fst.add continuous_snd).prodMk continuous_snd }
    have hmp : MeasurePreserving e_sub (volume.prod volume) (volume.prod volume) := by
      refine ⟨e_sub.continuous.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e_sub.continuous.measurable hs, Measure.prod_apply_symm hs,
        Measure.prod_apply_symm (e_sub.continuous.measurable hs)]
      congr 1; ext y
      have hsec : (fun x => (x, y)) ⁻¹' (e_sub ⁻¹' s) = (· - y) ⁻¹' ((fun x => (x, y)) ⁻¹' s) := rfl
      rw [hsec]
      exact (measurePreserving_sub_right volume y).measure_preimage
        (hs.preimage measurable_prodMk_right).nullMeasurableSet
    exact (hmp.integrable_comp_emb e_sub.measurableEmbedding).mpr (hHm_int.mul_prod hu.1.integrable_sq)
  have hdom2_val : ∫ xy : Space n × Space n, Hm (xy.1 - xy.2) * (u xy.2) ^ 2 ∂(volume.prod volume) =
      R ^ (-(2 * s)) * C_ker * ∫ y, (u y) ^ 2 := by
    let e_sub : Space n × Space n ≃ₜ Space n × Space n :=
      { toFun := fun xy => (xy.1 - xy.2, xy.2)
        invFun := fun xy => (xy.1 + xy.2, xy.2)
        left_inv := fun ⟨x, y⟩ => by simp
        right_inv := fun ⟨x, y⟩ => by simp
        continuous_toFun := (continuous_fst.sub continuous_snd).prodMk continuous_snd
        continuous_invFun := (continuous_fst.add continuous_snd).prodMk continuous_snd }
    have hmp : MeasurePreserving e_sub (volume.prod volume) (volume.prod volume) := by
      refine ⟨e_sub.continuous.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e_sub.continuous.measurable hs, Measure.prod_apply_symm hs,
        Measure.prod_apply_symm (e_sub.continuous.measurable hs)]
      congr 1; ext y
      have hsec : (fun x => (x, y)) ⁻¹' (e_sub ⁻¹' s) = (· - y) ⁻¹' ((fun x => (x, y)) ⁻¹' s) := rfl
      rw [hsec]
      exact (measurePreserving_sub_right volume y).measure_preimage
        (hs.preimage measurable_prodMk_right).nullMeasurableSet
    have h1 := hmp.integral_comp e_sub.measurableEmbedding
      (fun xy : Space n × Space n => Hm xy.1 * (u xy.2) ^ 2)
    have h2 : ∫ xy : Space n × Space n, Hm xy.1 * (u xy.2) ^ 2 ∂(volume.prod volume) =
        (∫ x, Hm x) * ∫ y, (u y) ^ 2 := integral_prod_mul Hm (fun y => (u y) ^ 2)
    rw [h2, hHm_eq] at h1
    exact h1
  have hχ_memLp : MemLp (w - u) 2 volume := by
    have hcont : Continuous (fun x => χ m x - 1) := (hχ_cont m).sub continuous_const
    have hmeas : AEStronglyMeasurable (w - u) volume := by
      have heq : w - u = fun x => (χ m x - 1) * u x := by ext x; simp [w]; ring
      rw [heq]; exact hcont.aestronglyMeasurable.mul hu.1.aestronglyMeasurable
    refine hu.1.mono hmeas (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, w, Real.norm_eq_abs]
    have h1 : |χ m x - 1| ≤ 1 := by
      rw [abs_le]; have := hχ_01 m x; constructor <;> linarith
    have heq : χ m x * u x - u x = (χ m x - 1) * u x := by ring
    rw [heq, abs_mul]
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (one_mul _)
  have hdom1_int : Integrable (fun xy : Space n × Space n =>
      (1 - χ m xy.1) ^ 2 * ((u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)))
      (volume.prod volume) := by
    have hcont : Continuous (fun xy : Space n × Space n => (1 - χ m xy.1) ^ 2) :=
      (continuous_const.sub ((hχ_cont m).comp continuous_fst)).pow 2
    refine hu.2.mono' (hcont.aestronglyMeasurable.mul hu.2.aestronglyMeasurable)
      (ae_of_all _ fun xy => ?_)
    have hd : 0 ≤ (u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) :=
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hd)]
    have h1 : (1 - χ m xy.1) ^ 2 ≤ 1 := by have := hχ_01 m xy.1; nlinarith
    nlinarith
  have hdiag : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume), xy.1 ≠ xy.2 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Nontrivial (Space n) := inferInstance
    rw [ae_iff]
    have heq : {xy : Space n × Space n | ¬ xy.1 ≠ xy.2} = {xy | xy.2 = xy.1} := by
      ext ⟨x, y⟩; simp [eq_comm]
    rw [heq, Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_fst)]
    have h0 : ∀ x : Space n, volume (Prod.mk x ⁻¹' {xy : Space n × Space n | xy.2 = xy.1}) = 0 := by
      intro x; change volume {y : Space n | y = x} = 0; exact measure_singleton x
    simp_rw [h0]; simp
  have hpw_g : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume),
      ((w - u) xy.1 - (w - u) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) ≤
        2 * ((1 - χ m xy.1) ^ 2 * ((u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) +
          Hm (xy.1 - xy.2) * (u xy.2) ^ 2) := by
    filter_upwards [hdiag] with xy hxy
    have hpos : 0 < ‖xy.1 - xy.2‖ := norm_sub_pos_iff.mpr hxy
    have hden_pos : 0 < ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) := Real.rpow_pos_of_pos hpos _
    have halg : (w - u) xy.1 - (w - u) xy.2 =
        -(1 - χ m xy.1) * (u xy.1 - u xy.2) + (χ m xy.1 - χ m xy.2) * u xy.2 := by
      simp only [Pi.sub_apply, w]; ring
    have hsq : ((w - u) xy.1 - (w - u) xy.2) ^ 2 ≤
        2 * ((1 - χ m xy.1) ^ 2 * (u xy.1 - u xy.2) ^ 2 +
          (χ m xy.1 - χ m xy.2) ^ 2 * (u xy.2) ^ 2) := by
      rw [halg]
      have : 0 ≤ (-(1 - χ m xy.1) * (u xy.1 - u xy.2) - (χ m xy.1 - χ m xy.2) * u xy.2) ^ 2 :=
        sq_nonneg _
      nlinarith
    have hχ_bd : (χ m xy.1 - χ m xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) ≤
        Hm (xy.1 - xy.2) := by
      dsimp only [Hm]
      split_ifs with hz
      · have h1 : (χ m xy.1 - χ m xy.2) ^ 2 ≤ (L / R) ^ 2 * ‖xy.1 - xy.2‖ ^ 2 := by
          have := hχ_lip m xy.1 xy.2
          rw [← sq_abs (χ m xy.1 - χ m xy.2)]
          nlinarith [abs_nonneg (χ m xy.1 - χ m xy.2)]
        have h2 : (L / R) ^ 2 * ‖xy.1 - xy.2‖ ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) =
            (L / R) ^ 2 * ‖xy.1 - xy.2‖ ^ (2 - (n : ℝ) - 2 * s) := by
          rw [mul_div_assoc, ← Real.rpow_natCast ‖xy.1 - xy.2‖ 2, ← Real.rpow_sub hpos]
          congr 2; push_cast; ring
        rw [← h2]; exact div_le_div_of_nonneg_right h1 hden_pos.le
      · have h1 : (χ m xy.1 - χ m xy.2) ^ 2 ≤ 1 := by
          have h01 := hχ_01 m xy.1; have h02 := hχ_01 m xy.2; nlinarith
        have h2 : 1 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) = ‖xy.1 - xy.2‖ ^ (-((n : ℝ) + 2 * s)) := by
          rw [one_div, ← Real.rpow_neg hpos.le]
        rw [← h2]; exact div_le_div_of_nonneg_right h1 hden_pos.le
    calc ((w - u) xy.1 - (w - u) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
        ≤ 2 * ((1 - χ m xy.1) ^ 2 * (u xy.1 - u xy.2) ^ 2 +
            (χ m xy.1 - χ m xy.2) ^ 2 * (u xy.2) ^ 2) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) :=
          div_le_div_of_nonneg_right hsq hden_pos.le
      _ = 2 * ((1 - χ m xy.1) ^ 2 * ((u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) +
            ((χ m xy.1 - χ m xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) * (u xy.2) ^ 2) := by
          ring
      _ ≤ 2 * ((1 - χ m xy.1) ^ 2 * ((u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) +
            Hm (xy.1 - xy.2) * (u xy.2) ^ 2) := by
          gcongr
  have hwu_en : HasEnergy s (w - u) := by
    refine ⟨hχ_memLp, ?_⟩
    have hmeas : AEStronglyMeasurable
        (fun xy : Space n × Space n =>
          ((w - u) xy.1 - (w - u) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
        (volume.prod volume) := by
      have h1 := hχ_memLp.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
      have h2 := hχ_memLp.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
      have hden : Measurable (fun xy : Space n × Space n =>
          (‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹) :=
        (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _).inv
      convert ((h1.sub h2).pow 2).mul hden.aestronglyMeasurable using 1
      ext xy; simp [div_eq_mul_inv]
    refine ((hdom1_int.add hdom2_int).const_mul 2).mono' hmeas ?_
    filter_upwards [hpw_g] with xy hxy
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    exact hxy
  have hw_en : HasEnergy s w := by
    have : w = (w - u) + u := by ext x; simp
    rw [this]; exact hasEnergy_add hwu_en hu
  have hw_supp : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) (2 * R)) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    apply hx
    simp [w, hχ_zero m x hlt.le]
  have hw_l2 : ∫ x, (w x - u x) ^ 2 < ε := by
    have heq : (fun x => (w x - u x) ^ 2) = fun x => (1 - χ m x) ^ 2 * (u x) ^ 2 := by
      ext x; dsimp only [w]; ring
    rw [heq]; exact hm1
  have hw_gag : gagliardo s (w - u) < ε := by
    unfold gagliardo
    have hdom12 : Integrable (fun xy : Space n × Space n =>
        (1 - χ m xy.1) ^ 2 * ((u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) +
        Hm (xy.1 - xy.2) * (u xy.2) ^ 2) (volume.prod volume) := hdom1_int.add hdom2_int
    have hle := integral_mono_ae hwu_en.2 (hdom12.const_mul 2) hpw_g
    rw [integral_const_mul, integral_add hdom1_int hdom2_int, hdom2_val] at hle
    linarith
  exact ⟨w, hw_en, hw_supp, hw_l2, hw_gag⟩

/-- Step 3b: Mollification of a compactly supported `w ∈ H^s` by `ContDiffBump.normed`. -/
lemma exists_smooth_approx_compact {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {w : Space n → ℝ}
    (hw : HasEnergy s w) (hw_supp : HasCompactSupport w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Space n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, (φ x - w x) ^ 2) < ε ∧ gagliardo s (φ - w) < ε := by
  -- Use L^2 translation continuity on Space n and on Space n × Space n!
  have htr1 := tendsto_l2_translate hw.1
  let F : Space n × Space n → ℝ := fun xy =>
    (w xy.1 - w xy.2) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) / 2 + s)
  have hF_lp : MemLp F 2 (volume.prod volume) := by
    have h1 := hw.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
    have h2 := hw.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n))))
    have hden : Measurable (fun xy : Space n × Space n =>
        (‖xy.1 - xy.2‖ ^ ((n : ℝ) / 2 + s))⁻¹) :=
      (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _).inv
    have hmeasF : AEStronglyMeasurable F (volume.prod volume) := by
      convert (h1.sub h2).mul hden.aestronglyMeasurable using 1
      ext xy; simp [F, div_eq_mul_inv]
    refine (memLp_two_iff_integrable_sq hmeasF).mpr ?_
    refine hw.2.congr (ae_of_all _ fun xy => ?_)
    dsimp only [F]
    rw [div_pow, ← Real.rpow_natCast (‖xy.1 - xy.2‖ ^ ((n : ℝ) / 2 + s)) 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 2; push_cast; ring
  have htr2_raw := tendsto_l2_translate (μ := (volume : Measure (Space n)).prod (volume : Measure (Space n))) hF_lp
  have htr2 : Tendsto (fun z : Space n =>
      ∫ xy : Space n × Space n, (F (xy - (z, z)) - F xy) ^ 2 ∂(volume.prod volume)) (𝓝 0) (𝓝 0) :=
    htr2_raw.comp (continuous_id.prodMk continuous_id |>.tendsto 0 |>.mono_right (by simp))
  rw [Metric.tendsto_nhds_nhds] at htr1 htr2
  obtain ⟨r1, hr1_pos, hr1⟩ := htr1 (ε / 2) (by linarith)
  obtain ⟨r2, hr2_pos, hr2⟩ := htr2 (ε / 2) (by linarith)
  let r : ℝ := min r1 r2
  have hr_pos : 0 < r := lt_min hr1_pos hr2_pos
  let b : ContDiffBump (0 : Space n) := ⟨r / 2, r, by positivity, by linarith⟩
  let ρ : Space n → ℝ := b.normed volume
  have hρ_nn : ∀ z, 0 ≤ ρ z := fun z => b.nonneg_normed z
  have hρ_int1 : ∫ z, ρ z = 1 := b.integral_normed
  have hρ_int : Integrable ρ volume := b.integrable_normed
  have hρ_sm : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hρ_supp : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρ_zero : ∀ z : Space n, r ≤ ‖z‖ → ρ z = 0 := by
    intro z hz
    dsimp only [ρ, ContDiffBump.normed]
    have hb0 : b z = 0 := b.zero_of_le_dist (by simpa [b, dist_zero_right] using hz)
    simp [hb0]
  -- Define φ = ρ ⋆ w
  let φ : Space n → ℝ := convolution ρ w (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hw_loc : LocallyIntegrable w volume := hw.1.locallyIntegrable one_le_two
  have hφ_sm : ContDiff ℝ ∞ φ :=
    hρ_supp.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_sm hw_loc
  have hφ_supp : HasCompactSupport φ :=
    hρ_supp.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hw_supp
  have hφ_en : HasEnergy s φ := hasEnergy_of_contDiff_hasCompactSupport hn hs0 hs1 hφ_sm hφ_supp
  -- Express φ x = ∫ z, ρ z * w (x - z)
  have hφ_eq : ∀ x, φ x = ∫ z, ρ z * w (x - z) := fun x => by
    simp [φ, convolution_def]
  -- Jensen inequality for probability density ρ: (∫ z, ρ z * f z)^2 ≤ ∫ z, ρ z * (f z)^2
  have hjensen : ∀ f : Space n → ℝ, Integrable (fun z => ρ z * f z) volume →
      Integrable (fun z => ρ z * (f z) ^ 2) volume →
      (∫ z, ρ z * f z) ^ 2 ≤ ∫ z, ρ z * (f z) ^ 2 := by
    intro f hf1 hf2
    let c := ∫ z, ρ z * f z
    have h0 : 0 ≤ ∫ z, ρ z * (f z - c) ^ 2 :=
      integral_nonneg fun z => mul_nonneg (hρ_nn z) (sq_nonneg _)
    have hexp : (fun z => ρ z * (f z - c) ^ 2) =
        fun z => ρ z * (f z) ^ 2 - (2 * c) * (ρ z * f z) + c ^ 2 * ρ z := by
      ext z; ring
    have h12 : Integrable (fun z => ρ z * (f z) ^ 2 - (2 * c) * (ρ z * f z)) volume :=
      hf2.sub (hf1.const_mul _)
    rw [hexp, integral_add h12 (hρ_int.const_mul _), integral_sub hf2 (hf1.const_mul _),
      integral_const_mul, integral_const_mul, hρ_int1] at h0
    dsimp only [c] at h0 ⊢
    nlinarith
  -- Step 1: L^2 bound ∫ x, (φ x - w x)^2 < ε
  have hL2_prod : Integrable (fun zx : Space n × Space n => ρ zx.1 * (w (zx.2 - zx.1) - w zx.2) ^ 2)
      (volume.prod volume) := by
    have h1 : Integrable (fun zx : Space n × Space n => ρ zx.1 * (w (zx.2 - zx.1)) ^ 2)
        (volume.prod volume) := by
      let e_sub : Space n × Space n ≃ₜ Space n × Space n :=
        { toFun := fun zx => (zx.1, zx.2 - zx.1)
          invFun := fun zx => (zx.1, zx.2 + zx.1)
          left_inv := fun ⟨z, x⟩ => by simp
          right_inv := fun ⟨z, x⟩ => by simp
          continuous_toFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
          continuous_invFun := continuous_fst.prodMk (continuous_snd.add continuous_fst) }
      have hmp : MeasurePreserving e_sub (volume.prod volume) (volume.prod volume) := by
        refine ⟨e_sub.continuous.measurable, ?_⟩
        ext t ht
        rw [Measure.map_apply e_sub.continuous.measurable ht, Measure.prod_apply ht,
          Measure.prod_apply (e_sub.continuous.measurable ht)]
        congr 1; ext z
        exact (measurePreserving_sub_right volume z).measure_preimage
          (ht.preimage measurable_prodMk_left).nullMeasurableSet
      exact (hmp.integrable_comp_emb e_sub.measurableEmbedding).mpr (hρ_int.mul_prod hw.1.integrable_sq)
    have h2 : Integrable (fun zx : Space n × Space n => ρ zx.1 * (w zx.2) ^ 2)
        (volume.prod volume) := hρ_int.mul_prod hw.1.integrable_sq
    have hmeas : AEStronglyMeasurable
        (fun zx : Space n × Space n => ρ zx.1 * (w (zx.2 - zx.1) - w zx.2) ^ 2)
        (volume.prod volume) := by
      have h1m : AEStronglyMeasurable (fun zx : Space n × Space n => w (zx.2 - zx.1))
          (volume.prod volume) := by
        let e_sub : Space n × Space n ≃ₜ Space n × Space n :=
          { toFun := fun zx => (zx.1, zx.2 - zx.1)
            invFun := fun zx => (zx.1, zx.2 + zx.1)
            left_inv := fun ⟨z, x⟩ => by simp
            right_inv := fun ⟨z, x⟩ => by simp
            continuous_toFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
            continuous_invFun := continuous_fst.prodMk (continuous_snd.add continuous_fst) }
        have hmp : MeasurePreserving e_sub (volume.prod volume) (volume.prod volume) := by
          refine ⟨e_sub.continuous.measurable, ?_⟩
          ext t ht
          rw [Measure.map_apply e_sub.continuous.measurable ht, Measure.prod_apply ht,
            Measure.prod_apply (e_sub.continuous.measurable ht)]
          congr 1; ext z
          exact (measurePreserving_sub_right volume z).measure_preimage
            (ht.preimage measurable_prodMk_left).nullMeasurableSet
        exact (hw.1.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n)))
            (ν := (volume : Measure (Space n))))).comp_measurePreserving hmp
      have h2m := hw.1.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n)))
          (ν := (volume : Measure (Space n))))
      exact (hρ_sm.continuous.comp continuous_fst).aestronglyMeasurable.mul ((h1m.sub h2m).pow 2)
    refine ((h1.add h2).const_mul 2).mono' hmeas (ae_of_all _ fun zx => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn _) (sq_nonneg _))]
    have hsq : (w (zx.2 - zx.1) - w zx.2) ^ 2 ≤ 2 * (w (zx.2 - zx.1) ^ 2 + w zx.2 ^ 2) := by
      have : 0 ≤ (w (zx.2 - zx.1) + w zx.2) ^ 2 := sq_nonneg _
      nlinarith
    have hρ0 := hρ_nn zx.1
    change ρ zx.1 * (w (zx.2 - zx.1) - w zx.2) ^ 2 ≤
      2 * (ρ zx.1 * w (zx.2 - zx.1) ^ 2 + ρ zx.1 * w zx.2 ^ 2)
    nlinarith
  have hL2_bd : ∫ x, (φ x - w x) ^ 2 < ε := by
    have hae_x : ∀ᵐ x ∂volume, Integrable (fun z => ρ z * (w (x - z) - w x) ^ 2) volume :=
      hL2_prod.prod_left_ae
    have hpw : ∀ᵐ x ∂volume, (φ x - w x) ^ 2 ≤ ∫ z, ρ z * (w (x - z) - w x) ^ 2 := by
      filter_upwards [hae_x] with x hx
      have h1 : Integrable (fun z => ρ z * (w (x - z) - w x)) volume := by
        refine (hx.add hρ_int).mono'
          (hρ_sm.continuous.aestronglyMeasurable.mul
            ((hw.1.aestronglyMeasurable.comp_measurePreserving
              ((measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume))).sub
              aestronglyMeasurable_const)) (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z)]
        have : |w (x - z) - w x| ≤ (w (x - z) - w x) ^ 2 + 1 := by
          have h0 : 0 ≤ (|w (x - z) - w x| - 1) ^ 2 := sq_nonneg _
          have hsq : |w (x - z) - w x| ^ 2 = (w (x - z) - w x) ^ 2 := sq_abs _
          nlinarith
        change ρ z * |w (x - z) - w x| ≤ ρ z * (w (x - z) - w x) ^ 2 + ρ z
        nlinarith [hρ_nn z]
      have hdiff : φ x - w x = ∫ z, ρ z * (w (x - z) - w x) := by
        rw [hφ_eq x]
        have hsub : (fun z => ρ z * (w (x - z) - w x)) = fun z => ρ z * w (x - z) - w x * ρ z := by
          ext z; ring
        have hw1 : Integrable (fun z => ρ z * w (x - z)) volume := by
          have heq : (fun z => ρ z * w (x - z)) = fun z => ρ z * (w (x - z) - w x) + w x * ρ z := by
            ext z; ring
          rw [heq]; exact h1.add (hρ_int.const_mul _)
        rw [hsub, integral_sub hw1 (hρ_int.const_mul _), integral_const_mul, hρ_int1, mul_one]
      rw [hdiff]
      exact hjensen _ h1 hx
    have hle1 : ∫ x, (φ x - w x) ^ 2 ≤
        ∫ x, ∫ z, ρ z * (w (x - z) - w x) ^ 2 :=
      integral_mono_ae (hφ_en.1.sub hw.1).integrable_sq hL2_prod.integral_prod_right hpw
    have hswap : (∫ x, ∫ z, ρ z * (w (x - z) - w x) ^ 2) =
        ∫ z, ρ z * ∫ x, (w (x - z) - w x) ^ 2 := by
      rw [← integral_prod_symm (fun zx : Space n × Space n => ρ zx.1 * (w (zx.2 - zx.1) - w zx.2) ^ 2) hL2_prod,
        integral_prod (fun zx : Space n × Space n => ρ zx.1 * (w (zx.2 - zx.1) - w zx.2) ^ 2) hL2_prod]
      congr 1; ext z; exact integral_const_mul (ρ z) _
    rw [hswap] at hle1
    have hle2 : ∫ z, ρ z * (∫ x, (w (x - z) - w x) ^ 2) ≤ ε / 2 := by
      have hdom : Integrable (fun z => ρ z * (ε / 2)) volume := hρ_int.mul_const _
      have hlhs_int : Integrable (fun z => ρ z * ∫ x, (w (x - z) - w x) ^ 2) volume :=
        hL2_prod.integral_prod_left.congr (ae_of_all _ fun z => integral_const_mul (ρ z) _)
      have hle_z : ∫ z, ρ z * (∫ x, (w (x - z) - w x) ^ 2) ≤ ∫ z, ρ z * (ε / 2) := by
        apply integral_mono hlhs_int hdom
        intro z
        dsimp only
        by_cases hz : ‖z‖ < r
        · have hdist : dist z 0 < r1 := by
            rw [dist_zero_right]; exact lt_of_lt_of_le hz (min_le_left _ _)
          have hbd := hr1 hdist
          rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)] at hbd
          exact mul_le_mul_of_nonneg_left hbd.le (hρ_nn z)
        · push Not at hz
          rw [hρ_zero z hz, zero_mul, zero_mul]
      simpa [integral_mul_const, hρ_int1] using hle_z
    linarith
  -- Step 2: Gagliardo bound gagliardo s (φ - w) < ε via identical Jensen + Tonelli on Space n × Space n!
  have hG_prod : Integrable
      (fun zxy : Space n × (Space n × Space n) =>
        ρ zxy.1 * (F (zxy.2 - (zxy.1, zxy.1)) - F zxy.2) ^ 2)
      (volume.prod (volume.prod volume)) := by
    let e_sh : Space n × (Space n × Space n) ≃ₜ Space n × (Space n × Space n) :=
      { toFun := fun zxy => (zxy.1, zxy.2 - (zxy.1, zxy.1))
        invFun := fun zxy => (zxy.1, zxy.2 + (zxy.1, zxy.1))
        left_inv := fun ⟨z, xy⟩ => by simp
        right_inv := fun ⟨z, xy⟩ => by simp
        continuous_toFun := continuous_fst.prodMk
          (continuous_snd.sub (continuous_fst.prodMk continuous_fst))
        continuous_invFun := continuous_fst.prodMk
          (continuous_snd.add (continuous_fst.prodMk continuous_fst)) }
    have hmp : MeasurePreserving e_sh (volume.prod (volume.prod volume))
        (volume.prod (volume.prod volume)) := by
      refine ⟨e_sh.continuous.measurable, ?_⟩
      ext t ht
      rw [Measure.map_apply e_sh.continuous.measurable ht, Measure.prod_apply ht,
        Measure.prod_apply (e_sh.continuous.measurable ht)]
      congr 1; ext z
      exact (measurePreserving_sub_right (volume.prod volume) (z, z)).measure_preimage
        (ht.preimage measurable_prodMk_left).nullMeasurableSet
    have h1 : Integrable (fun zxy : Space n × (Space n × Space n) =>
        ρ zxy.1 * (F (zxy.2 - (zxy.1, zxy.1))) ^ 2) (volume.prod (volume.prod volume)) :=
      (hmp.integrable_comp_emb e_sh.measurableEmbedding).mpr (hρ_int.mul_prod hF_lp.integrable_sq)
    have h2 : Integrable (fun zxy : Space n × (Space n × Space n) =>
        ρ zxy.1 * (F zxy.2) ^ 2) (volume.prod (volume.prod volume)) :=
      hρ_int.mul_prod hF_lp.integrable_sq
    have hmeas : AEStronglyMeasurable
        (fun zxy : Space n × (Space n × Space n) =>
          ρ zxy.1 * (F (zxy.2 - (zxy.1, zxy.1)) - F zxy.2) ^ 2)
        (volume.prod (volume.prod volume)) := by
      have h2m := hF_lp.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n)))
          (ν := (volume : Measure (Space n)).prod (volume : Measure (Space n))))
      have h1m := h2m.comp_measurePreserving hmp
      exact (hρ_sm.continuous.comp continuous_fst).aestronglyMeasurable.mul ((h1m.sub h2m).pow 2)
    refine ((h1.add h2).const_mul 2).mono' hmeas (ae_of_all _ fun zxy => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn _) (sq_nonneg _))]
    have hsq : (F (zxy.2 - (zxy.1, zxy.1)) - F zxy.2) ^ 2 ≤
        2 * (F (zxy.2 - (zxy.1, zxy.1)) ^ 2 + F zxy.2 ^ 2) := by
      have : 0 ≤ (F (zxy.2 - (zxy.1, zxy.1)) + F zxy.2) ^ 2 := sq_nonneg _
      nlinarith
    have hρ0 := hρ_nn zxy.1
    change ρ zxy.1 * (F (zxy.2 - (zxy.1, zxy.1)) - F zxy.2) ^ 2 ≤
      2 * (ρ zxy.1 * F (zxy.2 - (zxy.1, zxy.1)) ^ 2 + ρ zxy.1 * F zxy.2 ^ 2)
    nlinarith
  have hG_bd : gagliardo s (φ - w) < ε := by
    have hae_xy : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume),
        Integrable (fun z => ρ z * (F (xy - (z, z)) - F xy) ^ 2) volume :=
      hG_prod.prod_left_ae
    have hae_x1 : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume),
        Integrable (fun z => ρ z * (w (xy.1 - z) - w xy.1) ^ 2) volume :=
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n)))
        (ν := (volume : Measure (Space n)))).ae hL2_prod.prod_left_ae
    have hae_x2 : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume),
        Integrable (fun z => ρ z * (w (xy.2 - z) - w xy.2) ^ 2) volume :=
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n)))
        (ν := (volume : Measure (Space n)))).ae hL2_prod.prod_left_ae
    have hpw : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume),
        ((φ - w) xy.1 - (φ - w) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) ≤
          ∫ z, ρ z * (F (xy - (z, z)) - F xy) ^ 2 := by
      filter_upwards [hae_xy, hae_x1, hae_x2] with xy hxy hx1 hx2
      have h1 : Integrable (fun z => ρ z * (F (xy - (z, z)) - F xy)) volume := by
        have hmeas_z : AEStronglyMeasurable (fun z => ρ z * (F (xy - (z, z)) - F xy)) volume := by
          have hm1 : AEStronglyMeasurable (fun z => w (xy.1 - z)) volume :=
            hw.1.aestronglyMeasurable.comp_measurePreserving
              ((measurePreserving_add_left volume xy.1).comp (Measure.measurePreserving_neg volume))
          have hm2 : AEStronglyMeasurable (fun z => w (xy.2 - z)) volume :=
            hw.1.aestronglyMeasurable.comp_measurePreserving
              ((measurePreserving_add_left volume xy.2).comp (Measure.measurePreserving_neg volume))
          have hF_eq : (fun z => ρ z * (F (xy - (z, z)) - F xy)) =
              fun z => ρ z * (((w (xy.1 - z) - w (xy.2 - z)) - (w xy.1 - w xy.2)) *
                (‖xy.1 - xy.2‖ ^ ((n : ℝ) / 2 + s))⁻¹) := by
            ext z; simp only [F, Prod.sub_def, sub_sub_sub_cancel_right, div_eq_mul_inv]; ring
          rw [hF_eq]
          exact hρ_sm.continuous.aestronglyMeasurable.mul
            (((hm1.sub hm2).sub aestronglyMeasurable_const).mul_const _)
        refine (hxy.add hρ_int).mono' hmeas_z (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z)]
        have : |F (xy - (z, z)) - F xy| ≤ (F (xy - (z, z)) - F xy) ^ 2 + 1 := by
          have h0 : 0 ≤ (|F (xy - (z, z)) - F xy| - 1) ^ 2 := sq_nonneg _
          have hsq : |F (xy - (z, z)) - F xy| ^ 2 = (F (xy - (z, z)) - F xy) ^ 2 := sq_abs _
          nlinarith
        change ρ z * |F (xy - (z, z)) - F xy| ≤ ρ z * (F (xy - (z, z)) - F xy) ^ 2 + ρ z
        nlinarith [hρ_nn z]
      have hdiff_int : ∀ x : Space n, Integrable (fun z => ρ z * (w (x - z) - w x) ^ 2) volume →
          φ x - w x = ∫ z, ρ z * (w (x - z) - w x) ∧ Integrable (fun z => ρ z * (w (x - z) - w x)) volume := by
        intro x hx
        have hi : Integrable (fun z => ρ z * (w (x - z) - w x)) volume := by
          refine (hx.add hρ_int).mono'
            (hρ_sm.continuous.aestronglyMeasurable.mul
              ((hw.1.aestronglyMeasurable.comp_measurePreserving
                ((measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume))).sub
                aestronglyMeasurable_const)) (ae_of_all _ fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn z)]
          have : |w (x - z) - w x| ≤ (w (x - z) - w x) ^ 2 + 1 := by
            have h0 : 0 ≤ (|w (x - z) - w x| - 1) ^ 2 := sq_nonneg _
            have hsq : |w (x - z) - w x| ^ 2 = (w (x - z) - w x) ^ 2 := sq_abs _
            nlinarith
          change ρ z * |w (x - z) - w x| ≤ ρ z * (w (x - z) - w x) ^ 2 + ρ z
          nlinarith [hρ_nn z]
        refine ⟨?_, hi⟩
        rw [hφ_eq x]
        have hw1 : Integrable (fun z => ρ z * w (x - z)) volume := by
          have heq : (fun z => ρ z * w (x - z)) = fun z => ρ z * (w (x - z) - w x) + w x * ρ z := by
            ext z; ring
          rw [heq]; exact hi.add (hρ_int.const_mul _)
        have hsub : (fun z => ρ z * (w (x - z) - w x)) = fun z => ρ z * w (x - z) - w x * ρ z := by
          ext z; ring
        rw [hsub, integral_sub hw1 (hρ_int.const_mul _), integral_const_mul, hρ_int1, mul_one]
      obtain ⟨hd1, hi1⟩ := hdiff_int xy.1 hx1
      obtain ⟨hd2, hi2⟩ := hdiff_int xy.2 hx2
      have hlhs : ((φ - w) xy.1 - (φ - w) xy.2) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) / 2 + s) =
          ∫ z, ρ z * (F (xy - (z, z)) - F xy) := by
        simp only [Pi.sub_apply]
        rw [hd1, hd2, ← integral_sub hi1 hi2, ← integral_div]
        congr 1; ext z
        simp only [F, Prod.sub_def, sub_sub_sub_cancel_right]
        ring
      have hsq_eq : ((φ - w) xy.1 - (φ - w) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) =
          (((φ - w) xy.1 - (φ - w) xy.2) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) / 2 + s)) ^ 2 := by
        rw [div_pow, ← Real.rpow_natCast (‖xy.1 - xy.2‖ ^ ((n : ℝ) / 2 + s)) 2,
          ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; ring
      rw [hsq_eq, hlhs]
      exact hjensen _ h1 hxy
    unfold gagliardo
    have hle1 : ∫ xy : Space n × Space n,
        ((φ - w) xy.1 - (φ - w) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
        ∂(volume.prod volume) ≤
        ∫ xy : Space n × Space n, ∫ z : Space n, ρ z * (F (xy - (z, z)) - F xy) ^ 2
        ∂volume ∂(volume.prod volume) :=
      integral_mono_ae (hasEnergy_sub hφ_en hw).2 hG_prod.integral_prod_right hpw
    have hswap : (∫ xy : Space n × Space n, ∫ z : Space n, ρ z * (F (xy - (z, z)) - F xy) ^ 2
          ∂volume ∂(volume.prod volume)) =
        ∫ z : Space n, ρ z * ∫ xy : Space n × Space n, (F (xy - (z, z)) - F xy) ^ 2
          ∂(volume.prod volume) := by
      calc (∫ xy : Space n × Space n, ∫ z : Space n, ρ z * (F (xy - (z, z)) - F xy) ^ 2
              ∂volume ∂(volume.prod volume))
          = ∫ zxy : Space n × (Space n × Space n),
              ρ zxy.1 * (F (zxy.2 - (zxy.1, zxy.1)) - F zxy.2) ^ 2
              ∂(volume.prod (volume.prod volume)) := (integral_prod_symm _ hG_prod).symm
        _ = ∫ z : Space n, ∫ xy : Space n × Space n, ρ z * (F (xy - (z, z)) - F xy) ^ 2
              ∂(volume.prod volume) := integral_prod _ hG_prod
        _ = ∫ z : Space n, ρ z * ∫ xy : Space n × Space n, (F (xy - (z, z)) - F xy) ^ 2
              ∂(volume.prod volume) := by
            congr 1; ext z; exact integral_const_mul (ρ z) _
    rw [hswap] at hle1
    have hle2 : ∫ z, ρ z * (∫ xy : Space n × Space n, (F (xy - (z, z)) - F xy) ^ 2
          ∂(volume.prod volume)) ≤ ε / 2 := by
      have hdom : Integrable (fun z => ρ z * (ε / 2)) volume := hρ_int.mul_const _
      have hlhs_int : Integrable (fun z : Space n => ρ z * (∫ xy : Space n × Space n,
          (F (xy - (z, z)) - F xy) ^ 2 ∂(volume.prod volume))) volume :=
        hG_prod.integral_prod_left.congr (ae_of_all _ fun z => integral_const_mul (ρ z) _)
      have hle_z : ∫ z : Space n, ρ z * (∫ xy : Space n × Space n, (F (xy - (z, z)) - F xy) ^ 2
            ∂(volume.prod volume)) ≤ ∫ z : Space n, ρ z * (ε / 2) := by
        apply integral_mono hlhs_int hdom
        intro z
        dsimp only
        by_cases hz : ‖z‖ < r
        · have hdist : dist z 0 < r2 := by
            rw [dist_zero_right]; exact lt_of_lt_of_le hz (min_le_right _ _)
          have hbd := hr2 hdist
          rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun xy => sq_nonneg _)] at hbd
          exact mul_le_mul_of_nonneg_left hbd.le (hρ_nn z)
        · push Not at hz
          rw [hρ_zero z hz, zero_mul, zero_mul]
      simpa [integral_mul_const, hρ_int1] using hle_z
    linarith
  exact ⟨φ, hφ_sm, hφ_supp, hL2_bd, hG_bd⟩

/-- Full density of `C_c^∞(Space n)` in `H^s(Space n)`. -/
lemma exists_smooth_approx_hasEnergy {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : Space n → ℝ} (hu : HasEnergy s u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Space n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∫ x, (φ x - u x) ^ 2) < ε ∧ gagliardo s (φ - u) < ε := by
  obtain ⟨w, hw_en, hw_supp, hw_l2, hw_g⟩ :=
    exists_compact_approx_hasEnergy hn hs0 hs1 hu (by linarith : 0 < ε / 4)
  obtain ⟨φ, hφ_sm, hφ_supp, hφ_l2, hφ_g⟩ :=
    exists_smooth_approx_compact hn hs0 hs1 hw_en hw_supp (by linarith : 0 < ε / 4)
  have hφ_en : HasEnergy s φ := hasEnergy_of_contDiff_hasCompactSupport hn hs0 hs1 hφ_sm hφ_supp
  refine ⟨φ, hφ_sm, hφ_supp, ?_, ?_⟩
  · have hle : ∫ x, (φ x - u x) ^ 2 ≤ 2 * ((∫ x, (φ x - w x) ^ 2) + ∫ x, (w x - u x) ^ 2) := by
      have h1 : Integrable (fun x => (φ x - w x) ^ 2) volume := (hφ_en.1.sub hw_en.1).integrable_sq
      have h2 : Integrable (fun x => (w x - u x) ^ 2) volume := (hw_en.1.sub hu.1).integrable_sq
      calc ∫ x, (φ x - u x) ^ 2
          ≤ ∫ x, 2 * ((φ x - w x) ^ 2 + (w x - u x) ^ 2) := by
            apply integral_mono (hφ_en.1.sub hu.1).integrable_sq ((h1.add h2).const_mul 2)
            intro x
            change (φ x - u x) ^ 2 ≤ 2 * ((φ x - w x) ^ 2 + (w x - u x) ^ 2)
            have : 0 ≤ ((φ x - w x) - (w x - u x)) ^ 2 := sq_nonneg _
            nlinarith
        _ = 2 * ((∫ x, (φ x - w x) ^ 2) + ∫ x, (w x - u x) ^ 2) := by
            rw [integral_const_mul, integral_add h1 h2]
    linarith
  · have hle : gagliardo s (φ - u) ≤ 2 * (gagliardo s (φ - w) + gagliardo s (w - u)) := by
      unfold gagliardo
      have h1 := (hasEnergy_sub hφ_en hw_en).2
      have h2 := (hasEnergy_sub hw_en hu).2
      calc ∫ xy : Space n × Space n,
            ((φ - u) xy.1 - (φ - u) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
            ∂(volume.prod volume)
          ≤ ∫ xy : Space n × Space n,
            2 * (((φ - w) xy.1 - (φ - w) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) +
              ((w - u) xy.1 - (w - u) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
            ∂(volume.prod volume) := by
            apply integral_mono (hasEnergy_sub hφ_en hu).2 ((h1.add h2).const_mul 2)
            intro xy
            have hd : 0 ≤ ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) := Real.rpow_nonneg (norm_nonneg _) _
            have ha : ((φ - u) xy.1 - (φ - u) xy.2) =
                ((φ - w) xy.1 - (φ - w) xy.2) + ((w - u) xy.1 - (w - u) xy.2) := by
              simp only [Pi.sub_apply]; ring
            have hsq : ((φ - u) xy.1 - (φ - u) xy.2) ^ 2 ≤
                2 * (((φ - w) xy.1 - (φ - w) xy.2) ^ 2 + ((w - u) xy.1 - (w - u) xy.2) ^ 2) := by
              rw [ha]
              have : 0 ≤ (((φ - w) xy.1 - (φ - w) xy.2) - ((w - u) xy.1 - (w - u) xy.2)) ^ 2 :=
                sq_nonneg _
              nlinarith
            change ((φ - u) xy.1 - (φ - u) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) ≤
              2 * (((φ - w) xy.1 - (φ - w) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) +
                ((w - u) xy.1 - (w - u) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
            calc ((φ - u) xy.1 - (φ - u) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
                ≤ 2 * (((φ - w) xy.1 - (φ - w) xy.2) ^ 2 + ((w - u) xy.1 - (w - u) xy.2) ^ 2) /
                    ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) := div_le_div_of_nonneg_right hsq hd
              _ = _ := by ring
        _ = 2 * ((∫ xy : Space n × Space n,
              ((φ - w) xy.1 - (φ - w) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
              ∂(volume.prod volume)) +
              ∫ xy : Space n × Space n,
              ((w - u) xy.1 - (w - u) xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
              ∂(volume.prod volume)) := by
            rw [integral_const_mul, integral_add h1 h2]
    linarith

/-- Extending the weak kernel equation from `C_c^∞` to all `u ∈ H^s`. -/
lemma ker_of_hasEnergy {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q v : Space n → ℝ} (hQ : HasEnergy s Q) (hQpos : ∀ x, 0 ≤ Q x)
    (hv : HasEnergy s v)
    (hker : ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → linearized s p Q v φ = 0)
    {u : Space n → ℝ} (hu : HasEnergy s u) :
    linearized s p Q v u = 0 := by
  obtain ⟨M, hM_pos, hM⟩ := linearized_abs_le hn hs0 hs1 h2sn hp1 hp2 hQ hQpos
  by_contra hne
  have hpos : 0 < |linearized s p Q v u| := abs_pos.mpr hne
  let Nv : ℝ := Real.sqrt (∫ x, (v x) ^ 2) + Real.sqrt (gagliardo s v) + 1
  have hNv_pos : 0 < Nv := by dsimp only [Nv]; positivity
  let δ : ℝ := (|linearized s p Q v u| / (4 * M * Nv)) ^ 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨φ, hφ_sm, hφ_supp, hφ_l2, hφ_g⟩ :=
    exists_smooth_approx_hasEnergy hn hs0 hs1 hu hδ_pos
  have hφ_en : HasEnergy s φ := hasEnergy_of_contDiff_hasCompactSupport hn hs0 hs1 hφ_sm hφ_supp
  have hsub : linearized s p Q v u = linearized s p Q v (u - φ) := by
    rw [linearized_sub_right hn hs0 h2sn hp1 hp2 hQ hQpos hv hu hφ_en, hker φ hφ_sm hφ_supp, sub_zero]
  have hbd := hM v (u - φ) hv (hasEnergy_sub hu hφ_en)
  rw [← hsub] at hbd
  have hl2_rev : ∫ x, ((u - φ) x) ^ 2 = ∫ x, (φ x - u x) ^ 2 := by
    congr 1; ext x; simp only [Pi.sub_apply]; ring
  have hg_rev : gagliardo s (u - φ) = gagliardo s (φ - u) := by
    unfold gagliardo; congr 1; ext xy; simp only [Pi.sub_apply]; ring
  rw [hl2_rev, hg_rev] at hbd
  have hsq1 : Real.sqrt (∫ x, (φ x - u x) ^ 2) ≤ |linearized s p Q v u| / (4 * M * Nv) := by
    have := Real.sqrt_le_sqrt hφ_l2.le
    rwa [Real.sqrt_sq (by positivity)] at this
  have hsq2 : Real.sqrt (gagliardo s (φ - u)) ≤ |linearized s p Q v u| / (4 * M * Nv) := by
    have := Real.sqrt_le_sqrt hφ_g.le
    rwa [Real.sqrt_sq (by positivity)] at this
  have hNv_le : Real.sqrt (∫ x, (v x) ^ 2) + Real.sqrt (gagliardo s v) ≤ Nv := by
    dsimp only [Nv]; linarith
  have hlt : |linearized s p Q v u| ≤
      M * Nv * (2 * (|linearized s p Q v u| / (4 * M * Nv))) := by
    calc |linearized s p Q v u|
        ≤ M * (Real.sqrt (∫ x, (v x) ^ 2) + Real.sqrt (gagliardo s v)) *
            (Real.sqrt (∫ x, (φ x - u x) ^ 2) + Real.sqrt (gagliardo s (φ - u))) := hbd
      _ ≤ M * Nv * (2 * (|linearized s p Q v u| / (4 * M * Nv))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hNv_le hM_pos.le) (by linarith)
            (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
  have hsimp : M * Nv * (2 * (|linearized s p Q v u| / (4 * M * Nv))) =
      |linearized s p Q v u| / 2 := by
    field_simp [hM_pos.ne', hNv_pos.ne']; ring
  linarith

/-- Extending the ground-state weak PDE from `C_c^∞` to all `u ∈ H^s`. -/
lemma pde_of_hasEnergy {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : HasEnergy s Q) (hQpos : ∀ x, 0 ≤ Q x)
    (hpde : ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      energy s Q φ + (∫ x, (Q x - Q x ^ p) * φ x) = 0)
    {u : Space n → ℝ} (hu : HasEnergy s u) :
    energy s Q u + (∫ x, (Q x - Q x ^ p) * u x) = 0 := by
  -- Notice (Q x - Q x ^ p) * u x = (1 - Q x ^ (p - 1)) * Q x * u x!
  have hQp : ∀ w : Space n → ℝ, HasEnergy s w →
      Integrable (fun x => (Q x - Q x ^ p) * w x) volume := by
    intro w hw
    obtain ⟨C, _, hC⟩ := fractional_sobolev hn hs0 h2sn (by linarith : (2 : ℝ) ≤ p + 1)
      (p_add_one_lt_critical h2sn hp2)
    have hQ_lp := (hC Q hQ).1
    have hw_lp := (hC w hw).1
    have h1 := integrable_mul_of_memLp2 hQ.1 hw.1
    have h2 := (integrable_rpow_mul_mul_bound hp1 hQ.1.aestronglyMeasurable
      hQ.1.aestronglyMeasurable hw.1.aestronglyMeasurable hQ_lp hQ_lp hw_lp).1
    have hmeas : AEStronglyMeasurable (fun x => (Q x - Q x ^ p) * w x) volume :=
      (hQ.1.aestronglyMeasurable.sub
        (hQ.1.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable).mul
        hw.1.aestronglyMeasurable
    refine (h1.norm.add h2).mono' hmeas (ae_of_all _ fun x => ?_)
    have hpow : Q x ^ p = Q x ^ (p - 1) * Q x := by
      by_cases h0 : Q x = 0
      · rw [h0, Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
      · have hpos := lt_of_le_of_ne (hQpos x) (Ne.symm h0)
        rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
    rw [Real.norm_eq_abs, hpow, show (Q x - Q x ^ (p - 1) * Q x) * w x =
        Q x * w x - Q x ^ (p - 1) * Q x * w x by ring]
    calc |Q x * w x - Q x ^ (p - 1) * Q x * w x|
        ≤ |Q x * w x| + |Q x ^ (p - 1) * Q x * w x| := abs_sub _ _
      _ = ‖Q x * w x‖ + |Q x| ^ (p - 1) * |Q x| * |w x| := by
          rw [Real.norm_eq_abs, abs_mul (Q x ^ (p - 1) * Q x), abs_mul (Q x ^ (p - 1)),
            abs_of_nonneg (Real.rpow_nonneg (hQpos x) _), abs_of_nonneg (hQpos x)]
  -- Also |energy s Q w + ∫ (Q - Q^p) w| ≤ M * NQ * Nw!
  obtain ⟨C, hC_pos, hC⟩ := fractional_sobolev hn hs0 h2sn (by linarith : (2 : ℝ) ≤ p + 1)
    (p_add_one_lt_critical h2sn hp2)
  have hQ_lp := hC Q hQ
  let c0 := normalization n s / 2
  have hc0_pos : 0 < c0 := div_pos (normalization_pos hs0 hs1) two_pos
  let IQp := (∫ x, |Q x| ^ (p + 1)) ^ ((p - 1) / (p + 1)) *
    (∫ x, |Q x| ^ (p + 1)) ^ (1 / (p + 1))
  have hIQp_nn : 0 ≤ IQp := by dsimp only [IQp]; positivity
  let M : ℝ := c0 * Real.sqrt (gagliardo s Q) + Real.sqrt (∫ x, (Q x) ^ 2) + IQp * C + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hbound : ∀ w : Space n → ℝ, HasEnergy s w →
      |energy s Q w + ∫ x, (Q x - Q x ^ p) * w x| ≤
        M * (Real.sqrt (∫ x, (w x) ^ 2) + Real.sqrt (gagliardo s w)) := by
    intro w hw
    have hE : |energy s Q w| ≤ c0 * Real.sqrt (gagliardo s Q) * Real.sqrt (gagliardo s w) := by
      have hcs := energy_cauchy_schwarz hs0 hs1 hQ hw
      rw [energy_self_eq, energy_self_eq, Real.sqrt_mul hc0_pos.le, Real.sqrt_mul hc0_pos.le] at hcs
      have hsq : Real.sqrt c0 * Real.sqrt c0 = c0 := Real.mul_self_sqrt hc0_pos.le
      calc |energy s Q w| ≤ (Real.sqrt c0 * Real.sqrt (gagliardo s Q)) *
              (Real.sqrt c0 * Real.sqrt (gagliardo s w)) := hcs
        _ = (Real.sqrt c0 * Real.sqrt c0) * Real.sqrt (gagliardo s Q) * Real.sqrt (gagliardo s w) := by ring
        _ = c0 * Real.sqrt (gagliardo s Q) * Real.sqrt (gagliardo s w) := by rw [hsq]
    have hw_lp := hC w hw
    have hpot := integrable_rpow_mul_mul_bound hp1 hQ.1.aestronglyMeasurable
      hQ.1.aestronglyMeasurable hw.1.aestronglyMeasurable hQ_lp.1 hQ_lp.1 hw_lp.1
    have h1 := integrable_mul_of_memLp2 hQ.1 hw.1
    have hQp_w : Integrable (fun x => Q x ^ p * w x) volume := by
      have heq : (fun x => Q x ^ p * w x) = fun x => Q x * w x - (Q x - Q x ^ p) * w x := by
        ext x; ring
      rw [heq]; exact h1.sub (hQp w hw)
    have hsplit : ∫ x, (Q x - Q x ^ p) * w x = (∫ x, Q x * w x) - ∫ x, Q x ^ p * w x := by
      have heq : (fun x => (Q x - Q x ^ p) * w x) = fun x => Q x * w x - Q x ^ p * w x := by
        ext x; ring
      rw [heq, integral_sub h1 hQp_w]
    have hpot_abs : |∫ x, Q x ^ p * w x| ≤ IQp * (∫ x, |w x| ^ (p + 1)) ^ (1 / (p + 1)) := by
      calc |∫ x, Q x ^ p * w x|
          ≤ ∫ x, |Q x ^ p * w x| := abs_integral_le_integral_abs
        _ = ∫ x, |Q x| ^ (p - 1) * |Q x| * |w x| := by
            congr 1; ext x
            have hpow : Q x ^ p = Q x ^ (p - 1) * Q x := by
              by_cases h0 : Q x = 0
              · rw [h0, Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
              · have hpos := lt_of_le_of_ne (hQpos x) (Ne.symm h0)
                rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
            rw [abs_mul, hpow, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hQpos x) _),
              abs_of_nonneg (hQpos x)]
        _ ≤ IQp * (∫ x, |w x| ^ (p + 1)) ^ (1 / (p + 1)) := hpot.2
    let Nw := Real.sqrt (∫ x, (w x) ^ 2) + Real.sqrt (gagliardo s w)
    have hNw_nn : 0 ≤ Nw := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hE' : |energy s Q w| ≤ c0 * Real.sqrt (gagliardo s Q) * Nw := by
      refine hE.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      dsimp only [Nw]; linarith [Real.sqrt_nonneg (∫ x, (w x) ^ 2)]
    have h1' : |∫ x, Q x * w x| ≤ Real.sqrt (∫ x, (Q x) ^ 2) * Nw := by
      refine (abs_integral_mul_le_l2 hQ.1 hw.1).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      dsimp only [Nw]; linarith [Real.sqrt_nonneg (gagliardo s w)]
    have h2' : |∫ x, Q x ^ p * w x| ≤ IQp * C * Nw := by
      calc |∫ x, Q x ^ p * w x|
          ≤ IQp * (∫ x, |w x| ^ (p + 1)) ^ (1 / (p + 1)) := hpot_abs
        _ ≤ IQp * (C * Nw) := mul_le_mul_of_nonneg_left hw_lp.2 hIQp_nn
        _ = IQp * C * Nw := by ring
    rw [hsplit]
    calc |energy s Q w + ((∫ x, Q x * w x) - ∫ x, Q x ^ p * w x)|
        ≤ |energy s Q w| + |(∫ x, Q x * w x) - ∫ x, Q x ^ p * w x| := abs_add_le _ _
      _ ≤ |energy s Q w| + (|∫ x, Q x * w x| + |∫ x, Q x ^ p * w x|) := by
          linarith [abs_sub (∫ x, Q x * w x) (∫ x, Q x ^ p * w x)]
      _ ≤ (c0 * Real.sqrt (gagliardo s Q) + Real.sqrt (∫ x, (Q x) ^ 2) + IQp * C) * Nw := by
          linarith
      _ ≤ M * Nw := by dsimp only [M]; nlinarith
  by_contra hne
  have hpos : 0 < |energy s Q u + ∫ x, (Q x - Q x ^ p) * u x| := abs_pos.mpr hne
  let δ : ℝ := (|energy s Q u + ∫ x, (Q x - Q x ^ p) * u x| / (4 * M)) ^ 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨φ, hφ_sm, hφ_supp, hφ_l2, hφ_g⟩ :=
    exists_smooth_approx_hasEnergy hn hs0 hs1 hu hδ_pos
  have hφ_en : HasEnergy s φ := hasEnergy_of_contDiff_hasCompactSupport hn hs0 hs1 hφ_sm hφ_supp
  have hsub : energy s Q u + ∫ x, (Q x - Q x ^ p) * u x =
      energy s Q (u - φ) + ∫ x, (Q x - Q x ^ p) * (u - φ) x := by
    rw [energy_sub_right hQ hu hφ_en]
    have heq : (fun x => (Q x - Q x ^ p) * (u - φ) x) =
        fun x => (Q x - Q x ^ p) * u x - (Q x - Q x ^ p) * φ x := by
      ext x; simp only [Pi.sub_apply]; ring
    rw [heq, integral_sub (hQp u hu) (hQp φ hφ_en)]
    linarith [hpde φ hφ_sm hφ_supp]
  have hbd := hbound (u - φ) (hasEnergy_sub hu hφ_en)
  rw [← hsub] at hbd
  have hl2_rev : ∫ x, ((u - φ) x) ^ 2 = ∫ x, (φ x - u x) ^ 2 := by
    congr 1; ext x; simp only [Pi.sub_apply]; ring
  have hg_rev : gagliardo s (u - φ) = gagliardo s (φ - u) := by
    unfold gagliardo; congr 1; ext xy; simp only [Pi.sub_apply]; ring
  rw [hl2_rev, hg_rev] at hbd
  have hsq1 : Real.sqrt (∫ x, (φ x - u x) ^ 2) ≤
      |energy s Q u + ∫ x, (Q x - Q x ^ p) * u x| / (4 * M) := by
    have := Real.sqrt_le_sqrt hφ_l2.le
    rwa [Real.sqrt_sq (by positivity)] at this
  have hsq2 : Real.sqrt (gagliardo s (φ - u)) ≤
      |energy s Q u + ∫ x, (Q x - Q x ^ p) * u x| / (4 * M) := by
    have := Real.sqrt_le_sqrt hφ_g.le
    rwa [Real.sqrt_sq (by positivity)] at this
  have hle : M * (Real.sqrt (∫ x, (φ x - u x) ^ 2) + Real.sqrt (gagliardo s (φ - u))) ≤
      |energy s Q u + ∫ x, (Q x - Q x ^ p) * u x| / 2 := by
    calc M * (Real.sqrt (∫ x, (φ x - u x) ^ 2) + Real.sqrt (gagliardo s (φ - u)))
        ≤ M * (2 * (|energy s Q u + ∫ x, (Q x - Q x ^ p) * u x| / (4 * M))) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_pos.le
      _ = |energy s Q u + ∫ x, (Q x - Q x ^ p) * u x| / 2 := by
          field_simp [hM_pos.ne']; ring
  linarith

/-- For a positive ground state `Q`, `linearized s p Q Q Q < 0`. -/
lemma linearized_Q_Q_lt_zero {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q) :
    linearized s p Q Q Q < 0 := by
  rcases hQ with ⟨hQ_en, hQ_sm, hQ_pos, _, hQ_pde, _, _⟩
  have hQnn : ∀ x, 0 ≤ Q x := fun x => (hQ_pos x).le
  have hpdeQ := pde_of_hasEnergy hn hs0 hs1 h2sn hp1 hp2 hQ_en hQnn hQ_pde hQ_en
  obtain ⟨C, _, hC⟩ := fractional_sobolev hn hs0 h2sn (by linarith : (2 : ℝ) ≤ p + 1)
    (p_add_one_lt_critical h2sn hp2)
  have hQ_lp : Integrable (fun x => Q x ^ (p + 1)) volume :=
    (hC Q hQ_en).1.congr (ae_of_all _ fun x => by dsimp only; rw [abs_of_pos (hQ_pos x)])
  have hlin_int := linearized_integrand_integrable hn hs0 h2sn hp1 hp2 hQ_en hQnn hQ_en hQ_en
  have hpde_int : Integrable (fun x => (Q x - Q x ^ p) * Q x) volume := by
    have heq : (fun x => (Q x - Q x ^ p) * Q x) = fun x => (Q x) ^ 2 - Q x ^ (p + 1) := by
      ext x
      have h1 : Q x ^ p * Q x = Q x ^ (p + 1) := (Real.rpow_add_one (hQ_pos x).ne' p).symm
      linarith [show (Q x - Q x ^ p) * Q x = Q x ^ 2 - Q x ^ p * Q x by ring]
    rw [heq]; exact hQ_en.1.integrable_sq.sub hQ_lp
  have hdiff : linearized s p Q Q Q = (1 - p) * ∫ x, Q x ^ (p + 1) := by
    have h1 : linearized s p Q Q Q - (energy s Q Q + ∫ x, (Q x - Q x ^ p) * Q x) =
        (1 - p) * ∫ x, Q x ^ (p + 1) := by
      unfold linearized
      rw [show energy s Q Q + (∫ x, (1 - p * Q x ^ (p - 1)) * Q x * Q x) -
          (energy s Q Q + ∫ x, (Q x - Q x ^ p) * Q x) =
          (∫ x, (1 - p * Q x ^ (p - 1)) * Q x * Q x) - ∫ x, (Q x - Q x ^ p) * Q x by ring,
        ← integral_sub hlin_int hpde_int, ← integral_const_mul]
      congr 1; ext x
      have h2 : Q x ^ (p - 1) * Q x * Q x = Q x ^ (p + 1) := by
        rw [mul_assoc, ← sq, ← Real.rpow_natCast (Q x) 2, ← Real.rpow_add (hQ_pos x)]
        congr 1; push_cast; ring
      have h3 : Q x ^ p * Q x = Q x ^ (p + 1) := (Real.rpow_add_one (hQ_pos x).ne' p).symm
      calc (1 - p * Q x ^ (p - 1)) * Q x * Q x - (Q x - Q x ^ p) * Q x
          = Q x ^ p * Q x - p * (Q x ^ (p - 1) * Q x * Q x) := by ring
        _ = (1 - p) * Q x ^ (p + 1) := by rw [h2, h3]; ring
    linarith [hpdeQ]
  rw [hdiff]
  have hint_pos : 0 < ∫ x, Q x ^ (p + 1) := by
    have hcont : Continuous (fun x => Q x ^ (p + 1)) :=
      hQ_sm.continuous.rpow_const fun x => Or.inl (hQ_pos x).ne'
    have hval_pos : 0 < Q 0 ^ (p + 1) := Real.rpow_pos_of_pos (hQ_pos 0) _
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : Space n)))
        (Q 0 ^ (p + 1) / 2) (by linarith)
    have hle : ∫ x in Metric.ball (0 : Space n) δ, Q x ^ (p + 1) ≤ ∫ x, Q x ^ (p + 1) :=
      setIntegral_le_integral hQ_lp (ae_of_all _ fun x => Real.rpow_nonneg (hQnn x) _)
    have hball_pos : 0 < ∫ x in Metric.ball (0 : Space n) δ, Q x ^ (p + 1) := by
      have h1 : (volume (Metric.ball (0 : Space n) δ)).toReal * (Q 0 ^ (p + 1) / 2) ≤
          ∫ x in Metric.ball (0 : Space n) δ, Q x ^ (p + 1) := by
        calc (volume (Metric.ball (0 : Space n) δ)).toReal * (Q 0 ^ (p + 1) / 2)
            = ∫ _ in Metric.ball (0 : Space n) δ, (Q 0 ^ (p + 1) / 2) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
          _ ≤ ∫ x in Metric.ball (0 : Space n) δ, Q x ^ (p + 1) := by
              apply integral_mono_ae
                (integrableOn_const (C := Q 0 ^ (p + 1) / 2) (hs := measure_ball_lt_top.ne))
                hQ_lp.integrableOn
              filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
              have hd := hδ hx
              rw [Real.dist_eq, abs_lt] at hd
              linarith
      have hvol_pos : 0 < (volume (Metric.ball (0 : Space n) δ)).toReal := by
        rw [volume_ball_toReal hn 0 hδ_pos.le]; exact mul_pos (pow_pos hδ_pos n) volume_unitBall_toReal_pos
      have : 0 < (volume (Metric.ball (0 : Space n) δ)).toReal * (Q 0 ^ (p + 1) / 2) := by positivity
      linarith
    linarith
  nlinarith

/-! ### Section 4: Regularity bootstrap (`HasEnergy s Q → HasEnergy s (∂_i Q)`) and properties of `∂_i Q` -/

/-- Elementary scalar inequality: for `0 ≤ a, b` and `1 < p`,
`(b ^ p - a ^ p) * (b - a) ≤ p * (max a b) ^ (p - 1) * (b - a) ^ 2`. -/
lemma rpow_sub_mul_sub_le {p a b : ℝ} (hp1 : 1 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (b ^ p - a ^ p) * (b - a) ≤ p * (max a b) ^ (p - 1) * (b - a) ^ 2 := by
  have haux : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y →
      (y ^ p - x ^ p) * (y - x) ≤ p * y ^ (p - 1) * (y - x) ^ 2 := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Icc x y) :=
        fun t ht => (Real.continuousAt_rpow_const t p (Or.inr (by linarith : (0 : ℝ) ≤ p))).continuousWithinAt
      have hderiv : ∀ t ∈ Ioo x y, HasDerivAt (fun u : ℝ => u ^ p) (p * t ^ (p - 1)) t := by
        intro t ht
        have htpos : 0 < t := lt_of_le_of_lt hx ht.1
        simpa [one_mul] using Real.hasDerivAt_rpow_const (p := p) (Or.inl htpos.ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => t ^ p)
        (fun t => p * t ^ (p - 1)) hlt hcont hderiv
      have hc_le : c ^ (p - 1) ≤ y ^ (p - 1) :=
        Real.rpow_le_rpow (lt_of_le_of_lt hx hc.1).le hc.2.le (by linarith)
      have hdiff : y ^ p - x ^ p = p * c ^ (p - 1) * (y - x) := by
        have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne] at hslope
        linarith
      rw [hdiff]
      have hsq : 0 ≤ (y - x) ^ 2 := sq_nonneg _
      have hp0 : 0 ≤ p := by linarith
      calc p * c ^ (p - 1) * (y - x) * (y - x)
          = p * c ^ (p - 1) * (y - x) ^ 2 := by ring
        _ ≤ p * y ^ (p - 1) * (y - x) ^ 2 := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hp0) hsq
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]; exact haux ha hab
  · rw [max_eq_left hba]
    have h1 := haux hb hba
    have heq1 : (b ^ p - a ^ p) * (b - a) = (a ^ p - b ^ p) * (a - b) := by ring
    have heq2 : (b - a) ^ 2 = (a - b) ^ 2 := by ring
    rw [heq1, heq2]; exact h1

/-- Uniform Gagliardo bound for finite differences `Δ_h Q` of a ground state `Q`. -/
lemma diffQuot_energy_bound {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q) :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ h : Space n,
      gagliardo s (fun x => Q (x + h) - Q x) ≤ C_M * ∫ x, (Q (x + h) - Q x) ^ 2 := by
  rcases hQ with ⟨hQ_en, hQ_sm, hQ_pos, _, hQ_pde, _, _⟩
  have hQnn : ∀ x, 0 ≤ Q x := fun x => (hQ_pos x).le
  have hQ_cont : Continuous Q := hQ_sm.continuous
  obtain ⟨C_sob, hCsob_pos, hCsob⟩ := fractional_sobolev hn hs0 h2sn
    (by linarith : (2 : ℝ) ≤ p + 1) (p_add_one_lt_critical h2sn hp2)
  have hQ_lp : Integrable (fun x => |Q x| ^ (p + 1)) volume := (hCsob Q hQ_en).1
  -- Tail function fTail m x = Q x if Q x > m else 0
  let fTail (m : ℕ) (x : Space n) : ℝ := if (m : ℝ) < Q x then Q x else 0
  have hfTail_meas : ∀ m : ℕ, AEStronglyMeasurable (fTail m) volume := fun m =>
    (hQ_cont.measurable.ite (isOpen_Ioi.measurableSet.preimage hQ_cont.measurable)
      measurable_const).aestronglyMeasurable
  have hfTail_nn : ∀ m x, 0 ≤ fTail m x := by
    intro m x; dsimp only [fTail]; split_ifs; exacts [hQnn x, le_rfl]
  have hfTail_le : ∀ m x, |fTail m x| ≤ |Q x| := by
    intro m x; dsimp only [fTail]; split_ifs
    · exact le_rfl
    · simp [abs_nonneg]
  have hfTail_lp : ∀ m : ℕ, Integrable (fun x => |fTail m x| ^ (p + 1)) volume := by
    intro m
    refine hQ_lp.mono' (((hfTail_meas m).norm.aemeasurable.pow_const (p + 1)).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hfTail_le m x) (by linarith)
  -- ∫ |fTail m|^(p+1) → 0 as m → ∞ by DCT
  have htend : Tendsto (fun m : ℕ => ∫ x, |fTail m x| ^ (p + 1)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Space n, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x => |Q x| ^ (p + 1))
      (fun m => ((hfTail_meas m).norm.aemeasurable.pow_const (p + 1)).aestronglyMeasurable)
      hQ_lp (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hfTail_le m x) (by linarith)
    · obtain ⟨N, hN⟩ := exists_nat_gt (Q x)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm => ?_
      have hnot : ¬ ((m : ℝ) < Q x) := not_lt.mpr (hN.le.trans (Nat.cast_le.mpr hm))
      simp [fTail, hnot, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
  -- Pick m so that 4 * p * C_sob^2 * (∫ |fTail m|^(p+1))^((p-1)/(p+1)) ≤ normalization n s / 4
  have hnorm_pos : 0 < normalization n s := normalization_pos hs0 hs1
  have hexp_pos : 0 < (p - 1) / (p + 1) := div_pos (by linarith) (by linarith)
  have htend_pow : Tendsto (fun m : ℕ => (∫ x, |fTail m x| ^ (p + 1)) ^ ((p - 1) / (p + 1)))
      atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => t ^ ((p - 1) / (p + 1))) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr hexp_pos.le)
    simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using hcont.tendsto.comp htend
  have hε_pos : 0 < normalization n s / (16 * p * C_sob ^ 2) := by positivity
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend_pow) _ hε_pos
  have hm_bd : (∫ x, |fTail m x| ^ (p + 1)) ^ ((p - 1) / (p + 1)) ≤
      normalization n s / (16 * p * C_sob ^ 2) := by
    have h1 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _)] at h1
    exact h1.le
  let M : ℝ := (m : ℝ)
  have hM_nn : 0 ≤ M := Nat.cast_nonneg m
  refine ⟨(p * M ^ (p - 1) + normalization n s / 4) / (normalization n s / 4), by positivity, ?_⟩
  intro h
  let Qh : Space n → ℝ := fun x => Q (x + h)
  let u : Space n → ℝ := fun x => Qh x - Q x
  have hQh_en : HasEnergy s Qh := hasEnergy_comp_add_right h hQ_en
  have hu_en : HasEnergy s u := hasEnergy_sub hQh_en hQ_en
  have hQh_nn : ∀ x, 0 ≤ Qh x := fun x => hQnn (x + h)
  -- Qh also satisfies the weak PDE
  have hQh_pde : ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      energy s Qh φ + (∫ x, (Qh x - Qh x ^ p) * φ x) = 0 := by
    intro φ hφ_sm hφ_supp
    let ψ : Space n → ℝ := fun x => φ (x - h)
    have hψ_sm : ContDiff ℝ ∞ ψ := hφ_sm.comp (contDiff_id.sub contDiff_const)
    have hψ_supp : HasCompactSupport ψ :=
      hφ_supp.comp_homeomorph (Homeomorph.subRight h)
    have hE : energy s Qh φ = energy s Q ψ := by
      have hφ_eq : φ = fun x => ψ (x + h) := by ext x; simp [ψ]
      rw [hφ_eq]; exact energy_comp_add_right s h Q ψ
    have hI : (∫ x, (Qh x - Qh x ^ p) * φ x) = ∫ x, (Q x - Q x ^ p) * ψ x := by
      have heq : (fun x => (Qh x - Qh x ^ p) * φ x) =
          fun x => (Q (x + h) - Q (x + h) ^ p) * ψ (x + h) := by
        ext x; simp [Qh, ψ]
      rw [heq]; exact integral_add_right_eq_self (fun x => (Q x - Q x ^ p) * ψ x) h
    rw [hE, hI]; exact hQ_pde ψ hψ_sm hψ_supp
  -- Test both PDEs against u
  have hpde1 := pde_of_hasEnergy hn hs0 hs1 h2sn hp1 hp2 hQ_en hQnn hQ_pde hu_en
  have hpde2 := pde_of_hasEnergy hn hs0 hs1 h2sn hp1 hp2 hQh_en hQh_nn hQh_pde hu_en
  -- Integrability of (Q - Q^p) * u and (Qh - Qh^p) * u and (Qh^p - Q^p) * u
  have hu_lp := hCsob u hu_en
  have hQh_lp : Integrable (fun x => |Qh x| ^ (p + 1)) volume :=
    hQ_lp.comp_add_right h
  have hQp_u : Integrable (fun x => Q x ^ p * u x) volume := by
    have hbd := (integrable_rpow_mul_mul_bound hp1 hQ_en.1.aestronglyMeasurable
      hQ_en.1.aestronglyMeasurable hu_en.1.aestronglyMeasurable hQ_lp hQ_lp hu_lp.1).1
    refine hbd.mono' ((hQ_en.1.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable.mul
      hu_en.1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hQnn x) _)]
    have hpow : Q x ^ p = |Q x| ^ (p - 1) * |Q x| := by
      rw [abs_of_nonneg (hQnn x), ← Real.rpow_add_one (hQ_pos x).ne']
      congr 1; ring
    rw [hpow]
  have hQhp_u : Integrable (fun x => Qh x ^ p * u x) volume := by
    have hbd := (integrable_rpow_mul_mul_bound hp1 hQh_en.1.aestronglyMeasurable
      hQh_en.1.aestronglyMeasurable hu_en.1.aestronglyMeasurable hQh_lp hQh_lp hu_lp.1).1
    refine hbd.mono' ((hQh_en.1.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable.mul
      hu_en.1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hQh_nn x) _)]
    have hpow : Qh x ^ p = |Qh x| ^ (p - 1) * |Qh x| := by
      rw [abs_of_nonneg (hQh_nn x), ← Real.rpow_add_one (hQ_pos (x + h)).ne']
      congr 1; ring
    rw [hpow]
  have hQ_u := integrable_mul_of_memLp2 hQ_en.1 hu_en.1
  have hQh_u := integrable_mul_of_memLp2 hQh_en.1 hu_en.1
  have hdiff_id : energy s u u + ∫ x, (u x) ^ 2 = ∫ x, (Qh x ^ p - Q x ^ p) * u x := by
    have hEsub : energy s u u = energy s Qh u - energy s Q u :=
      energy_sub_left hQh_en hQ_en hu_en
    have h1 : ∫ x, (Qh x - Qh x ^ p) * u x = (∫ x, Qh x * u x) - ∫ x, Qh x ^ p * u x := by
      have heq : (fun x => (Qh x - Qh x ^ p) * u x) = fun x => Qh x * u x - Qh x ^ p * u x := by
        ext x; ring
      rw [heq, integral_sub hQh_u hQhp_u]
    have h2 : ∫ x, (Q x - Q x ^ p) * u x = (∫ x, Q x * u x) - ∫ x, Q x ^ p * u x := by
      have heq : (fun x => (Q x - Q x ^ p) * u x) = fun x => Q x * u x - Q x ^ p * u x := by
        ext x; ring
      rw [heq, integral_sub hQ_u hQp_u]
    have h3 : ∫ x, (u x) ^ 2 = (∫ x, Qh x * u x) - ∫ x, Q x * u x := by
      have heq : (fun x => (u x) ^ 2) = fun x => Qh x * u x - Q x * u x := by
        ext x; simp only [u]; ring
      rw [heq, integral_sub hQh_u hQ_u]
    have h4 : ∫ x, (Qh x ^ p - Q x ^ p) * u x = (∫ x, Qh x ^ p * u x) - ∫ x, Q x ^ p * u x := by
      have heq : (fun x => (Qh x ^ p - Q x ^ p) * u x) = fun x => Qh x ^ p * u x - Q x ^ p * u x := by
        ext x; ring
      rw [heq, integral_sub hQhp_u hQp_u]
    linarith
  -- Bound ∫ (Qh^p - Q^p) * u by splitting at M
  let fTailh : Space n → ℝ := fun x => fTail m (x + h)
  have hfTailh_meas : AEStronglyMeasurable fTailh volume :=
    (hfTail_meas m).comp_measurePreserving (measurePreserving_add_right volume h)
  have hfTailh_lp : Integrable (fun x => |fTailh x| ^ (p + 1)) volume :=
    (hfTail_lp m).comp_add_right h
  have hT1 := integrable_rpow_mul_mul_bound hp1 (hfTail_meas m)
    hu_en.1.aestronglyMeasurable hu_en.1.aestronglyMeasurable (hfTail_lp m) hu_lp.1 hu_lp.1
  have hT2 := integrable_rpow_mul_mul_bound hp1 hfTailh_meas
    hu_en.1.aestronglyMeasurable hu_en.1.aestronglyMeasurable hfTailh_lp hu_lp.1 hu_lp.1
  have hpw : ∀ x : Space n, (Qh x ^ p - Q x ^ p) * u x ≤
      p * M ^ (p - 1) * (u x) ^ 2 +
      p * (|fTail m x| ^ (p - 1) * |u x| * |u x|) +
      p * (|fTailh x| ^ (p - 1) * |u x| * |u x|) := by
    intro x
    have h1 := rpow_sub_mul_sub_le hp1 (hQnn x) (hQh_nn x)
    have hmax : (max (Q x) (Qh x)) ^ (p - 1) ≤
        M ^ (p - 1) + |fTail m x| ^ (p - 1) + |fTailh x| ^ (p - 1) := by
      have hnn1 : 0 ≤ M ^ (p - 1) := Real.rpow_nonneg hM_nn _
      have hnn2 : 0 ≤ |fTail m x| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg _) _
      have hnn3 : 0 ≤ |fTailh x| ^ (p - 1) := Real.rpow_nonneg (abs_nonneg _) _
      by_cases hle : max (Q x) (Qh x) ≤ M
      · have := Real.rpow_le_rpow (le_max_of_le_left (hQnn x)) hle (by linarith : 0 ≤ p - 1)
        linarith
      · push Not at hle
        rcases le_total (Q x) (Qh x) with hq | hq
        · rw [max_eq_right hq] at hle ⊢
          have hft : fTailh x = Qh x := by simp only [fTailh, fTail, Qh]; rw [if_pos hle]
          rw [hft, abs_of_nonneg (hQh_nn x)]; linarith
        · rw [max_eq_left hq] at hle ⊢
          have hft : fTail m x = Q x := by simp only [fTail]; rw [if_pos hle]
          rw [hft, abs_of_nonneg (hQnn x)]; linarith
    have hu_sq : |u x| * |u x| = (u x) ^ 2 := by rw [← sq, sq_abs]
    have hp0 : 0 ≤ p := by linarith
    have hsq0 : 0 ≤ (u x) ^ 2 := sq_nonneg _
    have h2 : p * (max (Q x) (Qh x)) ^ (p - 1) * (u x) ^ 2 ≤
        p * (M ^ (p - 1) + |fTail m x| ^ (p - 1) + |fTailh x| ^ (p - 1)) * (u x) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hp0) hsq0
    calc (Qh x ^ p - Q x ^ p) * u x
        ≤ p * (max (Q x) (Qh x)) ^ (p - 1) * (u x) ^ 2 := h1
      _ ≤ p * (M ^ (p - 1) + |fTail m x| ^ (p - 1) + |fTailh x| ^ (p - 1)) * (u x) ^ 2 := h2
      _ = p * M ^ (p - 1) * (u x) ^ 2 +
          p * (|fTail m x| ^ (p - 1) * |u x| * |u x|) +
          p * (|fTailh x| ^ (p - 1) * |u x| * |u x|) := by
          rw [mul_assoc (|fTail m x| ^ (p - 1)), mul_assoc (|fTailh x| ^ (p - 1)), hu_sq]; ring
  have hlhs_int : Integrable (fun x => (Qh x ^ p - Q x ^ p) * u x) volume := by
    have heq : (fun x => (Qh x ^ p - Q x ^ p) * u x) = fun x => Qh x ^ p * u x - Q x ^ p * u x := by
      ext x; ring
    rw [heq]; exact hQhp_u.sub hQp_u
  have hiA : Integrable (fun x => p * M ^ (p - 1) * (u x) ^ 2) volume :=
    hu_en.1.integrable_sq.const_mul (p * M ^ (p - 1))
  have hiB : Integrable (fun x => p * (|fTail m x| ^ (p - 1) * |u x| * |u x|)) volume :=
    hT1.1.const_mul p
  have hiC : Integrable (fun x => p * (|fTailh x| ^ (p - 1) * |u x| * |u x|)) volume :=
    hT2.1.const_mul p
  have hiAB : Integrable (fun x => p * M ^ (p - 1) * (u x) ^ 2 +
      p * (|fTail m x| ^ (p - 1) * |u x| * |u x|)) volume := hiA.add hiB
  have hrhs_int : Integrable (fun x =>
      p * M ^ (p - 1) * (u x) ^ 2 +
      p * (|fTail m x| ^ (p - 1) * |u x| * |u x|) +
      p * (|fTailh x| ^ (p - 1) * |u x| * |u x|)) volume := hiAB.add hiC
  have hint_le := integral_mono hlhs_int hrhs_int hpw
  have hrhs_eq : (∫ x, (p * M ^ (p - 1) * (u x) ^ 2 +
      p * (|fTail m x| ^ (p - 1) * |u x| * |u x|) +
      p * (|fTailh x| ^ (p - 1) * |u x| * |u x|))) =
      p * M ^ (p - 1) * (∫ x, (u x) ^ 2) +
      p * (∫ x, |fTail m x| ^ (p - 1) * |u x| * |u x|) +
      p * (∫ x, |fTailh x| ^ (p - 1) * |u x| * |u x|) := by
    rw [integral_add hiAB hiC, integral_add hiA hiB,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [hrhs_eq] at hint_le
  -- Bound the two tail integrals via Sobolev
  have hshift_eq : ∫ x, |fTailh x| ^ (p + 1) = ∫ x, |fTail m x| ^ (p + 1) :=
    integral_add_right_eq_self (fun x => |fTail m x| ^ (p + 1)) h
  have hu_pow2 : (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) * (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) ≤
      2 * C_sob ^ 2 * ((∫ x, (u x) ^ 2) + gagliardo s u) := by
    have h1 := hu_lp.2
    have hnn_l : 0 ≤ (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) :=
      Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _
    have hsq_le : ((∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1))) ^ 2 ≤
        (C_sob * (Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u))) ^ 2 :=
      pow_le_pow_left₀ hnn_l h1 2
    have hab : (Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u)) ^ 2 ≤
        2 * ((∫ x, (u x) ^ 2) + gagliardo s u) := by
      have h0 : 0 ≤ (Real.sqrt (∫ x, (u x) ^ 2) - Real.sqrt (gagliardo s u)) ^ 2 := sq_nonneg _
      have hs1' : Real.sqrt (∫ x, (u x) ^ 2) ^ 2 = ∫ x, (u x) ^ 2 :=
        Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)
      have hs2' : Real.sqrt (gagliardo s u) ^ 2 = gagliardo s u :=
        Real.sq_sqrt (gagliardo_nonneg s u)
      nlinarith
    calc (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) * (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1))
        = ((∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1))) ^ 2 := (sq _).symm
      _ ≤ (C_sob * (Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u))) ^ 2 := hsq_le
      _ = C_sob ^ 2 * (Real.sqrt (∫ x, (u x) ^ 2) + Real.sqrt (gagliardo s u)) ^ 2 := by ring
      _ ≤ C_sob ^ 2 * (2 * ((∫ x, (u x) ^ 2) + gagliardo s u)) :=
          mul_le_mul_of_nonneg_left hab (sq_nonneg _)
      _ = 2 * C_sob ^ 2 * ((∫ x, (u x) ^ 2) + gagliardo s u) := by ring
  have hT_comb : p * (∫ x, |fTail m x| ^ (p - 1) * |u x| * |u x|) +
      p * (∫ x, |fTailh x| ^ (p - 1) * |u x| * |u x|) ≤
      normalization n s / 4 * ((∫ x, (u x) ^ 2) + gagliardo s u) := by
    have h1 := hT1.2
    have h2 := hT2.2
    rw [hshift_eq] at h2
    have hnn_f : 0 ≤ (∫ x, |fTail m x| ^ (p + 1)) ^ ((p - 1) / (p + 1)) :=
      Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _) _
    have hsum_nn : 0 ≤ (∫ x, (u x) ^ 2) + gagliardo s u :=
      add_nonneg (integral_nonneg fun x => sq_nonneg _) (gagliardo_nonneg s u)
    have hcoef : 4 * p * C_sob ^ 2 * (∫ x, |fTail m x| ^ (p + 1)) ^ ((p - 1) / (p + 1)) ≤
        normalization n s / 4 := by
      have hpos16 : 0 < 16 * p * C_sob ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hm_bd (show 0 ≤ 4 * p * C_sob ^ 2 by positivity)
      calc 4 * p * C_sob ^ 2 * (∫ x, |fTail m x| ^ (p + 1)) ^ ((p - 1) / (p + 1))
          ≤ 4 * p * C_sob ^ 2 * (normalization n s / (16 * p * C_sob ^ 2)) := this
        _ = normalization n s / 4 := by field_simp [hCsob_pos.ne', (show p ≠ 0 by linarith)]; ring
    have hbound12 : p * (∫ x, |fTail m x| ^ (p - 1) * |u x| * |u x|) +
        p * (∫ x, |fTailh x| ^ (p - 1) * |u x| * |u x|) ≤
        2 * p * ((∫ x, |fTail m x| ^ (p + 1)) ^ ((p - 1) / (p + 1)) *
          ((∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) * (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)))) := by
      have hp0 : 0 ≤ p := by linarith
      nlinarith
    calc p * (∫ x, |fTail m x| ^ (p - 1) * |u x| * |u x|) +
          p * (∫ x, |fTailh x| ^ (p - 1) * |u x| * |u x|)
        ≤ 2 * p * ((∫ x, |fTail m x| ^ (p + 1)) ^ ((p - 1) / (p + 1)) *
            ((∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)) * (∫ x, |u x| ^ (p + 1)) ^ (1 / (p + 1)))) :=
          hbound12
      _ ≤ 2 * p * ((∫ x, |fTail m x| ^ (p + 1)) ^ ((p - 1) / (p + 1)) *
            (2 * C_sob ^ 2 * ((∫ x, (u x) ^ 2) + gagliardo s u))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_pow2 hnn_f) (by linarith)
      _ = (4 * p * C_sob ^ 2 * (∫ x, |fTail m x| ^ (p + 1)) ^ ((p - 1) / (p + 1))) *
            ((∫ x, (u x) ^ 2) + gagliardo s u) := by ring
      _ ≤ normalization n s / 4 * ((∫ x, (u x) ^ 2) + gagliardo s u) :=
          mul_le_mul_of_nonneg_right hcoef hsum_nn
  rw [energy_self_eq] at hdiff_id
  have hfinal : normalization n s / 4 * gagliardo s u ≤
      (p * M ^ (p - 1) + normalization n s / 4) * ∫ x, (u x) ^ 2 := by
    have hnn_u2 : 0 ≤ ∫ x, (u x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    linarith
  have hc4 : 0 < normalization n s / 4 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hc4]
  linarith

/-- Complexification of a real `L²` function on `Space n`. -/
lemma memLp_ofReal_two {n : ℕ} {u : Space n → ℝ} (hu : MemLp u 2 volume) :
    MemLp (fun x => (u x : ℂ)) 2 volume :=
  Complex.ofRealCLM.comp_memLp' hu

/-- Explicit `L²` Fourier transform on `Space n` (avoids `FourierTransform` instance ambiguity). -/
noncomputable def fourierLp {n : ℕ} (u : Lp (α := Space n) ℂ 2 volume) :
    Lp (α := Space n) ℂ 2 volume :=
  Lp.fourierTransformₗᵢ (Space n) ℂ u

/-- Top-level multiplication by `e_h(ξ) = Real.fourierChar ⟪h, ξ⟫` on `Lp ℂ 2 volume`. -/
lemma memLp_mulFourierChar {n : ℕ} (h : Space n) (v : Lp (α := Space n) ℂ 2 volume) :
    MemLp (fun ξ => (Real.fourierChar ⟪h, ξ⟫ : ℂ) * (v : Space n → ℂ) ξ) 2 volume := by
  have hcont : Continuous (fun ξ : Space n => (Real.fourierChar ⟪h, ξ⟫ : ℂ)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.inner continuous_id))
  refine (Lp.memLp v).mono (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, Circle.norm_coe, one_mul]

noncomputable def mulFourierCharLp {n : ℕ} (h : Space n) (v : Lp (α := Space n) ℂ 2 volume) :
    Lp (α := Space n) ℂ 2 volume :=
  (memLp_mulFourierChar h v).toLp (fun ξ => (Real.fourierChar ⟪h, ξ⟫ : ℂ) * (v : Space n → ℂ) ξ)

lemma mulFourierCharLp_coeFn {n : ℕ} (h : Space n) (v : Lp (α := Space n) ℂ 2 volume) :
    (mulFourierCharLp h v : Space n → ℂ) =ᵐ[volume]
    fun ξ => (Real.fourierChar ⟪h, ξ⟫ : ℂ) * (v : Space n → ℂ) ξ :=
  (memLp_mulFourierChar h v).coeFn_toLp

lemma mulFourierCharLp_norm {n : ℕ} (h : Space n) (v : Lp (α := Space n) ℂ 2 volume) :
    ‖mulFourierCharLp h v‖ = ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [mulFourierCharLp_coeFn h v] with ξ hξ
  rw [hξ, norm_mul, Circle.norm_coe, one_mul]

lemma mulFourierCharLp_sub {n : ℕ} (h : Space n) (v w : Lp (α := Space n) ℂ 2 volume) :
    mulFourierCharLp h v - mulFourierCharLp h w = mulFourierCharLp h (v - w) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (mulFourierCharLp h v) (mulFourierCharLp h w),
    mulFourierCharLp_coeFn h v, mulFourierCharLp_coeFn h w,
    mulFourierCharLp_coeFn h (v - w), Lp.coeFn_sub v w] with ξ h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, h5, Pi.sub_apply]; ring

/-- For any `u : Lp ℂ 2 volume` and `h : Space n`, the `L²` Fourier transform of `x ↦ u (x + h)`
is a.e. `ξ ↦ (Real.fourierChar ⟪h, ξ⟫ : ℂ) * (fourierLp u) ξ`. -/
lemma fourier_translate_ae {n : ℕ} (u : Lp (α := Space n) ℂ 2 volume) (h : Space n) :
    (fourierLp (Lp.compMeasurePreservingₗᵢ ℂ (· + h) (measurePreserving_add_right volume h) u) :
      Space n → ℂ) =ᵐ[volume]
    fun ξ => (Real.fourierChar ⟪h, ξ⟫ : ℂ) * (fourierLp u : Space n → ℂ) ξ := by
  let T : Lp (α := Space n) ℂ 2 volume →ₗᵢ[ℂ] Lp (α := Space n) ℂ 2 volume :=
    Lp.compMeasurePreservingₗᵢ ℂ (· + h) (measurePreserving_add_right volume h)
  have heq_Lp : fourierLp (T u) = mulFourierCharLp h (fourierLp u) := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hdense := SchwartzMap.denseRange_toLpCLM (E := Space n) (F := ℂ) (p := 2)
      (μ := (volume : Measure (Space n))) ENNReal.ofNat_ne_top
    obtain ⟨f, hf⟩ := hdense.exists_dist_lt u (by linarith : 0 < ε / 2)
    rw [SchwartzMap.toLpCLM_apply, dist_eq_norm] at hf
    have hg_temp : Function.HasTemperateGrowth (fun x : Space n => x + h) :=
      Function.HasTemperateGrowth.id.add (Function.HasTemperateGrowth.const h)
    have hg_anti : AntilipschitzWith 1 (fun x : Space n => x + h) :=
      (isometry_add_right h).antilipschitz
    let fh : SchwartzMap (Space n) ℂ :=
      SchwartzMap.compCLMOfAntilipschitz ℂ hg_temp hg_anti f
    have hTf : T (f.toLp 2 volume) = fh.toLp 2 volume := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (f.toLp 2 volume)
          (measurePreserving_add_right volume h),
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (f.coeFn_toLp 2 volume),
        fh.coeFn_toLp 2 volume] with x hx1 hx2 hx3
      change ((Lp.compMeasurePreserving (· + h) (measurePreserving_add_right volume h)
        (f.toLp 2 volume)) : Space n → ℂ) x = (fh.toLp 2 volume : Space n → ℂ) x
      rw [hx1, Function.comp_apply, hx2, hx3]
      simp [fh]
    have hFfh : fourierLp (T (f.toLp 2 volume)) =
        mulFourierCharLp h (fourierLp (f.toLp 2 volume)) := by
      rw [hTf]
      have h1 : fourierLp (fh.toLp 2 volume) = (𝓕 fh).toLp 2 volume := SchwartzMap.toLp_fourier_eq fh
      have h2 : fourierLp (f.toLp 2 volume) = (𝓕 f).toLp 2 volume := SchwartzMap.toLp_fourier_eq f
      rw [h1, h2]
      apply Lp.ext
      filter_upwards [(𝓕 fh).coeFn_toLp 2 volume,
        mulFourierCharLp_coeFn h ((𝓕 f).toLp 2 volume),
        (𝓕 f).coeFn_toLp 2 volume] with ξ ha hb hc
      rw [ha, hb, hc]
      have hfv : (𝓕 fh) ξ = 𝓕 (fh : Space n → ℂ) ξ :=
        congr_fun (SchwartzMap.fourier_coe fh) ξ
      have hff : (𝓕 f) ξ = 𝓕 (f : Space n → ℂ) ξ :=
        congr_fun (SchwartzMap.fourier_coe f) ξ
      rw [hfv, hff]
      have hcomp : (fh : Space n → ℂ) = (f : Space n → ℂ) ∘ fun x => x + h := by
        ext x; simp [fh]
      rw [hcomp]
      have htr := congr_fun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
        (volume : Measure (Space n)) (innerₗ (Space n)) (f : Space n → ℂ) h) ξ
      change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Space n))
        ((f : Space n → ℂ) ∘ fun x => x + h) ξ =
        (Real.fourierChar ⟪h, ξ⟫ : ℂ) *
          VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Space n)) (f : Space n → ℂ) ξ
      simpa [Circle.smul_def] using htr
    have htri : ‖fourierLp (T u) - mulFourierCharLp h (fourierLp u)‖ ≤
        ‖fourierLp (T u) - fourierLp (T (f.toLp 2 volume))‖ +
        ‖mulFourierCharLp h (fourierLp (f.toLp 2 volume)) - mulFourierCharLp h (fourierLp u)‖ := by
      rw [← hFfh]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hterm1 : ‖fourierLp (T u) - fourierLp (T (f.toLp 2 volume))‖ = ‖f.toLp 2 volume - u‖ := by
      dsimp only [fourierLp]
      rw [← map_sub (Lp.fourierTransformₗᵢ (Space n) ℂ),
        (Lp.fourierTransformₗᵢ (Space n) ℂ).norm_map,
        ← map_sub T, T.norm_map, norm_sub_rev]
    have hterm2 : ‖mulFourierCharLp h (fourierLp (f.toLp 2 volume)) -
        mulFourierCharLp h (fourierLp u)‖ = ‖f.toLp 2 volume - u‖ := by
      rw [mulFourierCharLp_sub, mulFourierCharLp_norm]
      dsimp only [fourierLp]
      rw [← map_sub (Lp.fourierTransformₗᵢ (Space n) ℂ),
        (Lp.fourierTransformₗᵢ (Space n) ℂ).norm_map]
    rw [norm_sub_rev] at hf
    linarith
  rw [heq_Lp]
  exact (memLp_mulFourierChar h (fourierLp u)).coeFn_toLp

/-- Squared `L²` norm identity for `Lp ℂ 2 volume`. -/
lemma lp2_norm_sq_eq_integral {n : ℕ} (v : Lp (α := Space n) ℂ 2 volume) :
    ‖v‖ ^ 2 = ∫ x, ‖(v : Space n → ℂ) x‖ ^ 2 := by
  have h1 : ‖v‖ = (∫ x, ‖(v : Space n → ℂ) x‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, one_div]
    have hint : Integrable (fun x => ‖(v : Space n → ℂ) x‖ ^ (2 : ℝ)) volume := by
      simpa [Real.rpow_two] using (Lp.memLp v).norm.integrable_sq
    have hconv : (∫⁻ x, ‖(v : Space n → ℂ) x‖ₑ ^ (2 : ℝ)) =
        ∫⁻ x, ENNReal.ofReal (‖(v : Space n → ℂ) x‖ ^ (2 : ℝ)) := by
      congr 1; ext x
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hconv, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  rw [h1, ← Real.rpow_natCast _ 2, ← Real.rpow_mul
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  simp only [Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
  congr 1; ext x; exact Real.rpow_two _

/-- Plancherel formula for `L²` differences of a real `L²` function. -/
lemma l2_diff_eq_fourier {n : ℕ} {u : Space n → ℝ} (hu : MemLp u 2 volume) (h : Space n) :
    ∫ x, (u (x + h) - u x) ^ 2 =
    ∫ ξ, ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 *
      ‖(fourierLp ((memLp_ofReal_two hu).toLp (fun x => (u x : ℂ))) : Space n → ℂ) ξ‖ ^ 2 := by
  let uℂ : Lp (α := Space n) ℂ 2 volume := (memLp_ofReal_two hu).toLp (fun x => (u x : ℂ))
  let T : Lp (α := Space n) ℂ 2 volume →ₗᵢ[ℂ] Lp (α := Space n) ℂ 2 volume :=
    Lp.compMeasurePreservingₗᵢ ℂ (· + h) (measurePreserving_add_right volume h)
  have hPlanch : ‖T uℂ - uℂ‖ ^ 2 = ‖fourierLp (T uℂ - uℂ)‖ ^ 2 := by
    dsimp only [fourierLp]
    rw [(Lp.fourierTransformₗᵢ (Space n) ℂ).norm_map]
  rw [lp2_norm_sq_eq_integral, lp2_norm_sq_eq_integral] at hPlanch
  have hL : ∫ x, ‖((T uℂ - uℂ : Lp (α := Space n) ℂ 2 volume) : Space n → ℂ) x‖ ^ 2 =
      ∫ x, (u (x + h) - u x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (T uℂ) uℂ,
      Lp.coeFn_compMeasurePreserving uℂ (measurePreserving_add_right volume h),
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
        ((memLp_ofReal_two hu).coeFn_toLp),
      (memLp_ofReal_two hu).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply]
    have hT_eq : (T uℂ : Space n → ℂ) x = (uℂ : Space n → ℂ) (x + h) := h2
    rw [hT_eq, h3, h4, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hR : ∫ ξ, ‖(fourierLp (T uℂ - uℂ) : Space n → ℂ) ξ‖ ^ 2 =
      ∫ ξ, ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖(fourierLp uℂ : Space n → ℂ) ξ‖ ^ 2 := by
    have hFsub : fourierLp (T uℂ - uℂ) = fourierLp (T uℂ) - fourierLp uℂ :=
      map_sub (Lp.fourierTransformₗᵢ (Space n) ℂ) (T uℂ) uℂ
    rw [hFsub]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (fourierLp (T uℂ)) (fourierLp uℂ), fourier_translate_ae uℂ h]
      with ξ h1 h2
    rw [h1, Pi.sub_apply, h2,
      show (Real.fourierChar ⟪h, ξ⟫ : ℂ) * (fourierLp uℂ : Space n → ℂ) ξ -
          (fourierLp uℂ : Space n → ℂ) ξ =
        ((Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1) * (fourierLp uℂ : Space n → ℂ) ξ by ring,
      norm_mul, mul_pow]
  linarith

/-- Plancherel formula for the `L²` difference of two difference quotients. -/
lemma l2_diffQuot_sub_eq_fourier {n : ℕ} {u : Space n → ℝ} (hu : MemLp u 2 volume)
    (v : Space n) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    ∫ x, ((u (x + t₁ • v) - u x) / t₁ - (u (x + t₂ • v) - u x) / t₂) ^ 2 =
    ∫ ξ, ‖((Real.fourierChar (t₁ * ⟪v, ξ⟫) : ℂ) - 1) / (t₁ : ℂ) -
        ((Real.fourierChar (t₂ * ⟪v, ξ⟫) : ℂ) - 1) / (t₂ : ℂ)‖ ^ 2 *
      ‖(fourierLp ((memLp_ofReal_two hu).toLp (fun x => (u x : ℂ))) : Space n → ℂ) ξ‖ ^ 2 := by
  let uℂ : Lp (α := Space n) ℂ 2 volume := (memLp_ofReal_two hu).toLp (fun x => (u x : ℂ))
  let T₁ : Lp (α := Space n) ℂ 2 volume →ₗᵢ[ℂ] Lp (α := Space n) ℂ 2 volume :=
    Lp.compMeasurePreservingₗᵢ ℂ (· + t₁ • v) (measurePreserving_add_right volume (t₁ • v))
  let T₂ : Lp (α := Space n) ℂ 2 volume →ₗᵢ[ℂ] Lp (α := Space n) ℂ 2 volume :=
    Lp.compMeasurePreservingₗᵢ ℂ (· + t₂ • v) (measurePreserving_add_right volume (t₂ • v))
  let w : Lp (α := Space n) ℂ 2 volume :=
    ((t₁ : ℂ)⁻¹ • (T₁ uℂ - uℂ)) - ((t₂ : ℂ)⁻¹ • (T₂ uℂ - uℂ))
  have hPlanch : ‖w‖ ^ 2 = ‖fourierLp w‖ ^ 2 := by
    dsimp only [fourierLp]
    rw [(Lp.fourierTransformₗᵢ (Space n) ℂ).norm_map]
  rw [lp2_norm_sq_eq_integral, lp2_norm_sq_eq_integral] at hPlanch
  have hL : ∫ x, ‖(w : Space n → ℂ) x‖ ^ 2 =
      ∫ x, ((u (x + t₁ • v) - u x) / t₁ - (u (x + t₂ • v) - u x) / t₂) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((t₁ : ℂ)⁻¹ • (T₁ uℂ - uℂ)) ((t₂ : ℂ)⁻¹ • (T₂ uℂ - uℂ)),
      Lp.coeFn_smul (t₁ : ℂ)⁻¹ (T₁ uℂ - uℂ), Lp.coeFn_smul (t₂ : ℂ)⁻¹ (T₂ uℂ - uℂ),
      Lp.coeFn_sub (T₁ uℂ) uℂ, Lp.coeFn_sub (T₂ uℂ) uℂ,
      Lp.coeFn_compMeasurePreserving uℂ (measurePreserving_add_right volume (t₁ • v)),
      Lp.coeFn_compMeasurePreserving uℂ (measurePreserving_add_right volume (t₂ • v)),
      (measurePreserving_add_right volume (t₁ • v)).quasiMeasurePreserving.ae
        ((memLp_ofReal_two hu).coeFn_toLp),
      (measurePreserving_add_right volume (t₂ • v)).quasiMeasurePreserving.ae
        ((memLp_ofReal_two hu).coeFn_toLp),
      (memLp_ofReal_two hu).coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    dsimp only [w]
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, Pi.sub_apply, Pi.sub_apply]
    have hT1 : (T₁ uℂ : Space n → ℂ) x = (uℂ : Space n → ℂ) (x + t₁ • v) := h6
    have hT2 : (T₂ uℂ : Space n → ℂ) x = (uℂ : Space n → ℂ) (x + t₂ • v) := h7
    rw [hT1, hT2, h8, h9, h10, smul_eq_mul, smul_eq_mul, ← div_eq_inv_mul, ← div_eq_inv_mul]
    have hcast : ((u (x + t₁ • v) : ℂ) - (u x : ℂ)) / (t₁ : ℂ) -
        ((u (x + t₂ • v) : ℂ) - (u x : ℂ)) / (t₂ : ℂ) =
        (((u (x + t₁ • v) - u x) / t₁ - (u (x + t₂ • v) - u x) / t₂ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hR : ∫ ξ, ‖(fourierLp w : Space n → ℂ) ξ‖ ^ 2 =
      ∫ ξ, ‖((Real.fourierChar (t₁ * ⟪v, ξ⟫) : ℂ) - 1) / (t₁ : ℂ) -
          ((Real.fourierChar (t₂ * ⟪v, ξ⟫) : ℂ) - 1) / (t₂ : ℂ)‖ ^ 2 *
        ‖(fourierLp uℂ : Space n → ℂ) ξ‖ ^ 2 := by
    have hFw : fourierLp w =
        ((t₁ : ℂ)⁻¹ • (fourierLp (T₁ uℂ) - fourierLp uℂ)) -
        ((t₂ : ℂ)⁻¹ • (fourierLp (T₂ uℂ) - fourierLp uℂ)) := by
      dsimp only [w, fourierLp]
      simp only [map_sub (Lp.fourierTransformₗᵢ (Space n) ℂ),
        map_smul (Lp.fourierTransformₗᵢ (Space n) ℂ)]
    rw [hFw]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((t₁ : ℂ)⁻¹ • (fourierLp (T₁ uℂ) - fourierLp uℂ))
        ((t₂ : ℂ)⁻¹ • (fourierLp (T₂ uℂ) - fourierLp uℂ)),
      Lp.coeFn_smul (t₁ : ℂ)⁻¹ (fourierLp (T₁ uℂ) - fourierLp uℂ),
      Lp.coeFn_smul (t₂ : ℂ)⁻¹ (fourierLp (T₂ uℂ) - fourierLp uℂ),
      Lp.coeFn_sub (fourierLp (T₁ uℂ)) (fourierLp uℂ),
      Lp.coeFn_sub (fourierLp (T₂ uℂ)) (fourierLp uℂ),
      fourier_translate_ae uℂ (t₁ • v), fourier_translate_ae uℂ (t₂ • v)]
      with ξ h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, Pi.sub_apply, Pi.sub_apply,
      h6, h7, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
    have hfac : (t₁ : ℂ)⁻¹ * ((Real.fourierChar (t₁ * ⟪v, ξ⟫) : ℂ) * (fourierLp uℂ : Space n → ℂ) ξ -
          (fourierLp uℂ : Space n → ℂ) ξ) -
        (t₂ : ℂ)⁻¹ * ((Real.fourierChar (t₂ * ⟪v, ξ⟫) : ℂ) * (fourierLp uℂ : Space n → ℂ) ξ -
          (fourierLp uℂ : Space n → ℂ) ξ) =
        (((Real.fourierChar (t₁ * ⟪v, ξ⟫) : ℂ) - 1) / (t₁ : ℂ) -
          ((Real.fourierChar (t₂ * ⟪v, ξ⟫) : ℂ) - 1) / (t₂ : ℂ)) * (fourierLp uℂ : Space n → ℂ) ξ := by
      have ht1c : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₁
      have ht2c : (t₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₂
      field_simp [ht1c, ht2c]
    rw [hfac, norm_mul, mul_pow]
  linarith

/-- Exact trigonometric identity for `‖Real.fourierChar r - 1‖²`. -/
lemma norm_fourierChar_sub_one_sq (r : ℝ) :
    ‖(Real.fourierChar r : ℂ) - 1‖ ^ 2 = 4 * Real.sin (Real.pi * r) ^ 2 := by
  rw [Real.fourierChar_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h1 : Real.cos (2 * Real.pi * r) ^ 2 + Real.sin (2 * Real.pi * r) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have h2 : Real.cos (2 * Real.pi * r) = 1 - 2 * Real.sin (Real.pi * r) ^ 2 := by
    rw [show 2 * Real.pi * r = 2 * (Real.pi * r) by ring, Real.cos_two_mul']
    nlinarith [Real.cos_sq_add_sin_sq (Real.pi * r)]
  nlinarith

/-- Exact Fourier fractional weight identity: for `0 < α < 1`,
`∫ h, ‖Real.fourierChar ⟪h, ξ⟫ - 1‖² / ‖h‖^(n + 2α) = C_α * ‖ξ‖^(2α)` with `0 < C_α`. -/
lemma fourier_frac_weight {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C_α : ℝ, 0 < C_α ∧ ∀ ξ : Space n,
      Integrable (fun h : Space n =>
        ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + 2 * α)) volume ∧
      ∫ h : Space n, ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + 2 * α) =
        C_α * ‖ξ‖ ^ (2 * α) := by
  let e₀ : Space n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let f₀ : Space n → ℝ := fun w =>
    ‖(Real.fourierChar ⟪w, e₀⟫ : ℂ) - 1‖ ^ 2 / ‖w‖ ^ ((n : ℝ) + 2 * α)
  have hf₀_nn : ∀ w, 0 ≤ f₀ w := fun w => by dsimp only [f₀]; positivity
  have hf₀_meas : AEStronglyMeasurable f₀ volume := by
    have hnum : Continuous (fun w : Space n => ‖(Real.fourierChar ⟪w, e₀⟫ : ℂ) - 1‖ ^ 2) :=
      ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const))).sub continuous_const).norm.pow 2
    have hden : Measurable (fun w : Space n => (‖w‖ ^ ((n : ℝ) + 2 * α))⁻¹) :=
      (continuous_norm.measurable.pow_const _).inv
    have heq : f₀ = fun w => ‖(Real.fourierChar ⟪w, e₀⟫ : ℂ) - 1‖ ^ 2 *
        (‖w‖ ^ ((n : ℝ) + 2 * α))⁻¹ := by
      ext w; simp [f₀, div_eq_mul_inv]
    rw [heq]; exact hnum.aestronglyMeasurable.mul hden.aestronglyMeasurable
  have hf₀_int : Integrable f₀ volume := by
    have hint1 : IntegrableOn f₀ (Metric.ball (0 : Space n) 1) volume := by
      have hdom := (integrableOn_norm_rpow_ball hn (R := 1) (α := 2 - 2 * α - (n : ℝ))
        (by linarith) one_pos).const_mul (4 * Real.pi ^ 2)
      refine hdom.mono' hf₀_meas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      rw [Real.norm_of_nonneg (hf₀_nn w)]
      dsimp only [f₀]
      by_cases hw0 : w = 0
      · subst hw0
        simp only [norm_zero, Real.zero_rpow (by positivity : (n : ℝ) + 2 * α ≠ 0), div_zero]
        positivity
      · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        rw [norm_fourierChar_sub_one_sq]
        have hsin : Real.sin (Real.pi * ⟪w, e₀⟫) ^ 2 ≤ (Real.pi * ‖w‖) ^ 2 := by
          have h1 : |Real.sin (Real.pi * ⟪w, e₀⟫)| ≤ |Real.pi * ⟪w, e₀⟫| := Real.abs_sin_le_abs
          have h2 : |⟪w, e₀⟫| ≤ ‖w‖ := by
            simpa [he₀_norm, mul_one] using abs_real_inner_le_norm w e₀
          have h3 : |Real.pi * ⟪w, e₀⟫| ≤ Real.pi * ‖w‖ := by
            rw [abs_mul, abs_of_pos Real.pi_pos]
            exact mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
          have h4 := h1.trans h3
          nlinarith [sq_abs (Real.sin (Real.pi * ⟪w, e₀⟫)), abs_nonneg (Real.sin (Real.pi * ⟪w, e₀⟫))]
        calc 4 * Real.sin (Real.pi * ⟪w, e₀⟫) ^ 2 / ‖w‖ ^ ((n : ℝ) + 2 * α)
            ≤ 4 * (Real.pi * ‖w‖) ^ 2 / ‖w‖ ^ ((n : ℝ) + 2 * α) :=
              div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hwn.le _)
          _ = 4 * Real.pi ^ 2 * (‖w‖ ^ (2 : ℝ) / ‖w‖ ^ ((n : ℝ) + 2 * α)) := by
              rw [Real.rpow_two]; ring
          _ = 4 * Real.pi ^ 2 * ‖w‖ ^ (2 - 2 * α - (n : ℝ)) := by
              rw [← Real.rpow_sub hwn]; congr 2; ring
    have hint2 : IntegrableOn f₀ (Metric.ball (0 : Space n) 1)ᶜ volume := by
      have hdom := (integrableOn_norm_rpow_compl_ball hn (R := 1) (α := -((n : ℝ) + 2 * α))
        (by linarith) one_pos).const_mul 4
      refine hdom.mono' hf₀_meas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with w hw
      rw [Real.norm_of_nonneg (hf₀_nn w)]
      dsimp only [f₀]
      rw [norm_fourierChar_sub_one_sq, Real.rpow_neg (norm_nonneg w), ← div_eq_mul_inv]
      have hsin : Real.sin (Real.pi * ⟪w, e₀⟫) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      calc 4 * Real.sin (Real.pi * ⟪w, e₀⟫) ^ 2 / ‖w‖ ^ ((n : ℝ) + 2 * α)
          ≤ 4 * 1 / ‖w‖ ^ ((n : ℝ) + 2 * α) :=
            div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg w) _)
        _ = 4 * (‖w‖ ^ ((n : ℝ) + 2 * α))⁻¹ := by rw [mul_one, div_eq_mul_inv]
        _ = 4 / ‖w‖ ^ ((n : ℝ) + 2 * α) := by rw [div_eq_mul_inv]
    have hunion := hint1.union hint2
    simpa [Set.union_compl_self, integrableOn_univ] using hunion
  let C_α : ℝ := ∫ w, f₀ w
  have hC_pos : 0 < C_α := by
    let w₀ : Space n := ((1 : ℝ) / 2) • e₀
    have hw₀_norm : ‖w₀‖ = 1 / 2 := by simp [w₀, norm_smul, he₀_norm]
    have hw₀_val : f₀ w₀ = 4 / ((1 : ℝ) / 2) ^ ((n : ℝ) + 2 * α) := by
      dsimp only [f₀]
      rw [norm_fourierChar_sub_one_sq, hw₀_norm]
      have hin : ⟪w₀, e₀⟫ = 1 / 2 := by
        simp [w₀, real_inner_smul_left, he₀_norm]
      rw [hin, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      norm_num
    have hf₀_pos : 0 < f₀ w₀ := by rw [hw₀_val]; positivity
    have hcont : ContinuousAt f₀ w₀ := by
      have hnum : ContinuousAt (fun w : Space n => ‖(Real.fourierChar ⟪w, e₀⟫ : ℂ) - 1‖ ^ 2) w₀ :=
        (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const))).sub continuous_const).norm.pow 2).continuousAt
      have hden : ContinuousAt (fun w : Space n => ‖w‖ ^ ((n : ℝ) + 2 * α)) w₀ :=
        (Real.continuousAt_rpow_const ‖w₀‖ _ (Or.inl (by rw [hw₀_norm]; norm_num))).comp
          continuous_norm.continuousAt
      exact hnum.div hden (ne_of_gt (Real.rpow_pos_of_pos (by rw [hw₀_norm]; norm_num) _))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (f₀ w₀ / 2) (by linarith)
    have hle : ∫ w in Metric.ball w₀ δ, f₀ w ≤ ∫ w, f₀ w :=
      setIntegral_le_integral hf₀_int (ae_of_all _ hf₀_nn)
    have hball_pos : 0 < ∫ w in Metric.ball w₀ δ, f₀ w := by
      have h1 : (volume (Metric.ball w₀ δ)).toReal * (f₀ w₀ / 2) ≤
          ∫ w in Metric.ball w₀ δ, f₀ w := by
        calc (volume (Metric.ball w₀ δ)).toReal * (f₀ w₀ / 2)
            = ∫ _ in Metric.ball w₀ δ, (f₀ w₀ / 2) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
          _ ≤ ∫ w in Metric.ball w₀ δ, f₀ w := by
              apply integral_mono_ae
                (integrableOn_const (C := f₀ w₀ / 2) (hs := measure_ball_lt_top.ne))
                hf₀_int.integrableOn
              filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
              have hd := hδ hw
              rw [Real.dist_eq, abs_lt] at hd
              linarith
      have hvol_pos : 0 < (volume (Metric.ball w₀ δ)).toReal := by
        rw [volume_ball_toReal hn w₀ hδ_pos.le]
        exact mul_pos (pow_pos hδ_pos n) volume_unitBall_toReal_pos
      have : 0 < (volume (Metric.ball w₀ δ)).toReal * (f₀ w₀ / 2) := by positivity
      linarith
    exact lt_of_lt_of_le hball_pos hle
  refine ⟨C_α, hC_pos, fun ξ => ?_⟩
  by_cases hξ : ξ = 0
  · subst hξ
    have hzero : (fun h : Space n =>
        ‖(Real.fourierChar ⟪h, (0 : Space n)⟫ : ℂ) - 1‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + 2 * α)) =
        fun _ => (0 : ℝ) := by
      ext h; simp
    rw [hzero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp [Real.zero_rpow (by linarith : (2 * α) ≠ 0)]
  · let r : ℝ := ‖ξ‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hξ
    have hnorm_eq : ‖r • e₀‖ = ‖ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀_norm, mul_one]
    let U : Space n ≃ₗᵢ[ℝ] Space n := Submodule.reflection (ℝ ∙ (r • e₀ - ξ))ᗮ
    have hU : U (r • e₀) = ξ := Submodule.reflection_sub hnorm_eq
    have hUsymm : U.symm ξ = r • e₀ := by
      rw [← hU, U.symm_apply_apply]
    -- Change of variable h = r⁻¹ • U w
    let g : Space n → ℝ := fun h =>
      ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 / ‖h‖ ^ ((n : ℝ) + 2 * α)
    have hchange : ∀ w : Space n, g (r⁻¹ • U w) = r ^ ((n : ℝ) + 2 * α) * f₀ w := by
      intro w
      dsimp only [g, f₀]
      have hin : ⟪r⁻¹ • U w, ξ⟫ = ⟪w, e₀⟫ := by
        rw [real_inner_smul_left, ← hU, U.inner_map_map, real_inner_smul_right]
        field_simp [hr_pos.ne']
      have hnm : ‖r⁻¹ • U w‖ ^ ((n : ℝ) + 2 * α) =
          (r ^ ((n : ℝ) + 2 * α))⁻¹ * ‖w‖ ^ ((n : ℝ) + 2 * α) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), U.norm_map,
          Real.mul_rpow (inv_nonneg.mpr hr_pos.le) (norm_nonneg w),
          Real.inv_rpow hr_pos.le]
      rw [hin, hnm, div_mul_eq_div_div, div_inv_eq_mul]
      ring
    have hg_int : Integrable g volume := by
      have h1 : Integrable (fun w => g (r⁻¹ • U w)) volume := by
        have heq : (fun w => g (r⁻¹ • U w)) = fun w => r ^ ((n : ℝ) + 2 * α) * f₀ w :=
          funext hchange
        rw [heq]; exact hf₀_int.const_mul _
      have h2 : Integrable (fun w => g (r⁻¹ • w)) volume := by
        have := (U.symm.measurePreserving.integrable_comp_emb
          U.symm.toHomeomorph.measurableEmbedding).mpr h1
        simpa [Function.comp_def] using this
      have h3 : Integrable (fun w => g (r⁻¹ • (r • w))) volume :=
        h2.comp_smul hr_pos.ne'
      simpa [smul_smul, inv_mul_cancel₀ hr_pos.ne'] using h3
    refine ⟨hg_int, ?_⟩
    have hdim : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
    have hsmul : ∫ w, g (r⁻¹ • w) = r ^ n * ∫ h, g h := by
      rw [Measure.integral_comp_smul (volume : Measure (Space n)) g r⁻¹, hdim,
        inv_pow, inv_inv, abs_of_pos (pow_pos hr_pos n), smul_eq_mul]
    have hUeq : ∫ w, g (r⁻¹ • U w) = ∫ w, g (r⁻¹ • w) :=
      U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding (fun w => g (r⁻¹ • w))
    have hval : ∫ w, g (r⁻¹ • U w) = r ^ ((n : ℝ) + 2 * α) * C_α := by
      simp_rw [hchange, integral_const_mul]; rfl
    have hcomb : r ^ n * ∫ h, g h = r ^ ((n : ℝ) + 2 * α) * C_α := by linarith
    have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
    have hpow_split : r ^ ((n : ℝ) + 2 * α) = r ^ n * r ^ (2 * α) := by
      rw [Real.rpow_add hr_pos, Real.rpow_natCast]
    rw [hpow_split] at hcomb
    have : ∫ h, g h = C_α * r ^ (2 * α) := by
      have := mul_left_cancel₀ hrn_pos.ne' (by linarith : r ^ n * ∫ h, g h = r ^ n * (C_α * r ^ (2 * α)))
      exact this
    exact this

/-- Plancherel representation of `gagliardo s u`: for any `u` with `HasEnergy s u`,
`gagliardo s u = C_s * ∫ ξ, ‖ξ‖^(2*s) * ‖uhat ξ‖^2`. -/
lemma gagliardo_eq_fourier {n : ℕ} (hn : 0 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ {u : Space n → ℝ} (hu : HasEnergy s u),
      Integrable (fun ξ => ‖ξ‖ ^ (2 * s) *
        ‖(fourierLp ((memLp_ofReal_two hu.1).toLp (fun x => (u x : ℂ))) : Space n → ℂ) ξ‖ ^ 2) volume ∧
      gagliardo s u = C_s * ∫ ξ, ‖ξ‖ ^ (2 * s) *
        ‖(fourierLp ((memLp_ofReal_two hu.1).toLp (fun x => (u x : ℂ))) : Space n → ℂ) ξ‖ ^ 2 := by
  obtain ⟨C_s, hCs_pos, hCs⟩ := fourier_frac_weight hn hs0 hs1
  refine ⟨C_s, hCs_pos, fun {u} hu => ?_⟩
  let uℂ : Lp (α := Space n) ℂ 2 volume := (memLp_ofReal_two hu.1).toLp (fun x => (u x : ℂ))
  let uhat : Space n → ℂ := (fourierLp uℂ : Space n → ℂ)
  have huhat_meas : AEStronglyMeasurable uhat volume := Lp.aestronglyMeasurable (fourierLp uℂ)
  -- Shear (x, h) ↦ (x + h, x) is measure preserving on Space n × Space n
  let e_sh : Space n × Space n ≃ᵐ Space n × Space n :=
    { toFun := fun xh => (xh.1 + xh.2, xh.1)
      invFun := fun xy => (xy.2, xy.1 - xy.2)
      left_inv := fun ⟨x, h⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp
      measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_fst
      measurable_invFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd) }
  have hmp_sh : MeasurePreserving e_sh (volume.prod volume) (volume.prod volume) := by
    refine ⟨e_sh.measurable, ?_⟩
    ext t ht
    rw [Measure.map_apply e_sh.measurable ht]
    have h1 : (volume.prod volume) (e_sh ⁻¹' t) =
        ∫⁻ x : Space n, volume {h : Space n | (x + h, x) ∈ t} := by
      rw [Measure.prod_apply (e_sh.measurable ht)]; rfl
    have h2 : (volume.prod volume) t = ∫⁻ y : Space n, volume {x : Space n | (x, y) ∈ t} :=
      Measure.prod_apply_symm ht
    rw [h1, h2]
    congr 1; ext x
    have hpre : {h : Space n | (x + h, x) ∈ t} = (fun h => x + h) ⁻¹' {z : Space n | (z, x) ∈ t} := rfl
    rw [hpre]
    exact (measurePreserving_add_left volume x).measure_preimage
      (ht.preimage measurable_prodMk_right).nullMeasurableSet
  -- Tonelli identity in ℝ≥0∞: ofReal (gagliardo s u) = ofReal C_s * ∫⁻ ξ, ofReal (‖ξ‖^(2s) * ‖uhat ξ‖^2)
  have hG_ofReal : ENNReal.ofReal (gagliardo s u) =
      ∫⁻ xh : Space n × Space n,
        ENNReal.ofReal ((u (xh.1 + xh.2) - u xh.1) ^ 2) *
          ENNReal.ofReal ((‖xh.2‖ ^ ((n : ℝ) + 2 * s))⁻¹) ∂(volume.prod volume) := by
    unfold gagliardo
    rw [ofReal_integral_eq_lintegral_ofReal hu.2 (ae_of_all _ fun xy => by positivity)]
    have hcomp := hmp_sh.lintegral_comp_emb e_sh.measurableEmbedding
      (fun xy : Space n × Space n =>
        ENNReal.ofReal ((u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)))
    rw [← hcomp]
    congr 1; ext ⟨x, h⟩
    simp only [e_sh, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, add_sub_cancel_left, div_eq_mul_inv]
    exact ENNReal.ofReal_mul (sq_nonneg _)
  have hmeas_xh : AEMeasurable (fun xh : Space n × Space n =>
      ENNReal.ofReal ((u (xh.1 + xh.2) - u xh.1) ^ 2) *
        ENNReal.ofReal ((‖xh.2‖ ^ ((n : ℝ) + 2 * s))⁻¹)) (volume.prod volume) := by
    have h1 := hu.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n)))
        (ν := (volume : Measure (Space n)))).comp hmp_sh.quasiMeasurePreserving)
    have h2 := hu.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space n)))
        (ν := (volume : Measure (Space n))))
    have h3 : Measurable (fun xh : Space n × Space n => (‖xh.2‖ ^ ((n : ℝ) + 2 * s))⁻¹) :=
      ((continuous_norm.comp continuous_snd).measurable.pow_const _).inv
    exact (((h1.sub h2).pow 2).aemeasurable.ennreal_ofReal).mul h3.aemeasurable.ennreal_ofReal
  have hTonelli1 : ENNReal.ofReal (gagliardo s u) =
      ∫⁻ h : Space n,
        (∫⁻ x : Space n, ENNReal.ofReal ((u (x + h) - u x) ^ 2)) *
          ENNReal.ofReal ((‖h‖ ^ ((n : ℝ) + 2 * s))⁻¹) := by
    rw [hG_ofReal, lintegral_prod_symm _ hmeas_xh]
    congr 1; ext h
    have hm1 := hu.1.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume h)
    have hma : AEMeasurable (fun x : Space n => ENNReal.ofReal ((u (x + h) - u x) ^ 2)) volume :=
      ((hm1.sub hu.1.aestronglyMeasurable).pow 2).aemeasurable.ennreal_ofReal
    exact lintegral_mul_const'' (ENNReal.ofReal ((‖h‖ ^ ((n : ℝ) + 2 * s))⁻¹)) hma
  -- Replace inner x-integral by Fourier ξ-integral
  have hinner_eq : ∀ h : Space n,
      ∫⁻ x : Space n, ENNReal.ofReal ((u (x + h) - u x) ^ 2) =
      ∫⁻ ξ : Space n, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖uhat ξ‖ ^ 2) := by
    intro h
    have hint_x : Integrable (fun x => (u (x + h) - u x) ^ 2) volume :=
      ((hu.1.comp_measurePreserving (measurePreserving_add_right volume h)).sub hu.1).integrable_sq
    have hint_ξ : Integrable (fun ξ => ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖uhat ξ‖ ^ 2) volume := by
      have hcont : Continuous (fun ξ : Space n => ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2) :=
        ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner continuous_id))).sub continuous_const).norm.pow 2
      refine ((Lp.memLp (fourierLp uℂ)).norm.integrable_sq.const_mul 4).mono'
        (hcont.aestronglyMeasurable.mul (huhat_meas.norm.pow 2)) (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity), norm_fourierChar_sub_one_sq]
      have hsin := Real.sin_sq_le_one (Real.pi * ⟪h, ξ⟫)
      have hnn := sq_nonneg ‖uhat ξ‖
      nlinarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun x => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint_ξ (ae_of_all _ fun ξ => by positivity),
      l2_diff_eq_fourier hu.1 h]
  have hmeas_hξ : AEMeasurable (fun hξ : Space n × Space n =>
      ENNReal.ofReal (‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2 /
        ‖hξ.1‖ ^ ((n : ℝ) + 2 * s)) * ENNReal.ofReal (‖uhat hξ.2‖ ^ 2)) (volume.prod volume) := by
    have hnum : Continuous (fun hξ : Space n × Space n =>
        ‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2) :=
      ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_fst.inner continuous_snd))).sub continuous_const).norm.pow 2
    have hden : Measurable (fun hξ : Space n × Space n => (‖hξ.1‖ ^ ((n : ℝ) + 2 * s))⁻¹) :=
      ((continuous_norm.comp continuous_fst).measurable.pow_const _).inv
    have h1 : Measurable (fun hξ : Space n × Space n =>
        ‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2 / ‖hξ.1‖ ^ ((n : ℝ) + 2 * s)) := by
      have heq : (fun hξ : Space n × Space n =>
          ‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2 / ‖hξ.1‖ ^ ((n : ℝ) + 2 * s)) =
          fun hξ => ‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2 *
            (‖hξ.1‖ ^ ((n : ℝ) + 2 * s))⁻¹ := by
        ext hξ; simp [div_eq_mul_inv]
      rw [heq]; exact hnum.measurable.mul hden
    have h2 := (huhat_meas.norm.pow 2).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n)))
        (ν := (volume : Measure (Space n))))
    exact h1.aemeasurable.ennreal_ofReal.mul h2.aemeasurable.ennreal_ofReal
  have hTonelli2 : ENNReal.ofReal (gagliardo s u) =
      ENNReal.ofReal C_s * ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖uhat ξ‖ ^ 2) := by
    rw [hTonelli1]
    have hstep1 : (∫⁻ h : Space n,
          (∫⁻ x : Space n, ENNReal.ofReal ((u (x + h) - u x) ^ 2)) *
            ENNReal.ofReal ((‖h‖ ^ ((n : ℝ) + 2 * s))⁻¹)) =
        ∫⁻ h : Space n, ∫⁻ ξ : Space n,
          ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * s)) * ENNReal.ofReal (‖uhat ξ‖ ^ 2) := by
      congr 1; ext h
      rw [hinner_eq h, ← lintegral_mul_const'' _ (by
        have hcont : Continuous (fun ξ : Space n => ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2) :=
          ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_const.inner continuous_id))).sub continuous_const).norm.pow 2
        exact (hcont.aestronglyMeasurable.mul (huhat_meas.norm.pow 2)).aemeasurable.ennreal_ofReal)]
      congr 1; ext ξ
      rw [ENNReal.ofReal_mul (sq_nonneg _), mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg _),
        div_eq_mul_inv]
    rw [hstep1, ← lintegral_prod _ hmeas_hξ, lintegral_prod_symm _ hmeas_hξ]
    have hstep2 : (∫⁻ ξ : Space n, ∫⁻ h : Space n,
          ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * s)) * ENNReal.ofReal (‖uhat ξ‖ ^ 2)) =
        ∫⁻ ξ : Space n, ENNReal.ofReal C_s * ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖uhat ξ‖ ^ 2) := by
      congr 1; ext ξ
      rw [lintegral_mul_const'' _ ((hCs ξ).1.aemeasurable.ennreal_ofReal)]
      rw [← ofReal_integral_eq_lintegral_ofReal (hCs ξ).1 (ae_of_all _ fun h => by positivity),
        (hCs ξ).2, ENNReal.ofReal_mul hCs_pos.le, mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hstep2, lintegral_const_mul'' _ (by
      exact ((continuous_norm.measurable.pow_const (2 * s)).aestronglyMeasurable.mul
        (huhat_meas.norm.pow 2)).aemeasurable.ennreal_ofReal)]
  have hlt_top : ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖uhat ξ‖ ^ 2) < ⊤ := by
    have hne : ENNReal.ofReal C_s * ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖uhat ξ‖ ^ 2) ≠ ⊤ := by
      rw [← hTonelli2]; exact ENNReal.ofReal_ne_top
    have hCs_ne : ENNReal.ofReal C_s ≠ 0 := (ENNReal.ofReal_pos.mpr hCs_pos).ne'
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hCs_ne] at hne
    exact hne rfl
  have hint_final : Integrable (fun ξ => ‖ξ‖ ^ (2 * s) * ‖uhat ξ‖ ^ 2) volume := by
    refine ⟨(continuous_norm.measurable.pow_const (2 * s)).aestronglyMeasurable.mul
      (huhat_meas.norm.pow 2), ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ ξ : Space n, ‖‖ξ‖ ^ (2 * s) * ‖uhat ξ‖ ^ 2‖ₑ) =
        ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖uhat ξ‖ ^ 2) := by
      congr 1; ext ξ
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [heq]; exact hlt_top
  refine ⟨hint_final, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_final (ae_of_all _ fun ξ => by positivity),
    ← ENNReal.ofReal_mul hCs_pos.le] at hTonelli2
  exact (ENNReal.ofReal_eq_ofReal_iff (gagliardo_nonneg s u)
    (mul_nonneg hCs_pos.le (integral_nonneg fun ξ => by positivity))).mp hTonelli2

/-- Fourier regularity bootstrap for a ground state `Q`: `‖ξ‖^2 * ‖Qhat ξ‖^2` is integrable! -/
lemma fourier_bootstrap {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q) :
    Integrable (fun ξ : Space n => ‖ξ‖ ^ 2 *
      ‖(fourierLp ((memLp_ofReal_two hQ.1.1).toLp (fun x => (Q x : ℂ))) : Space n → ℂ) ξ‖ ^ 2) volume := by
  have hQ_en : HasEnergy s Q := hQ.1
  let Qℂ : Lp (α := Space n) ℂ 2 volume := (memLp_ofReal_two hQ_en.1).toLp (fun x => (Q x : ℂ))
  let Qhat : Space n → ℂ := (fourierLp Qℂ : Space n → ℂ)
  have hQhat_meas : AEStronglyMeasurable Qhat volume := Lp.aestronglyMeasurable (fourierLp Qℂ)
  obtain ⟨C_M, hCM_pos, hCM⟩ := diffQuot_energy_bound hn hs0 hs1 h2sn hp1 hp2 hQ
  obtain ⟨C_s, hCs_pos, hCs⟩ := gagliardo_eq_fourier hn hs0 hs1
  -- For any h, C_s * ∫ ‖ξ‖^(2s) * ‖e_h - 1‖^2 * ‖Qhat‖^2 ≤ C_M * ∫ ‖e_h - 1‖^2 * ‖Qhat‖^2
  have hstep_h : ∀ h : Space n,
      ENNReal.ofReal C_s *
        ∫⁻ ξ : Space n, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 *
          (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2)) ≤
      ENNReal.ofReal C_M *
        ∫⁻ ξ : Space n, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖Qhat ξ‖ ^ 2) := by
    intro h
    let uh : Space n → ℝ := fun x => Q (x + h) - Q x
    have huh_en : HasEnergy s uh := hasEnergy_sub (hasEnergy_comp_add_right h hQ_en) hQ_en
    have h1 := hCM h
    have h2 := hCs huh_en
    let T : Lp (α := Space n) ℂ 2 volume →ₗᵢ[ℂ] Lp (α := Space n) ℂ 2 volume :=
      Lp.compMeasurePreservingₗᵢ ℂ (· + h) (measurePreserving_add_right volume h)
    have huh_Lp : (memLp_ofReal_two huh_en.1).toLp (fun x => (uh x : ℂ)) = T Qℂ - Qℂ := by
      apply Lp.ext
      filter_upwards [(memLp_ofReal_two huh_en.1).coeFn_toLp, Lp.coeFn_sub (T Qℂ) Qℂ,
        Lp.coeFn_compMeasurePreserving Qℂ (measurePreserving_add_right volume h),
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
          ((memLp_ofReal_two hQ_en.1).coeFn_toLp),
        (memLp_ofReal_two hQ_en.1).coeFn_toLp] with x ha hb hc hd he
      rw [ha, hb, Pi.sub_apply]
      have hT : (T Qℂ : Space n → ℂ) x = (Qℂ : Space n → ℂ) (x + h) := hc
      rw [hT, hd, he]; simp [uh]
    have hFuh : (fourierLp ((memLp_ofReal_two huh_en.1).toLp (fun x => (uh x : ℂ))) : Space n → ℂ) =ᵐ[volume]
        fun ξ => ((Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1) * Qhat ξ := by
      rw [huh_Lp]
      have hFsub : fourierLp (T Qℂ - Qℂ) = fourierLp (T Qℂ) - fourierLp Qℂ :=
        map_sub (Lp.fourierTransformₗᵢ (Space n) ℂ) (T Qℂ) Qℂ
      rw [hFsub]
      filter_upwards [Lp.coeFn_sub (fourierLp (T Qℂ)) (fourierLp Qℂ), fourier_translate_ae Qℂ h]
        with ξ ha hb
      rw [ha, Pi.sub_apply, hb]; dsimp only [Qhat]; ring
    have hL_eq : ∫ ξ, ‖ξ‖ ^ (2 * s) *
          ‖(fourierLp ((memLp_ofReal_two huh_en.1).toLp (fun x => (uh x : ℂ))) : Space n → ℂ) ξ‖ ^ 2 =
        ∫ ξ, ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 * (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [hFuh] with ξ hξ
      rw [hξ, norm_mul, mul_pow]; ring
    have hint_L : Integrable (fun ξ => ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 *
        (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2)) volume := by
      refine h2.1.congr ?_
      filter_upwards [hFuh] with ξ hξ
      rw [hξ, norm_mul, mul_pow]; ring
    have hint_R : Integrable (fun ξ => ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖Qhat ξ‖ ^ 2) volume := by
      have hcont : Continuous (fun ξ : Space n => ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2) :=
        ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner continuous_id))).sub continuous_const).norm.pow 2
      refine ((Lp.memLp (fourierLp Qℂ)).norm.integrable_sq.const_mul 4).mono'
        (hcont.aestronglyMeasurable.mul (hQhat_meas.norm.pow 2)) (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity), norm_fourierChar_sub_one_sq]
      nlinarith [Real.sin_sq_le_one (Real.pi * ⟪h, ξ⟫), sq_nonneg ‖Qhat ξ‖]
    have hineq : C_s * ∫ ξ, ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 *
          (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2) ≤
        C_M * ∫ ξ, ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖Qhat ξ‖ ^ 2 := by
      rw [← hL_eq, ← h2.2, ← l2_diff_eq_fourier hQ_en.1 h]; exact h1
    have hof := ENNReal.ofReal_le_ofReal hineq
    rw [ENNReal.ofReal_mul hCs_pos.le, ENNReal.ofReal_mul hCM_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint_L (ae_of_all _ fun ξ => by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_R (ae_of_all _ fun ξ => by positivity)] at hof
    exact hof
  -- Bootstrap step: for 0 < α < 1, finiteness at α implies finiteness at α + s
  have hboost : ∀ {α : ℝ}, 0 < α → α < 1 →
      (∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * α) * ‖Qhat ξ‖ ^ 2) < ⊤) →
      (∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * (α + s)) * ‖Qhat ξ‖ ^ 2) < ⊤) := by
    intro α hα0 hα1 hfin
    obtain ⟨C_α, hCα_pos, hCα⟩ := fourier_frac_weight hn hα0 hα1
    have hstep_w : ∀ h : Space n,
        ENNReal.ofReal C_s *
          ∫⁻ ξ : Space n, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * α)) * ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2) ≤
        ENNReal.ofReal C_M *
          ∫⁻ ξ : Space n, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * α)) * ENNReal.ofReal (‖Qhat ξ‖ ^ 2) := by
      intro h
      have h1 : (ENNReal.ofReal C_s *
            ∫⁻ ξ : Space n, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 *
              (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2))) * ENNReal.ofReal ((‖h‖ ^ ((n : ℝ) + 2 * α))⁻¹) ≤
          (ENNReal.ofReal C_M *
            ∫⁻ ξ : Space n, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖Qhat ξ‖ ^ 2)) *
            ENNReal.ofReal ((‖h‖ ^ ((n : ℝ) + 2 * α))⁻¹) :=
        mul_le_mul_of_nonneg_right (hstep_h h) bot_le
      have hcont : Continuous (fun ξ : Space n => ‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2) :=
        ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner continuous_id))).sub continuous_const).norm.pow 2
      have hL : (ENNReal.ofReal C_s * ∫⁻ ξ, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 *
            (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2))) * ENNReal.ofReal ((‖h‖ ^ ((n : ℝ) + 2 * α))⁻¹) =
          ENNReal.ofReal C_s * ∫⁻ ξ, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * α)) * ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2) := by
        rw [mul_assoc, ← lintegral_mul_const'' _ (by
          exact (hcont.aestronglyMeasurable.mul
            ((continuous_norm.measurable.pow_const (2 * s)).aestronglyMeasurable.mul
              (hQhat_meas.norm.pow 2))).aemeasurable.ennreal_ofReal)]
        congr 1; congr 1; ext ξ
        rw [ENNReal.ofReal_mul (sq_nonneg _), mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg _),
          div_eq_mul_inv]
      have hR : (ENNReal.ofReal C_M * ∫⁻ ξ, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 *
            ‖Qhat ξ‖ ^ 2)) * ENNReal.ofReal ((‖h‖ ^ ((n : ℝ) + 2 * α))⁻¹) =
          ENNReal.ofReal C_M * ∫⁻ ξ, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * α)) * ENNReal.ofReal (‖Qhat ξ‖ ^ 2) := by
        rw [mul_assoc, ← lintegral_mul_const'' _ (by
          exact (hcont.aestronglyMeasurable.mul (hQhat_meas.norm.pow 2)).aemeasurable.ennreal_ofReal)]
        congr 1; congr 1; ext ξ
        rw [ENNReal.ofReal_mul (sq_nonneg _), mul_right_comm, ← ENNReal.ofReal_mul (sq_nonneg _),
          div_eq_mul_inv]
      rw [← hL, ← hR]; exact h1
    have hint_h := lintegral_mono (μ := (volume : Measure (Space n))) hstep_w
    -- Measurability of joint integrands for Tonelli
    have hK_meas : Measurable (fun hξ : Space n × Space n =>
        ‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2 / ‖hξ.1‖ ^ ((n : ℝ) + 2 * α)) := by
      have hnum : Continuous (fun hξ : Space n × Space n =>
          ‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2) :=
        ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_fst.inner continuous_snd))).sub continuous_const).norm.pow 2
      have hden : Measurable (fun hξ : Space n × Space n => (‖hξ.1‖ ^ ((n : ℝ) + 2 * α))⁻¹) :=
        ((continuous_norm.comp continuous_fst).measurable.pow_const _).inv
      have heq : (fun hξ : Space n × Space n =>
          ‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2 / ‖hξ.1‖ ^ ((n : ℝ) + 2 * α)) =
          fun hξ => ‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2 *
            (‖hξ.1‖ ^ ((n : ℝ) + 2 * α))⁻¹ := by ext hξ; simp [div_eq_mul_inv]
      rw [heq]; exact hnum.measurable.mul hden
    have hQhat2_snd := (hQhat_meas.norm.pow 2).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space n)))
        (ν := (volume : Measure (Space n))))
    have hL_meas : AEMeasurable (fun hξ : Space n × Space n =>
        ENNReal.ofReal (‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2 /
          ‖hξ.1‖ ^ ((n : ℝ) + 2 * α)) * ENNReal.ofReal (‖hξ.2‖ ^ (2 * s) * ‖Qhat hξ.2‖ ^ 2))
        (volume.prod volume) :=
      hK_meas.aemeasurable.ennreal_ofReal.mul
        (((continuous_norm.comp continuous_snd).measurable.pow_const (2 * s)).aestronglyMeasurable.mul
          hQhat2_snd).aemeasurable.ennreal_ofReal
    have hR_meas : AEMeasurable (fun hξ : Space n × Space n =>
        ENNReal.ofReal (‖(Real.fourierChar ⟪hξ.1, hξ.2⟫ : ℂ) - 1‖ ^ 2 /
          ‖hξ.1‖ ^ ((n : ℝ) + 2 * α)) * ENNReal.ofReal (‖Qhat hξ.2‖ ^ 2))
        (volume.prod volume) :=
      hK_meas.aemeasurable.ennreal_ofReal.mul hQhat2_snd.aemeasurable.ennreal_ofReal
    -- Pull constants out of outer lintegral
    have hL_eval : (∫⁻ h : Space n, ENNReal.ofReal C_s *
          ∫⁻ ξ : Space n, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * α)) * ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2)) =
        ENNReal.ofReal (C_s * C_α) *
          ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * (α + s)) * ‖Qhat ξ‖ ^ 2) := by
      rw [lintegral_const_mul'' _ (by exact hL_meas.lintegral_prod_right'),
        ← lintegral_prod _ hL_meas, lintegral_prod_symm _ hL_meas]
      have hinner : (∫⁻ ξ : Space n, ∫⁻ h : Space n,
            ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 /
              ‖h‖ ^ ((n : ℝ) + 2 * α)) * ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2)) =
          ∫⁻ ξ : Space n, ENNReal.ofReal C_α *
            ENNReal.ofReal (‖ξ‖ ^ (2 * (α + s)) * ‖Qhat ξ‖ ^ 2) := by
        congr 1; ext ξ
        rw [lintegral_mul_const'' _ (by
          exact (hK_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable.ennreal_ofReal)]
        rw [← ofReal_integral_eq_lintegral_ofReal (hCα ξ).1 (ae_of_all _ fun h => by positivity),
          (hCα ξ).2, ENNReal.ofReal_mul hCα_pos.le, mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
        congr 2
        by_cases hξ0 : ξ = 0
        · subst hξ0
          simp [Real.zero_rpow (by linarith : (2 * α) ≠ 0),
            Real.zero_rpow (by linarith : (2 * (α + s)) ≠ 0)]
        · have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
          rw [← mul_assoc, ← Real.rpow_add hξn]; congr 2; ring
      rw [hinner, lintegral_const_mul'' _ (by
        exact ((continuous_norm.measurable.pow_const (2 * (α + s))).aestronglyMeasurable.mul
          (hQhat_meas.norm.pow 2)).aemeasurable.ennreal_ofReal),
        ← mul_assoc, ← ENNReal.ofReal_mul hCs_pos.le]
    have hR_eval : (∫⁻ h : Space n, ENNReal.ofReal C_M *
          ∫⁻ ξ : Space n, ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 /
            ‖h‖ ^ ((n : ℝ) + 2 * α)) * ENNReal.ofReal (‖Qhat ξ‖ ^ 2)) =
        ENNReal.ofReal (C_M * C_α) *
          ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * α) * ‖Qhat ξ‖ ^ 2) := by
      rw [lintegral_const_mul'' _ (by exact hR_meas.lintegral_prod_right'),
        ← lintegral_prod _ hR_meas, lintegral_prod_symm _ hR_meas]
      have hinner : (∫⁻ ξ : Space n, ∫⁻ h : Space n,
            ENNReal.ofReal (‖(Real.fourierChar ⟪h, ξ⟫ : ℂ) - 1‖ ^ 2 /
              ‖h‖ ^ ((n : ℝ) + 2 * α)) * ENNReal.ofReal (‖Qhat ξ‖ ^ 2)) =
          ∫⁻ ξ : Space n, ENNReal.ofReal C_α *
            ENNReal.ofReal (‖ξ‖ ^ (2 * α) * ‖Qhat ξ‖ ^ 2) := by
        congr 1; ext ξ
        rw [lintegral_mul_const'' _ (by
          exact (hK_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable.ennreal_ofReal)]
        rw [← ofReal_integral_eq_lintegral_ofReal (hCα ξ).1 (ae_of_all _ fun h => by positivity),
          (hCα ξ).2, ENNReal.ofReal_mul hCα_pos.le, mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      rw [hinner, lintegral_const_mul'' _ (by
        exact ((continuous_norm.measurable.pow_const (2 * α)).aestronglyMeasurable.mul
          (hQhat_meas.norm.pow 2)).aemeasurable.ennreal_ofReal),
        ← mul_assoc, ← ENNReal.ofReal_mul hCM_pos.le]
    rw [hL_eval, hR_eval] at hint_h
    have hR_lt : ENNReal.ofReal (C_M * C_α) *
        ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * α) * ‖Qhat ξ‖ ^ 2) < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    have hL_lt : ENNReal.ofReal (C_s * C_α) *
        ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * (α + s)) * ‖Qhat ξ‖ ^ 2) < ⊤ :=
      lt_of_le_of_lt hint_h hR_lt
    have hpos_c : ENNReal.ofReal (C_s * C_α) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos hCs_pos hCα_pos)).ne'
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hpos_c] at hL_lt
    exact (lt_irrefl ⊤) hL_lt
  -- Base case: finiteness at s
  have hbase : ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * s) * ‖Qhat ξ‖ ^ 2) < ⊤ := by
    have hint_s := (hCs hQ_en).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun ξ => by positivity)]
    exact ENNReal.ofReal_lt_top
  -- Induction: ∀ k, (k : ℝ) * s < 1 → finiteness at ((k + 1 : ℝ) * s)
  have hind : ∀ k : ℕ, (k : ℝ) * s < 1 →
      ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * (((k : ℝ) + 1) * s)) * ‖Qhat ξ‖ ^ 2) < ⊤ := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hbase
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      have hk' : (k : ℝ) * s < 1 := by nlinarith
      have hprev := ih hk'
      have hpos : 0 < ((k : ℝ) + 1) * s := by positivity
      have hnext := hboost hpos hk hprev
      have heq : (2 : ℝ) * (((k : ℝ) + 1) * s + s) = 2 * (((k : ℝ) + 1 + 1) * s) := by ring
      simpa [heq] using hnext
  -- Extract γ ≥ 1 with ∫⁻ ‖ξ‖^(2*γ) * ‖Qhat ξ‖^2 < ⊤
  have hexists_γ : ∃ γ : ℝ, 1 ≤ γ ∧
      ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * γ) * ‖Qhat ξ‖ ^ 2) < ⊤ := by
    let k : ℕ := Nat.floor (1 / s)
    have hk_le : (k : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    have hk_gt : 1 / s < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
    have hks_le : (k : ℝ) * s ≤ 1 := (le_div_iff₀ hs0).mp hk_le
    have hks_gt : 1 < ((k : ℝ) + 1) * s := (div_lt_iff₀ hs0).mp hk_gt
    rcases lt_or_eq_of_le hks_le with hlt | heq
    · exact ⟨((k : ℝ) + 1) * s, hks_gt.le, hind k hlt⟩
    · have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at heq; norm_num at heq
      have hkm_lt : ((k - 1 : ℕ) : ℝ) * s < 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]; linarith
      have hfin_km := hind (k - 1) hkm_lt
      have heq1 : (((k - 1 : ℕ) : ℝ) + 1) * s = 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]; linarith
      rw [heq1] at hfin_km
      exact ⟨1, le_rfl, hfin_km⟩
  obtain ⟨γ, hγ1, hfin_γ⟩ := hexists_γ
  -- Conclude Integrable (‖ξ‖^2 * ‖Qhat ξ‖^2) using ‖ξ‖^2 ≤ 1 + ‖ξ‖^(2*γ)
  have hdom_int : Integrable (fun ξ : Space n => (1 + ‖ξ‖ ^ (2 * γ)) * ‖Qhat ξ‖ ^ 2) volume := by
    have hQhat2_int : Integrable (fun ξ : Space n => ‖Qhat ξ‖ ^ 2) volume :=
      (Lp.memLp (fourierLp Qℂ)).norm.integrable_sq
    have hγ_int : Integrable (fun ξ : Space n => ‖ξ‖ ^ (2 * γ) * ‖Qhat ξ‖ ^ 2) volume := by
      refine ⟨(continuous_norm.measurable.pow_const (2 * γ)).aestronglyMeasurable.mul
        (hQhat_meas.norm.pow 2), ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ ξ : Space n, ‖‖ξ‖ ^ (2 * γ) * ‖Qhat ξ‖ ^ 2‖ₑ) =
          ∫⁻ ξ : Space n, ENNReal.ofReal (‖ξ‖ ^ (2 * γ) * ‖Qhat ξ‖ ^ 2) := by
        congr 1; ext ξ
        rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      rw [heq]; exact hfin_γ
    have heq : (fun ξ : Space n => (1 + ‖ξ‖ ^ (2 * γ)) * ‖Qhat ξ‖ ^ 2) =
        fun ξ => ‖Qhat ξ‖ ^ 2 + ‖ξ‖ ^ (2 * γ) * ‖Qhat ξ‖ ^ 2 := by ext ξ; ring
    rw [heq]; exact hQhat2_int.add hγ_int
  refine hdom_int.mono' ((continuous_norm.pow 2).aestronglyMeasurable.mul (hQhat_meas.norm.pow 2))
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hle1 : ‖ξ‖ ≤ 1
  · have hsq1 : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
    linarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * γ)]
  · push Not at hle1
    have h1 : ‖ξ‖ ^ (2 : ℝ) ≤ ‖ξ‖ ^ (2 * γ) :=
      Real.rpow_le_rpow_of_exponent_le hle1.le (by linarith)
    rw [Real.rpow_two] at h1
    linarith

/-- The `i`-th partial derivative of `Q`. -/
noncomputable def partialQ {n : ℕ} (Q : Space n → ℝ) (i : Fin n) (x : Space n) : ℝ :=
  fderiv ℝ Q x (EuclideanSpace.single i 1)

/-- Continuity of `partialQ Q i` when `Q` is smooth. -/
lemma continuous_partialQ {n : ℕ} {Q : Space n → ℝ} (hQ_sm : ContDiff ℝ ∞ Q) (i : Fin n) :
    Continuous (partialQ Q i) := by
  have hfd : Continuous (fderiv ℝ Q) := hQ_sm.continuous_fderiv (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp hfd

/-- Pointwise convergence of forward difference quotients to `partialQ Q i`. -/
lemma tendsto_diffQuot_partialQ {n : ℕ} {Q : Space n → ℝ} (hQ_sm : ContDiff ℝ ∞ Q)
    (i : Fin n) (x : Space n) :
    Tendsto (fun m : ℕ =>
      (Q (x + (1 / ((m : ℝ) + 1)) • EuclideanSpace.single i 1) - Q x) / (1 / ((m : ℝ) + 1)))
      atTop (𝓝 (partialQ Q i x)) := by
  let e : Space n := EuclideanSpace.single i 1
  have hfd : HasFDerivAt Q (fderiv ℝ Q x) (x + (0 : ℝ) • e) := by
    simpa using (hQ_sm.differentiable (by simp) x).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add x
  have hcomp : HasDerivAt (fun t : ℝ => Q (x + t • e)) (partialQ Q i x) 0 := by
    change HasDerivAt (Q ∘ fun t : ℝ => x + t • e) (partialQ Q i x) 0
    exact hfd.comp_hasDerivAt 0 hline
  have hslope := hcomp.tendsto_slope_zero_right
  have ht_pos : ∀ m : ℕ, 0 < (1 : ℝ) / ((m : ℝ) + 1) := fun m => by positivity
  have ht_tend : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ht_pos⟩
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h1
  have hres := hslope.comp ht_tend
  refine hres.congr fun m => ?_
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div, e]

/-- Uniform `L²` and Gagliardo bounds for difference quotients of a ground state `Q`. -/
lemma diffQuot_l2_gagliardo_bounds {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q) (i : Fin n) :
    ∃ M_l2 M_g : ℝ, 0 < M_l2 ∧ 0 < M_g ∧ ∀ t : ℝ, t ≠ 0 →
      (∫ x, ((Q (x + t • EuclideanSpace.single i 1) - Q x) / t) ^ 2) ≤ M_l2 ∧
      gagliardo s (fun x => (Q (x + t • EuclideanSpace.single i 1) - Q x) / t) ≤ M_g := by
  have hQ_en : HasEnergy s Q := hQ.1
  let e : Space n := EuclideanSpace.single i 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let Qℂ : Lp (α := Space n) ℂ 2 volume := (memLp_ofReal_two hQ_en.1).toLp (fun x => (Q x : ℂ))
  let Qhat : Space n → ℂ := (fourierLp Qℂ : Space n → ℂ)
  have hQhat_meas : AEStronglyMeasurable Qhat volume := Lp.aestronglyMeasurable (fourierLp Qℂ)
  have hB_int : Integrable (fun ξ : Space n => ‖ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2) volume :=
    fourier_bootstrap hn hs0 hs1 h2sn hp1 hp2 hQ
  obtain ⟨C_M, hCM_pos, hCM⟩ := diffQuot_energy_bound hn hs0 hs1 h2sn hp1 hp2 hQ
  let B : ℝ := ∫ ξ : Space n, ‖ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2
  have hB_nn : 0 ≤ B := integral_nonneg fun ξ => by positivity
  have hl2_bd : ∀ t : ℝ, t ≠ 0 →
      ∫ x, ((Q (x + t • e) - Q x) / t) ^ 2 ≤ 4 * Real.pi ^ 2 * B := by
    intro t ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hdiv : ∫ x, ((Q (x + t • e) - Q x) / t) ^ 2 =
        (t ^ 2)⁻¹ * ∫ x, (Q (x + t • e) - Q x) ^ 2 := by
      rw [← integral_const_mul]
      congr 1; ext x; rw [div_pow, div_eq_inv_mul]
    rw [hdiv, l2_diff_eq_fourier hQ_en.1 (t • e), ← integral_const_mul]
    have hint_L : Integrable (fun ξ : Space n =>
        (t ^ 2)⁻¹ * (‖(Real.fourierChar ⟪t • e, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖Qhat ξ‖ ^ 2)) volume := by
      have hcont : Continuous (fun ξ : Space n => ‖(Real.fourierChar ⟪t • e, ξ⟫ : ℂ) - 1‖ ^ 2) :=
        ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner continuous_id))).sub continuous_const).norm.pow 2
      refine (((Lp.memLp (fourierLp Qℂ)).norm.integrable_sq.const_mul 4).const_mul (t ^ 2)⁻¹).mono'
        ((hcont.aestronglyMeasurable.mul (hQhat_meas.norm.pow 2)).const_mul _)
        (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity), norm_fourierChar_sub_one_sq]
      have hsin := Real.sin_sq_le_one (Real.pi * ⟪t • e, ξ⟫)
      have hnn := sq_nonneg ‖Qhat ξ‖
      have hinv_nn : 0 ≤ (t ^ 2)⁻¹ := inv_nonneg.mpr ht2.le
      change (t ^ 2)⁻¹ * (4 * Real.sin (Real.pi * ⟪t • e, ξ⟫) ^ 2 * ‖Qhat ξ‖ ^ 2) ≤
        (t ^ 2)⁻¹ * (4 * ‖Qhat ξ‖ ^ 2)
      exact mul_le_mul_of_nonneg_left (by nlinarith) hinv_nn
    have hint_R : Integrable (fun ξ : Space n => 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2)) volume :=
      hB_int.const_mul (4 * Real.pi ^ 2)
    calc ∫ ξ, (t ^ 2)⁻¹ * (‖(Real.fourierChar ⟪t • e, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖Qhat ξ‖ ^ 2)
        ≤ ∫ ξ, 4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2) := by
          refine integral_mono hint_L hint_R fun ξ => ?_
          rw [norm_fourierChar_sub_one_sq, real_inner_smul_left]
          have hsin : Real.sin (Real.pi * (t * ⟪e, ξ⟫)) ^ 2 ≤ (Real.pi * (t * ⟪e, ξ⟫)) ^ 2 := by
            have h1 := Real.abs_sin_le_abs (x := Real.pi * (t * ⟪e, ξ⟫))
            nlinarith [sq_abs (Real.sin (Real.pi * (t * ⟪e, ξ⟫))),
              sq_abs (Real.pi * (t * ⟪e, ξ⟫)), abs_nonneg (Real.sin (Real.pi * (t * ⟪e, ξ⟫)))]
          have hin : ⟪e, ξ⟫ ^ 2 ≤ ‖ξ‖ ^ 2 := by
            have h1 := abs_real_inner_le_norm e ξ
            rw [he_norm, one_mul] at h1
            nlinarith [sq_abs ⟪e, ξ⟫, abs_nonneg ⟪e, ξ⟫, norm_nonneg ξ]
          have h1 : (t ^ 2)⁻¹ * (4 * Real.sin (Real.pi * (t * ⟪e, ξ⟫)) ^ 2) ≤
              4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
            calc (t ^ 2)⁻¹ * (4 * Real.sin (Real.pi * (t * ⟪e, ξ⟫)) ^ 2)
                ≤ (t ^ 2)⁻¹ * (4 * (Real.pi * (t * ⟪e, ξ⟫)) ^ 2) :=
                  mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht2.le)
              _ = 4 * Real.pi ^ 2 * ⟪e, ξ⟫ ^ 2 := by field_simp [ht]
              _ ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left hin (by positivity)
          have hnn := sq_nonneg ‖Qhat ξ‖
          nlinarith
      _ = 4 * Real.pi ^ 2 * B := integral_const_mul _ _
  have hG_bd : ∀ t : ℝ, t ≠ 0 →
      gagliardo s (fun x => (Q (x + t • e) - Q x) / t) ≤ 4 * Real.pi ^ 2 * C_M * B := by
    intro t ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    have hscale : gagliardo s (fun x => (Q (x + t • e) - Q x) / t) =
        (t ^ 2)⁻¹ * gagliardo s (fun x => Q (x + t • e) - Q x) := by
      unfold gagliardo
      rw [← integral_const_mul]
      congr 1; ext xy
      rw [← sub_div, div_pow, div_div, mul_comm (t ^ 2), ← div_div, div_eq_inv_mul]
    have hdiv : (t ^ 2)⁻¹ * ∫ x, (Q (x + t • e) - Q x) ^ 2 =
        ∫ x, ((Q (x + t • e) - Q x) / t) ^ 2 := by
      rw [← integral_const_mul]
      congr 1; ext x; rw [div_pow, div_eq_inv_mul]
    calc gagliardo s (fun x => (Q (x + t • e) - Q x) / t)
        = (t ^ 2)⁻¹ * gagliardo s (fun x => Q (x + t • e) - Q x) := hscale
      _ ≤ (t ^ 2)⁻¹ * (C_M * ∫ x, (Q (x + t • e) - Q x) ^ 2) :=
          mul_le_mul_of_nonneg_left (hCM (t • e)) (inv_nonneg.mpr ht2.le)
      _ = C_M * ((t ^ 2)⁻¹ * ∫ x, (Q (x + t • e) - Q x) ^ 2) := by ring
      _ = C_M * ∫ x, ((Q (x + t • e) - Q x) / t) ^ 2 := by rw [hdiv]
      _ ≤ C_M * (4 * Real.pi ^ 2 * B) := mul_le_mul_of_nonneg_left (hl2_bd t ht) hCM_pos.le
      _ = 4 * Real.pi ^ 2 * C_M * B := by ring
  have hM1_pos : 0 < 4 * Real.pi ^ 2 * B + 1 := by
    have : 0 ≤ 4 * Real.pi ^ 2 * B := mul_nonneg (by positivity) hB_nn
    linarith
  have hM2_pos : 0 < 4 * Real.pi ^ 2 * C_M * B + 1 := by
    have : 0 ≤ 4 * Real.pi ^ 2 * C_M * B := mul_nonneg (mul_nonneg (by positivity) hCM_pos.le) hB_nn
    linarith
  refine ⟨4 * Real.pi ^ 2 * B + 1, 4 * Real.pi ^ 2 * C_M * B + 1, hM1_pos, hM2_pos,
    fun t ht => ⟨by linarith [hl2_bd t ht], by linarith [hG_bd t ht]⟩⟩

/-- `HasEnergy s (partialQ Q i)` plus uniform Gagliardo bound for difference quotients. -/
lemma partialQ_hasEnergy_and_bounds {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q) (i : Fin n) :
    HasEnergy s (partialQ Q i) ∧
    ∃ M_g : ℝ, 0 < M_g ∧ ∀ t : ℝ, t ≠ 0 →
      gagliardo s (fun x => (Q (x + t • EuclideanSpace.single i 1) - Q x) / t) ≤ M_g := by
  have hQ_en : HasEnergy s Q := hQ.1
  have hQ_sm : ContDiff ℝ ∞ Q := hQ.2.1
  obtain ⟨M_l2, M_g, hMl2_pos, hMg_pos, hbd⟩ :=
    diffQuot_l2_gagliardo_bounds hn hs0 hs1 h2sn hp1 hp2 hQ i
  let e : Space n := EuclideanSpace.single i 1
  let tSeq (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have htSeq_ne : ∀ m : ℕ, tSeq m ≠ 0 := fun m => by dsimp only [tSeq]; positivity
  let D (m : ℕ) (x : Space n) : ℝ := (Q (x + tSeq m • e) - Q x) / tSeq m
  have hD_en : ∀ m : ℕ, HasEnergy s (D m) := fun m => by
    have h1 := hasEnergy_smul (tSeq m)⁻¹
      (hasEnergy_sub (hasEnergy_comp_add_right (tSeq m • e) hQ_en) hQ_en)
    exact hasEnergy_congr_ae h1 (ae_of_all _ fun x => by simp [D, div_eq_inv_mul])
  have hD_tend : ∀ x : Space n, Tendsto (fun m => D m x) atTop (𝓝 (partialQ Q i x)) :=
    tendsto_diffQuot_partialQ hQ_sm i
  have hmemLp : MemLp (partialQ Q i) 2 volume := by
    refine ⟨(continuous_partialQ hQ_sm i).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    have hconv : (∫⁻ x, ‖partialQ Q i x‖ₑ ^ (2 : ℝ)) =
        ∫⁻ x, ENNReal.ofReal ((partialQ Q i x) ^ 2) := by
      congr 1; ext x
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [hconv]
    have hliminf : ∀ x : Space n, ENNReal.ofReal ((partialQ Q i x) ^ 2) =
        liminf (fun m => ENNReal.ofReal ((D m x) ^ 2)) atTop := by
      intro x
      have ht : Tendsto (fun m => ENNReal.ofReal ((D m x) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((partialQ Q i x) ^ 2))) :=
        (ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp (hD_tend x)
      exact ht.liminf_eq.symm
    simp_rw [hliminf]
    have hfatou : ∫⁻ x, liminf (fun m => ENNReal.ofReal ((D m x) ^ 2)) atTop ≤
        liminf (fun m => ∫⁻ x, ENNReal.ofReal ((D m x) ^ 2)) atTop :=
      lintegral_liminf_le' fun m => ((hD_en m).1.aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
    have hle_const : liminf (fun m => ∫⁻ x, ENNReal.ofReal ((D m x) ^ 2)) atTop ≤
        ENNReal.ofReal M_l2 := by
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hD_en m).1.integrable_sq
        (ae_of_all _ fun x => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbd (tSeq m) (htSeq_ne m)).1
    exact lt_of_le_of_lt (hfatou.trans hle_const) ENNReal.ofReal_lt_top
  have hg_int : Integrable (fun xy : Space n × Space n =>
      (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun xy : Space n × Space n =>
        (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
        (volume.prod volume) := by
      have hnum : Continuous (fun xy : Space n × Space n =>
          (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2) :=
        (((continuous_partialQ hQ_sm i).comp continuous_fst).sub
          ((continuous_partialQ hQ_sm i).comp continuous_snd)).pow 2
      have hden : Measurable (fun xy : Space n × Space n =>
          (‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹) :=
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _).inv
      have heq : (fun xy : Space n × Space n =>
          (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) =
          fun xy => (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 *
            (‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹ := by ext xy; simp [div_eq_mul_inv]
      rw [heq]; exact hnum.aestronglyMeasurable.mul hden.aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hconv : (∫⁻ xy : Space n × Space n,
          ‖(partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)‖ₑ
          ∂(volume.prod volume)) =
        ∫⁻ xy : Space n × Space n,
          ENNReal.ofReal ((partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 /
            ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) ∂(volume.prod volume) := by
      congr 1; ext xy
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [hconv]
    have hliminf : ∀ xy : Space n × Space n,
        ENNReal.ofReal ((partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 /
          ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) =
        liminf (fun m => ENNReal.ofReal ((D m xy.1 - D m xy.2) ^ 2 /
          ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))) atTop := by
      intro xy
      have ht1 : Tendsto (fun m => (D m xy.1 - D m xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
          atTop (𝓝 ((partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))) :=
        (((hD_tend xy.1).sub (hD_tend xy.2)).pow 2).div_const _
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht1).liminf_eq.symm
    simp_rw [hliminf]
    have hfatou : ∫⁻ xy : Space n × Space n,
          liminf (fun m => ENNReal.ofReal ((D m xy.1 - D m xy.2) ^ 2 /
            ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))) atTop ∂(volume.prod volume) ≤
        liminf (fun m => ∫⁻ xy : Space n × Space n,
          ENNReal.ofReal ((D m xy.1 - D m xy.2) ^ 2 /
            ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) ∂(volume.prod volume)) atTop :=
      lintegral_liminf_le' fun m => (hD_en m).2.aemeasurable.ennreal_ofReal
    have hle_const : liminf (fun m => ∫⁻ xy : Space n × Space n,
          ENNReal.ofReal ((D m xy.1 - D m xy.2) ^ 2 /
            ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) ∂(volume.prod volume)) atTop ≤
        ENNReal.ofReal M_g := by
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hD_en m).2 (ae_of_all _ fun xy => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hbd (tSeq m) (htSeq_ne m)).2
    exact lt_of_le_of_lt (hfatou.trans hle_const) ENNReal.ofReal_lt_top
  exact ⟨⟨hmemLp, hg_int⟩, M_g, hMg_pos, fun t ht => (hbd t ht).2⟩

/-- Strong `L²` convergence of forward difference quotients of `Q` to `partialQ Q i`. -/
lemma partialQ_l2_tendsto {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q) (i : Fin n) :
    Tendsto (fun m : ℕ => ∫ x,
      ((Q (x + (1 / ((m : ℝ) + 1)) • EuclideanSpace.single i 1) - Q x) / (1 / ((m : ℝ) + 1)) -
        partialQ Q i x) ^ 2) atTop (𝓝 0) := by
  have hQ_en : HasEnergy s Q := hQ.1
  have hQ_sm : ContDiff ℝ ∞ Q := hQ.2.1
  have hdQ_en : HasEnergy s (partialQ Q i) :=
    (partialQ_hasEnergy_and_bounds hn hs0 hs1 h2sn hp1 hp2 hQ i).1
  let e : Space n := EuclideanSpace.single i 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let Qℂ : Lp (α := Space n) ℂ 2 volume := (memLp_ofReal_two hQ_en.1).toLp (fun x => (Q x : ℂ))
  let Qhat : Space n → ℂ := (fourierLp Qℂ : Space n → ℂ)
  have hQhat_meas : AEStronglyMeasurable Qhat volume := Lp.aestronglyMeasurable (fourierLp Qℂ)
  have hB_int : Integrable (fun ξ : Space n => ‖ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2) volume :=
    fourier_bootstrap hn hs0 hs1 h2sn hp1 hp2 hQ
  let tSeq (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have htSeq_pos : ∀ m : ℕ, 0 < tSeq m := fun m => by dsimp only [tSeq]; positivity
  have htSeq_ne : ∀ m : ℕ, tSeq m ≠ 0 := fun m => (htSeq_pos m).ne'
  let D (m : ℕ) (x : Space n) : ℝ := (Q (x + tSeq m • e) - Q x) / tSeq m
  have hD_en : ∀ m : ℕ, HasEnergy s (D m) := fun m => by
    have h1 := hasEnergy_smul (tSeq m)⁻¹
      (hasEnergy_sub (hasEnergy_comp_add_right (tSeq m • e) hQ_en) hQ_en)
    exact hasEnergy_congr_ae h1 (ae_of_all _ fun x => by simp [D, div_eq_inv_mul])
  -- Fourier multiplier φ_m(ξ) = (Real.fourierChar (t_m * ⟪e, ξ⟫) - 1) / t_m
  let mult (m : ℕ) (ξ : Space n) : ℂ :=
    ((Real.fourierChar (tSeq m * ⟪e, ξ⟫) : ℂ) - 1) / (tSeq m : ℂ)
  let multLim (ξ : Space n) : ℂ := ((2 * Real.pi * ⟪e, ξ⟫ : ℝ) : ℂ) * Complex.I
  have hmult_bd : ∀ m ξ, ‖mult m ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by
    intro m ξ
    dsimp only [mult]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (htSeq_pos m).le]
    have hsq : ‖(Real.fourierChar (tSeq m * ⟪e, ξ⟫) : ℂ) - 1‖ ^ 2 ≤
        (2 * Real.pi * tSeq m * ‖ξ‖) ^ 2 := by
      rw [norm_fourierChar_sub_one_sq]
      have h1 := Real.abs_sin_le_abs (x := Real.pi * (tSeq m * ⟪e, ξ⟫))
      have h2 : |⟪e, ξ⟫| ≤ ‖ξ‖ := by simpa [he_norm, one_mul] using abs_real_inner_le_norm e ξ
      have h3 : |Real.pi * (tSeq m * ⟪e, ξ⟫)| ≤ Real.pi * tSeq m * ‖ξ‖ := by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (htSeq_pos m), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (htSeq_pos m).le) Real.pi_pos.le
      have h4 := h1.trans h3
      nlinarith [sq_abs (Real.sin (Real.pi * (tSeq m * ⟪e, ξ⟫))),
        abs_nonneg (Real.sin (Real.pi * (tSeq m * ⟪e, ξ⟫)))]
    have hle : ‖(Real.fourierChar (tSeq m * ⟪e, ξ⟫) : ℂ) - 1‖ ≤ 2 * Real.pi * tSeq m * ‖ξ‖ := by
      nlinarith [norm_nonneg ((Real.fourierChar (tSeq m * ⟪e, ξ⟫) : ℂ) - 1),
        show 0 ≤ 2 * Real.pi * tSeq m * ‖ξ‖ by positivity]
    rw [div_le_iff₀ (htSeq_pos m)]
    linarith
  have hmultLim_bd : ∀ ξ, ‖multLim ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by
    intro ξ
    dsimp only [multLim]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h2 : |⟪e, ξ⟫| ≤ ‖ξ‖ := by simpa [he_norm, one_mul] using abs_real_inner_le_norm e ξ
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hmult_tend : ∀ ξ : Space n, Tendsto (fun m => mult m ξ) atTop (𝓝 (multLim ξ)) := by
    intro ξ
    let c : ℂ := ((2 * Real.pi * ⟪e, ξ⟫ : ℝ) : ℂ) * Complex.I
    have hderiv : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) c 0 := by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c 0 := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c
      simpa [mul_zero, Complex.exp_zero, mul_one] using h1.cexp
    have hslope := hderiv.tendsto_slope_zero_right
    have ht_tend : Tendsto tSeq atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall htSeq_pos⟩
      have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [Function.comp_def, tSeq, one_div] using tendsto_inv_atTop_zero.comp h1
    refine (hslope.comp ht_tend).congr fun m => ?_
    simp only [Function.comp_apply, zero_add, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Real.fourierChar_apply, mult]
    rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    have hexp : c * (tSeq m : ℂ) = ((2 * Real.pi * (tSeq m * ⟪e, ξ⟫) : ℝ) : ℂ) * Complex.I := by
      dsimp only [c]; push_cast; ring
    rw [hexp]
  -- Bound ∫ (D m - partialQ Q i)^2 ≤ ∫ ‖mult m ξ - multLim ξ‖^2 * ‖Qhat ξ‖^2 via Fatou + DCT
  have hle_fourier : ∀ m : ℕ,
      ∫ x, (D m x - partialQ Q i x) ^ 2 ≤
      ∫ ξ, ‖mult m ξ - multLim ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2 := by
    intro m
    have hdom_int : Integrable (fun ξ : Space n => 16 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2)) volume :=
      hB_int.const_mul (16 * Real.pi ^ 2)
    have hmult_cont : ∀ k : ℕ, Continuous (mult k) := fun k => by
      dsimp only [mult]
      exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_const.mul (continuous_const.inner continuous_id)))).sub continuous_const).div_const _
    have hmultLim_cont : Continuous multLim := by
      dsimp only [multLim]
      exact (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const
    have hdct_k : Tendsto (fun k : ℕ => ∫ ξ, ‖mult m ξ - mult k ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2)
        atTop (𝓝 (∫ ξ, ‖mult m ξ - multLim ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ξ => 16 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2))
        (fun k => (((hmult_cont m).sub (hmult_cont k)).norm.pow 2).aestronglyMeasurable.mul
          (hQhat_meas.norm.pow 2))
        hdom_int (fun k => ae_of_all _ fun ξ => ?_) (ae_of_all _ fun ξ => ?_)
      · rw [Real.norm_of_nonneg (by positivity)]
        have htri : ‖mult m ξ - mult k ξ‖ ≤ 4 * Real.pi * ‖ξ‖ := by
          calc ‖mult m ξ - mult k ξ‖ ≤ ‖mult m ξ‖ + ‖mult k ξ‖ := norm_sub_le _ _
            _ ≤ 2 * Real.pi * ‖ξ‖ + 2 * Real.pi * ‖ξ‖ := add_le_add (hmult_bd m ξ) (hmult_bd k ξ)
            _ = 4 * Real.pi * ‖ξ‖ := by ring
        have hsq : ‖mult m ξ - mult k ξ‖ ^ 2 ≤ 16 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) htri 2
          linarith [show (4 * Real.pi * ‖ξ‖) ^ 2 = 16 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by ring]
        nlinarith [sq_nonneg ‖Qhat ξ‖]
      · exact (((tendsto_const_nhds.sub (hmult_tend ξ)).norm).pow 2).mul_const _
    -- Fatou on x-side as k → ∞
    have hint_diff : Integrable (fun x => (D m x - partialQ Q i x) ^ 2) volume :=
      ((hD_en m).1.sub hdQ_en.1).integrable_sq
    have hliminf_x : ∀ x : Space n, ENNReal.ofReal ((D m x - partialQ Q i x) ^ 2) =
        liminf (fun k => ENNReal.ofReal ((D m x - D k x) ^ 2)) atTop := by
      intro x
      have ht : Tendsto (fun k => ENNReal.ofReal ((D m x - D k x) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((D m x - partialQ Q i x) ^ 2))) :=
        (ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (tendsto_diffQuot_partialQ hQ_sm i x))
      exact ht.liminf_eq.symm
    have hfatou : ENNReal.ofReal (∫ x, (D m x - partialQ Q i x) ^ 2) ≤
        liminf (fun k => ENNReal.ofReal (∫ x, (D m x - D k x) ^ 2)) atTop := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun x => sq_nonneg _)]
      simp_rw [hliminf_x]
      calc ∫⁻ x, liminf (fun k => ENNReal.ofReal ((D m x - D k x) ^ 2)) atTop
          ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal ((D m x - D k x) ^ 2)) atTop :=
            lintegral_liminf_le' fun k =>
              (((hD_en m).1.sub (hD_en k).1).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
        _ = liminf (fun k => ENNReal.ofReal (∫ x, (D m x - D k x) ^ 2)) atTop := by
            congr 1; ext k
            exact (ofReal_integral_eq_lintegral_ofReal
              ((hD_en m).1.sub (hD_en k).1).integrable_sq (ae_of_all _ fun x => sq_nonneg _)).symm
    have hlim_eq : liminf (fun k => ENNReal.ofReal (∫ x, (D m x - D k x) ^ 2)) atTop =
        ENNReal.ofReal (∫ ξ, ‖mult m ξ - multLim ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2) := by
      have heq_k : ∀ k : ℕ, ∫ x, (D m x - D k x) ^ 2 = ∫ ξ, ‖mult m ξ - mult k ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2 :=
        fun k => l2_diffQuot_sub_eq_fourier hQ_en.1 e (htSeq_ne m) (htSeq_ne k)
      simp_rw [heq_k]
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdct_k).liminf_eq
    rw [hlim_eq] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ξ => by positivity)).mp hfatou
  -- RHS → 0 as m → ∞ by DCT
  have hrhs_tend : Tendsto (fun m : ℕ => ∫ ξ, ‖mult m ξ - multLim ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Space n, (0 : ℝ) := by simp
    rw [h0]
    have hdom_int : Integrable (fun ξ : Space n => 16 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2)) volume :=
      hB_int.const_mul (16 * Real.pi ^ 2)
    have hmult_cont : ∀ m : ℕ, Continuous (mult m) := fun m => by
      dsimp only [mult]
      exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
        (continuous_const.mul (continuous_const.inner continuous_id)))).sub continuous_const).div_const _
    have hmultLim_cont : Continuous multLim := by
      dsimp only [multLim]
      exact (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const
    refine tendsto_integral_of_dominated_convergence
      (fun ξ => 16 * Real.pi ^ 2 * (‖ξ‖ ^ 2 * ‖Qhat ξ‖ ^ 2))
      (fun m => (((hmult_cont m).sub hmultLim_cont).norm.pow 2).aestronglyMeasurable.mul
        (hQhat_meas.norm.pow 2))
      hdom_int (fun m => ae_of_all _ fun ξ => ?_) (ae_of_all _ fun ξ => ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      have htri : ‖mult m ξ - multLim ξ‖ ≤ 4 * Real.pi * ‖ξ‖ := by
        calc ‖mult m ξ - multLim ξ‖ ≤ ‖mult m ξ‖ + ‖multLim ξ‖ := norm_sub_le _ _
          _ ≤ 2 * Real.pi * ‖ξ‖ + 2 * Real.pi * ‖ξ‖ := add_le_add (hmult_bd m ξ) (hmultLim_bd ξ)
          _ = 4 * Real.pi * ‖ξ‖ := by ring
      have hsq : ‖mult m ξ - multLim ξ‖ ^ 2 ≤ 16 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) htri 2
        linarith [show (4 * Real.pi * ‖ξ‖) ^ 2 = 16 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by ring]
      nlinarith [sq_nonneg ‖Qhat ξ‖]
    · have ht := (((hmult_tend ξ).sub (tendsto_const_nhds (x := multLim ξ))).norm.pow 2).mul_const
        (‖Qhat ξ‖ ^ 2)
      simpa using ht
  exact squeeze_zero (fun m => integral_nonneg fun x => sq_nonneg _) hle_fourier hrhs_tend

/-- Set-restricted Cauchy-Schwarz for the Gagliardo bilinear integrand. -/
lemma energy_abs_setIntegral_le_sqrt {n : ℕ} {s : ℝ} {w φ : Space n → ℝ}
    (hw : HasEnergy s w) (hφ : HasEnergy s φ)
    {S : Set (Space n × Space n)} (hS : MeasurableSet S) :
    ∫ xy in S, |((w xy.1 - w xy.2) * (φ xy.1 - φ xy.2)) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)|
      ∂(volume.prod volume) ≤
    Real.sqrt (∫ xy in S, (w xy.1 - w xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
      ∂(volume.prod volume)) *
    Real.sqrt (∫ xy in S, (φ xy.1 - φ xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
      ∂(volume.prod volume)) := by
  let H (xy : Space n × Space n) : ℝ :=
    ((w xy.1 - w xy.2) * (φ xy.1 - φ xy.2)) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
  let Gw (xy : Space n × Space n) : ℝ :=
    (w xy.1 - w xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
  let Gφ (xy : Space n × Space n) : ℝ :=
    (φ xy.1 - φ xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
  have hH_int : Integrable H (volume.prod volume) := energy_integrable hw hφ
  let a := ∫ xy in S, Gw xy ∂(volume.prod volume)
  let b := ∫ xy in S, Gφ xy ∂(volume.prod volume)
  have ha_nn : 0 ≤ a := setIntegral_nonneg hS fun xy _ => by dsimp [Gw]; positivity
  have hb_nn : 0 ≤ b := setIntegral_nonneg hS fun xy _ => by dsimp [Gφ]; positivity
  have hab_bound : ∀ t : ℝ, 0 < t →
      ∫ xy in S, |H xy| ∂(volume.prod volume) ≤ (t / 2) * a + (1 / (2 * t)) * b := by
    intro t ht
    have hiL : IntegrableOn (fun xy => |H xy|) S (volume.prod volume) := hH_int.norm.integrableOn
    have hiR1 : IntegrableOn (fun xy => (t / 2) * Gw xy) S (volume.prod volume) :=
      (hw.2.const_mul (t / 2)).integrableOn
    have hiR2 : IntegrableOn (fun xy => (1 / (2 * t)) * Gφ xy) S (volume.prod volume) :=
      (hφ.2.const_mul (1 / (2 * t))).integrableOn
    calc ∫ xy in S, |H xy| ∂(volume.prod volume)
        ≤ ∫ xy in S, ((t / 2) * Gw xy + (1 / (2 * t)) * Gφ xy) ∂(volume.prod volume) := by
          refine setIntegral_mono_on hiL (hiR1.add hiR2) hS fun xy _ => ?_
          dsimp only [H, Gw, Gφ]
          rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_mul]
          have hamgm : |w xy.1 - w xy.2| * |φ xy.1 - φ xy.2| ≤
              (t / 2) * (w xy.1 - w xy.2) ^ 2 + (1 / (2 * t)) * (φ xy.1 - φ xy.2) ^ 2 := by
            have h0 : 0 ≤ (t * |w xy.1 - w xy.2| - |φ xy.1 - φ xy.2|) ^ 2 := sq_nonneg _
            have hsq1 : |w xy.1 - w xy.2| ^ 2 = (w xy.1 - w xy.2) ^ 2 := sq_abs _
            have hsq2 : |φ xy.1 - φ xy.2| ^ 2 = (φ xy.1 - φ xy.2) ^ 2 := sq_abs _
            have h2t : 0 < 2 * t := by positivity
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
            have hmul : 2 * t * (|w xy.1 - w xy.2| * |φ xy.1 - φ xy.2|) ≤
                t ^ 2 * (w xy.1 - w xy.2) ^ 2 + (φ xy.1 - φ xy.2) ^ 2 := by nlinarith
            have hdiv2 := div_le_div_of_nonneg_right hmul h2t.le
            have hL : 2 * t * (|w xy.1 - w xy.2| * |φ xy.1 - φ xy.2|) / (2 * t) =
                |w xy.1 - w xy.2| * |φ xy.1 - φ xy.2| := by field_simp [ht.ne']
            have hR : (t ^ 2 * (w xy.1 - w xy.2) ^ 2 + (φ xy.1 - φ xy.2) ^ 2) / (2 * t) =
                t * (w xy.1 - w xy.2) ^ 2 / 2 + 1 * (φ xy.1 - φ xy.2) ^ 2 / (2 * t) := by
              field_simp [ht.ne']
            linarith
          have hd := Real.rpow_nonneg (norm_nonneg (xy.1 - xy.2)) ((n : ℝ) + 2 * s)
          have hdiv := div_le_div_of_nonneg_right hamgm hd
          linarith [show ((t / 2) * (w xy.1 - w xy.2) ^ 2 + (1 / (2 * t)) * (φ xy.1 - φ xy.2) ^ 2) /
              ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) =
              (t / 2) * ((w xy.1 - w xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) +
              (1 / (2 * t)) * ((φ xy.1 - φ xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) by ring]
      _ = (t / 2) * a + (1 / (2 * t)) * b := by
          rw [integral_add hiR1 hiR2, integral_const_mul, integral_const_mul]
  by_cases ha0 : a = 0
  · have hle0 : ∫ xy in S, |H xy| ∂(volume.prod volume) ≤ 0 := by
      refine le_of_forall_pos_le_add fun r hr => ?_
      rw [zero_add]
      let t := (b + 1) / (2 * r)
      have ht : 0 < t := div_pos (by linarith) (mul_pos two_pos hr)
      have h1 := hab_bound t ht
      rw [ha0, mul_zero, zero_add] at h1
      have h2 : (1 / (2 * t)) * b ≤ r := by
        dsimp only [t]; field_simp [hr.ne', (show b + 1 ≠ 0 by linarith)]; linarith
      linarith
    have hnn : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
    linarith
  · by_cases hb0 : b = 0
    · have hle0 : ∫ xy in S, |H xy| ∂(volume.prod volume) ≤ 0 := by
        refine le_of_forall_pos_le_add fun r hr => ?_
        rw [zero_add]
        let t := 2 * r / (a + 1)
        have ht : 0 < t := div_pos (mul_pos two_pos hr) (by linarith)
        have h1 := hab_bound t ht
        rw [hb0, mul_zero, add_zero] at h1
        have h2 : (t / 2) * a ≤ r := by
          dsimp only [t]; field_simp [(show a + 1 ≠ 0 by linarith)]; linarith
        linarith
      have hnn : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      let t := Real.sqrt b / Real.sqrt a
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hb_pos) (Real.sqrt_pos.mpr ha_pos)
      have h1 := hab_bound t ht
      have heq : (t / 2) * a + (1 / (2 * t)) * b = Real.sqrt a * Real.sqrt b := by
        dsimp only [t]
        have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha_nn
        have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb_nn
        have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
        field_simp [hsa, hsb]; nlinarith
      linarith

/-- If `w_m` has uniformly bounded Gagliardo seminorm and `‖w_m‖_{L²} → 0`, then `energy s (w_m) φ → 0`. -/
lemma energy_tendsto_zero_of_l2_tendsto_gagliardo_bdd {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {w : ℕ → Space n → ℝ} {φ : Space n → ℝ}
    (hw_en : ∀ m, HasEnergy s (w m)) (hφ_en : HasEnergy s φ)
    {M_w : ℝ} (hMw_pos : 0 < M_w) (hMw_bd : ∀ m, gagliardo s (w m) ≤ M_w)
    (hl2 : Tendsto (fun m => ∫ x, (w m x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun m => energy s (w m) φ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c0 : ℝ := normalization n s / 2
  have hc0_pos : 0 < c0 := div_pos (normalization_pos hs0 hs1) two_pos
  let Gφ (xy : Space n × Space n) : ℝ :=
    (φ xy.1 - φ xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
  have hGφ_int : Integrable Gφ (volume.prod volume) := hφ_en.2
  have htail_tend : Tendsto (fun k : ℕ =>
      ∫ xy in {xy : Space n × Space n | ‖xy.1 - xy.2‖ < 1 / ((k : ℝ) + 1)},
        Gφ xy ∂(volume.prod volume)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Space n × Space n, (0 : ℝ) ∂(volume.prod volume) := by simp
    rw [h0]
    let S (k : ℕ) : Set (Space n × Space n) := {xy | ‖xy.1 - xy.2‖ < 1 / ((k : ℝ) + 1)}
    have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k =>
      (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_snd)) continuous_const).measurableSet
    have heq_ind : ∀ k : ℕ, (∫ xy in S k, Gφ xy ∂(volume.prod volume)) =
        ∫ xy : Space n × Space n, (S k).indicator Gφ xy ∂(volume.prod volume) := fun k =>
      (integral_indicator (hS_meas k)).symm
    change Tendsto (fun k : ℕ => ∫ xy in S k, Gφ xy ∂(volume.prod volume)) atTop _
    simp_rw [heq_ind]
    refine tendsto_integral_of_dominated_convergence Gφ
      (fun k => hGφ_int.aestronglyMeasurable.indicator (hS_meas k))
      hGφ_int (fun k => ae_of_all _ fun xy => ?_) (ae_of_all _ fun xy => ?_)
    · by_cases hmem : xy ∈ S k
      · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (show 0 ≤ Gφ xy by dsimp [Gφ]; positivity)]
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        dsimp [Gφ]; positivity
    · by_cases hdiag : xy.1 = xy.2
      · have hG0 : Gφ xy = 0 := by simp [Gφ, hdiag]
        have h0seq : (fun k : ℕ => (S k).indicator Gφ xy) = fun _ => 0 := by
          ext k; by_cases hmem : xy ∈ S k
          · rw [Set.indicator_of_mem hmem, hG0]
          · rw [Set.indicator_of_notMem hmem]
        rw [h0seq]; exact tendsto_const_nhds
      · have hpos : 0 < ‖xy.1 - xy.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hdiag)
        obtain ⟨K, hK⟩ := exists_nat_gt (1 / ‖xy.1 - xy.2‖)
        refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => ?_
        have hnot : xy ∉ S k := by
          change ¬ (‖xy.1 - xy.2‖ < 1 / ((k : ℝ) + 1))
          rw [not_lt, div_le_iff₀ (by positivity)]
          have h1 : 1 / ‖xy.1 - xy.2‖ < (k : ℝ) + 1 :=
            lt_of_lt_of_le hK (by linarith [Nat.cast_le (α := ℝ).mpr hk])
          have h2 := (div_lt_iff₀ hpos).mp h1
          linarith
        rw [Set.indicator_of_notMem hnot]
  have hη_pos : 0 < (ε / (4 * c0 * Real.sqrt M_w)) ^ 2 := by positivity
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp htail_tend) _ hη_pos
  let δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let A : Set (Space n × Space n) := {xy | ‖xy.1 - xy.2‖ < δ}
  have hA_meas : MeasurableSet A :=
    (isOpen_lt (continuous_norm.comp (continuous_fst.sub continuous_snd)) continuous_const).measurableSet
  have htail_bd : ∫ xy in A, Gφ xy ∂(volume.prod volume) ≤ (ε / (4 * c0 * Real.sqrt M_w)) ^ 2 := by
    have h1 := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hA_meas fun xy _ =>
      by dsimp only [Gφ]; positivity)] at h1
    exact h1.le
  have hKδ_int : IntegrableOn (fun z : Space n => ‖z‖ ^ (-((n : ℝ) + 2 * s)))
      (Metric.ball (0 : Space n) δ)ᶜ volume :=
    integrableOn_norm_rpow_compl_ball hn (R := δ) (α := -((n : ℝ) + 2 * s)) (by linarith) hδ_pos
  let Kδ : ℝ := ∫ z in (Metric.ball (0 : Space n) δ)ᶜ, ‖z‖ ^ (-((n : ℝ) + 2 * s))
  have hKδ_nn : 0 ≤ Kδ := setIntegral_nonneg measurableSet_ball.compl
    fun z _ => Real.rpow_nonneg (norm_nonneg _) _
  let C_far : ℝ := 4 * (Kδ + 1) * (gagliardo s φ + 1)
  have hCfar_pos : 0 < C_far :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith [gagliardo_nonneg s φ])
  have hγ_pos : 0 < (ε / (4 * c0)) ^ 2 / C_far :=
    div_pos (sq_pos_of_pos (div_pos hε (mul_pos (by norm_num) hc0_pos))) hCfar_pos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hl2) _ hγ_pos
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero]
  let wm := w m
  have hwm_en : HasEnergy s wm := hw_en m
  let H (xy : Space n × Space n) : ℝ :=
    ((wm xy.1 - wm xy.2) * (φ xy.1 - φ xy.2)) / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
  have hH_int : Integrable H (volume.prod volume) := energy_integrable hwm_en hφ_en
  have hE_abs : |energy s wm φ| ≤
      c0 * ((∫ xy in A, |H xy| ∂(volume.prod volume)) +
        ∫ xy in Aᶜ, |H xy| ∂(volume.prod volume)) := by
    have h1 : energy s wm φ = c0 * ((∫ xy in A, H xy ∂(volume.prod volume)) +
        ∫ xy in Aᶜ, H xy ∂(volume.prod volume)) := by
      unfold energy; dsimp only [c0, H]
      rw [integral_add_compl hA_meas hH_int]
    rw [h1, abs_mul, abs_of_pos hc0_pos]
    refine mul_le_mul_of_nonneg_left ?_ hc0_pos.le
    calc |(∫ xy in A, H xy ∂(volume.prod volume)) + ∫ xy in Aᶜ, H xy ∂(volume.prod volume)|
        ≤ |∫ xy in A, H xy ∂(volume.prod volume)| + |∫ xy in Aᶜ, H xy ∂(volume.prod volume)| :=
          abs_add_le _ _
      _ ≤ (∫ xy in A, |H xy| ∂(volume.prod volume)) + ∫ xy in Aᶜ, |H xy| ∂(volume.prod volume) :=
          add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
  have hA_bd : c0 * ∫ xy in A, |H xy| ∂(volume.prod volume) < ε / 2 := by
    have h1 := energy_abs_setIntegral_le_sqrt hwm_en hφ_en hA_meas
    have hgw_A : ∫ xy in A, (wm xy.1 - wm xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
        ∂(volume.prod volume) ≤ M_w :=
      (setIntegral_le_integral hwm_en.2 (ae_of_all _ fun xy => by positivity)).trans (hMw_bd m)
    have hsq1 : Real.sqrt (∫ xy in A, (wm xy.1 - wm xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
        ∂(volume.prod volume)) ≤ Real.sqrt M_w := Real.sqrt_le_sqrt hgw_A
    have hsq2 : Real.sqrt (∫ xy in A, Gφ xy ∂(volume.prod volume)) ≤
        ε / (4 * c0 * Real.sqrt M_w) := by
      have := Real.sqrt_le_sqrt htail_bd
      rwa [Real.sqrt_sq (by positivity)] at this
    have hmul : c0 * ∫ xy in A, |H xy| ∂(volume.prod volume) ≤ ε / 4 := by
      calc c0 * ∫ xy in A, |H xy| ∂(volume.prod volume)
          ≤ c0 * (Real.sqrt M_w * (ε / (4 * c0 * Real.sqrt M_w))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul hsq1 hsq2
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hc0_pos.le
        _ = ε / 4 := by field_simp [hc0_pos.ne', (Real.sqrt_pos.mpr hMw_pos).ne']
    linarith
  have hAc_w_bd : ∫ xy in Aᶜ, (wm xy.1 - wm xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
      ∂(volume.prod volume) ≤ 4 * Kδ * ∫ x, (wm x) ^ 2 := by
    let fK (z : Space n) : ℝ := (Metric.ball (0 : Space n) δ)ᶜ.indicator
      (fun z => ‖z‖ ^ (-((n : ℝ) + 2 * s))) z
    have hfK_int : Integrable fK volume :=
      (integrable_indicator_iff measurableSet_ball.compl).mpr hKδ_int
    have hfK_eq : ∫ z, fK z = Kδ := integral_indicator measurableSet_ball.compl
    let e_sh : Space n × Space n ≃ᵐ Space n × Space n :=
      { toFun := fun xz => (xz.1 + xz.2, xz.1)
        invFun := fun xy => (xy.2, xy.1 - xy.2)
        left_inv := fun ⟨x, z⟩ => by simp
        right_inv := fun ⟨x, y⟩ => by simp
        measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_fst
        measurable_invFun := measurable_snd.prodMk (measurable_fst.sub measurable_snd) }
    have hmp_sh : MeasurePreserving e_sh (volume.prod volume) (volume.prod volume) := by
      refine ⟨e_sh.measurable, ?_⟩
      ext t ht
      rw [Measure.map_apply e_sh.measurable ht]
      have h1 : (volume.prod volume) (e_sh ⁻¹' t) =
          ∫⁻ x : Space n, volume {z : Space n | (x + z, x) ∈ t} := by
        rw [Measure.prod_apply (e_sh.measurable ht)]; rfl
      have h2 : (volume.prod volume) t = ∫⁻ y : Space n, volume {x : Space n | (x, y) ∈ t} :=
        Measure.prod_apply_symm ht
      rw [h1, h2]
      congr 1; ext x
      exact (measurePreserving_add_left volume x).measure_preimage
        (ht.preimage measurable_prodMk_right).nullMeasurableSet
    have hI1 : Integrable (fun xy : Space n × Space n =>
        (wm xy.2) ^ 2 * fK (xy.1 - xy.2)) (volume.prod volume) := by
      have hprod := hwm_en.1.integrable_sq.mul_prod hfK_int
      exact (hmp_sh.integrable_comp_emb e_sh.measurableEmbedding).mp
        (by simpa [e_sh, Function.comp_def] using hprod)
    have hI1_val : ∫ xy : Space n × Space n, (wm xy.2) ^ 2 * fK (xy.1 - xy.2)
        ∂(volume.prod volume) = (∫ x, (wm x) ^ 2) * Kδ := by
      have hcomp := hmp_sh.integral_comp e_sh.measurableEmbedding
        (fun xy : Space n × Space n => (wm xy.2) ^ 2 * fK (xy.1 - xy.2))
      rw [← hcomp]
      simpa [e_sh, hfK_eq] using
        integral_prod_mul (μ := (volume : Measure (Space n))) (ν := (volume : Measure (Space n)))
          (fun x => (wm x) ^ 2) fK
    have hI2 : Integrable (fun xy : Space n × Space n =>
        (wm xy.1) ^ 2 * fK (xy.1 - xy.2)) (volume.prod volume) := by
      have hsw := (Measure.measurePreserving_swap (μ := (volume : Measure (Space n)))
        (ν := (volume : Measure (Space n)))).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding
        (g := fun xy : Space n × Space n => (wm xy.1) ^ 2 * fK (xy.1 - xy.2))
      refine hsw.mp ?_
      refine hI1.congr (ae_of_all _ fun ⟨x, y⟩ => ?_)
      simp only [Function.comp_apply, Prod.swap_prod_mk, fK, Set.indicator,
        Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_sub_rev]
    have hI2_val : ∫ xy : Space n × Space n, (wm xy.1) ^ 2 * fK (xy.1 - xy.2)
        ∂(volume.prod volume) = (∫ x, (wm x) ^ 2) * Kδ := by
      have hsw := (Measure.measurePreserving_swap (μ := (volume : Measure (Space n)))
        (ν := (volume : Measure (Space n)))).integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding
        (fun xy : Space n × Space n => (wm xy.1) ^ 2 * fK (xy.1 - xy.2))
      rw [← hsw, ← hI1_val]
      congr 1; ext ⟨x, y⟩
      simp only [Prod.swap_prod_mk, fK, Set.indicator,
        Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, norm_sub_rev]
    rw [← integral_indicator hA_meas.compl]
    calc ∫ xy : Space n × Space n, Aᶜ.indicator
          (fun xy => (wm xy.1 - wm xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) xy
          ∂(volume.prod volume)
        ≤ ∫ xy : Space n × Space n, 2 * ((wm xy.1) ^ 2 * fK (xy.1 - xy.2) +
            (wm xy.2) ^ 2 * fK (xy.1 - xy.2)) ∂(volume.prod volume) := by
          refine integral_mono (hwm_en.2.indicator hA_meas.compl) ((hI2.add hI1).const_mul 2) fun xy => ?_
          by_cases hmem : xy ∈ Aᶜ
          · rw [Set.indicator_of_mem hmem]
            have hmemB : xy.1 - xy.2 ∈ (Metric.ball (0 : Space n) δ)ᶜ := by
              simpa [A, Metric.mem_ball, dist_zero_right] using hmem
            have hfK_val : fK (xy.1 - xy.2) = (‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹ := by
              dsimp only [fK]
              rw [Set.indicator_of_mem hmemB, Real.rpow_neg (norm_nonneg _)]
            rw [hfK_val, div_eq_mul_inv]
            have hsq : (wm xy.1 - wm xy.2) ^ 2 ≤ 2 * ((wm xy.1) ^ 2 + (wm xy.2) ^ 2) := by
              have : 0 ≤ (wm xy.1 + wm xy.2) ^ 2 := sq_nonneg _
              nlinarith
            have hd := inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg (xy.1 - xy.2)) ((n : ℝ) + 2 * s))
            have := mul_le_mul_of_nonneg_right hsq hd
            linarith
          · rw [Set.indicator_of_notMem hmem]
            have hfK_nn : 0 ≤ fK (xy.1 - xy.2) := by
              by_cases hb : xy.1 - xy.2 ∈ (Metric.ball (0 : Space n) δ)ᶜ
              · simp [fK, Set.indicator_of_mem hb, Real.rpow_nonneg (norm_nonneg _)]
              · simp [fK, Set.indicator_of_notMem hb]
            positivity
      _ = 2 * ((∫ xy, (wm xy.1) ^ 2 * fK (xy.1 - xy.2) ∂(volume.prod volume)) +
            ∫ xy, (wm xy.2) ^ 2 * fK (xy.1 - xy.2) ∂(volume.prod volume)) := by
          rw [integral_const_mul, integral_add hI2 hI1]
      _ = 4 * Kδ * ∫ x, (wm x) ^ 2 := by rw [hI2_val, hI1_val]; ring
  have hAc_bd : c0 * ∫ xy in Aᶜ, |H xy| ∂(volume.prod volume) < ε / 2 := by
    have h1 := energy_abs_setIntegral_le_sqrt hwm_en hφ_en hA_meas.compl
    have hw_l2_lt : ∫ x, (wm x) ^ 2 < (ε / (4 * c0)) ^ 2 / C_far := by
      have hNm := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)] at hNm
      exact hNm
    have hprod_le : (∫ xy in Aᶜ, (wm xy.1 - wm xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
          ∂(volume.prod volume)) * (∫ xy in Aᶜ, Gφ xy ∂(volume.prod volume)) ≤
        (ε / (4 * c0)) ^ 2 := by
      have hφ_le : ∫ xy in Aᶜ, Gφ xy ∂(volume.prod volume) ≤ gagliardo s φ :=
        setIntegral_le_integral hGφ_int (ae_of_all _ fun xy => by dsimp [Gφ]; positivity)
      have hnn2 : 0 ≤ ∫ xy in Aᶜ, Gφ xy ∂(volume.prod volume) :=
        setIntegral_nonneg hA_meas.compl fun xy _ => by dsimp [Gφ]; positivity
      calc (∫ xy in Aᶜ, (wm xy.1 - wm xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
            ∂(volume.prod volume)) * (∫ xy in Aᶜ, Gφ xy ∂(volume.prod volume))
          ≤ (4 * Kδ * ∫ x, (wm x) ^ 2) * gagliardo s φ :=
            mul_le_mul hAc_w_bd hφ_le hnn2 (by positivity)
        _ ≤ (4 * (Kδ + 1) * ∫ x, (wm x) ^ 2) * (gagliardo s φ + 1) := by
            have hnn_w : 0 ≤ ∫ x, (wm x) ^ 2 := integral_nonneg fun x => sq_nonneg _
            have hnn_g := gagliardo_nonneg s φ
            nlinarith
        _ = C_far * ∫ x, (wm x) ^ 2 := by dsimp only [C_far]; ring
        _ ≤ C_far * ((ε / (4 * c0)) ^ 2 / C_far) :=
            mul_le_mul_of_nonneg_left hw_l2_lt.le hCfar_pos.le
        _ = (ε / (4 * c0)) ^ 2 := by field_simp [hCfar_pos.ne']
    have hsq : Real.sqrt (∫ xy in Aᶜ, (wm xy.1 - wm xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
          ∂(volume.prod volume)) *
        Real.sqrt (∫ xy in Aᶜ, Gφ xy ∂(volume.prod volume)) ≤ ε / (4 * c0) := by
      rw [← Real.sqrt_mul (setIntegral_nonneg hA_meas.compl fun xy _ => by positivity)]
      have := Real.sqrt_le_sqrt hprod_le
      rwa [Real.sqrt_sq (by positivity)] at this
    have hmul : c0 * ∫ xy in Aᶜ, |H xy| ∂(volume.prod volume) ≤ ε / 4 := by
      calc c0 * ∫ xy in Aᶜ, |H xy| ∂(volume.prod volume)
          ≤ c0 * (ε / (4 * c0)) := mul_le_mul_of_nonneg_left (h1.trans hsq) hc0_pos.le
        _ = ε / 4 := by field_simp [hc0_pos.ne']
    linarith
  linarith

/-- Every partial derivative `∂_i Q` lies in the weak kernel of `linearized s p Q`. -/
lemma partialQ_ker {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q) (i : Fin n) :
    ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      linearized s p Q (partialQ Q i) φ = 0 := by
  have hQ_en : HasEnergy s Q := hQ.1
  have hQ_sm : ContDiff ℝ ∞ Q := hQ.2.1
  have hQ_pos : ∀ x, 0 < Q x := hQ.2.2.1
  have hQ_pde := hQ.2.2.2.2.1
  obtain ⟨hdQ_en, M_g, hMg_pos, hMg_bd⟩ := partialQ_hasEnergy_and_bounds hn hs0 hs1 h2sn hp1 hp2 hQ i
  let e : Space n := EuclideanSpace.single i 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let tSeq (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  have htSeq_pos : ∀ m : ℕ, 0 < tSeq m := fun m => by dsimp only [tSeq]; positivity
  have htSeq_ne : ∀ m : ℕ, tSeq m ≠ 0 := fun m => (htSeq_pos m).ne'
  have htSeq_le1 : ∀ m : ℕ, tSeq m ≤ 1 := fun m => by
    dsimp only [tSeq]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let D (m : ℕ) (x : Space n) : ℝ := (Q (x + tSeq m • e) - Q x) / tSeq m
  have hD_en : ∀ m : ℕ, HasEnergy s (D m) := fun m => by
    have h1 := hasEnergy_smul (tSeq m)⁻¹
      (hasEnergy_sub (hasEnergy_comp_add_right (tSeq m • e) hQ_en) hQ_en)
    exact hasEnergy_congr_ae h1 (ae_of_all _ fun x => by simp [D, div_eq_inv_mul])
  intro φ hφ_sm hφ_supp
  have hφ_en : HasEnergy s φ := hasEnergy_of_contDiff_hasCompactSupport hn hs0 hs1 hφ_sm hφ_supp
  -- Exact identity for difference quotients
  have hdiff_pde : ∀ m : ℕ,
      energy s (D m) φ +
        ∫ x, (D m x - (Q (x + tSeq m • e) ^ p - Q x ^ p) / tSeq m) * φ x = 0 := by
    intro m
    let h := tSeq m • e
    let ψ : Space n → ℝ := fun x => φ (x - h)
    have hψ_sm : ContDiff ℝ ∞ ψ := hφ_sm.comp (contDiff_id.sub contDiff_const)
    have hψ_supp : HasCompactSupport ψ := hφ_supp.comp_homeomorph (Homeomorph.subRight h)
    have hpde1 := hQ_pde φ hφ_sm hφ_supp
    have hpde2 : energy s (fun x => Q (x + h)) φ + ∫ x, (Q (x + h) - Q (x + h) ^ p) * φ x = 0 := by
      have hE : energy s (fun x => Q (x + h)) φ = energy s Q ψ := by
        have hφ_eq : φ = fun x => ψ (x + h) := by ext x; simp [ψ]
        rw [hφ_eq]; exact energy_comp_add_right s h Q ψ
      have hI : ∫ x, (Q (x + h) - Q (x + h) ^ p) * φ x = ∫ x, (Q x - Q x ^ p) * ψ x := by
        have heq : (fun x => (Q (x + h) - Q (x + h) ^ p) * φ x) =
            fun x => (Q (x + h) - Q (x + h) ^ p) * ψ (x + h) := by ext x; simp [ψ]
        rw [heq]; exact integral_add_right_eq_self (fun x => (Q x - Q x ^ p) * ψ x) h
      rw [hE, hI]; exact hQ_pde ψ hψ_sm hψ_supp
    have hE_D : energy s (D m) φ = (tSeq m)⁻¹ * (energy s (fun x => Q (x + h)) φ - energy s Q φ) := by
      have hD_eq : D m = (tSeq m)⁻¹ • ((fun x => Q (x + h)) - Q) := by
        ext x; simp [D, h, div_eq_inv_mul]
      rw [hD_eq, energy_smul_left,
        energy_sub_left (hasEnergy_comp_add_right h hQ_en) hQ_en hφ_en]
    have hi1 : Integrable (fun x => (Q x - Q x ^ p) * φ x) volume := by
      have hcont : Continuous (fun x => (Q x - Q x ^ p) * φ x) :=
        (hQ_sm.continuous.sub (hQ_sm.continuous.rpow_const fun x => Or.inl (hQ_pos x).ne')).mul
          hφ_sm.continuous
      exact hcont.integrable_of_hasCompactSupport (hφ_supp.mul_left)
    have hi2 : Integrable (fun x => (Q (x + h) - Q (x + h) ^ p) * φ x) volume := by
      have hcont : Continuous (fun x => (Q (x + h) - Q (x + h) ^ p) * φ x) :=
        ((hQ_sm.continuous.comp (continuous_id.add continuous_const)).sub
          ((hQ_sm.continuous.comp (continuous_id.add continuous_const)).rpow_const
            fun x => Or.inl (hQ_pos (x + h)).ne')).mul hφ_sm.continuous
      exact hcont.integrable_of_hasCompactSupport (hφ_supp.mul_left)
    have hI_D : ∫ x, (D m x - (Q (x + h) ^ p - Q x ^ p) / tSeq m) * φ x =
        (tSeq m)⁻¹ * ((∫ x, (Q (x + h) - Q (x + h) ^ p) * φ x) -
          ∫ x, (Q x - Q x ^ p) * φ x) := by
      rw [← integral_sub hi2 hi1, ← integral_const_mul]
      congr 1; ext x; dsimp only [D, h]; field_simp [htSeq_ne m]; ring
    rw [hE_D, hI_D]
    have hsub0 : (energy s (fun x => Q (x + h)) φ - energy s Q φ) +
        ((∫ x, (Q (x + h) - Q (x + h) ^ p) * φ x) - ∫ x, (Q x - Q x ^ p) * φ x) = 0 := by
      linarith
    calc (tSeq m)⁻¹ * (energy s (fun x => Q (x + h)) φ - energy s Q φ) +
          (tSeq m)⁻¹ * ((∫ x, (Q (x + h) - Q (x + h) ^ p) * φ x) - ∫ x, (Q x - Q x ^ p) * φ x)
        = (tSeq m)⁻¹ * ((energy s (fun x => Q (x + h)) φ - energy s Q φ) +
          ((∫ x, (Q (x + h) - Q (x + h) ^ p) * φ x) - ∫ x, (Q x - Q x ^ p) * φ x)) := by ring
      _ = 0 := by rw [hsub0, mul_zero]
  -- Part A: energy s (D m) φ → energy s (partialQ Q i) φ
  have hE_tend : Tendsto (fun m : ℕ => energy s (D m) φ) atTop (𝓝 (energy s (partialQ Q i) φ)) := by
    let w (m : ℕ) : Space n → ℝ := D m - partialQ Q i
    have hw_en : ∀ m, HasEnergy s (w m) := fun m => hasEnergy_sub (hD_en m) hdQ_en
    let M_w : ℝ := 2 * (M_g + gagliardo s (partialQ Q i)) + 1
    have hMw_pos : 0 < M_w := by dsimp only [M_w]; linarith [gagliardo_nonneg s (partialQ Q i)]
    have hMw_bd : ∀ m, gagliardo s (w m) ≤ M_w := by
      intro m
      have h1 : gagliardo s (w m) ≤ 2 * (gagliardo s (D m) + gagliardo s (partialQ Q i)) := by
        unfold gagliardo
        have hiR : Integrable (fun xy : Space n × Space n =>
            2 * ((D m xy.1 - D m xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) +
              (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)))
            (volume.prod volume) := ((hD_en m).2.add hdQ_en.2).const_mul 2
        calc ∫ xy, (w m xy.1 - w m xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) ∂(volume.prod volume)
            ≤ ∫ xy, 2 * ((D m xy.1 - D m xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) +
                (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
                ∂(volume.prod volume) := by
              refine integral_mono (hw_en m).2 hiR fun xy => ?_
              have hsq : (w m xy.1 - w m xy.2) ^ 2 ≤
                  2 * ((D m xy.1 - D m xy.2) ^ 2 + (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2) := by
                have h0 : 0 ≤ ((D m xy.1 - D m xy.2) + (partialQ Q i xy.1 - partialQ Q i xy.2)) ^ 2 :=
                  sq_nonneg _
                have heq : w m xy.1 - w m xy.2 = (D m xy.1 - D m xy.2) -
                    (partialQ Q i xy.1 - partialQ Q i xy.2) := by
                  simp only [w, Pi.sub_apply]; ring
                rw [heq]; nlinarith
              have hd := Real.rpow_nonneg (norm_nonneg (xy.1 - xy.2)) ((n : ℝ) + 2 * s)
              have := div_le_div_of_nonneg_right hsq hd
              linarith [show 2 * ((D m xy.1 - D m xy.2) ^ 2 + (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2) /
                  ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) =
                  2 * ((D m xy.1 - D m xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) +
                    (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) by ring]
          _ = 2 * ((∫ xy, (D m xy.1 - D m xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
                ∂(volume.prod volume)) +
              ∫ xy, (partialQ Q i xy.1 - partialQ Q i xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)
                ∂(volume.prod volume)) := by
              rw [integral_const_mul, integral_add (hD_en m).2 hdQ_en.2]
      have h2 := hMg_bd (tSeq m) (htSeq_ne m)
      dsimp only [M_w]; linarith
    have hw_tend : Tendsto (fun m => energy s (w m) φ) atTop (𝓝 0) :=
      energy_tendsto_zero_of_l2_tendsto_gagliardo_bdd hn hs0 hs1 hw_en hφ_en hMw_pos hMw_bd
        (partialQ_l2_tendsto hn hs0 hs1 h2sn hp1 hp2 hQ i)
    have heq : (fun m => energy s (D m) φ) = fun m => energy s (w m) φ + energy s (partialQ Q i) φ := by
      ext m; dsimp only [w]; linarith [energy_sub_left (hD_en m) hdQ_en hφ_en]
    rw [heq]
    simpa using hw_tend.add tendsto_const_nhds
  -- Part B: potential term converges by DCT on compact tsupport φ
  have hP_tend : Tendsto (fun m : ℕ =>
      ∫ x, (D m x - (Q (x + tSeq m • e) ^ p - Q x ^ p) / tSeq m) * φ x)
      atTop (𝓝 (∫ x, (1 - p * Q x ^ (p - 1)) * partialQ Q i x * φ x)) := by
    obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Metric.closedBall (0 : Space n) R := by
      obtain ⟨R0, hR0⟩ := hφ_supp.isBounded.subset_closedBall (0 : Space n)
      exact ⟨max R0 1, by positivity, hR0.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
    let K' : Set (Space n) := Metric.closedBall (0 : Space n) (R + 2)
    have hK'_comp : IsCompact K' := isCompact_closedBall _ _
    have hK'_conv : Convex ℝ K' := convex_closedBall _ _
    have hQp_sm : ContDiff ℝ 1 (fun x => Q x ^ p) :=
      hQ_sm.of_le (by simp) |>.rpow_const_of_ne (fun x => (hQ_pos x).ne')
    obtain ⟨L1, hL1⟩ := hK'_comp.exists_bound_of_continuousOn
      (hQ_sm.continuous_fderiv (by simp)).continuousOn
    obtain ⟨L2, hL2⟩ := hK'_comp.exists_bound_of_continuousOn
      (hQp_sm.continuous_fderiv one_ne_zero).continuousOn
    let L : ℝ := max L1 0 + max L2 0 + 1
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have hdom_int : Integrable (fun x : Space n => L * |φ x|) volume :=
      (hφ_sm.continuous.abs.integrable_of_hasCompactSupport hφ_supp.abs).const_mul L
    refine tendsto_integral_of_dominated_convergence (fun x => L * |φ x|)
      (fun m => by
        have hcont : Continuous (fun x =>
            (D m x - (Q (x + tSeq m • e) ^ p - Q x ^ p) / tSeq m) * φ x) :=
          ((((hQ_sm.continuous.comp (continuous_id.add continuous_const)).sub hQ_sm.continuous).div_const _).sub
            ((((hQ_sm.continuous.comp (continuous_id.add continuous_const)).rpow_const
                fun x => Or.inl (hQ_pos _).ne').sub
              (hQ_sm.continuous.rpow_const fun x => Or.inl (hQ_pos _).ne')).div_const _)).mul
            hφ_sm.continuous
        exact hcont.aestronglyMeasurable)
      hdom_int (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ tsupport φ
      · have hxK' : x ∈ K' := by
          have := hR_sub hx
          simp only [K', Metric.mem_closedBall, dist_zero_right] at this ⊢
          linarith
        have hxhK' : x + tSeq m • e ∈ K' := by
          have := hR_sub hx
          simp only [K', Metric.mem_closedBall, dist_zero_right] at this ⊢
          calc ‖x + tSeq m • e‖ ≤ ‖x‖ + ‖tSeq m • e‖ := norm_add_le _ _
            _ = ‖x‖ + tSeq m := by rw [norm_smul, Real.norm_of_nonneg (htSeq_pos m).le, he_norm, mul_one]
            _ ≤ R + 2 := by linarith [htSeq_le1 m]
        have hmv1 : |D m x| ≤ max L1 0 := by
          have h1 := hK'_conv.norm_image_sub_le_of_norm_fderiv_le
            (fun y _ => hQ_sm.differentiable (by simp) y)
            (fun y hy => (hL1 y hy).trans (le_max_left L1 (0 : ℝ))) hxK' hxhK'
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (htSeq_pos m).le, he_norm, mul_one,
            Real.norm_eq_abs] at h1
          dsimp only [D]
          rw [abs_div, abs_of_pos (htSeq_pos m), div_le_iff₀ (htSeq_pos m)]
          exact h1
        have hmv2 : |(Q (x + tSeq m • e) ^ p - Q x ^ p) / tSeq m| ≤ max L2 0 := by
          have h1 := hK'_conv.norm_image_sub_le_of_norm_fderiv_le
            (fun y _ => hQp_sm.differentiable one_ne_zero y)
            (fun y hy => (hL2 y hy).trans (le_max_left L2 (0 : ℝ))) hxK' hxhK'
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (htSeq_pos m).le, he_norm, mul_one,
            Real.norm_eq_abs] at h1
          rw [abs_div, abs_of_pos (htSeq_pos m), div_le_iff₀ (htSeq_pos m)]
          exact h1
        have hsum : |D m x - (Q (x + tSeq m • e) ^ p - Q x ^ p) / tSeq m| ≤ L := by
          have := abs_sub (D m x) ((Q (x + tSeq m • e) ^ p - Q x ^ p) / tSeq m)
          dsimp only [L]; linarith
        exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hφ0]
    · have h1 := tendsto_diffQuot_partialQ hQ_sm i x
      have h2 : Tendsto (fun m : ℕ => (Q (x + tSeq m • e) ^ p - Q x ^ p) / tSeq m)
          atTop (𝓝 (p * Q x ^ (p - 1) * partialQ Q i x)) := by
        have hfd : HasFDerivAt Q (fderiv ℝ Q x) (x + (0 : ℝ) • e) := by
          simpa using (hQ_sm.differentiable (by simp) x).hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
          simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add x
        have hQline : HasDerivAt (fun t : ℝ => Q (x + t • e)) (partialQ Q i x) 0 := by
          change HasDerivAt (Q ∘ fun t : ℝ => x + t • e) (partialQ Q i x) 0
          exact hfd.comp_hasDerivAt 0 hline
        have hpow : HasDerivAt (fun u : ℝ => u ^ p) (p * Q x ^ (p - 1)) (Q (x + (0 : ℝ) • e)) := by
          simpa [one_mul, zero_smul, add_zero] using
            Real.hasDerivAt_rpow_const (p := p) (Or.inl (hQ_pos x).ne')
        have hcomp : HasDerivAt (fun t : ℝ => Q (x + t • e) ^ p)
            (p * Q x ^ (p - 1) * partialQ Q i x) 0 := by
          change HasDerivAt ((fun u : ℝ => u ^ p) ∘ fun t : ℝ => Q (x + t • e))
            (p * Q x ^ (p - 1) * partialQ Q i x) 0
          exact hpow.comp 0 hQline
        have hslope := hcomp.tendsto_slope_zero_right
        have ht_tend : Tendsto tSeq atTop (𝓝[>] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall htSeq_pos⟩
          have h1' : Tendsto (fun m : ℕ => ((m : ℝ) + 1)) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa [Function.comp_def, tSeq, one_div] using tendsto_inv_atTop_zero.comp h1'
        refine (hslope.comp ht_tend).congr fun m => ?_
        simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div]
      have hcomb := (h1.sub h2).mul_const (φ x)
      have hlim_eq : (partialQ Q i x - p * Q x ^ (p - 1) * partialQ Q i x) * φ x =
          (1 - p * Q x ^ (p - 1)) * partialQ Q i x * φ x := by ring
      rwa [hlim_eq] at hcomb
  have hsum_tend := hE_tend.add hP_tend
  have hzero_tend : Tendsto (fun m : ℕ =>
      energy s (D m) φ + ∫ x, (D m x - (Q (x + tSeq m • e) ^ p - Q x ^ p) / tSeq m) * φ x)
      atTop (𝓝 0) := by
    simp_rw [hdiff_pde]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hsum_tend hzero_tend

/-- Every partial derivative `∂_i Q` of a smooth radial function `Q` has degree-one form
`∂_i Q x = g ‖x‖ * (x i / ‖x‖)` for all `x ≠ 0`, with continuous (hence measurable) `g`. -/
lemma partialQ_radial_form {n : ℕ} (hn : 0 < n) {Q : Space n → ℝ}
    (hQ_sm : ContDiff ℝ ∞ Q) (hQ_rad : ∃ q : ℝ → ℝ, ∀ x, Q x = q ‖x‖) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ (i : Fin n) (x : Space n), x ≠ 0 →
      partialQ Q i x = g ‖x‖ * (x i / ‖x‖) := by
  obtain ⟨q, hq⟩ := hQ_rad
  let e₀ : Space n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let g : ℝ → ℝ := fun r => fderiv ℝ Q (r • e₀) e₀
  have hg_cont : Continuous g := by
    have hfd : Continuous (fderiv ℝ Q) := hQ_sm.continuous_fderiv (by simp)
    exact ((ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp hfd).comp
      (continuous_id.smul continuous_const)
  refine ⟨g, hg_cont, fun i x hx => ?_⟩
  let r : ℝ := ‖x‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hx
  have hnorm_eq : ‖r • e₀‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀_norm, mul_one]
  let U : Space n ≃ₗᵢ[ℝ] Space n := Submodule.reflection (ℝ ∙ (r • e₀ - x))ᗮ
  have hU : U (r • e₀) = x := Submodule.reflection_sub hnorm_eq
  -- Chain rule for Q ∘ U = Q at r • e₀
  have hQU : Q ∘ U = Q := by
    ext y; simp only [Function.comp_apply, hq, U.norm_map]
  have hfd_U : ∀ v : Space n, fderiv ℝ Q x (U v) = fderiv ℝ Q (r • e₀) v := by
    intro v
    have h1 : HasFDerivAt (Q ∘ U) ((fderiv ℝ Q x).comp U.toContinuousLinearEquiv.toContinuousLinearMap)
        (r • e₀) := by
      have hfdQ : HasFDerivAt Q (fderiv ℝ Q x) (U (r • e₀)) := by
        rw [hU]; exact (hQ_sm.differentiable (by simp) x).hasFDerivAt
      exact hfdQ.comp (r • e₀) U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    rw [hQU] at h1
    have heq := h1.fderiv
    have h2 := congr_arg (fun L : Space n →L[ℝ] ℝ => L v) heq
    simpa using h2.symm
  -- Reflection V across ℝ ∙ e₀ fixes r • e₀ and negates anything orthogonal to e₀
  let K : Submodule ℝ (Space n) := ℝ ∙ e₀
  let V : Space n ≃ₗᵢ[ℝ] Space n := Submodule.reflection K
  have hQV : Q ∘ V = Q := by
    ext y; simp only [Function.comp_apply, hq, V.norm_map]
  have hV_fix : V (r • e₀) = r • e₀ :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.smul_mem K r (Submodule.mem_span_singleton_self e₀))
  have hfd_orth : ∀ w : Space n, ⟪w, e₀⟫ = 0 → fderiv ℝ Q (r • e₀) w = 0 := by
    intro w hw
    have hwK : w ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [real_inner_smul_left, real_inner_comm, hw, mul_zero]
    have hVw : V w = -w := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hwK
    have h1 : HasFDerivAt (Q ∘ V) ((fderiv ℝ Q (r • e₀)).comp V.toContinuousLinearEquiv.toContinuousLinearMap)
        (r • e₀) := by
      have hfdQ : HasFDerivAt Q (fderiv ℝ Q (r • e₀)) (V (r • e₀)) := by
        rw [hV_fix]; exact (hQ_sm.differentiable (by simp) (r • e₀)).hasFDerivAt
      exact hfdQ.comp (r • e₀) V.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    rw [hQV] at h1
    have h2 := congr_arg (fun L : Space n →L[ℝ] ℝ => L w) h1.fderiv
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, hVw, map_neg] at h2
    linarith
  -- Decompose v = U.symm e_i into ⟪v, e₀⟫ • e₀ + w with w ⊥ e₀
  let ei : Space n := EuclideanSpace.single i 1
  let v : Space n := U.symm ei
  let w : Space n := v - ⟪v, e₀⟫ • e₀
  have hw_orth : ⟪w, e₀⟫ = 0 := by
    dsimp only [w]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]
    ring
  have hv_decomp : v = ⟪v, e₀⟫ • e₀ + w := by dsimp only [w]; abel
  have hin : ⟪v, e₀⟫ = x i / r := by
    have h1 : r * ⟪v, e₀⟫ = ⟪ei, x⟫ := by
      rw [← real_inner_smul_right, ← U.inner_map_map v (r • e₀), hU]
      dsimp only [v]
      rw [U.apply_symm_apply]
    have h2 : ⟪ei, x⟫ = x i := by
      simp [ei, EuclideanSpace.inner_single_left]
    rw [h2] at h1
    rw [eq_div_iff hr_pos.ne']; linarith
  have hres : partialQ Q i x = fderiv ℝ Q (r • e₀) v := by
    change fderiv ℝ Q x ei = fderiv ℝ Q (r • e₀) v
    have hUv : U v = ei := U.apply_symm_apply ei
    rw [← hUv]
    exact hfd_U v
  rw [hres, hv_decomp, map_add, map_smul, hfd_orth w hw_orth, add_zero, smul_eq_mul, hin]
  dsimp only [g, r]; ring

/-- Every partial derivative `∂_i Q` of a positive smooth radial `L²` function is not a.e. zero. -/
lemma partialQ_ne_ae_zero {n : ℕ} (hn : 0 < n) {Q : Space n → ℝ}
    (hQ_l2 : MemLp Q 2 volume) (hQ_sm : ContDiff ℝ ∞ Q)
    (hQ_pos : ∀ x, 0 < Q x) (hQ_rad : ∃ q : ℝ → ℝ, ∀ x, Q x = q ‖x‖) (i : Fin n) :
    ¬ (partialQ Q i =ᵐ[volume] 0) := by
  intro hae
  have hcont : Continuous (partialQ Q i) := continuous_partialQ hQ_sm i
  have hzero_all : ∀ x : Space n, partialQ Q i x = 0 := fun x =>
    congr_fun (hcont.ae_eq_iff_eq volume continuous_const |>.mp hae) x
  -- Q is constant along the line t ↦ t • e_i
  let ei : Space n := EuclideanSpace.single i 1
  have hei_norm : ‖ei‖ = 1 := by simp [ei]
  have hconst_line : ∀ t : ℝ, Q (t • ei) = Q 0 := by
    intro t
    have hderiv : ∀ u : ℝ, deriv (fun s : ℝ => Q (s • ei)) u = 0 := by
      intro u
      have hfd : HasFDerivAt Q (fderiv ℝ Q (u • ei)) (u • ei) :=
        (hQ_sm.differentiable (by simp) (u • ei)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => s • ei) ei u := by
        simpa [one_smul] using (hasDerivAt_id u).smul_const ei
      have hcomp := hfd.comp_hasDerivAt u hline
      change deriv (Q ∘ fun s => s • ei) u = 0
      rw [hcomp.deriv]
      exact hzero_all (u • ei)
    have hconst := is_const_of_deriv_eq_zero
      (fun u => ((hQ_sm.differentiable (by simp) (u • ei)).hasFDerivAt.comp_hasDerivAt u
        (by simpa [one_smul] using (hasDerivAt_id u).smul_const ei)).differentiableAt)
      hderiv t 0
    simpa using hconst
  -- By radiality, Q x = Q 0 everywhere
  obtain ⟨q, hq⟩ := hQ_rad
  have hQ_const : ∀ x : Space n, Q x = Q 0 := by
    intro x
    calc Q x = q ‖x‖ := hq x
      _ = q ‖‖x‖ • ei‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), hei_norm, mul_one]
      _ = Q (‖x‖ • ei) := (hq _).symm
      _ = Q 0 := hconst_line ‖x‖
  -- Contradicts Integrable (Q^2)
  have hint : Integrable (fun x : Space n => (Q x) ^ 2) volume := hQ_l2.integrable_sq
  let vol1 : ℝ := (volume (Metric.ball (0 : Space n) 1)).toReal
  have hvol1_pos : 0 < vol1 := volume_unitBall_toReal_pos
  have hI_bd : ∀ R : ℝ, 0 < R →
      R ^ n * vol1 * (Q 0) ^ 2 ≤ ∫ x, (Q x) ^ 2 := by
    intro R hR
    calc R ^ n * vol1 * (Q 0) ^ 2
        = (volume (Metric.ball (0 : Space n) R)).toReal * (Q 0) ^ 2 := by
          rw [volume_ball_toReal hn 0 hR.le]
      _ = ∫ _ in Metric.ball (0 : Space n) R, (Q 0) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ = ∫ x in Metric.ball (0 : Space n) R, (Q x) ^ 2 := by
          congr 1; ext x; rw [hQ_const x]
      _ ≤ ∫ x, (Q x) ^ 2 := setIntegral_le_integral hint (ae_of_all _ fun x => sq_nonneg _)
  have hc_pos : 0 < vol1 * (Q 0) ^ 2 :=
    mul_pos hvol1_pos (sq_pos_of_pos (hQ_pos 0))
  let R : ℝ := max 1 ((∫ x, (Q x) ^ 2) / (vol1 * (Q 0) ^ 2) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRn : R ≤ R ^ n := by
    have := pow_le_pow_right₀ hR1 hn
    simpa using this
  have h1 := hI_bd R hR_pos
  have h2 : (∫ x, (Q x) ^ 2) / (vol1 * (Q 0) ^ 2) + 1 ≤ R := le_max_right _ _
  have h3 : (∫ x, (Q x) ^ 2) + vol1 * (Q 0) ^ 2 ≤
      R * (vol1 * (Q 0) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right h2 hc_pos.le
    rw [add_mul, div_mul_cancel₀ _ hc_pos.ne', one_mul] at hmul
    linarith
  have h4 : R * (vol1 * (Q 0) ^ 2) ≤
      R ^ n * vol1 * (Q 0) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hRn hc_pos.le]
  linarith

/-! ### Section 5: Coordinate reflections, decoupling, Morse index nonnegativity, and Constant-Sign Lemma -/

/-- Coordinate reflection `R_i : Space n ≃ₗᵢ[ℝ] Space n` flipping the `i`-th coordinate. -/
noncomputable def coordRefl {n : ℕ} (i : Fin n) : Space n ≃ₗᵢ[ℝ] Space n where
  toFun x := WithLp.toLp 2 (fun j => if j = i then -(x j) else x j)
  invFun x := WithLp.toLp 2 (fun j => if j = i then -(x j) else x j)
  left_inv x := by ext j; change (if j = i then -(if j = i then -(x j) else x j) else (if j = i then -(x j) else x j)) = x j; by_cases h : j = i <;> simp [h]
  right_inv x := by ext j; change (if j = i then -(if j = i then -(x j) else x j) else (if j = i then -(x j) else x j)) = x j; by_cases h : j = i <;> simp [h]
  map_add' x y := by
    ext j; simp only [PiLp.add_apply]; change (if j = i then -(x j + y j) else x j + y j) =
      (if j = i then -(x j) else x j) + (if j = i then -(y j) else y j); split_ifs <;> ring
  map_smul' c x := by
    ext j; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    change (if j = i then -(c * x j) else c * x j) = c * (if j = i then -(x j) else x j)
    split_ifs <;> ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    change ‖if j = i then -(x j) else x j‖ ^ 2 = ‖x j‖ ^ 2
    split_ifs <;> simp

lemma coordRefl_apply {n : ℕ} (i : Fin n) (x : Space n) (j : Fin n) :
    (coordRefl i x) j = if j = i then -(x i) else x j := by
  change (if j = i then -(x j) else x j) = if j = i then -(x i) else x j
  split_ifs with h
  · subst h; rfl
  · rfl

lemma coordRefl_involutive {n : ℕ} (i : Fin n) (x : Space n) :
    coordRefl i (coordRefl i x) = x :=
  (coordRefl i).left_inv x

lemma norm_sub_coordRefl_sq {n : ℕ} (i : Fin n) (x y : Space n) :
    ‖x - coordRefl i y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * x i * y i := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin n,
      ‖(x - coordRefl i y) j‖ ^ 2 - ‖(x - y) j‖ ^ 2 = if j = i then 4 * x i * y i else 0 := by
    intro j
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, coordRefl_apply]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The coordinate hyperplane `{x : Space n | x i = 0}` has Lebesgue measure zero. -/
lemma volume_coord_eq_zero {n : ℕ} (i : Fin n) :
    volume {x : Space n | x i = 0} = 0 := by
  let K : Submodule ℝ (Space n) := LinearMap.ker (EuclideanSpace.proj i).toLinearMap
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ K := by rw [htop]; trivial
    have h0 : (EuclideanSpace.single i (1 : ℝ) : Space n) i = 0 := hmem
    simp at h0
  exact Measure.addHaar_submodule volume K hK_ne

/-- Singletons in `Space n` have Lebesgue measure zero when `0 < n`. -/
lemma volume_singleton_space {n : ℕ} (hn : 0 < n) (x : Space n) :
    volume ({x} : Set (Space n)) = 0 := by
  have : Nontrivial (Space n) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h => by
      have := congr_fun (congr_arg WithLp.ofLp h) ⟨0, hn⟩
      simp at this⟩⟩
  exact measure_singleton x

/-- A radial function is invariant under every coordinate reflection. -/
lemma radial_comp_coordRefl {n : ℕ} {Q : Space n → ℝ}
    (hQ_rad : ∃ q : ℝ → ℝ, ∀ x, Q x = q ‖x‖) (i : Fin n) :
    Q ∘ coordRefl i = Q := by
  obtain ⟨q, hq⟩ := hQ_rad
  ext x
  simp only [Function.comp_apply, hq, (coordRefl i).norm_map]

/-- Decoupling: for `v` in the degree-one kernel with radial components `a_i`, each
component `v_i(x) = a_i ‖x‖ * (x i / ‖x‖)` equals `(v - v ∘ coordRefl i) / 2` a.e.,
has finite energy, and lies in the weak kernel of `linearized s p Q`. -/
lemma decouple_degreeOne {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q)
    {v : Space n → ℝ} (hv : HasEnergy s v)
    {a : Fin n → ℝ → ℝ} (hv_eq : v =ᵐ[volume] fun x => ∑ j, a j ‖x‖ * (x j / ‖x‖))
    (hv_ker : ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      linearized s p Q v φ = 0)
    (i : Fin n) :
    let vi : Space n → ℝ := fun x => a i ‖x‖ * (x i / ‖x‖)
    HasEnergy s vi ∧
    (∀ w : Space n → ℝ, HasEnergy s w → linearized s p Q vi w = 0) := by
  intro vi
  have hQ_en : HasEnergy s Q := hQ.1
  have hQnn : ∀ x, 0 ≤ Q x := fun x => (hQ.2.2.1 x).le
  have hQ_refl : Q ∘ coordRefl i = Q := radial_comp_coordRefl hQ.2.2.2.1 i
  -- vi =ᵐ (1/2) • (v - v ∘ coordRefl i)
  have hvi_ae : ((1 / 2 : ℝ) • (v - v ∘ coordRefl i)) =ᵐ[volume] vi := by
    have hv_refl := (coordRefl i).measurePreserving.quasiMeasurePreserving.ae hv_eq
    filter_upwards [hv_eq, hv_refl] with x hx1 hx2
    simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul, hx1, hx2,
      (coordRefl i).norm_map]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n,
        a j ‖x‖ * (x j / ‖x‖) - a j ‖x‖ * ((coordRefl i x) j / ‖x‖) =
          if j = i then 2 * (a i ‖x‖ * (x i / ‖x‖)) else 0 := by
      intro j
      rw [coordRefl_apply]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    dsimp only [vi]; ring
  have hvR_en : HasEnergy s (v ∘ coordRefl i) :=
    hasEnergy_comp_linearIsometryEquiv (coordRefl i) hv
  have hvi_en : HasEnergy s vi :=
    hasEnergy_congr_ae (hasEnergy_smul (1 / 2) (hasEnergy_sub hv hvR_en)) hvi_ae
  refine ⟨hvi_en, ?_⟩
  -- First show linearized s p Q vi φ = 0 for all φ ∈ C_c^∞
  have hvi_ker_smooth : ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      linearized s p Q vi φ = 0 := by
    intro φ hφ_sm hφ_supp
    have hφ_en : HasEnergy s φ := hasEnergy_of_contDiff_hasCompactSupport hn hs0 hs1 hφ_sm hφ_supp
    have h1 := linearized_congr_ae s p Q hvi_ae (EventuallyEq.refl _ φ)
    rw [← h1, linearized_smul_left,
      linearized_sub_left hn hs0 h2sn hp1 hp2 hQ_en hQnn hv hvR_en hφ_en]
    have hφR_sm : ContDiff ℝ ∞ (φ ∘ coordRefl i) :=
      hφ_sm.comp (coordRefl i).toContinuousLinearEquiv.contDiff
    have hφR_supp : HasCompactSupport (φ ∘ coordRefl i) :=
      hφ_supp.comp_homeomorph (coordRefl i).toHomeomorph
    have hlin_refl : linearized s p Q (v ∘ coordRefl i) φ = linearized s p Q v (φ ∘ coordRefl i) := by
      have hcomp := linearized_comp_linearIsometryEquiv s p (coordRefl i)
        (fun x => congr_fun hQ_refl x) v (φ ∘ coordRefl i)
      have hφ_inv : (φ ∘ coordRefl i) ∘ coordRefl i = φ := by
        ext x; simp [coordRefl_involutive]
      rw [hφ_inv] at hcomp
      exact hcomp
    rw [hlin_refl, hv_ker φ hφ_sm hφ_supp, hv_ker (φ ∘ coordRefl i) hφR_sm hφR_supp, sub_self, mul_zero]
  intro w hw
  exact ker_of_hasEnergy hn hs0 hs1 h2sn hp1 hp2 hQ_en hQnn hvi_en hvi_ker_smooth hw

/-- Morse index nonnegativity: for any `i`-odd function `u` with `HasEnergy s u`,
`0 ≤ linearized s p Q u u`. -/
lemma morse_nonneg_of_odd {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q)
    (i : Fin n) {u : Space n → ℝ} (hu : HasEnergy s u)
    (hodd : u ∘ coordRefl i =ᵐ[volume] -u) :
    0 ≤ linearized s p Q u u := by
  have hQ_en : HasEnergy s Q := hQ.1
  have hQnn : ∀ x, 0 ≤ Q x := fun x => (hQ.2.2.1 x).le
  have hQ_refl : Q ∘ coordRefl i = Q := radial_comp_coordRefl hQ.2.2.2.1 i
  have hQQ_neg : linearized s p Q Q Q < 0 :=
    linearized_Q_Q_lt_zero hn hs0 hs1 h2sn hp1 hp2 hQ
  have hno2 := hQ.2.2.2.2.2.2
  -- Orthogonality linearized s p Q Q u = 0 by reflection symmetry
  have hQu_zero : linearized s p Q Q u = 0 := by
    have hcomp := linearized_comp_linearIsometryEquiv s p (coordRefl i)
      (fun x => congr_fun hQ_refl x) Q u
    rw [hQ_refl] at hcomp
    have hcongr := linearized_congr_ae s p Q (EventuallyEq.refl _ Q) hodd
    have hneg_eq : linearized s p Q Q (-u) = -linearized s p Q Q u := by
      have h1 := linearized_congr_ae s p Q (EventuallyEq.refl _ Q)
        (ae_of_all _ fun x => by simp : (-1 : ℝ) • u =ᵐ[volume] -u)
      rw [← h1, linearized_smul_right]
      ring
    linarith
  by_contra hlt
  push Not at hlt
  apply hno2
  refine ⟨Q, u, hQ_en, hu, fun a b hab => ?_⟩
  have haQ_en : HasEnergy s (a • Q) := hasEnergy_smul a hQ_en
  have hbu_en : HasEnergy s (b • u) := hasEnergy_smul b hu
  have hexp : linearized s p Q (a • Q + b • u) (a • Q + b • u) =
      a ^ 2 * linearized s p Q Q Q + b ^ 2 * linearized s p Q u u := by
    rw [linearized_add_left hn hs0 h2sn hp1 hp2 hQ_en hQnn haQ_en hbu_en (hasEnergy_add haQ_en hbu_en),
      linearized_add_right hn hs0 h2sn hp1 hp2 hQ_en hQnn haQ_en haQ_en hbu_en,
      linearized_add_right hn hs0 h2sn hp1 hp2 hQ_en hQnn hbu_en haQ_en hbu_en,
      linearized_smul_left, linearized_smul_right,
      linearized_smul_left, linearized_smul_right,
      linearized_smul_left, linearized_smul_right,
      linearized_smul_left, linearized_smul_right,
      linearized_symm s p Q u Q, hQu_zero]
    ring
  rw [hexp]
  rcases hab with ha | hb
  · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    nlinarith
  · have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    nlinarith

/-- Radial Constant-Sign Lemma: if `u(x) = b ‖x‖ * (x i / ‖x‖)` (`b` measurable)
satisfies `HasEnergy s u` and `linearized s p Q u u = 0`, then `b ‖x‖` has constant sign a.e.:
either `∀ᵐ x, 0 ≤ b ‖x‖` or `∀ᵐ x, b ‖x‖ ≤ 0`. -/
lemma constant_sign_radial_profile {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q)
    (i : Fin n) {b : ℝ → ℝ} (hb_meas : Measurable b)
    (hu_en : HasEnergy s (fun x => b ‖x‖ * (x i / ‖x‖)))
    (hlin0 : linearized s p Q (fun x => b ‖x‖ * (x i / ‖x‖)) (fun x => b ‖x‖ * (x i / ‖x‖)) = 0) :
    (∀ᵐ x : Space n, 0 ≤ b ‖x‖) ∨ (∀ᵐ x : Space n, b ‖x‖ ≤ 0) := by
  let u : Space n → ℝ := fun x => b ‖x‖ * (x i / ‖x‖)
  let uabs : Space n → ℝ := fun x => |b ‖x‖| * (x i / ‖x‖)
  let R : Space n ≃ₗᵢ[ℝ] Space n := coordRefl i
  -- Oddness of u and uabs under R
  have hu_odd : ∀ x : Space n, u (R x) = -u x := by
    intro x; simp only [u, R, (coordRefl i).norm_map, coordRefl_apply, if_true]; ring
  have huabs_odd : ∀ x : Space n, uabs (R x) = -uabs x := by
    intro x; simp only [uabs, R, (coordRefl i).norm_map, coordRefl_apply, if_true]; ring
  -- Pointwise symmetrized Gagliardo integrands A and B
  let A (xy : Space n × Space n) : ℝ :=
    (u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) +
    (u xy.1 - u (R xy.2)) ^ 2 / ‖xy.1 - R xy.2‖ ^ ((n : ℝ) + 2 * s)
  let B (xy : Space n × Space n) : ℝ :=
    (uabs xy.1 - uabs xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) +
    (uabs xy.1 - uabs (R xy.2)) ^ 2 / ‖xy.1 - R xy.2‖ ^ ((n : ℝ) + 2 * s)
  -- Exact algebraic difference formula for A - B
  have hAB_diff : ∀ xy : Space n × Space n,
      A xy - B xy =
        2 * (((‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹ - (‖xy.1 - R xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹) *
            ((xy.1 i / ‖xy.1‖) * (xy.2 i / ‖xy.2‖))) *
          (|b ‖xy.1‖| * |b ‖xy.2‖| - b ‖xy.1‖ * b ‖xy.2‖) := by
    intro ⟨x, y⟩
    dsimp only [A, B]
    rw [hu_odd y, huabs_odd y, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    dsimp only [u, uabs]
    have hsq1 : |b ‖x‖| ^ 2 = (b ‖x‖) ^ 2 := sq_abs _
    have hsq2 : |b ‖y‖| ^ 2 = (b ‖y‖) ^ 2 := sq_abs _
    simp only [sub_neg_eq_add, sub_sq, add_sq, mul_pow, hsq1, hsq2]
    ring
  -- Measure-preserving map (x, y) ↦ (x, R y)
  have hmp_R2 : MeasurePreserving (Prod.map id R) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure (Space n))).prod R.measurePreserving
  have hemb_R2 : MeasurableEmbedding (Prod.map id R : Space n × Space n → Space n × Space n) :=
    ((Homeomorph.refl (Space n)).prodCongr R.toHomeomorph).measurableEmbedding
  -- Off-diagonal full-measure set
  let Bad : Set (Space n × Space n) :=
    {xy | xy.1 = 0 ∨ xy.2 = 0 ∨ xy.1 = xy.2 ∨ xy.1 = R xy.2 ∨ xy.1 i = 0 ∨ xy.2 i = 0}
  have hBad_null : (volume.prod volume) Bad = 0 := by
    have hsub : Bad ⊆
        ({xy : Space n × Space n | xy.1 = 0} ∪ {xy | xy.2 = 0}) ∪
        ({xy | xy.1 = xy.2} ∪ {xy | xy.1 = R xy.2}) ∪
        ({xy | xy.1 i = 0} ∪ {xy | xy.2 i = 0}) := by
      intro xy hxy
      rcases hxy with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    refine measure_mono_null hsub ?_
    have h0_vol : volume ({(0 : Space n)} : Set (Space n)) = 0 := volume_singleton_space hn 0
    have h1 : (volume.prod volume) {xy : Space n × Space n | xy.1 = 0} = 0 := by
      have : {xy : Space n × Space n | xy.1 = 0} = ({0} : Set (Space n)) ×ˢ Set.univ := by
        ext ⟨x, y⟩; simp
      rw [this, Measure.prod_prod, h0_vol, zero_mul]
    have h2 : (volume.prod volume) {xy : Space n × Space n | xy.2 = 0} = 0 := by
      have : {xy : Space n × Space n | xy.2 = 0} = Set.univ ×ˢ ({0} : Set (Space n)) := by
        ext ⟨x, y⟩; simp
      rw [this, Measure.prod_prod, h0_vol, mul_zero]
    have h3 : (volume.prod volume) {xy : Space n × Space n | xy.1 = xy.2} = 0 := by
      have h3_meas : MeasurableSet {xy : Space n × Space n | xy.1 = xy.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      rw [Measure.prod_apply h3_meas]
      have hz : ∀ x : Space n, volume (Prod.mk x ⁻¹' {xy : Space n × Space n | xy.1 = xy.2}) = 0 := by
        intro x
        have heq : Prod.mk x ⁻¹' {xy : Space n × Space n | xy.1 = xy.2} = {x} := by
          ext y; simp [eq_comm]
        rw [heq]; exact volume_singleton_space hn x
      simp_rw [hz]; simp
    have h4 : (volume.prod volume) {xy : Space n × Space n | xy.1 = R xy.2} = 0 := by
      have h4_meas : MeasurableSet {xy : Space n × Space n | xy.1 = R xy.2} :=
        (isClosed_eq continuous_fst (R.continuous.comp continuous_snd)).measurableSet
      rw [Measure.prod_apply h4_meas]
      have hz : ∀ x : Space n, volume (Prod.mk x ⁻¹' {xy : Space n × Space n | xy.1 = R xy.2}) = 0 := by
        intro x
        have heq : Prod.mk x ⁻¹' {xy : Space n × Space n | xy.1 = R xy.2} = {R x} := by
          ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · intro h; rw [h, coordRefl_involutive]
          · intro h; rw [h, coordRefl_involutive]
        rw [heq]; exact volume_singleton_space hn (R x)
      simp_rw [hz]; simp
    have h5 : (volume.prod volume) {xy : Space n × Space n | xy.1 i = 0} = 0 := by
      have : {xy : Space n × Space n | xy.1 i = 0} = {x : Space n | x i = 0} ×ˢ Set.univ := by
        ext ⟨x, y⟩; simp
      rw [this, Measure.prod_prod, volume_coord_eq_zero i, zero_mul]
    have h6 : (volume.prod volume) {xy : Space n × Space n | xy.2 i = 0} = 0 := by
      have : {xy : Space n × Space n | xy.2 i = 0} = Set.univ ×ˢ {y : Space n | y i = 0} := by
        ext ⟨x, y⟩; simp
      rw [this, Measure.prod_prod, volume_coord_eq_zero i, mul_zero]
    exact measure_union_null (measure_union_null (measure_union_null h1 h2) (measure_union_null h3 h4))
      (measure_union_null h5 h6)
  -- Strict positivity of the geometric factor off Bad
  have hgeom_pos : ∀ xy : Space n × Space n, xy ∉ Bad →
      0 < ((‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹ - (‖xy.1 - R xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹) *
          ((xy.1 i / ‖xy.1‖) * (xy.2 i / ‖xy.2‖)) := by
    intro ⟨x, y⟩ hnot
    simp only [Bad, Set.mem_ofPred_eq, not_or] at hnot
    rcases hnot with ⟨hx0, hy0, hxy, hxRy, hxi, hyi⟩
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hd1 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hd2 : 0 < ‖x - R y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxRy)
    have hsq := norm_sub_coordRefl_sq i x y
    have hexp_pos : 0 < (n : ℝ) + 2 * s := by positivity
    have hprod_ne : x i * y i ≠ 0 := mul_ne_zero hxi hyi
    rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
    · -- x i * y i < 0 => ‖x - R y‖ < ‖x - y‖ => K₁ < K₂ and α_x * α_y < 0
      have hlt_sq : ‖x - R y‖ ^ 2 < ‖x - y‖ ^ 2 := by dsimp only [R]; linarith
      have hlt : ‖x - R y‖ < ‖x - y‖ := by nlinarith
      have hrp : ‖x - R y‖ ^ ((n : ℝ) + 2 * s) < ‖x - y‖ ^ ((n : ℝ) + 2 * s) :=
        Real.rpow_lt_rpow hd2.le hlt hexp_pos
      have hK : (‖x - y‖ ^ ((n : ℝ) + 2 * s))⁻¹ < (‖x - R y‖ ^ ((n : ℝ) + 2 * s))⁻¹ :=
        inv_strictAnti₀ (Real.rpow_pos_of_pos hd2 _) hrp
      have hα : (x i / ‖x‖) * (y i / ‖y‖) < 0 := by
        rw [div_mul_div_comm]; exact div_neg_of_neg_of_pos hneg (mul_pos hxn hyn)
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hK) hα
    · -- x i * y i > 0 => ‖x - y‖ < ‖x - R y‖ => K₂ < K₁ and α_x * α_y > 0
      have hlt_sq : ‖x - y‖ ^ 2 < ‖x - R y‖ ^ 2 := by dsimp only [R]; linarith
      have hlt : ‖x - y‖ < ‖x - R y‖ := by nlinarith
      have hrp : ‖x - y‖ ^ ((n : ℝ) + 2 * s) < ‖x - R y‖ ^ ((n : ℝ) + 2 * s) :=
        Real.rpow_lt_rpow hd1.le hlt hexp_pos
      have hK : (‖x - R y‖ ^ ((n : ℝ) + 2 * s))⁻¹ < (‖x - y‖ ^ ((n : ℝ) + 2 * s))⁻¹ :=
        inv_strictAnti₀ (Real.rpow_pos_of_pos hd1 _) hrp
      have hα : 0 < (x i / ‖x‖) * (y i / ‖y‖) := by
        rw [div_mul_div_comm]; exact div_pos hpos (mul_pos hxn hyn)
      exact mul_pos (sub_pos.mpr hK) hα
  -- Hence A xy - B xy ≥ 0 for a.e. xy
  have hAB_nn_ae : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume), 0 ≤ A xy - B xy := by
    have hae : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume), xy ∉ Bad := by
      rw [ae_iff]
      have heq : {xy : Space n × Space n | ¬ xy ∉ Bad} = Bad := by ext xy; simp
      rw [heq]; exact hBad_null
    filter_upwards [hae] with xy hnot
    rw [hAB_diff xy]
    have hg := (hgeom_pos xy hnot).le
    have hcs : 0 ≤ |b ‖xy.1‖| * |b ‖xy.2‖| - b ‖xy.1‖ * b ‖xy.2‖ := by
      rw [← abs_mul]; exact sub_nonneg.mpr (le_abs_self _)
    positivity
  -- A is integrable with ∫ A = 2 * gagliardo s u
  have hA2_int : Integrable (fun xy : Space n × Space n =>
      (u xy.1 - u (R xy.2)) ^ 2 / ‖xy.1 - R xy.2‖ ^ ((n : ℝ) + 2 * s)) (volume.prod volume) :=
    (hmp_R2.integrable_comp_emb hemb_R2).mpr hu_en.2
  have hA_int : Integrable A (volume.prod volume) := hu_en.2.add hA2_int
  have hA_val : ∫ xy : Space n × Space n, A xy ∂(volume.prod volume) = 2 * gagliardo s u := by
    have h2 : ∫ xy : Space n × Space n,
        (u xy.1 - u (R xy.2)) ^ 2 / ‖xy.1 - R xy.2‖ ^ ((n : ℝ) + 2 * s) ∂(volume.prod volume) =
        gagliardo s u :=
      hmp_R2.integral_comp hemb_R2
        (fun xy : Space n × Space n => (u xy.1 - u xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
    dsimp only [A]
    rw [integral_add hu_en.2 hA2_int, h2]
    unfold gagliardo; ring
  -- Deduce HasEnergy s uabs!
  have huabs_meas : Measurable uabs :=
    (continuous_abs.measurable.comp (hb_meas.comp continuous_norm.measurable)).mul
      ((EuclideanSpace.proj i).continuous.measurable.div continuous_norm.measurable)
  have huabs_en : HasEnergy s uabs := by
    have hmem : MemLp uabs 2 volume := by
      refine hu_en.1.mono huabs_meas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      simp only [uabs, Real.norm_eq_abs, abs_mul, abs_abs, le_rfl]
    refine ⟨hmem, ?_⟩
    have hGabs_meas : AEStronglyMeasurable (fun xy : Space n × Space n =>
        (uabs xy.1 - uabs xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) (volume.prod volume) := by
      have h1 : Measurable (fun xy : Space n × Space n => uabs xy.1) := huabs_meas.comp measurable_fst
      have h2 : Measurable (fun xy : Space n × Space n => uabs xy.2) := huabs_meas.comp measurable_snd
      have hden : Measurable (fun xy : Space n × Space n => (‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹) :=
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _).inv
      have heq : (fun xy : Space n × Space n =>
          (uabs xy.1 - uabs xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s)) =
          fun xy => (uabs xy.1 - uabs xy.2) ^ 2 * (‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))⁻¹ := by
        ext xy; simp [div_eq_mul_inv]
      rw [heq]; exact (((h1.sub h2).pow_const 2).mul hden).aestronglyMeasurable
    refine hA_int.mono' hGabs_meas ?_
    filter_upwards [hAB_nn_ae] with xy hAB
    rw [Real.norm_of_nonneg (by positivity)]
    have hB_ge : (uabs xy.1 - uabs xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s) ≤ B xy := by
      dsimp only [B]; linarith [show 0 ≤ (uabs xy.1 - uabs (R xy.2)) ^ 2 /
        ‖xy.1 - R xy.2‖ ^ ((n : ℝ) + 2 * s) by positivity]
    linarith
  have hB2_int : Integrable (fun xy : Space n × Space n =>
      (uabs xy.1 - uabs (R xy.2)) ^ 2 / ‖xy.1 - R xy.2‖ ^ ((n : ℝ) + 2 * s)) (volume.prod volume) :=
    (hmp_R2.integrable_comp_emb hemb_R2).mpr huabs_en.2
  have hB_int : Integrable B (volume.prod volume) := huabs_en.2.add hB2_int
  have hB_val : ∫ xy : Space n × Space n, B xy ∂(volume.prod volume) = 2 * gagliardo s uabs := by
    have h2 : ∫ xy : Space n × Space n,
        (uabs xy.1 - uabs (R xy.2)) ^ 2 / ‖xy.1 - R xy.2‖ ^ ((n : ℝ) + 2 * s) ∂(volume.prod volume) =
        gagliardo s uabs :=
      hmp_R2.integral_comp hemb_R2
        (fun xy : Space n × Space n => (uabs xy.1 - uabs xy.2) ^ 2 / ‖xy.1 - xy.2‖ ^ ((n : ℝ) + 2 * s))
    dsimp only [B]
    rw [integral_add huabs_en.2 hB2_int, h2]
    unfold gagliardo; ring
  -- By Morse index nonnegativity on i-odd uabs: 0 ≤ linearized s p Q uabs uabs
  have hlin_abs_nn : 0 ≤ linearized s p Q uabs uabs :=
    morse_nonneg_of_odd hn hs0 hs1 h2sn hp1 hp2 hQ i huabs_en (ae_of_all _ huabs_odd)
  -- Potential terms of u and uabs are identical, so energy s u u - energy s uabs uabs ≤ 0
  have hpot_eq : ∫ x, (1 - p * Q x ^ (p - 1)) * u x * u x =
      ∫ x, (1 - p * Q x ^ (p - 1)) * uabs x * uabs x := by
    congr 1; ext x; dsimp only [u, uabs]
    have hsq : |b ‖x‖| ^ 2 = (b ‖x‖) ^ 2 := sq_abs _
    calc (1 - p * Q x ^ (p - 1)) * (b ‖x‖ * (x i / ‖x‖)) * (b ‖x‖ * (x i / ‖x‖))
        = (1 - p * Q x ^ (p - 1)) * (b ‖x‖) ^ 2 * (x i / ‖x‖) ^ 2 := by ring
      _ = (1 - p * Q x ^ (p - 1)) * |b ‖x‖| ^ 2 * (x i / ‖x‖) ^ 2 := by rw [hsq]
      _ = (1 - p * Q x ^ (p - 1)) * (|b ‖x‖| * (x i / ‖x‖)) * (|b ‖x‖| * (x i / ‖x‖)) := by ring
  have hAB_int_le : ∫ xy : Space n × Space n, (A xy - B xy) ∂(volume.prod volume) ≤ 0 := by
    have hdiff_lin : linearized s p Q u u - linearized s p Q uabs uabs =
        normalization n s / 4 * ∫ xy : Space n × Space n, (A xy - B xy) ∂(volume.prod volume) := by
      unfold linearized
      rw [hpot_eq, energy_self_eq, energy_self_eq, integral_sub hA_int hB_int, hA_val, hB_val]
      ring
    have hnorm_pos : 0 < normalization n s / 4 := div_pos (normalization_pos hs0 hs1) (by norm_num)
    nlinarith
  have hAB_int_zero : ∫ xy : Space n × Space n, (A xy - B xy) ∂(volume.prod volume) = 0 :=
    le_antisymm hAB_int_le (integral_nonneg_of_ae hAB_nn_ae)
  have hAB_zero_ae : (fun xy : Space n × Space n => A xy - B xy) =ᵐ[volume.prod volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hAB_nn_ae (hA_int.sub hB_int)).mp hAB_int_zero
  -- Therefore 0 ≤ b ‖x‖ * b ‖y‖ for a.e. (x, y)
  have hprod_nn_ae : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume), 0 ≤ b ‖xy.1‖ * b ‖xy.2‖ := by
    have hae : ∀ᵐ xy : Space n × Space n ∂(volume.prod volume), xy ∉ Bad := by
      rw [ae_iff]
      have heq : {xy : Space n × Space n | ¬ xy ∉ Bad} = Bad := by ext xy; simp
      rw [heq]; exact hBad_null
    filter_upwards [hae, hAB_zero_ae] with xy hnot hzero
    rw [Pi.zero_apply, hAB_diff xy] at hzero
    have hg := hgeom_pos xy hnot
    have hfac : |b ‖xy.1‖| * |b ‖xy.2‖| - b ‖xy.1‖ * b ‖xy.2‖ = 0 := by
      rcases mul_eq_zero.mp hzero with h1 | h2
      · linarith
      · exact h2
    have hnn : 0 ≤ |b ‖xy.1‖| * |b ‖xy.2‖| := by positivity
    linarith
  -- Deduce either volume {x | b ‖x‖ < 0} = 0 or volume {x | 0 < b ‖x‖} = 0
  let P : Set (Space n) := {x | 0 < b ‖x‖}
  let N : Set (Space n) := {x | b ‖x‖ < 0}
  have hP_meas : MeasurableSet P :=
    isOpen_Ioi.measurableSet.preimage (hb_meas.comp continuous_norm.measurable)
  have hN_meas : MeasurableSet N :=
    isOpen_Iio.measurableSet.preimage (hb_meas.comp continuous_norm.measurable)
  have hPN_null : (volume.prod volume) (P ×ˢ N) = 0 := by
    have hsub : P ×ˢ N ⊆ {xy : Space n × Space n | ¬ (0 ≤ b ‖xy.1‖ * b ‖xy.2‖)} := by
      intro ⟨x, y⟩ ⟨hx, hy⟩
      simp only [Set.mem_ofPred_eq, not_le]
      exact mul_neg_of_pos_of_neg hx hy
    exact measure_mono_null hsub (ae_iff.mp hprod_nn_ae)
  rw [Measure.prod_prod, mul_eq_zero] at hPN_null
  rcases hPN_null with hP0 | hN0
  · right
    rw [ae_iff]
    have heq : {x : Space n | ¬ (b ‖x‖ ≤ 0)} = P := by ext x; simp [P]
    rw [heq]; exact hP0
  · left
    rw [ae_iff]
    have heq : {x : Space n | ¬ (0 ≤ b ‖x‖)} = N := by ext x; simp [N]
    rw [heq]; exact hN0

/-! ### Section 6: Single-component 1D kernel and main theorem `OMA.solution` -/

/-- For each coordinate `i`, every element `v_i(x) = a_i ‖x‖ * (x i / ‖x‖)` in the
weak kernel of `linearized s p Q` is a.e. a scalar multiple of `∂_i Q`. -/
lemma single_component_eq_smul_partialQ {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q : Space n → ℝ} (hQ : IsGroundState s p Q)
    (i : Fin n) {a : ℝ → ℝ} (ha_meas : Measurable a)
    (hv_en : HasEnergy s (fun x => a ‖x‖ * (x i / ‖x‖)))
    (hv_ker : ∀ w : Space n → ℝ, HasEnergy s w →
      linearized s p Q (fun x => a ‖x‖ * (x i / ‖x‖)) w = 0) :
    ∃ c : ℝ, (fun x : Space n => a ‖x‖ * (x i / ‖x‖)) =ᵐ[volume]
      fun x => c * partialQ Q i x := by
  have hQ_en : HasEnergy s Q := hQ.1
  have hQ_sm : ContDiff ℝ ∞ Q := hQ.2.1
  have hQnn : ∀ x, 0 ≤ Q x := fun x => (hQ.2.2.1 x).le
  have hQ_rad := hQ.2.2.2.1
  obtain ⟨g, hg_cont, hg_eq⟩ := partialQ_radial_form hn hQ_sm hQ_rad
  have hg_meas : Measurable g := hg_cont.measurable
  let vi : Space n → ℝ := fun x => a ‖x‖ * (x i / ‖x‖)
  let wi : Space n → ℝ := fun x => g ‖x‖ * (x i / ‖x‖)
  have hwi_ae : partialQ Q i =ᵐ[volume] wi := by
    have hae0 : ∀ᵐ x : Space n, x ≠ 0 := mem_ae_iff.mpr (by simpa using volume_singleton_space hn 0)
    filter_upwards [hae0] with x hx
    exact hg_eq i x hx
  have hdQ_en : HasEnergy s (partialQ Q i) :=
    (partialQ_hasEnergy_and_bounds hn hs0 hs1 h2sn hp1 hp2 hQ i).1
  have hwi_en : HasEnergy s wi := hasEnergy_congr_ae hdQ_en hwi_ae
  have hdQ_ker : ∀ w : Space n → ℝ, HasEnergy s w → linearized s p Q (partialQ Q i) w = 0 :=
    fun w hw => ker_of_hasEnergy hn hs0 hs1 h2sn hp1 hp2 hQ_en hQnn hdQ_en
      (partialQ_ker hn hs0 hs1 h2sn hp1 hp2 hQ i) hw
  have hwi_ker : ∀ w : Space n → ℝ, HasEnergy s w → linearized s p Q wi w = 0 := by
    intro w hw
    rw [← linearized_congr_ae s p Q hwi_ae (EventuallyEq.refl _ w)]
    exact hdQ_ker w hw
  have hwi_ne : ¬ (wi =ᵐ[volume] 0) := by
    intro h0
    exact partialQ_ne_ae_zero hn hQ_en.1 hQ_sm hQ.2.2.1 hQ_rad i (hwi_ae.trans h0)
  -- ∫ wi^2 > 0
  have hwi_l2_pos : 0 < ∫ x, (wi x) ^ 2 := by
    have hnn : 0 ≤ ∫ x, (wi x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso; apply hwi_ne
      have hsq0 : (fun x => (wi x) ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hwi_en.1.integrable_sq).mp heq.symm
      filter_upwards [hsq0] with x hx
      exact sq_eq_zero_iff.mp hx
  -- Orthogonal projection c := (∫ vi * wi) / (∫ wi^2)
  let c : ℝ := (∫ x, vi x * wi x) / (∫ x, (wi x) ^ 2)
  let b : ℝ → ℝ := fun r => a r - c * g r
  have hb_meas : Measurable b := ha_meas.sub (measurable_const.mul hg_meas)
  let u : Space n → ℝ := fun x => b ‖x‖ * (x i / ‖x‖)
  have hu_eq : u = vi - c • wi := by
    ext x; simp only [u, b, vi, wi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hu_en : HasEnergy s u := by rw [hu_eq]; exact hasEnergy_sub hv_en (hasEnergy_smul c hwi_en)
  have hu_ker : ∀ w : Space n → ℝ, HasEnergy s w → linearized s p Q u w = 0 := by
    intro w hw
    rw [hu_eq, linearized_sub_left hn hs0 h2sn hp1 hp2 hQ_en hQnn hv_en (hasEnergy_smul c hwi_en) hw,
      linearized_smul_left, hv_ker w hw, hwi_ker w hw, mul_zero, sub_self]
  have hu_orth : ∫ x, u x * wi x = 0 := by
    have heq : (fun x => u x * wi x) = fun x => vi x * wi x - c * (wi x) ^ 2 := by
      ext x; rw [hu_eq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, integral_sub (integrable_mul_of_memLp2 hv_en.1 hwi_en.1)
      (hwi_en.1.integrable_sq.const_mul c), integral_const_mul]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hwi_l2_pos.ne', sub_self]
  -- Helper: constant sign on any radial kernel combination (α * b + β * g)
  have hcs_comb : ∀ α β : ℝ,
      (∀ᵐ x : Space n, 0 ≤ α * b ‖x‖ + β * g ‖x‖) ∨ (∀ᵐ x : Space n, α * b ‖x‖ + β * g ‖x‖ ≤ 0) := by
    intro α β
    let hprof : ℝ → ℝ := fun r => α * b r + β * g r
    have hh_meas : Measurable hprof := (measurable_const.mul hb_meas).add (measurable_const.mul hg_meas)
    let f : Space n → ℝ := fun x => hprof ‖x‖ * (x i / ‖x‖)
    have hf_eq : f = α • u + β • wi := by
      ext x; simp only [f, hprof, u, wi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hf_en : HasEnergy s f := by
      rw [hf_eq]; exact hasEnergy_add (hasEnergy_smul α hu_en) (hasEnergy_smul β hwi_en)
    have hf_lin0 : linearized s p Q f f = 0 := by
      rw [hf_eq, linearized_add_left hn hs0 h2sn hp1 hp2 hQ_en hQnn
          (hasEnergy_smul α hu_en) (hasEnergy_smul β hwi_en) (hf_eq ▸ hf_en),
        linearized_smul_left, linearized_smul_left,
        hu_ker _ (hf_eq ▸ hf_en), hwi_ker _ (hf_eq ▸ hf_en), mul_zero, mul_zero, add_zero]
    exact constant_sign_radial_profile hn hs0 hs1 h2sn hp1 hp2 hQ i hh_meas hf_en hf_lin0
  -- Deduce u =ᵐ 0!
  have hu_zero : u =ᵐ[volume] 0 := by
    have hcs_u := constant_sign_radial_profile hn hs0 hs1 h2sn hp1 hp2 hQ i hb_meas hu_en (hu_ker u hu_en)
    have hcs_w := constant_sign_radial_profile hn hs0 hs1 h2sn hp1 hp2 hQ i hg_meas hwi_en (hwi_ker wi hwi_en)
    -- u * wi has constant sign a.e. and integral 0, hence u * wi = 0 a.e.
    have huw_int : Integrable (fun x => u x * wi x) volume :=
      integrable_mul_of_memLp2 hu_en.1 hwi_en.1
    have huw_zero : (fun x => u x * wi x) =ᵐ[volume] 0 := by
      have hconst_sign : (∀ᵐ x : Space n, 0 ≤ u x * wi x) ∨ (∀ᵐ x : Space n, u x * wi x ≤ 0) := by
        have hfac : ∀ x : Space n, u x * wi x = (b ‖x‖ * g ‖x‖) * (x i / ‖x‖) ^ 2 := by
          intro x; dsimp only [u, wi]; ring
        rcases hcs_u with hu_p | hu_n <;> rcases hcs_w with hw_p | hw_n
        · left; filter_upwards [hu_p, hw_p] with x hx1 hx2; rw [hfac x]; positivity
        · right; filter_upwards [hu_p, hw_n] with x hx1 hx2
          rw [hfac x]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx1 hx2) (sq_nonneg _)
        · right; filter_upwards [hu_n, hw_p] with x hx1 hx2
          rw [hfac x]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx1 hx2) (sq_nonneg _)
        · left; filter_upwards [hu_n, hw_n] with x hx1 hx2
          rw [hfac x]; exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hx1 hx2) (sq_nonneg _)
      rcases hconst_sign with hp_ae | hn_ae
      · exact (integral_eq_zero_iff_of_nonneg_ae hp_ae huw_int).mp hu_orth
      · have hneg_int : Integrable (fun x => -(u x * wi x)) volume := huw_int.neg
        have hneg_nn : ∀ᵐ x : Space n, 0 ≤ -(u x * wi x) := by
          filter_upwards [hn_ae] with x hx; linarith
        have hneg_zero : (fun x => -(u x * wi x)) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae hneg_nn hneg_int).mp
            (by rw [integral_neg, hu_orth, neg_zero])
        filter_upwards [hneg_zero] with x hx; linarith [show -(u x * wi x) = 0 from hx]
    -- Hence b ‖x‖ * g ‖x‖ = 0 a.e.
    have hbg_zero : ∀ᵐ x : Space n, b ‖x‖ * g ‖x‖ = 0 := by
      have hae0 : ∀ᵐ x : Space n, x ≠ 0 := mem_ae_iff.mpr (by simpa using volume_singleton_space hn 0)
      have haei : ∀ᵐ x : Space n, x i ≠ 0 := by
        rw [ae_iff]
        have heq : {x : Space n | ¬ x i ≠ 0} = {x : Space n | x i = 0} := by
          ext x; simp
        rw [heq]; exact volume_coord_eq_zero i
      filter_upwards [huw_zero, hae0, haei] with x hx hx0 hxi
      have hfac : u x * wi x = (b ‖x‖ * g ‖x‖) * (x i / ‖x‖) ^ 2 := by dsimp only [u, wi]; ring
      rw [Pi.zero_apply, hfac] at hx
      have hsq_pos : 0 < (x i / ‖x‖) ^ 2 :=
        sq_pos_of_ne_zero (div_ne_zero hxi (norm_pos_iff.mpr hx0).ne')
      rcases mul_eq_zero.mp hx with h1 | h2
      · exact h1
      · linarith
    -- Suppose u is not a.e. zero, get contradiction via u + wi or u - wi
    by_contra hu_ne
    have hSu_pos : volume {x : Space n | b ‖x‖ ≠ 0} ≠ 0 := by
      intro h0
      apply hu_ne
      have hae_b0 : ∀ᵐ x : Space n, b ‖x‖ = 0 := by
        rw [ae_iff]; simpa using h0
      filter_upwards [hae_b0] with x hx; simp [u, hx]
    have hSw_pos : volume {x : Space n | g ‖x‖ ≠ 0} ≠ 0 := by
      intro h0
      apply hwi_ne
      have hae_g0 : ∀ᵐ x : Space n, g ‖x‖ = 0 := by
        rw [ae_iff]; simpa using h0
      filter_upwards [hae_g0] with x hx; simp [wi, hx]
    -- Helper: if f is > 0 on positive-measure set and < 0 on positive-measure set, contradicts constant sign
    have hcontra_sign : ∀ (α β : ℝ),
        volume {x : Space n | 0 < α * b ‖x‖ + β * g ‖x‖} ≠ 0 →
        volume {x : Space n | α * b ‖x‖ + β * g ‖x‖ < 0} ≠ 0 → False := by
      intro α β hpos hneg
      rcases hcs_comb α β with hnn | hnp
      · apply hneg
        have hle : {x : Space n | α * b ‖x‖ + β * g ‖x‖ < 0} ⊆
            {x : Space n | ¬ (0 ≤ α * b ‖x‖ + β * g ‖x‖)} := fun x hx => not_le.mpr hx
        exact measure_mono_null hle (ae_iff.mp hnn)
      · apply hpos
        have hle : {x : Space n | 0 < α * b ‖x‖ + β * g ‖x‖} ⊆
            {x : Space n | ¬ (α * b ‖x‖ + β * g ‖x‖ ≤ 0)} := fun x hx => not_le.mpr hx
        exact measure_mono_null hle (ae_iff.mp hnp)
    -- Null sets for b = 0 ∧ g = 0 and sign violations
    let Good : Set (Space n) := {x | b ‖x‖ * g ‖x‖ = 0}
    have hGood_compl : volume Goodᶜ = 0 := ae_iff.mp hbg_zero
    -- Check all 4 sign combinations of (b, g)
    rcases hcs_u with hb_p | hb_n <;> rcases hcs_w with hg_p | hg_n
    · -- b ≥ 0, g ≥ 0 => use α = 1, β = -1 (i.e. b - g)
      have hpos : volume {x : Space n | 0 < 1 * b ‖x‖ + (-1) * g ‖x‖} ≠ 0 := by
        intro h0; apply hSu_pos
        have hsub : {x : Space n | b ‖x‖ ≠ 0} ⊆
            {x | 0 < 1 * b ‖x‖ + (-1) * g ‖x‖} ∪ Goodᶜ ∪ {x | ¬ (0 ≤ b ‖x‖)} := by
          intro x hx
          by_cases h1 : x ∈ Goodᶜ
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : 0 ≤ b ‖x‖
            · left; left
              have hbg : b ‖x‖ * g ‖x‖ = 0 := not_not.mp h1
              have hg0 : g ‖x‖ = 0 := (mul_eq_zero.mp hbg).resolve_left hx
              have hbpos : 0 < b ‖x‖ := lt_of_le_of_ne h2 (Ne.symm hx)
              change 0 < 1 * b ‖x‖ + (-1) * g ‖x‖
              rw [hg0]; linarith
            · exact Or.inr h2
        exact measure_mono_null hsub (measure_union_null (measure_union_null h0 hGood_compl) (ae_iff.mp hb_p))
      have hneg : volume {x : Space n | 1 * b ‖x‖ + (-1) * g ‖x‖ < 0} ≠ 0 := by
        intro h0; apply hSw_pos
        have hsub : {x : Space n | g ‖x‖ ≠ 0} ⊆
            {x | 1 * b ‖x‖ + (-1) * g ‖x‖ < 0} ∪ Goodᶜ ∪ {x | ¬ (0 ≤ g ‖x‖)} := by
          intro x hx
          by_cases h1 : x ∈ Goodᶜ
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : 0 ≤ g ‖x‖
            · left; left
              have hbg : b ‖x‖ * g ‖x‖ = 0 := not_not.mp h1
              have hb0 : b ‖x‖ = 0 := (mul_eq_zero.mp hbg).resolve_right hx
              have hgpos : 0 < g ‖x‖ := lt_of_le_of_ne h2 (Ne.symm hx)
              change 1 * b ‖x‖ + (-1) * g ‖x‖ < 0
              rw [hb0]; linarith
            · exact Or.inr h2
        exact measure_mono_null hsub (measure_union_null (measure_union_null h0 hGood_compl) (ae_iff.mp hg_p))
      exact hcontra_sign 1 (-1) hpos hneg
    · -- b ≥ 0, g ≤ 0 => use α = 1, β = 1 (i.e. b + g)
      have hpos : volume {x : Space n | 0 < 1 * b ‖x‖ + 1 * g ‖x‖} ≠ 0 := by
        intro h0; apply hSu_pos
        have hsub : {x : Space n | b ‖x‖ ≠ 0} ⊆
            {x | 0 < 1 * b ‖x‖ + 1 * g ‖x‖} ∪ Goodᶜ ∪ {x | ¬ (0 ≤ b ‖x‖)} := by
          intro x hx
          by_cases h1 : x ∈ Goodᶜ
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : 0 ≤ b ‖x‖
            · left; left
              have hbg : b ‖x‖ * g ‖x‖ = 0 := not_not.mp h1
              have hg0 : g ‖x‖ = 0 := (mul_eq_zero.mp hbg).resolve_left hx
              have hbpos : 0 < b ‖x‖ := lt_of_le_of_ne h2 (Ne.symm hx)
              change 0 < 1 * b ‖x‖ + 1 * g ‖x‖
              rw [hg0]; linarith
            · exact Or.inr h2
        exact measure_mono_null hsub (measure_union_null (measure_union_null h0 hGood_compl) (ae_iff.mp hb_p))
      have hneg : volume {x : Space n | 1 * b ‖x‖ + 1 * g ‖x‖ < 0} ≠ 0 := by
        intro h0; apply hSw_pos
        have hsub : {x : Space n | g ‖x‖ ≠ 0} ⊆
            {x | 1 * b ‖x‖ + 1 * g ‖x‖ < 0} ∪ Goodᶜ ∪ {x | ¬ (g ‖x‖ ≤ 0)} := by
          intro x hx
          by_cases h1 : x ∈ Goodᶜ
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : g ‖x‖ ≤ 0
            · left; left
              have hbg : b ‖x‖ * g ‖x‖ = 0 := not_not.mp h1
              have hb0 : b ‖x‖ = 0 := (mul_eq_zero.mp hbg).resolve_right hx
              have hgneg : g ‖x‖ < 0 := lt_of_le_of_ne h2 hx
              change 1 * b ‖x‖ + 1 * g ‖x‖ < 0
              rw [hb0]; linarith
            · exact Or.inr h2
        exact measure_mono_null hsub (measure_union_null (measure_union_null h0 hGood_compl) (ae_iff.mp hg_n))
      exact hcontra_sign 1 1 hpos hneg
    · -- b ≤ 0, g ≥ 0 => use α = 1, β = 1 (i.e. b + g)
      have hpos : volume {x : Space n | 0 < 1 * b ‖x‖ + 1 * g ‖x‖} ≠ 0 := by
        intro h0; apply hSw_pos
        have hsub : {x : Space n | g ‖x‖ ≠ 0} ⊆
            {x | 0 < 1 * b ‖x‖ + 1 * g ‖x‖} ∪ Goodᶜ ∪ {x | ¬ (0 ≤ g ‖x‖)} := by
          intro x hx
          by_cases h1 : x ∈ Goodᶜ
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : 0 ≤ g ‖x‖
            · left; left
              have hbg : b ‖x‖ * g ‖x‖ = 0 := not_not.mp h1
              have hb0 : b ‖x‖ = 0 := (mul_eq_zero.mp hbg).resolve_right hx
              have hgpos : 0 < g ‖x‖ := lt_of_le_of_ne h2 (Ne.symm hx)
              change 0 < 1 * b ‖x‖ + 1 * g ‖x‖
              rw [hb0]; linarith
            · exact Or.inr h2
        exact measure_mono_null hsub (measure_union_null (measure_union_null h0 hGood_compl) (ae_iff.mp hg_p))
      have hneg : volume {x : Space n | 1 * b ‖x‖ + 1 * g ‖x‖ < 0} ≠ 0 := by
        intro h0; apply hSu_pos
        have hsub : {x : Space n | b ‖x‖ ≠ 0} ⊆
            {x | 1 * b ‖x‖ + 1 * g ‖x‖ < 0} ∪ Goodᶜ ∪ {x | ¬ (b ‖x‖ ≤ 0)} := by
          intro x hx
          by_cases h1 : x ∈ Goodᶜ
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : b ‖x‖ ≤ 0
            · left; left
              have hbg : b ‖x‖ * g ‖x‖ = 0 := not_not.mp h1
              have hg0 : g ‖x‖ = 0 := (mul_eq_zero.mp hbg).resolve_left hx
              have hbneg : b ‖x‖ < 0 := lt_of_le_of_ne h2 hx
              change 1 * b ‖x‖ + 1 * g ‖x‖ < 0
              rw [hg0]; linarith
            · exact Or.inr h2
        exact measure_mono_null hsub (measure_union_null (measure_union_null h0 hGood_compl) (ae_iff.mp hb_n))
      exact hcontra_sign 1 1 hpos hneg
    · -- b ≤ 0, g ≤ 0 => use α = 1, β = -1 (i.e. b - g)
      have hpos : volume {x : Space n | 0 < 1 * b ‖x‖ + (-1) * g ‖x‖} ≠ 0 := by
        intro h0; apply hSw_pos
        have hsub : {x : Space n | g ‖x‖ ≠ 0} ⊆
            {x | 0 < 1 * b ‖x‖ + (-1) * g ‖x‖} ∪ Goodᶜ ∪ {x | ¬ (g ‖x‖ ≤ 0)} := by
          intro x hx
          by_cases h1 : x ∈ Goodᶜ
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : g ‖x‖ ≤ 0
            · left; left
              have hbg : b ‖x‖ * g ‖x‖ = 0 := not_not.mp h1
              have hb0 : b ‖x‖ = 0 := (mul_eq_zero.mp hbg).resolve_right hx
              have hgneg : g ‖x‖ < 0 := lt_of_le_of_ne h2 hx
              change 0 < 1 * b ‖x‖ + (-1) * g ‖x‖
              rw [hb0]; linarith
            · exact Or.inr h2
        exact measure_mono_null hsub (measure_union_null (measure_union_null h0 hGood_compl) (ae_iff.mp hg_n))
      have hneg : volume {x : Space n | 1 * b ‖x‖ + (-1) * g ‖x‖ < 0} ≠ 0 := by
        intro h0; apply hSu_pos
        have hsub : {x : Space n | b ‖x‖ ≠ 0} ⊆
            {x | 1 * b ‖x‖ + (-1) * g ‖x‖ < 0} ∪ Goodᶜ ∪ {x | ¬ (b ‖x‖ ≤ 0)} := by
          intro x hx
          by_cases h1 : x ∈ Goodᶜ
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : b ‖x‖ ≤ 0
            · left; left
              have hbg : b ‖x‖ * g ‖x‖ = 0 := not_not.mp h1
              have hg0 : g ‖x‖ = 0 := (mul_eq_zero.mp hbg).resolve_left hx
              have hbneg : b ‖x‖ < 0 := lt_of_le_of_ne h2 hx
              change 1 * b ‖x‖ + (-1) * g ‖x‖ < 0
              rw [hg0]; linarith
            · exact Or.inr h2
        exact measure_mono_null hsub (measure_union_null (measure_union_null h0 hGood_compl) (ae_iff.mp hb_n))
      exact hcontra_sign 1 (-1) hpos hneg
  refine ⟨c, ?_⟩
  filter_upwards [hu_zero, hwi_ae] with x hx1 hx2
  rw [Pi.zero_apply, hu_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx1
  rw [hx2]; linarith

/-- Finite sum of `HasEnergy` functions has finite energy. -/
lemma hasEnergy_finset_sum {n : ℕ} {s : ℝ} {ι : Type*} (S : Finset ι)
    (f : ι → Space n → ℝ) (hf : ∀ i ∈ S, HasEnergy s (f i)) :
    HasEnergy s (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hasEnergy_zero (n := n) s
  | insert a S ha ih =>
    have heq : (fun x => ∑ i ∈ insert a S, f i x) = f a + (fun x => ∑ i ∈ S, f i x) := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact hasEnergy_add (hf a (Finset.mem_insert_self a S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of `linearized` over a finite sum in the first argument. -/
lemma linearized_finset_sum_left {n : ℕ} (hn : 0 < n) {s p : ℝ}
    (hs0 : 0 < s) (h2sn : 2 * s < (n : ℝ))
    (hp1 : 1 < p) (hp2 : p < ((n : ℝ) + 2 * s) / ((n : ℝ) - 2 * s))
    {Q v : Space n → ℝ} (hQ : HasEnergy s Q) (hQnn : ∀ x, 0 ≤ Q x) (hv : HasEnergy s v)
    {ι : Type*} (S : Finset ι) (f : ι → Space n → ℝ) (hf : ∀ i ∈ S, HasEnergy s (f i)) :
    linearized s p Q (fun x => ∑ i ∈ S, f i x) v = ∑ i ∈ S, linearized s p Q (f i) v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold linearized energy
    simp
  | insert a S ha ih =>
    have heq : (fun x => ∑ i ∈ insert a S, f i x) = f a + (fun x => ∑ i ∈ S, f i x) := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha,
      linearized_add_left hn hs0 h2sn hp1 hp2 hQ hQnn
        (hf a (Finset.mem_insert_self a S))
        (hasEnergy_finset_sum S f fun i hi => hf i (Finset.mem_insert_of_mem hi)) hv,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end OMA.Mo495969

theorem OMA.solution : type_of% @OMA.S_mo_495969.main := by
  intro n s p hn2 hs0 hs1 h2sn hp1 hp2 Q hQ v hv hv_deg
  have hn : 0 < n := by omega
  open OMA.S_mo_495969 OMA.Mo495969 MeasureTheory in
  constructor
  · intro hv_ker
    rcases hv_deg with ⟨a, ha_meas, hv_eq⟩
    have hcomp : ∀ i : Fin n, ∃ c : ℝ,
        (fun x : Space n => a i ‖x‖ * (x i / ‖x‖)) =ᵐ[volume]
          fun x => c * partialQ Q i x := by
      intro i
      obtain ⟨hvi_en, hvi_ker⟩ :=
        decouple_degreeOne hn hs0 hs1 h2sn hp1 hp2 hQ hv hv_eq hv_ker i
      exact single_component_eq_smul_partialQ hn hs0 hs1 h2sn hp1 hp2 hQ i (ha_meas i) hvi_en hvi_ker
    choose c hc using hcomp
    refine ⟨c, ?_⟩
    have hsum_ae : (fun x : Space n => ∑ i, a i ‖x‖ * (x i / ‖x‖)) =ᵐ[volume]
        fun x => ∑ i, c i * partialQ Q i x := by
      have hall : ∀ᵐ x : Space n, ∀ i : Fin n, a i ‖x‖ * (x i / ‖x‖) = c i * partialQ Q i x :=
        ae_all_iff.mpr hc
      filter_upwards [hall] with x hx
      exact Finset.sum_congr rfl fun i _ => hx i
    exact hv_eq.trans hsum_ae
  · rintro ⟨c, hc⟩ φ hφ_sm hφ_supp
    have hQ_en : HasEnergy s Q := hQ.1
    have hQnn : ∀ x, 0 ≤ Q x := fun x => (hQ.2.2.1 x).le
    have hφ_en : HasEnergy s φ := hasEnergy_of_contDiff_hasCompactSupport hn hs0 hs1 hφ_sm hφ_supp
    have hterm_en : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasEnergy s (fun x => c i * partialQ Q i x) := fun i _ =>
      hasEnergy_smul (c i) (partialQ_hasEnergy_and_bounds hn hs0 hs1 h2sn hp1 hp2 hQ i).1
    have hsum_en : HasEnergy s (fun x => ∑ i : Fin n, c i * partialQ Q i x) :=
      hasEnergy_finset_sum Finset.univ (fun i x => c i * partialQ Q i x) hterm_en
    rw [linearized_congr_ae s p Q hc (EventuallyEq.refl _ φ)]
    change linearized s p Q (fun x => ∑ i : Fin n, c i * partialQ Q i x) φ = 0
    rw [linearized_finset_sum_left hn hs0 h2sn hp1 hp2 hQ_en hQnn hφ_en Finset.univ
        (fun i x => c i * partialQ Q i x) hterm_en]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hsm : (fun x => c i * partialQ Q i x) = c i • partialQ Q i := by ext x; rfl
    rw [hsm, linearized_smul_left,
      partialQ_ker hn hs0 hs1 h2sn hp1 hp2 hQ i φ hφ_sm hφ_supp, mul_zero]
