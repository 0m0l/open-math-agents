import OMAReductions.R_Erdos1002_erdos_1002_R1_H1_R2
import Mathlib

open Filter Finset MeasureTheory ProbabilityTheory Set BigOperators
open scoped Topology ENNReal NNReal Real

namespace Erdos1002Proof

private noncomputable def cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
private noncomputable def cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
private noncomputable def convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
  Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
    (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
private noncomputable def convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
private noncomputable def convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
private noncomputable def convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
private noncomputable def convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
private noncomputable def convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
private noncomputable def convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
private noncomputable def sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Finset.Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
private noncomputable def recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
private noncomputable def recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
private noncomputable def recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
private noncomputable def recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
private noncomputable def gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
private noncomputable def gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
private noncomputable def gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
private def cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
  let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
private noncomputable def cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
private noncomputable def cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
private noncomputable def transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
private noncomputable def gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
private noncomputable def renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
private noncomputable def gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
private noncomputable def gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
private def InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
private noncomputable def gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
private noncomputable def cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
private noncomputable def truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
private noncomputable def eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
private noncomputable def fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
private noncomputable def fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
private noncomputable def periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
private lemma integrableOn_neg_log_Ioc : IntegrableOn (fun x : ℝ => -Real.log x) (Ioc 0 1) volume := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.integrableOn_neg_log_Ioc
private lemma cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
private lemma cylTuple_cons_eq (d : ℕ) (r : List ℕ) : cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := rfl
private noncomputable def badRatioSet (j K B₀ : ℕ) (δ' : ℝ) : Set ℝ :=
  {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ ((B₀ : ℝ) < (cfDigit α (j - 1) : ℝ) ∨
    ∃ k₁ k₂ : ℤ, (k₁ ≠ 0 ∨ k₂ ≠ 0) ∧ |k₁| ≤ K ∧ |k₂| ≤ K ∧
      |(k₂ : ℝ) * (convQ α j : ℝ) - (k₁ : ℝ) * Nat.cast (convQPrev α j)| < δ' * (convQ α j : ℝ))}
private noncomputable def rLow (n : ℕ) : ℕ :=
  Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
private noncomputable def rHigh (n : ℕ) : ℕ :=
  Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))

private lemma cfAlpha_irrational : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < cfAlpha α j ∧ cfAlpha α j < 1 ∧ Irrational (cfAlpha α j) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.1
private lemma cfDigit_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.1
private lemma convQ_zero : ∀ {α : ℝ}, convQ α 0 = 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.1
private lemma convP_zero : ∀ {α : ℝ}, convP α 0 = 0 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.1
private lemma convQ_one : ∀ {α : ℝ}, convQ α 1 = cfDigit α 0 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.1
private lemma convP_one : ∀ {α : ℝ}, convP α 1 = 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.2.1
private lemma convQ_succ : ∀ {α : ℝ} (j : ℕ), convQ α (j + 1) = cfDigit α j * convQ α j + convQPrev α j := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.2.2.1
private lemma convP_succ : ∀ {α : ℝ} (j : ℕ), convP α (j + 1) = cfDigit α j * convP α j + (match j with | 0 => 1 | k + 1 => convP α k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.2.2.2.1
private lemma convQ_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < convQ α j := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.2.2.2.2.1
private lemma convQ_mono : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), convQ α j ≤ convQ α (j + 1) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.2.2.2.2.2.1
private lemma conv_error : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, (convQ α j : ℝ) * α - (convP α j : ℝ) = (-1 : ℝ) ^ j * convTheta α j := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma conv_det : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, (convP α (j + 1) : ℤ) * convQ α j - (convP α j : ℤ) * convQ α (j + 1) = (-1 : ℤ) ^ j := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma convTheta_lt_inv_convQ_succ : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), convTheta α j < 1 / (convQ α (j + 1) : ℝ) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma recErr_bounds : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n : ℕ), ∀ j : ℕ, 0 ≤ recErr α n j ∧ recErr α n j < 4 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle.2.2.2.1
private lemma recTerm_abs_le : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ), |recTerm α n j| ≤ (cfDigit α j : ℝ) + 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle.2.2.2.2.2
private lemma isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.1
private lemma gaussMap_iter_eq_cfAlpha : ∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.1
private lemma gaussDensity_pos : ∀ {x : ℝ} (hx : 0 ≤ x), 0 < gaussDensity x := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.1
private lemma gaussDensity_le : ∀ {x : ℝ} (hx : 0 ≤ x), gaussDensity x ≤ (Real.log 2)⁻¹ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.1
private lemma ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.1
private lemma ae_irrational_gaussMeasure : ∀ᵐ x ∂gaussMeasure, Irrational x := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.1
private lemma cylTuple_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    let (p, q, p', q') := cylTuple w
    0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q') := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.1
private lemma cylTuple_det : ∀ w : List ℕ,
    let (p, q, p', q') := cylTuple w
    (p : ℤ) * q' - (p' : ℤ) * q = (-1 : ℤ) ^ (w.length + 1) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.1
private lemma cylMap_nil : ∀ (y : ℝ), cylMap [] y = y := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.1
private lemma cylMap_mem_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1), cylMap w y ∈ Ioo (0 : ℝ) 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma cylMap_sub_abs : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y), |cylMap w x - cylMap w y| ≤ |x - y| / ((cylTuple w).2.1 : ℝ) ^ 2 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma measurable_gaussMap : Measurable gaussMap := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMap_measurePreserving : MeasurePreserving gaussMap gaussMeasure gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma transferOp_duality_real : ∀ {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N), ∫ x, transferOp g x * h x ∂gaussMeasure = ∫ x, g x * h (gaussMap x) ∂gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMixRho_pos : 0 < gaussMixRho := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMixRho_lt_one : gaussMixRho < 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMixC_pos : 0 < gaussMixC := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma osc_cyl_ibp : ∀ {a b q₁ q₀ C D : ℝ} (hab : a ≤ b) (hb1 : b ≤ 1)
    (ha0 : 0 ≤ a) (hq₁ : 0 < q₁) (hq₀ : 0 ≤ q₀) (hqle : q₀ ≤ q₁)
    (hΔ : D * q₁ - C * q₀ ≠ 0), ‖∫ y in a..b, ((1 / (q₁ + q₀ * y) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / (q₁ + q₀ * y)))‖ ≤
      4 / |D * q₁ - C * q₀| := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private instance : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
private lemma volume_restrict_Ioo_real_le_gauss : ∀ {s : Set ℝ} (hs : MeasurableSet s), (volume.restrict (Ioo (0 : ℝ) 1)).real s ≤ (2 * Real.log 2) * gaussMeasure.real s := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.1
private lemma psi_mixing_cone_func : ∀ {g h : ℝ → ℝ} (hg : InCone2 g) (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ), |∫ x, g x * h (gaussMap^[m] x) ∂gaussMeasure - ∫ x, h x ∂gaussMeasure| ≤
      gaussMixC * gaussMixRho ^ m * ∫ x, |h x| ∂gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.1
private lemma cylMap_injOn : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), Set.InjOn (cylMap w) (Ici (0 : ℝ)) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.1
private lemma measurableSet_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), MeasurableSet (cylSet w) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.1
private lemma cylSet_subset_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.1
private lemma volume_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), (volume (cylSet w)).toReal =
      1 / (((cylTuple w).2.1 : ℝ) * (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ))) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.1
private lemma cylMap_irrational : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational y), Irrational (cylMap w y) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.1
private lemma cylMap_cfAlpha_and_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1), gaussMap^[w.length] (cylMap w y) = y ∧
      ∀ i : Fin w.length, cfDigit (cylMap w y) i.1 = w.get i := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.1
private lemma cylTuple_eq_convPair : ∀ {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.1
private lemma cylSet_disjoint_of_ne : ∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂), Disjoint (cylSet w₁) (cylSet w₂) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.1
private lemma volume_digit_gt : ∀ (j : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
      Real.exp 2 / (Real.log 2 * L) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma truncNegLog_bounds : ∀ {L x : ℝ} (hL : 0 ≤ L) (hx : x ∈ Ioc (0 : ℝ) 1), 1 ≤ truncNegLog L x ∧ truncNegLog L x ≤ 1 + L := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma transferOp_truncNegLog_mem_cone : ∀ {L : ℝ} (hL : 0 ≤ L), InCone2 (fun x => transferOp (truncNegLog L) x / ∫ y, truncNegLog L y ∂gaussMeasure) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma integral_neg_log_gaussMeasure : ∫ x, (-Real.log x) ∂gaussMeasure = Real.pi ^ 2 / (12 * Real.log 2) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma integrable_neg_log_gaussMeasure : Integrable (fun x => -Real.log x) gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma log_convQ_approx : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (r : ℕ), |Real.log (convQ α (r + 1) : ℝ) - ∑ j ∈ range (r + 1), (-Real.log (cfAlpha α j))| ≤
      Real.log 2 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma truncNegLog_iter_bounds : ∀ {L : ℝ} (hL : 0 ≤ L) (i : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1), 1 ≤ truncNegLog L (gaussMap^[i] x) ∧ truncNegLog L (gaussMap^[i] x) ≤ 1 + L := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private lemma cylTuple_append : ∀ (u v : List ℕ),
    let (p₁, q₁, p₁', q₁') := cylTuple u
    let (p₂, q₂, p₂', q₂') := cylTuple v
    cylTuple (u ++ v) =
      (p₁ * q₂ + p₁' * p₂, q₁ * q₂ + q₁' * p₂, p₁ * q₂' + p₁' * p₂', q₁ * q₂' + q₁' * p₂')
  | [], v => by
      rcases h : cylTuple v with ⟨p₂, q₂, p₂', q₂'⟩
      simp [cylTuple_nil_eq, cylTuple_cons_eq, h]
  | d :: rest, v => by
      have ih := cylTuple_append rest v
      rcases h1 : cylTuple rest with ⟨p₁, q₁, p₁', q₁'⟩
      rcases h2 : cylTuple v with ⟨p₂, q₂, p₂', q₂'⟩
      rw [h1, h2] at ih
      simp only [List.cons_append, cylTuple_nil_eq, cylTuple_cons_eq, h1, ih]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_)) <;> ring

private lemma cylTuple_reverse : ∀ w : List ℕ,
    let (p, q, p', q') := cylTuple w
    cylTuple w.reverse = (q', q, p', p)
  | [] => by simp [cylTuple_nil_eq, cylTuple_cons_eq]
  | d :: rest => by
      have ih := cylTuple_reverse rest
      rcases h : cylTuple rest with ⟨p, q, p', q'⟩
      rw [h] at ih
      simp only [List.reverse_cons, cylTuple_nil_eq, cylTuple_cons_eq, h]
      have happ := cylTuple_append rest.reverse [d]
      rw [ih] at happ
      simp only [cylTuple_nil_eq, cylTuple_cons_eq] at happ
      rw [happ]
      refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private lemma cylTuple_q_append_ge (u v : List ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) :
    (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1 := by
  have hb1 := cylTuple_bounds u hu
  have hb2 := cylTuple_bounds v hv
  have happ := cylTuple_append u v
  rcases h1 : cylTuple u with ⟨p₁, q₁, p₁', q₁'⟩
  rcases h2 : cylTuple v with ⟨p₂, q₂, p₂', q₂'⟩
  rw [h1] at happ hb1
  rw [h2] at happ hb2
  rw [happ]; dsimp only at hb1 hb2 ⊢
  have hq2 : 1 ≤ q₂ := hb2.1
  nlinarith

private lemma cylTuple_q_two_step (u : List ℕ) (d₁ d₂ : ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    2 * (cylTuple u).2.1 ≤ (cylTuple (u ++ [d₁, d₂])).2.1 := by
  have hb1 := cylTuple_bounds u hu
  have happ := cylTuple_append u [d₁, d₂]
  rcases h1 : cylTuple u with ⟨p₁, q₁, p₁', q₁'⟩
  rw [h1] at happ hb1
  simp only [cylTuple_nil_eq, cylTuple_cons_eq] at happ
  rw [happ]; dsimp only at hb1 ⊢
  have : 2 ≤ d₁ * (d₂ * 1 + 0) + 1 := by nlinarith
  nlinarith

private lemma cylTuple_q_exp_ge : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    2 ^ ((w.length - 1) / 2) ≤ (cylTuple w).2.1
  | [], _ => by simp [cylTuple_nil_eq, cylTuple_cons_eq]
  | [d], hd => by simp [cylTuple_nil_eq, cylTuple_cons_eq]; exact hd d (by simp)
  | [d₁, d₂], _ => by simp [cylTuple_nil_eq, cylTuple_cons_eq]
  | d₁ :: d₂ :: d₃ :: rest, hw => by
      have hr : ∀ d ∈ d₃ :: rest, 1 ≤ d := fun d hd => hw d (by simp [hd])
      have hd₁ : 1 ≤ d₁ := hw d₁ (by simp)
      have hd₂ : 1 ≤ d₂ := hw d₂ (by simp)
      have ih := cylTuple_q_exp_ge (d₃ :: rest) hr
      have hb := cylTuple_bounds (d₃ :: rest) hr
      rcases h1 : cylTuple (d₃ :: rest) with ⟨p, q, p', q'⟩
      rw [h1] at ih hb
      dsimp only at ih hb
      have hlen : ((d₁ :: d₂ :: d₃ :: rest).length - 1) / 2 = ((d₃ :: rest).length - 1) / 2 + 1 := by
        simp; omega
      rw [hlen, pow_succ]
      change _ ≤ (cylTuple (d₁ :: d₂ :: d₃ :: rest)).2.1
      have hct : cylTuple (d₁ :: d₂ :: d₃ :: rest) =
          (d₂ * q + p, d₁ * (d₂ * q + p) + q, d₂ * q' + p', d₁ * (d₂ * q' + p') + q') := by
        show (match cylTuple (d₂ :: d₃ :: rest) with | (p, q, p', q') => (q, d₁ * q + p, q', d₁ * q' + p')) = _
        have h2 : cylTuple (d₂ :: d₃ :: rest) = (q, d₂ * q + p, q', d₂ * q' + p') := by
          show (match cylTuple (d₃ :: rest) with | (p, q, p', q') => (q, d₂ * q + p, q', d₂ * q' + p')) = _
          rw [h1]
        rw [h2]
      rw [hct]; dsimp only
      have hq1 : 1 ≤ q := hb.1
      have hs1 : q ≤ d₂ * q + p := by nlinarith
      have hs2 : 2 * q ≤ d₁ * (d₂ * q + p) + q := by nlinarith
      omega

private lemma cylTuple_q_of_take_eq {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α) (m : ℕ) :
    let w := List.ofFn (fun i : Fin m => cfDigit α i.1)
    cylTuple w = (convP α m, convQ α m,
      (match m with | 0 => 1 | k + 1 => convP α k),
      (match m with | 0 => 0 | k + 1 => convQ α k)) := by
  intro w
  rcases m with _ | k
  · simp [w, cylTuple_nil_eq, cylTuple_cons_eq, convP_zero, convQ_zero]
  · change cylTuple (List.ofFn (fun i : Fin (k + 1) => cfDigit α i.1)) = _
    induction k with
    | zero =>
        simp [cylTuple_nil_eq, cylTuple_cons_eq, convP_zero, convQ_zero, convP_one, convQ_one]
    | succ k ih =>
        have hstep : List.ofFn (fun i : Fin (k + 2) => cfDigit α i.1) =
            List.ofFn (fun i : Fin (k + 1) => cfDigit α i.1) ++ [cfDigit α (k + 1)] := by
          refine List.ext_get (by simp) fun i hi1 hi2 => ?_
          simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
            List.getElem_singleton]
          split_ifs with hlt
          · rfl
          · have hi_eq : i = k + 1 := by simp at hi1; omega
            subst hi_eq; simp
        rw [hstep]
        have happ := cylTuple_append (List.ofFn (fun i : Fin (k + 1) => cfDigit α i.1)) [cfDigit α (k + 1)]
        rw [ih] at happ
        simp only [cylTuple_nil_eq, cylTuple_cons_eq] at happ
        rw [happ]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (by simp) (by simp)))
        · rw [convP_succ (k + 1)]; simp only []; ring
        · rw [convQ_succ (k + 1)]; dsimp only [convQPrev]; ring

private lemma convQ_two_step {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ) :
    2 * convQ α m ≤ convQ α (m + 2) := by
  have hd1 := cfDigit_pos hα0 hα1 hirr m
  have hd2 := cfDigit_pos hα0 hα1 hirr (m + 1)
  have h1 := cylTuple_q_of_take_eq hα0 hα1 hirr m
  have h2 := cylTuple_q_of_take_eq hα0 hα1 hirr (m + 2)
  have hpos : ∀ d ∈ List.ofFn (fun i : Fin m => cfDigit α i.1), 1 ≤ d := fun d hd => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα0 hα1 hirr i.1
  have heq : List.ofFn (fun i : Fin (m + 2) => cfDigit α i.1) =
      List.ofFn (fun i : Fin m => cfDigit α i.1) ++ [cfDigit α m, cfDigit α (m + 1)] := by
    refine List.ext_get (by simp) fun i hi1 hi2 => ?_
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt
    · rfl
    · have hi : i = m ∨ i = m + 1 := by simp at hi1; omega
      rcases hi with rfl | rfl <;> simp
  have hg := cylTuple_q_two_step (List.ofFn (fun i : Fin m => cfDigit α i.1))
    (cfDigit α m) (cfDigit α (m + 1)) hpos hd1 hd2
  rw [← heq, h2, h1] at hg; exact hg

private lemma convQ_exp_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ) :
    2 ^ ((m - 1) / 2) ≤ convQ α m := by
  have hpos : ∀ d ∈ List.ofFn (fun i : Fin m => cfDigit α i.1), 1 ≤ d := fun d hd => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα0 hα1 hirr i.1
  have hg := cylTuple_q_exp_ge (List.ofFn (fun i : Fin m => cfDigit α i.1)) hpos
  simp only [List.length_ofFn] at hg
  rw [cylTuple_q_of_take_eq hα0 hα1 hirr m] at hg; exact hg

private lemma convQ_mono_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) {a b : ℕ} (hab : a ≤ b) :
    convQ α a ≤ convQ α b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (convQ_mono hα0 hα1 hirr _)

private lemma volume_cylSet_ne_top {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) : volume (cylSet w) ≠ ⊤ :=
  ((measure_mono (cylSet_subset_Ioo hw)).trans_lt (by rw [Real.volume_Ioo]; simp)).ne

private lemma cyl_mem_of_digits {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ) :
    α ∈ cylSet (List.ofFn (fun i : Fin m => cfDigit α i.1)) := by
  set w := List.ofFn (fun i : Fin m => cfDigit α i.1)
  have hw : ∀ d ∈ w, 1 ≤ d := fun d hd => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα0 hα1 hirr i.1
  have ⟨hy0, hy1, _⟩ := cfAlpha_irrational hα0 hα1 hirr m
  refine ⟨cfAlpha α m, ⟨hy0, hy1⟩, ?_⟩
  have hct := cylTuple_q_of_take_eq hα0 hα1 hirr m
  cases m with
  | zero => simp [w, cylMap_nil, cfAlpha]
  | succ k =>
      have herr := conv_error hα0 hα1 hirr k
      have herr1 := conv_error hα0 hα1 hirr (k + 1)
      have hdet : (convP α (k + 1) : ℝ) * convQ α k - (convP α k : ℝ) * convQ α (k + 1) = (-1 : ℝ) ^ k := by
        exact_mod_cast conv_det hα0 hα1 hirr k
      have hth : convTheta α (k + 1) = convThetaPrev α (k + 1) * cfAlpha α (k + 1) := by
        simp [convTheta, convThetaPrev, mul_comm]
      have hqpos : (0 : ℝ) < convQ α (k + 1) := by exact_mod_cast convQ_pos hα0 hα1 hirr (k + 1)
      have hqk_nn : (0 : ℝ) ≤ convQ α k := Nat.cast_nonneg _
      have hden : 0 < (convQ α (k + 1) : ℝ) + (convQ α k : ℝ) * cfAlpha α (k + 1) := by nlinarith
      simp only [cylMap, w, hct]
      rw [div_eq_iff hden.ne']
      have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hpow : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by ring
      have heq1 : ((convQ α (k + 1) : ℝ) * α - convP α (k + 1)) =
          -(((convQ α k : ℝ) * α - convP α k) * cfAlpha α (k + 1)) := by
        have h1 : (-1 : ℝ) ^ (k + 1) * convTheta α (k + 1) = (convQ α (k + 1) : ℝ) * α - convP α (k + 1) := by
          rw [← herr1]
        have h2 : (-1 : ℝ) ^ k * convThetaPrev α (k + 1) = (convQ α k : ℝ) * α - convP α k := by
          simp only [convThetaPrev]; rw [← herr]
        rw [← h1, ← h2, hth, hpow]; ring
      linarith

private lemma cyl_sum_inv_q_le {m : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (F : Finset (List ℕ))
    (hF_len : ∀ w ∈ F, w.length = m) (hF_pos : ∀ w ∈ F, ∀ d ∈ w, 1 ≤ d)
    (hF_q : ∀ w ∈ F, ((cylTuple w).2.1 : ℝ) ≤ Q) :
    ∑ w ∈ F, (1 : ℝ) / ((cylTuple w).2.1 : ℝ) ≤ 16 * Q := by
  set S : ℕ := Nat.log 2 (Nat.floor Q)
  have hmap : ∀ w ∈ F, Nat.log 2 (cylTuple w).2.1 ∈ Finset.range (S + 1) := fun w hw => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (Nat.le_floor (hF_q w hw))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hscale : ∀ s ∈ Finset.range (S + 1),
      ∑ w ∈ F.filter (fun w => Nat.log 2 (cylTuple w).2.1 = s), (1 : ℝ) / ((cylTuple w).2.1 : ℝ) ≤
        8 * (2 : ℝ) ^ s := fun s _ => by
    set Fs := F.filter (fun w => Nat.log 2 (cylTuple w).2.1 = s)
    have hq_lo : ∀ w ∈ Fs, (2 : ℝ) ^ s ≤ ((cylTuple w).2.1 : ℝ) := fun w hw => by
      have hpos := (cylTuple_bounds w (hF_pos w (Finset.mem_filter.mp hw).1)).1
      have h : 2 ^ Nat.log 2 (cylTuple w).2.1 ≤ (cylTuple w).2.1 := Nat.pow_log_le_self 2 hpos.ne'
      rw [(Finset.mem_filter.mp hw).2] at h; exact_mod_cast h
    have hq_hi : ∀ w ∈ Fs, ((cylTuple w).2.1 : ℝ) ≤ (2 : ℝ) ^ (s + 1) := fun w hw => by
      have h := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (cylTuple w).2.1).le
      rw [(Finset.mem_filter.mp hw).2] at h; exact_mod_cast h
    have hcard : (Fs.card : ℝ) ≤ 8 * (4 : ℝ) ^ s := by
      have hsum_vol : ∑ w ∈ Fs, (volume (cylSet w)).toReal ≤ 1 := by
        have hdisj : Set.PairwiseDisjoint (Fs : Set (List ℕ)) cylSet := fun u hu v hv hne =>
          cylSet_disjoint_of_ne (hF_pos u (Finset.mem_filter.mp hu).1)
            (hF_pos v (Finset.mem_filter.mp hv).1)
            ((hF_len u (Finset.mem_filter.mp hu).1).trans (hF_len v (Finset.mem_filter.mp hv).1).symm) hne
        have hsub : (⋃ w ∈ Fs, cylSet w) ⊆ Ioo (0 : ℝ) 1 :=
          Set.iUnion₂_subset fun w hw => cylSet_subset_Ioo (hF_pos w (Finset.mem_filter.mp hw).1)
        have hmeas_u : volume (⋃ w ∈ Fs, cylSet w) = ∑ w ∈ Fs, volume (cylSet w) :=
          measure_biUnion_finset hdisj fun w hw => measurableSet_cylSet (hF_pos w (Finset.mem_filter.mp hw).1)
        have hle : volume (⋃ w ∈ Fs, cylSet w) ≤ 1 := by
          calc volume (⋃ w ∈ Fs, cylSet w) ≤ volume (Ioo (0 : ℝ) 1) := measure_mono hsub
            _ = 1 := by rw [Real.volume_Ioo]; simp
        rw [hmeas_u] at hle
        have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle
        rw [ENNReal.toReal_sum fun w hw => (volume_cylSet_ne_top (hF_pos w (Finset.mem_filter.mp hw).1)),
          ENNReal.toReal_one] at htr
        exact htr
      have hlb : ∀ w ∈ Fs, (1 : ℝ) / (8 * (4 : ℝ) ^ s) ≤ (volume (cylSet w)).toReal := fun w hw => by
        have hb := cylTuple_bounds w (hF_pos w (Finset.mem_filter.mp hw).1)
        rw [volume_cylSet (hF_pos w (Finset.mem_filter.mp hw).1)]
        rcases hct : cylTuple w with ⟨p, q, p', q'⟩
        rw [hct] at hb; dsimp only
        have hqq' : (q' : ℝ) ≤ q := by exact_mod_cast hb.2.1
        have hqhi := hq_hi w hw; rw [hct] at hqhi; dsimp only at hqhi
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hb.1
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h4 : ((2 : ℝ) ^ (s + 1)) ^ 2 = 4 * (4 : ℝ) ^ s := by
          rw [show (2 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ s by rw [pow_succ]; ring, mul_pow,
            show ((2 : ℝ) ^ s) ^ 2 = (2 ^ 2 : ℝ) ^ s by rw [← pow_mul, mul_comm, pow_mul]]; norm_num
        nlinarith
      have htot := (Finset.sum_le_sum hlb).trans hsum_vol
      rw [Finset.sum_const, nsmul_eq_mul] at htot
      have := mul_le_mul_of_nonneg_right htot (by positivity : (0 : ℝ) ≤ 8 * (4 : ℝ) ^ s)
      field_simp [(by positivity : (8 * (4 : ℝ) ^ s : ℝ) ≠ 0)] at this
      linarith
    calc ∑ w ∈ Fs, (1 : ℝ) / ((cylTuple w).2.1 : ℝ)
        ≤ ∑ _w ∈ Fs, (1 : ℝ) / (2 : ℝ) ^ s := Finset.sum_le_sum fun w hw =>
          one_div_le_one_div_of_le (by positivity) (hq_lo w hw)
      _ = (Fs.card : ℝ) / (2 : ℝ) ^ s := by simp [div_eq_mul_inv]
      _ ≤ (8 * (4 : ℝ) ^ s) / (2 : ℝ) ^ s := div_le_div_of_nonneg_right hcard (by positivity)
      _ = 8 * (2 : ℝ) ^ s := by
          rw [show (4 : ℝ) ^ s = (2 : ℝ) ^ s * (2 : ℝ) ^ s by rw [← mul_pow]; norm_num]
          field_simp [(by positivity : ((2 : ℝ) ^ s : ℝ) ≠ 0)]
  calc _ ≤ ∑ s ∈ Finset.range (S + 1), 8 * (2 : ℝ) ^ s := Finset.sum_le_sum hscale
    _ = 8 * ((2 : ℝ) ^ (S + 1) - 1) := by
        rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
    _ ≤ 16 * (2 : ℝ) ^ S := by rw [pow_succ]; linarith
    _ ≤ 16 * Q := by
        have h2S : (2 : ℝ) ^ S ≤ (Nat.floor Q : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hQ).ne'
        linarith [Nat.floor_le (by linarith : 0 ≤ Q)]

private lemma cyl_integral_change_var_sub {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (_hb1 : b ≤ 1) {F : ℝ → ℂ} :
    ‖∫ α in cylMap w '' Ioo a b, F α‖ =
      ‖∫ y in a..b,
        ((1 / (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y) ^ 2 : ℝ) : ℂ) *
          F (cylMap w y)‖ := by
  have hb := cylTuple_bounds w hw
  rcases hct : cylTuple w with ⟨p, q, p', q'⟩
  rw [hct] at hb
  have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
  have hq' : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hderiv : ∀ y ∈ Ioo a b,
      HasDerivWithinAt (cylMap w) ((-1 : ℝ) ^ w.length / ((q : ℝ) + (q' : ℝ) * y) ^ 2) (Ioo a b) y := by
    intro y hy
    have hden : 0 < (q : ℝ) + (q' : ℝ) * y := by nlinarith [hy.1]
    have hnum_d : HasDerivAt (fun t => (p : ℝ) + (p' : ℝ) * t) (p' : ℝ) y := by
      simpa using ((hasDerivAt_id y).const_mul (p' : ℝ)).const_add (p : ℝ)
    have hden_d : HasDerivAt (fun t => (q : ℝ) + (q' : ℝ) * t) (q' : ℝ) y := by
      simpa using ((hasDerivAt_id y).const_mul (q' : ℝ)).const_add (q : ℝ)
    have hdet : (p : ℝ) * q' - (p' : ℝ) * q = (-1 : ℝ) ^ (w.length + 1) := by
      have := cylTuple_det w; rw [hct] at this; exact_mod_cast this
    have hpow : (-1 : ℝ) ^ (w.length + 1) = -((-1 : ℝ) ^ w.length) := by ring
    have heq : cylMap w = fun t => ((p : ℝ) + (p' : ℝ) * t) / ((q : ℝ) + (q' : ℝ) * t) := by
      funext t; simp only [cylMap, hct]
    rw [heq]
    exact ((hnum_d.div hden_d hden.ne').congr_deriv (by rw [hpow] at hdet; field_simp [hden.ne']; linarith)).hasDerivWithinAt
  have hinj : Set.InjOn (cylMap w) (Ioo a b) :=
    (cylMap_injOn hw).mono fun _ (hx : _ ∈ Ioo a b) => ha0.trans hx.1.le
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj F,
    intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have hden : 0 < (q : ℝ) + (q' : ℝ) * y := by nlinarith [hy.1]
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (sq_pos_of_pos hden), Complex.real_smul]

private lemma cf_gold_osc_bound_sub {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (_hne : w ≠ [])
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, p.1 < w.length)
    (Λ : ℤ)
    (hΛ : Λ = ∑ p ∈ S, (-1 : ℤ) ^ (p.1 + w.length) * p.2 * ((cylTuple (w.take p.1)).2.1 : ℤ))
    (hn : 0 < n) (hΛ_ne : Λ ≠ 0) :
    ‖∫ α in cylMap w '' Ioo a b,
        Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1))‖ ≤
      4 / ((n : ℝ) * |(Λ : ℝ)|) := by
  have hb := cylTuple_bounds w hw
  have hdet_w := cylTuple_det w
  rcases hct : cylTuple w with ⟨p, q, p', q'⟩
  rw [hct] at hb hdet_w
  have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
  have hq'0 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hq'q : (q' : ℝ) ≤ q := by exact_mod_cast hb.2.1
  set C : ℝ := (n : ℝ) * ∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
    (((cylTuple (w.take s.1)).2.1 : ℝ) * (p : ℝ) - ((cylTuple (w.take s.1)).1 : ℝ) * (q : ℝ))
  set D : ℝ := (n : ℝ) * ∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
    (((cylTuple (w.take s.1)).2.1 : ℝ) * (p' : ℝ) - ((cylTuple (w.take s.1)).1 : ℝ) * (q' : ℝ))
  have hΔ_eq : D * (q : ℝ) - C * (q' : ℝ) = (n : ℝ) * (Λ : ℝ) := by
    have hdet_r : (p' : ℝ) * (q : ℝ) - (p : ℝ) * (q' : ℝ) = (-1 : ℝ) ^ w.length := by
      have hr : (p : ℝ) * q' - (p' : ℝ) * q = (-1 : ℝ) ^ (w.length + 1) := by exact_mod_cast hdet_w
      have hp : (-1 : ℝ) ^ (w.length + 1) = -((-1 : ℝ) ^ w.length) := by ring
      linarith
    have hΛ_r : (Λ : ℝ) = ∑ s ∈ S, (-1 : ℝ) ^ (s.1 + w.length) * (s.2 : ℝ) *
        ((cylTuple (w.take s.1)).2.1 : ℝ) := by rw [hΛ]; push_cast; rfl
    rw [hΛ_r]; dsimp only [C, D]
    have h1 : (n : ℝ) * (∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
          (((cylTuple (w.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.take s.1)).1 : ℝ) * q')) * q -
        (n : ℝ) * (∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
          (((cylTuple (w.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.take s.1)).1 : ℝ) * q)) * q' =
        (n : ℝ) * ∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
          (((cylTuple (w.take s.1)).2.1 : ℝ) * ((p' : ℝ) * q - (p : ℝ) * q')) := by
      rw [mul_assoc, Finset.sum_mul, mul_assoc, Finset.sum_mul, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hdet_r]; congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [pow_add]; ring
  have hΔ_ne : D * (q : ℝ) - C * (q' : ℝ) ≠ 0 := by
    rw [hΔ_eq]; exact mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hΛ_ne)
  have hphase_ae : ∀ᵐ y ∂(volume.restrict (Ioo a b)),
      (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w y) s.1 =
        (C + D * y) / ((q : ℝ) + (q' : ℝ) * y) := by
    have hq_null : ∀ᵐ y ∂(volume.restrict (Ioo a b)), Irrational y := by
      rw [ae_iff]
      have : {x : ℝ | ¬Irrational x} = Set.range ((↑) : ℚ → ℝ) := by ext x; simp [Irrational]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
        (by rw [this]; exact (Set.countable_range _).measure_zero volume))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hq_null] with y hy hyi
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hy.1, hy.2.trans_le hb1⟩
    have hαi := cylMap_irrational hw hy01 hyi
    have hαm := cylMap_mem_Ioo hw hy01
    have hdig := (cylMap_cfAlpha_and_digits hw hy01).2
    have hden : 0 < (q : ℝ) + (q' : ℝ) * y := by nlinarith [hy01.1]
    have hterm : ∀ s ∈ S, convTheta (cylMap w y) s.1 =
        (-1 : ℝ) ^ s.1 * ((((cylTuple (w.take s.1)).2.1 : ℝ) * p -
          ((cylTuple (w.take s.1)).1 : ℝ) * q) +
          (((cylTuple (w.take s.1)).2.1 : ℝ) * p' -
          ((cylTuple (w.take s.1)).1 : ℝ) * q') * y) / ((q : ℝ) + (q' : ℝ) * y) := by
      intro s hs
      have hslt := hS s hs
      have htake : List.ofFn (fun i : Fin s.1 => cfDigit (cylMap w y) i.1) = w.take s.1 := by
        refine List.ext_get (by simp [hslt.le]) fun i h1 h2 => ?_
        have hi : i < w.length := by rw [List.length_ofFn] at h1; omega
        simpa [List.getElem_take] using hdig ⟨i, hi⟩
      have hpair := cylTuple_eq_convPair hαm.1 hαm.2 hαi s.1
      rw [htake] at hpair
      have hp_eq : (cylTuple (w.take s.1)).1 = convP (cylMap w y) s.1 := by rw [hpair]
      have hq_eq : (cylTuple (w.take s.1)).2.1 = convQ (cylMap w y) s.1 := by rw [hpair]
      have herr := conv_error hαm.1 hαm.2 hαi s.1
      have hsq : (-1 : ℝ) ^ s.1 * (-1 : ℝ) ^ s.1 = 1 := by rw [← mul_pow]; norm_num
      have hth : convTheta (cylMap w y) s.1 =
          (-1 : ℝ) ^ s.1 * ((convQ (cylMap w y) s.1 : ℝ) * cylMap w y - convP (cylMap w y) s.1) := by
        rw [herr, ← mul_assoc, hsq, one_mul]
      rw [hth, ← hp_eq, ← hq_eq]; simp only [cylMap, hct]
      have hsub_eq : ((cylTuple (w.take s.1)).2.1 : ℝ) * (((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)) -
          ((cylTuple (w.take s.1)).1 : ℝ) =
          ((((cylTuple (w.take s.1)).2.1 : ℝ) * (p : ℝ) - ((cylTuple (w.take s.1)).1 : ℝ) * (q : ℝ)) +
           (((cylTuple (w.take s.1)).2.1 : ℝ) * (p' : ℝ) - ((cylTuple (w.take s.1)).1 : ℝ) * (q' : ℝ)) * y) /
          ((q : ℝ) + (q' : ℝ) * y) := by
        rw [mul_div_assoc', div_sub' hden.ne']
        ring
      rw [hsub_eq]; ring
    calc (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w y) s.1
        = (n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * (-1 : ℝ) ^ s.1 *
            ((((cylTuple (w.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.take s.1)).1 : ℝ) * q) +
             (((cylTuple (w.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.take s.1)).1 : ℝ) * q') * y)) /
            ((q : ℝ) + (q' : ℝ) * y)) := by
          rw [Finset.sum_div]; congr 1; exact Finset.sum_congr rfl fun s hs => by rw [hterm s hs]; ring
      _ = (C + D * y) / ((q : ℝ) + (q' : ℝ) * y) := by
          dsimp only [C, D]; rw [← mul_div_assoc]; congr 1
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
  rw [cyl_integral_change_var_sub hw ha0 hab hb1, hct]
  have hae_int : ∫ y in a..b,
      ((1 / ((q : ℝ) + (q' : ℝ) * y) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta (cylMap w y) p.1)) =
      ∫ y in a..b,
        ((1 / ((q : ℝ) + (q' : ℝ) * y) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / ((q : ℝ) + (q' : ℝ) * y))) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine integral_congr_ae ?_
    filter_upwards [hphase_ae] with y hy
    congr 2
    have hcy : ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w y) s.1 : ℝ) =
        (C + D * y) / ((q : ℝ) + (q' : ℝ) * y) := hy
    have hc := congrArg (fun r : ℝ => (2 : ℂ) * Real.pi * Complex.I * (r : ℂ)) hcy
    push_cast at hc
    simpa using hc
  rw [hae_int]
  have hibp := osc_cyl_ibp hab hb1 ha0 hq hq'0 hq'q hΔ_ne
  rwa [hΔ_eq, abs_mul, abs_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)] at hibp

private lemma reverse_ratio_bad_measure {j K B₀ : ℕ} (hj : 1 ≤ j) (hK : 1 ≤ K) (hB₀ : 1 ≤ B₀)
    {δ' : ℝ} (hδ' : 0 < δ') (hδ'_le : δ' ≤ 1 / ((B₀ : ℝ) + 1))
    (hjq : 1 / δ' ≤ (2 : ℝ) ^ ((j - 1) / 2)) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (badRatioSet j K B₀ δ') ≤
      Real.exp 2 / (Real.log 2 * (B₀ : ℝ)) + 16 * (K : ℝ) ^ 2 * δ' := by
  have hbad_dig := volume_digit_gt (j - 1) (L := (B₀ : ℝ)) (by exact_mod_cast hB₀)
  let ratBad (r s : ℕ) : Set ℝ :=
    {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      |Nat.cast (convQPrev α j) / (convQ α j : ℝ) - (r : ℝ) / (s : ℝ)| < δ'}
  have hsub : badRatioSet j K B₀ δ' ⊆
      {α | (B₀ : ℝ) < (cfDigit α (j - 1) : ℝ)} ∪
      ⋃ s ∈ Finset.Icc 1 K, ⋃ r ∈ Finset.Icc 0 s, ratBad r s := by
    rintro α ⟨hα, hi, h1 | ⟨k₁, k₂, hne, hk1, hk2, hlt⟩⟩
    · exact Or.inl h1
    · have hqpos : (0 : ℝ) < convQ α j := by exact_mod_cast convQ_pos hα.1 hα.2 hi j
      have hqp_pos : (0 : ℝ) < convQPrev α j := by
        cases j with | zero => omega | succ k => dsimp only [convQPrev]; exact_mod_cast convQ_pos hα.1 hα.2 hi k
      have hqp_le : Nat.cast (convQPrev α j) ≤ (convQ α j : ℝ) := by
        cases j with | zero => omega | succ k => dsimp only [convQPrev]; exact_mod_cast convQ_mono hα.1 hα.2 hi k
      by_cases hk1_0 : k₁ = 0
      · subst hk1_0
        have hk2_1 : (1 : ℝ) ≤ |(k₂ : ℝ)| := by exact_mod_cast Int.one_le_abs (hne.resolve_left (by simp))
        simp only [Int.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_pos hqpos] at hlt
        have : δ' < 1 := hδ'_le.trans_lt (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < B₀ + 1))
        exfalso; nlinarith
      · by_cases hk2_0 : k₂ = 0
        · subst hk2_0
          refine Or.inl ?_
          have hk1_1 : (1 : ℝ) ≤ |(k₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hk1_0
          simp only [Int.cast_zero, zero_mul, zero_sub, abs_neg, abs_mul, abs_of_pos hqp_pos] at hlt
          have hq_rec : (convQ α j : ℝ) ≤ ((cfDigit α (j - 1) : ℝ) + 1) * Nat.cast (convQPrev α j) := by
            cases j with
            | zero => omega
            | succ k =>
                simp only [Nat.add_sub_cancel, convQPrev]
                cases k with
                | zero => simp [convQ_zero, convQ_one]
                | succ m =>
                    have hrec : convQ α (m + 2) = cfDigit α (m + 1) * convQ α (m + 1) + convQ α m := by
                      rfl
                    have hm : convQ α m ≤ convQ α (m + 1) := convQ_mono hα.1 hα.2 hi m
                    exact_mod_cast (by nlinarith : convQ α (m + 2) ≤ (cfDigit α (m + 1) + 1) * convQ α (m + 1))
          have hlt2 : Nat.cast (convQPrev α j) < (convQ α j : ℝ) / ((B₀ : ℝ) + 1) := by
            have h1 := hlt.trans_le (mul_le_mul_of_nonneg_right hδ'_le hqpos.le)
            have h2 : Nat.cast (convQPrev α j) ≤ |(k₁ : ℝ)| * Nat.cast (convQPrev α j) := by nlinarith
            have h3 : (1 / ((B₀ : ℝ) + 1)) * (convQ α j : ℝ) = (convQ α j : ℝ) / ((B₀ : ℝ) + 1) := by ring
            linarith
          have hB_lt : (B₀ : ℝ) + 1 < (cfDigit α (j - 1) : ℝ) + 1 := by
            have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < B₀ + 1)).mp hlt2
            nlinarith
          exact show (B₀ : ℝ) < (cfDigit α (j - 1) : ℝ) by linarith
        ·
          refine Or.inr ?_
          have hs_pos : 1 ≤ k₁.natAbs := Int.natAbs_pos.mpr hk1_0
          have hs_le : k₁.natAbs ≤ K := by
            have h1 := abs_le.mp hk1; omega
          by_cases hsame : (0 < k₁ ∧ 0 < k₂) ∨ (k₁ < 0 ∧ k₂ < 0)
          · have hr_eq : (k₂ : ℝ) / (k₁ : ℝ) = (k₂.natAbs : ℝ) / (k₁.natAbs : ℝ) := by
              rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have e1 : (k₁.natAbs : ℝ) = (k₁ : ℝ) := by
                  have h : (k₁.natAbs : ℤ) = k₁ := Int.natAbs_of_nonneg h1.le
                  rw [← Int.cast_natCast, h]
                have e2 : (k₂.natAbs : ℝ) = (k₂ : ℝ) := by
                  have h : (k₂.natAbs : ℤ) = k₂ := Int.natAbs_of_nonneg h2.le
                  rw [← Int.cast_natCast, h]
                rw [e1, e2]
              · have e1 : (k₁ : ℝ) = -(k₁.natAbs : ℝ) := by exact_mod_cast (show k₁ = -(k₁.natAbs : ℤ) by omega)
                have e2 : (k₂ : ℝ) = -(k₂.natAbs : ℝ) := by exact_mod_cast (show k₂ = -(k₂.natAbs : ℤ) by omega)
                rw [e1, e2, neg_div_neg_eq]
            by_cases hle_rs : k₂.natAbs ≤ k₁.natAbs
            · refine Set.mem_iUnion₂.mpr ⟨k₁.natAbs, Finset.mem_Icc.mpr ⟨hs_pos, hs_le⟩,
                Set.mem_iUnion₂.mpr ⟨k₂.natAbs, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle_rs⟩, hα, hi, ?_⟩⟩
              have hk1_r : (1 : ℝ) ≤ |(k₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hk1_0
              have heq : |(k₂ : ℝ) * (convQ α j : ℝ) - (k₁ : ℝ) * Nat.cast (convQPrev α j)| =
                  |(k₁ : ℝ)| * (convQ α j : ℝ) * |Nat.cast (convQPrev α j) / (convQ α j : ℝ) - (k₂.natAbs : ℝ) / (k₁.natAbs : ℝ)| := by
                rw [← hr_eq]
                have hk1_ne : (k₁ : ℝ) ≠ 0 := by exact_mod_cast hk1_0
                have hfac : (k₂ : ℝ) * (convQ α j : ℝ) - (k₁ : ℝ) * Nat.cast (convQPrev α j) =
                    (k₁ : ℝ) * (convQ α j : ℝ) * ((k₂ : ℝ) / (k₁ : ℝ) - Nat.cast (convQPrev α j) / (convQ α j : ℝ)) := by
                  field_simp [hk1_ne, hqpos.ne']
                rw [hfac, abs_mul, abs_mul, abs_of_pos hqpos, abs_sub_comm]
              rw [heq] at hlt
              have hqabs : (convQ α j : ℝ) ≤ |(k₁ : ℝ)| * (convQ α j : ℝ) := by nlinarith
              have h1 := mul_le_mul_of_nonneg_right hqabs
                (abs_nonneg (Nat.cast (convQPrev α j) / (convQ α j : ℝ) - (k₂.natAbs : ℝ) / (k₁.natAbs : ℝ)))
              nlinarith
            ·
              have hdiff : (1 : ℝ) ≤ |(k₂ : ℝ)| - |(k₁ : ℝ)| := by
                have h1 : (k₁.natAbs : ℝ) + 1 ≤ (k₂.natAbs : ℝ) := by exact_mod_cast (by omega : k₁.natAbs + 1 ≤ k₂.natAbs)
                have e1 : |(k₁ : ℝ)| = (k₁.natAbs : ℝ) := by
                  rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
                have e2 : |(k₂ : ℝ)| = (k₂.natAbs : ℝ) := by
                  rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
                linarith
              have htri := abs_sub_abs_le_abs_sub ((k₂ : ℝ) * (convQ α j : ℝ)) ((k₁ : ℝ) * Nat.cast (convQPrev α j))
              rw [abs_mul, abs_mul, abs_of_pos hqpos, abs_of_pos hqp_pos] at htri
              have : δ' < 1 := hδ'_le.trans_lt (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < B₀ + 1))
              have hge : (convQ α j : ℝ) ≤ |(k₂ : ℝ)| * (convQ α j : ℝ) - |(k₁ : ℝ)| * Nat.cast (convQPrev α j) := by
                have : |(k₁ : ℝ)| * Nat.cast (convQPrev α j) ≤ |(k₁ : ℝ)| * (convQ α j : ℝ) :=
                  mul_le_mul_of_nonneg_left hqp_le (abs_nonneg _)
                nlinarith
              exfalso; nlinarith
          ·
            have hge : (convQ α j : ℝ) ≤ |(k₂ : ℝ) * (convQ α j : ℝ) - (k₁ : ℝ) * Nat.cast (convQPrev α j)| := by
              rcases lt_or_gt_of_ne hk1_0 with h1 | h1 <;> rcases lt_or_gt_of_ne hk2_0 with h2 | h2
              · exact absurd (Or.inr ⟨h1, h2⟩) hsame
              · have h2r : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₂)
                have h1r : (k₁ : ℝ) ≤ 0 := by exact_mod_cast h1.le
                rw [abs_of_nonneg (by nlinarith)]; nlinarith
              · have h2r : (k₂ : ℝ) ≤ -1 := by exact_mod_cast (by omega : k₂ ≤ -1)
                have h1r : (0 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast h1.le
                rw [abs_of_nonpos (by nlinarith)]; nlinarith
              · exact absurd (Or.inl ⟨h1, h2⟩) hsame
            have : δ' < 1 := hδ'_le.trans_lt (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < B₀ + 1))
            exfalso; nlinarith
  have hrat_le : ∀ r s : ℕ, 1 ≤ s → (volume.restrict (Ioo (0 : ℝ) 1)).real (ratBad r s) ≤ 8 * δ' := fun r s hs => by
    have hμ : volume (ratBad r s) ≤ ENNReal.ofReal (8 * δ') := by
      let goodW : Set (List ℕ) := {w : List ℕ | w.length = j ∧ (∀ d ∈ w, 1 ≤ d) ∧
        |((cylTuple w).2.2.2 : ℝ) / ((cylTuple w).2.1 : ℝ) - (r : ℝ) / (s : ℝ)| < δ'}
      have hcnt : goodW.Countable := (Set.countable_univ : (Set.univ : Set (List ℕ)).Countable).mono (Set.subset_univ _)
      have hcov : ratBad r s ⊆ ⋃ w ∈ goodW, cylSet w := by
        rintro α ⟨hα, hi, hlt⟩
        set w := List.ofFn (fun i : Fin j => cfDigit α i.1)
        have hct := cylTuple_q_of_take_eq hα.1 hα.2 hi j
        have hqeq : (cylTuple w).2.1 = convQ α j := by rw [hct]
        have hqpeq : (cylTuple w).2.2.2 = convQPrev α j := by
          rw [hct]; cases j with | zero => omega | succ k => dsimp only [convQPrev]
        have hw_pos : ∀ d ∈ w, 1 ≤ d := fun d hd => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hi i.1
        exact Set.mem_biUnion ⟨by simp [w], hw_pos, by rwa [hqeq, hqpeq]⟩ (cyl_mem_of_digits hα.1 hα.2 hi j)
      have hrev_sub : ∀ w ∈ goodW, cylSet w.reverse ⊆ Ioo ((r : ℝ) / s - 2 * δ') ((r : ℝ) / s + 2 * δ') := by
        rintro w ⟨hlen, hw, hlt⟩ α ⟨y, hy, rfl⟩
        have hwr : ∀ d ∈ w.reverse, 1 ≤ d := fun d hd => hw d (List.mem_reverse.mp hd)
        have hrev := cylTuple_reverse w
        have hb := cylTuple_bounds w hw
        rcases hct : cylTuple w with ⟨p, q, p', q'⟩
        rw [hct] at hrev hb hlt; dsimp only at hlt
        have hq_big : 1 / δ' ≤ (q : ℝ) := by
          have h1 := cylTuple_q_exp_ge w hw; rw [hlen, hct] at h1
          exact hjq.trans (by exact_mod_cast h1)
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast hb.1
        have h0eq : cylMap w.reverse 0 = (q' : ℝ) / (q : ℝ) := by simp [cylMap, hrev]
        have hdist : |cylMap w.reverse y - cylMap w.reverse 0| ≤ 1 / (q : ℝ) ^ 2 := by
          have h := cylMap_sub_abs hwr hy.1.le le_rfl
          rw [hrev] at h; dsimp only at h
          exact h.trans (by
            rw [sub_zero, abs_of_pos hy.1]
            exact div_le_div_of_nonneg_right hy.2.le (sq_nonneg _))
        have hq2_le : 1 / (q : ℝ) ^ 2 < δ' := by
          have hq1 : 1 < (q : ℝ) := by
            have : (1 : ℝ) < 1 / δ' := by
              rw [one_lt_div hδ']
              have hle2 : δ' ≤ 1 / 2 := hδ'_le.trans
                (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ B₀ + 1)))
              linarith
            linarith
          have hinv : 1 / (q : ℝ) ≤ δ' := (one_div_le hq_pos hδ').mpr hq_big
          have hinv2 : 1 / (q : ℝ) ^ 2 < 1 / (q : ℝ) := by
            rw [one_div_lt_one_div (sq_pos_of_pos hq_pos) hq_pos]; nlinarith
          exact hinv2.trans_le hinv
        have htri := abs_sub_le (cylMap w.reverse y) ((q' : ℝ) / (q : ℝ)) ((r : ℝ) / s)
        rw [← h0eq] at htri
        have htot : |cylMap w.reverse y - (r : ℝ) / s| < 2 * δ' := by
          rw [h0eq] at hdist htri; linarith
        exact ⟨by linarith [(abs_lt.mp htot).1], by linarith [(abs_lt.mp htot).2]⟩
      have hvol_le_rev : ∀ w ∈ goodW, volume (cylSet w) ≤ 2 * volume (cylSet w.reverse) := by
        rintro w ⟨_, hw, _⟩
        have hwr : ∀ d ∈ w.reverse, 1 ≤ d := fun d hd => hw d (List.mem_reverse.mp hd)
        have hrev := cylTuple_reverse w
        have hb := cylTuple_bounds w hw
        rcases hct : cylTuple w with ⟨p, q, p', q'⟩
        rw [hct] at hrev hb
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hb.1
        have hpq : (p : ℝ) ≤ q := by exact_mod_cast hb.2.2.1
        have hq'0 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
        have h1 : (volume (cylSet w)).toReal = 1 / ((q : ℝ) * ((q : ℝ) + (q' : ℝ))) := by
          rw [volume_cylSet hw, hct]
        have h2 : (volume (cylSet w.reverse)).toReal = 1 / ((q : ℝ) * ((q : ℝ) + (p : ℝ))) := by
          rw [volume_cylSet hwr, hrev]
        have hr : (volume (cylSet w)).toReal ≤ 2 * (volume (cylSet w.reverse)).toReal := by
          rw [h1, h2]
          have hle1 : 1 / ((q : ℝ) * ((q : ℝ) + (q' : ℝ))) ≤ 1 / (q : ℝ) ^ 2 :=
            one_div_le_one_div_of_le (sq_pos_of_pos hqpos) (by nlinarith)
          have hle2 : 1 / (q : ℝ) ^ 2 ≤ 2 * (1 / ((q : ℝ) * ((q : ℝ) + (p : ℝ)))) := by
            rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hqpos) (by positivity)]; nlinarith
          exact hle1.trans hle2
        rw [← ENNReal.ofReal_toReal (volume_cylSet_ne_top hw),
          ← ENNReal.ofReal_toReal (volume_cylSet_ne_top hwr),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hr
      have hdisj_rev : Set.PairwiseDisjoint goodW (fun w => cylSet w.reverse) := fun u hu v hv hne =>
        cylSet_disjoint_of_ne (fun d hd => hu.2.1 d (List.mem_reverse.mp hd))
          (fun d hd => hv.2.1 d (List.mem_reverse.mp hd))
          (by simp [hu.1, hv.1]) (fun heq => hne (List.reverse_injective heq))
      calc volume (ratBad r s)
          ≤ volume (⋃ w ∈ goodW, cylSet w) := measure_mono hcov
        _ ≤ ∑' w : goodW, volume (cylSet w.1) := by
            rw [Set.biUnion_eq_iUnion]; exact measure_iUnion_le _
        _ ≤ ∑' w : goodW, 2 * volume (cylSet w.1.reverse) :=
            ENNReal.tsum_le_tsum fun w => hvol_le_rev w.1 w.2
        _ = 2 * ∑' w : goodW, volume (cylSet w.1.reverse) := ENNReal.tsum_mul_left
        _ = 2 * volume (⋃ w : goodW, cylSet w.1.reverse) := by
            congr 1
            have hd' : Pairwise (fun u v : goodW => Disjoint (cylSet u.1.reverse) (cylSet v.1.reverse)) :=
              fun u v hne => hdisj_rev u.2 v.2 (fun heq => hne (Subtype.ext heq))
            exact (measure_iUnion hd' fun w =>
              measurableSet_cylSet fun d hd => w.2.2.1 d (List.mem_reverse.mp hd)).symm
        _ ≤ 2 * volume (Ioo ((r : ℝ) / s - 2 * δ') ((r : ℝ) / s + 2 * δ')) := by
            gcongr; exact Set.iUnion_subset fun w => hrev_sub w.1 w.2
        _ = ENNReal.ofReal (8 * δ') := by
            rw [Real.volume_Ioo, show (r : ℝ) / s + 2 * δ' - ((r : ℝ) / s - 2 * δ') = 4 * δ' by ring,
              show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    have hle := (Measure.restrict_le_self (μ := volume) (s := Ioo (0 : ℝ) 1) (ratBad r s)).trans hμ
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at hr
  have hsum_rat : (volume.restrict (Ioo (0 : ℝ) 1)).real
      (⋃ s ∈ Finset.Icc 1 K, ⋃ r ∈ Finset.Icc 0 s, ratBad r s) ≤ 16 * (K : ℝ) ^ 2 * δ' := by
    have h1 := measureReal_biUnion_finset_le (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (s := Finset.Icc 1 K) (f := fun s => ⋃ r ∈ Finset.Icc 0 s, ratBad r s)
    calc _ ≤ ∑ s ∈ Finset.Icc 1 K, (volume.restrict (Ioo (0 : ℝ) 1)).real (⋃ r ∈ Finset.Icc 0 s, ratBad r s) := h1
      _ ≤ ∑ s ∈ Finset.Icc 1 K, ∑ r ∈ Finset.Icc 0 s, (8 * δ') := Finset.sum_le_sum fun s hs =>
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun r _ => hrat_le r s (Finset.mem_Icc.mp hs).1)
      _ ≤ ∑ _s ∈ Finset.Icc 1 K, ((K : ℝ) + 1) * (8 * δ') := Finset.sum_le_sum fun s hs => by
          have hsK : s ≤ K := (Finset.mem_Icc.mp hs).2
          simp only [Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : s + 1 ≤ K + 1)) (by positivity)
      _ = (K : ℝ) * ((K : ℝ) + 1) * (8 * δ') := by simp [mul_assoc]
      _ ≤ 16 * (K : ℝ) ^ 2 * δ' := by
          have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
          nlinarith [mul_nonneg (sq_nonneg (K : ℝ)) hδ'.le]
  have hm := measureReal_mono hsub (measure_ne_top (volume.restrict (Ioo (0 : ℝ) 1)) _)
  have hu := measureReal_union_le (μ := volume.restrict (Ioo (0 : ℝ) 1))
    {α | (B₀ : ℝ) < (cfDigit α (j - 1) : ℝ)}
    (⋃ s ∈ Finset.Icc 1 K, ⋃ r ∈ Finset.Icc 0 s, ratBad r s)
  linarith

private lemma mid_count_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (R : ℕ) :
    (((Finset.range R).filter fun m => A < (convQ α m : ℝ) ^ 2 ∧ (convQ α m : ℝ) ^ 2 < B).card : ℝ) ≤
      2 * (Real.log (B / A) / Real.log 4) + 2 := by
  set S := (Finset.range R).filter fun m => A < (convQ α m : ℝ) ^ 2 ∧ (convQ α m : ℝ) ^ 2 < B
  by_cases hne : S.Nonempty
  · set m₀ := S.min' hne
    set m₁ := S.max' hne
    have hm0 := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.1
    have hm1 := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.2
    have hsub : S ⊆ Finset.Icc m₀ m₁ := fun m hm =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S m hm, Finset.le_max' S m hm⟩
    have hcard : S.card ≤ m₁ - m₀ + 1 := by
      have hm01 : m₀ ≤ m₁ := Finset.min'_le S m₁ (Finset.max'_mem S hne)
      calc S.card ≤ (Finset.Icc m₀ m₁).card := Finset.card_le_card hsub
        _ = m₁ - m₀ + 1 := by simp [Nat.card_Icc]; omega
    set k := (m₁ - m₀) / 2
    have hgrow : ∀ t : ℕ, (2 : ℝ) ^ t * (convQ α m₀ : ℝ) ≤ (convQ α (m₀ + 2 * t) : ℝ) := fun t => by
      induction t with
      | zero => simp
      | succ t ih =>
          have h2 := convQ_two_step hα0 hα1 hirr (m₀ + 2 * t)
          have h2r : (2 : ℝ) * (convQ α (m₀ + 2 * t) : ℝ) ≤ (convQ α (m₀ + 2 * (t + 1)) : ℝ) := by
            rw [show m₀ + 2 * (t + 1) = m₀ + 2 * t + 2 by ring]; exact_mod_cast h2
          rw [pow_succ]; nlinarith
    have hm01 : m₀ ≤ m₁ := Finset.min'_le S m₁ (Finset.max'_mem S hne)
    have hq_le : (convQ α (m₀ + 2 * k) : ℝ) ≤ (convQ α m₁ : ℝ) := by
      exact_mod_cast convQ_mono_le hα0 hα1 hirr (by omega)
    have h4k : (4 : ℝ) ^ k * A < B := by
      have hg := hgrow k
      have hsq : ((2 : ℝ) ^ k * (convQ α m₀ : ℝ)) ^ 2 ≤ (convQ α m₁ : ℝ) ^ 2 := by
        have hle : (2 : ℝ) ^ k * (convQ α m₀ : ℝ) ≤ (convQ α m₁ : ℝ) := hg.trans hq_le
        exact pow_le_pow_left₀ (by positivity) hle 2
      have h24 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      nlinarith
    have hlog_le : (k : ℝ) * Real.log 4 ≤ Real.log (B / A) := by
      have h1 : (4 : ℝ) ^ k < B / A := (lt_div_iff₀ hA).mpr h4k
      have h2 := Real.log_le_log (by positivity) h1.le
      rwa [Real.log_pow] at h2
    have hk_le : (k : ℝ) ≤ Real.log (B / A) / Real.log 4 :=
      (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 4))).mpr hlog_le
    have hmd : ((m₁ - m₀ : ℕ) : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : m₁ - m₀ ≤ 2 * k + 1)
    have hcr : (S.card : ℝ) ≤ ((m₁ - m₀ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ Real.log (B / A) := Real.log_nonneg ((one_le_div hA).mpr hAB)
    positivity

private lemma tail_neg_log_gauss_le {L : ℝ} (hL : 1 ≤ L) :
    ∫ x, ((-Real.log x) - min (-Real.log x) L) ∂gaussMeasure ≤ 2 / Real.log 2 * Real.exp (-L / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : ∫ x, ((-Real.log x) - min (-Real.log x) L) ∂gaussMeasure ≤
      (Real.log 2)⁻¹ * ∫ x in Ioc (0 : ℝ) (Real.exp (-L)), (-Real.log x) := by
    dsimp only [gaussMeasure]; rw [integral_withDensity_eq_integral_toReal_smul
      (by simp only [gaussDensity]; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hmono : ∫ x in Ioo (0 : ℝ) 1,
        (ENNReal.ofReal (gaussDensity x)).toReal • ((-Real.log x) - min (-Real.log x) L) ≤
        ∫ x in Ioc (0 : ℝ) 1, (Real.log 2)⁻¹ * (Set.Ioc (0 : ℝ) (Real.exp (-L))).indicator (fun y => -Real.log y) x := by
      rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine integral_mono_ae ?_ ?_ ?_
      · exact (integrableOn_neg_log_Ioc.const_mul (Real.log 2)⁻¹).mono'
          (by
            have hm1 : Measurable (fun x : ℝ => (ENNReal.ofReal (gaussDensity x)).toReal) :=
              ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp
                (measurable_const.div (measurable_const.add measurable_id)))
            exact (hm1.mul (Real.measurable_log.neg.sub (Real.measurable_log.neg.min measurable_const))).aestronglyMeasurable)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            have hnl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
            have hgd_nn : 0 ≤ gaussDensity x := (gaussDensity_pos hx.1.le).le
            rw [smul_eq_mul, ENNReal.toReal_ofReal hgd_nn, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg hgd_nn (sub_nonneg.mpr (min_le_left _ _)))]
            exact mul_le_mul (gaussDensity_le hx.1.le)
              (by linarith [le_min hnl (by linarith : 0 ≤ L)]) (sub_nonneg.mpr (min_le_left _ _)) (by positivity))
      · exact (integrableOn_neg_log_Ioc.indicator measurableSet_Ioc).const_mul _
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hnl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)
        have hgd_nn : 0 ≤ gaussDensity x := (gaussDensity_pos hx.1.le).le
        rw [smul_eq_mul, ENNReal.toReal_ofReal hgd_nn]
        by_cases hxe : x ≤ Real.exp (-L)
        · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) (Real.exp (-L)) from ⟨hx.1, hxe⟩)]
          exact mul_le_mul (gaussDensity_le hx.1.le) (by linarith [le_min hnl (by linarith : 0 ≤ L)])
            (sub_nonneg.mpr (min_le_left _ _)) (by positivity)
        · push Not at hxe
          have hlog_lt : -Real.log x < L := by
            have := Real.log_lt_log (Real.exp_pos _) hxe; rw [Real.log_exp] at this; linarith
          rw [Set.indicator_of_notMem (by intro h; linarith [h.2]), min_eq_left hlog_lt.le, sub_self, mul_zero, mul_zero]
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Ioc_subset_Ioc_right (Real.exp_le_one_iff.mpr (by linarith)))] at hmono
    exact hmono
  have hint_exp : ∫ x in Ioc (0 : ℝ) (Real.exp (-L)), (-Real.log x) = (L + 1) * Real.exp (-L) := by
    have hcov : ∫ x in Ioc (0 : ℝ) (Real.exp (-L)), (-Real.log x) =
        ∫ u in Ioi L, u * Real.exp (-u) := by
      rw [integral_Ioc_eq_integral_Ioo]
      let φ : ℝ → ℝ := fun u => Real.exp (-u)
      have himg : φ '' Ioi L = Ioo (0 : ℝ) (Real.exp (-L)) := by
        ext x; constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by linarith [hu.out])⟩
        · intro hx
          refine ⟨-Real.log x, ?_, by simp [φ, Real.exp_log hx.1]⟩
          show L < -Real.log x
          have := Real.log_lt_log hx.1 hx.2; rw [Real.log_exp] at this; linarith
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (f := φ) (f' := fun u => -Real.exp (-u))
        (fun u _ => by
          have := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
          rw [show Real.exp (-u) * -1 = -Real.exp (-u) by ring] at this
          exact this.hasDerivWithinAt)
        (fun a _ b _ h => by dsimp [φ] at h; linarith [Real.exp_injective h])]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp [φ, abs_of_pos (Real.exp_pos _), Real.log_exp]; ring
    rw [hcov]
    let F : ℝ → ℝ := fun s => -((s + 1) * Real.exp (-s))
    have hd : ∀ s ∈ Ici L, HasDerivAt F (s * Real.exp (-s)) s := fun s _ => by
      have ha : HasDerivAt (fun x : ℝ => x + 1) 1 s := (hasDerivAt_id s).add_const 1
      have hb : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s := by
        have h1 := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
        rw [show Real.exp (-s) * -1 = -Real.exp (-s) by ring] at h1
        exact h1
      exact (ha.mul hb).neg.congr_deriv (by ring)
    have ht : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => s * Real.exp (-s)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h3 := (h1.add h2).neg
      simpa [F, add_mul] using h3
    have hi : IntegrableOn (fun s : ℝ => s * Real.exp (-s)) (Ioi L) volume :=
      integrableOn_Ioi_deriv_of_nonneg (Continuous.continuousWithinAt (by fun_prop))
        (fun s hs => hd s (le_of_lt hs.out))
        (fun s hs => mul_nonneg (by linarith [hs.out]) (Real.exp_pos _).le) ht
    simpa [F] using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
  rw [hint_exp] at hsub
  have : Real.log 2⁻¹ = -Real.log 2 := Real.log_inv 2
  calc ∫ x, ((-Real.log x) - min (-Real.log x) L) ∂gaussMeasure
      ≤ (Real.log 2)⁻¹ * ((L + 1) * Real.exp (-L)) := hsub
    _ ≤ (Real.log 2)⁻¹ * (2 * Real.exp (-L / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : L / 2 + 1 ≤ Real.exp (L / 2) := Real.add_one_le_exp (L / 2)
        have h2 : L + 1 ≤ 2 * Real.exp (L / 2) := by linarith
        calc (L + 1) * Real.exp (-L) ≤ (2 * Real.exp (L / 2)) * Real.exp (-L) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = 2 * Real.exp (-L / 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = 2 / Real.log 2 * Real.exp (-L / 2) := by ring

set_option maxHeartbeats 800000 in
private lemma khinchin_levy_quant {L r : ℕ} {ε : ℝ} (hL1 : 1 ≤ L) (hr2 : 2 ≤ r) (hε : 0 < ε)
    (htail_small : 2 / Real.log 2 * Real.exp (-(L : ℝ) / 2) < ε / 8)
    (hlog2_small : Real.log 2 / (r : ℝ) ≤ ε / 8) :
    let cKL := Real.pi ^ 2 / (12 * Real.log 2)
    let Cvar := (1 + (L : ℝ)) ^ 2 * (1 + 2 * gaussMixC / (1 - gaussMixRho))
    (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α | ε < |(1 / (r : ℝ)) * Real.log (convQ α r : ℝ) - cKL|} ≤
      2 * Real.log 2 * (Cvar / ((r : ℝ) * (ε / 2) ^ 2) +
        (8 / (Real.log 2 * ε)) * Real.exp (-(L : ℝ) / 2)) := by
  intro cKL Cvar
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_nn : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hL_r1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  set f := truncNegLog (L : ℝ)
  set μf := ∫ x, f x ∂gaussMeasure
  have hm_f : Measurable f := measurable_const.add (Real.measurable_log.neg.min measurable_const)
  have hf_b : ∀ x ∈ Ioo (0 : ℝ) 1, 1 ≤ f x ∧ f x ≤ 1 + (L : ℝ) :=
    fun x hx => truncNegLog_bounds hL_nn ⟨hx.1, hx.2.le⟩
  have hint_f : Integrable f gaussMeasure := Integrable.of_bound hm_f.aestronglyMeasurable (1 + L) (by
    filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [(hf_b x hx).1])]; exact (hf_b x hx).2)
  have hμf_ge : 1 ≤ μf := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂gaussMeasure := by simp
      _ ≤ ∫ x, f x ∂gaussMeasure := integral_mono_ae (integrable_const _) hint_f
          (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact (hf_b x hx).1)
  have hμf_le : μf ≤ 1 + (L : ℝ) := by
    calc μf ≤ ∫ _, (1 + (L : ℝ)) ∂gaussMeasure := integral_mono_ae hint_f (integrable_const _)
          (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact (hf_b x hx).2)
      _ = 1 + (L : ℝ) := by simp
  have hμf_diff : (1 + cKL) - μf = ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure := by
    have h1 : 1 + cKL = ∫ x, (1 + (-Real.log x)) ∂gaussMeasure := by
      rw [integral_add (integrable_const _) integrable_neg_log_gaussMeasure,
        integral_neg_log_gaussMeasure]; simp [cKL]
    rw [h1, ← integral_sub (f := fun x => 1 + -Real.log x) (g := f)
      ((integrable_const _).add integrable_neg_log_gaussMeasure) hint_f]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [f, truncNegLog])
  have htail_nn : 0 ≤ ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure :=
    integral_nonneg_of_ae (Eventually.of_forall fun x => sub_nonneg.mpr (min_le_left _ _))
  have htail_le := tail_neg_log_gauss_le hL_r1
  have hcone := transferOp_truncNegLog_mem_cone hL_nn
  have hcov : ∀ m : ℕ, 1 ≤ m →
      |∫ x, (f x - μf) * (f (gaussMap^[m] x) - μf) ∂gaussMeasure| ≤
        gaussMixC * gaussMixRho ^ (m - 1) * (1 + (L : ℝ)) ^ 2 := fun m hm => by
    have hμf_pos : 0 < μf := by linarith
    have hfb_Icc : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ 1 + (L : ℝ) := fun x hx => by
      by_cases h0 : x = 0
      · subst h0; simp only [f, truncNegLog, Real.log_zero, neg_zero, min_eq_left hL_nn, add_zero, abs_one]; linarith
      · have hb := truncNegLog_bounds hL_nn ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), hx.2⟩
        rw [abs_of_pos (by linarith [hb.1])]; exact hb.2
    have hcenter : ∫ x, (f x - μf) * (f (gaussMap^[m] x) - μf) ∂gaussMeasure =
        (∫ x, f x * f (gaussMap^[m] x) ∂gaussMeasure) - μf ^ 2 := by
      have hm_fm : Integrable (fun x => f (gaussMap^[m] x)) gaussMeasure :=
        (gaussMap_measurePreserving.iterate m).integrable_comp_of_integrable hint_f
      have hfm_int : ∫ x, f (gaussMap^[m] x) ∂gaussMeasure = μf := by
        have h := integral_map (μ := gaussMeasure) (φ := gaussMap^[m]) (f := f)
          (measurable_gaussMap.iterate m).aemeasurable hm_f.aestronglyMeasurable
        rw [(gaussMap_measurePreserving.iterate m).map_eq] at h; exact h.symm
      have hprod_i : Integrable (fun x => f x * f (gaussMap^[m] x)) gaussMeasure :=
        Integrable.of_bound (hm_f.mul (hm_f.comp (measurable_gaussMap.iterate m))).aestronglyMeasurable
          ((1 + L) ^ 2) (by
            filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
            have h1 := hf_b x hx
            have h2 := truncNegLog_iter_bounds hL_nn m hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [h1.1]), abs_of_pos (by linarith [h2.1]), sq]
            exact mul_le_mul h1.2 h2.2 (by linarith [h2.1]) (by linarith))
      have hint_a : Integrable (fun x => f x * f (gaussMap^[m] x) - μf * f (gaussMap^[m] x)) gaussMeasure :=
        hprod_i.sub (hm_fm.const_mul μf)
      have hint_b : Integrable (fun x => μf * f x) gaussMeasure := hint_f.const_mul μf
      have hexp : (fun x => (f x - μf) * (f (gaussMap^[m] x) - μf)) =
          fun x => f x * f (gaussMap^[m] x) - μf * f (gaussMap^[m] x) - μf * f x + μf ^ 2 :=
        funext fun _ => by ring
      rw [hexp,
        integral_add (f := fun x => f x * f (gaussMap^[m] x) - μf * f (gaussMap^[m] x) - μf * f x)
          (g := fun _ => μf ^ 2) (hint_a.sub hint_b) (integrable_const _),
        integral_sub (f := fun x => f x * f (gaussMap^[m] x) - μf * f (gaussMap^[m] x))
          (g := fun x => μf * f x) hint_a hint_b,
        integral_sub (f := fun x => f x * f (gaussMap^[m] x))
          (g := fun x => μf * f (gaussMap^[m] x)) hprod_i (hm_fm.const_mul μf),
        integral_const_mul, integral_const_mul, integral_const, hfm_int]
      simp; ring
    have hrew : ∫ x, f x * f (gaussMap^[m] x) ∂gaussMeasure =
        μf * ∫ y, (transferOp f y / μf) * f (gaussMap^[m - 1] y) ∂gaussMeasure := by
      have h1 : (fun x => f x * f (gaussMap^[m] x)) =
          fun x => f x * (f ∘ gaussMap^[m - 1]) (gaussMap x) := funext fun x => by
        simp only [Function.comp_apply, ← Function.iterate_succ_apply]
        congr 2; rw [show (m - 1).succ = m by omega]
      rw [h1, ← transferOp_duality_real (M := 1 + L) (N := 1 + L) hm_f
        (hm_f.comp (measurable_gaussMap.iterate (m - 1)))
        (by linarith) (by linarith) hfb_Icc
        (fun x hx => by
          cases m - 1 with
          | zero => exact hfb_Icc x hx
          | succ k => simp only [Function.comp_apply, Function.iterate_succ_apply']; exact hfb_Icc _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩),
        ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        simp only [Function.comp_apply]; field_simp [hμf_pos.ne'])
    rw [hcenter, hrew, show μf * (∫ y, (transferOp f y / μf) * f (gaussMap^[m - 1] y) ∂gaussMeasure) - μf ^ 2 =
        μf * ((∫ y, (transferOp f y / μf) * f (gaussMap^[m - 1] y) ∂gaussMeasure) - ∫ x, f x ∂gaussMeasure) by ring,
      abs_mul, abs_of_pos hμf_pos]
    have hp := psi_mixing_cone_func hcone hm_f (by linarith) hfb_Icc (m - 1)
    have hfabs_le : ∫ x, |f x| ∂gaussMeasure ≤ 1 + (L : ℝ) := by
      calc ∫ x, |f x| ∂gaussMeasure ≤ ∫ _, (1 + (L : ℝ)) ∂gaussMeasure :=
            integral_mono_ae hint_f.abs (integrable_const _) (by
              filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact hfb_Icc x (Ioo_subset_Icc_self hx))
        _ = 1 + (L : ℝ) := by simp
    have hcr_nn : 0 ≤ gaussMixC * gaussMixRho ^ (m - 1) :=
      mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le _)
    calc μf * |(∫ y, (transferOp f y / μf) * f (gaussMap^[m - 1] y) ∂gaussMeasure) - ∫ x, f x ∂gaussMeasure|
        ≤ μf * (gaussMixC * gaussMixRho ^ (m - 1) * ∫ x, |f x| ∂gaussMeasure) := mul_le_mul_of_nonneg_left hp hμf_pos.le
      _ ≤ (1 + (L : ℝ)) * (gaussMixC * gaussMixRho ^ (m - 1) * (1 + (L : ℝ))) :=
          mul_le_mul hμf_le (mul_le_mul_of_nonneg_left hfabs_le hcr_nn)
            (mul_nonneg hcr_nn (integral_nonneg fun _ => abs_nonneg _)) (by linarith)
      _ = gaussMixC * gaussMixRho ^ (m - 1) * (1 + (L : ℝ)) ^ 2 := by ring
  have hvar : ∫ x, (∑ j ∈ Finset.range r, (f (gaussMap^[j] x) - μf)) ^ 2 ∂gaussMeasure ≤ Cvar * (r : ℝ) := by
    have hfb_iter : ∀ (i : ℕ) {x : ℝ}, x ∈ Ioo (0 : ℝ) 1 →
        1 ≤ f (gaussMap^[i] x) ∧ f (gaussMap^[i] x) ≤ 1 + (L : ℝ) :=
      fun i _ hx => truncNegLog_iter_bounds hL_nn i hx
    have hint_prod : ∀ j k : ℕ, Integrable (fun x => (f (gaussMap^[j] x) - μf) * (f (gaussMap^[k] x) - μf)) gaussMeasure :=
      fun j k => Integrable.of_bound
        (((hm_f.comp (measurable_gaussMap.iterate j)).sub measurable_const).mul
          ((hm_f.comp (measurable_gaussMap.iterate k)).sub measurable_const)).aestronglyMeasurable
        ((1 + L) ^ 2) (by
          filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
          have ⟨hl1, hh1⟩ := hfb_iter j hx; have ⟨hl2, hh2⟩ := hfb_iter k hx
          have h1 : |f (gaussMap^[j] x) - μf| ≤ 1 + L := abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : |f (gaussMap^[k] x) - μf| ≤ 1 + L := abs_le.mpr ⟨by linarith, by linarith⟩
          rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (f (gaussMap^[j] x) - μf), abs_nonneg (f (gaussMap^[k] x) - μf)])
    have hsq_eq : ∫ x, (∑ j ∈ Finset.range r, (f (gaussMap^[j] x) - μf)) ^ 2 ∂gaussMeasure =
        ∑ j ∈ Finset.range r, ∑ k ∈ Finset.range r,
          ∫ x, (f (gaussMap^[j] x) - μf) * (f (gaussMap^[k] x) - μf) ∂gaussMeasure := by
      have : (fun x => (∑ j ∈ Finset.range r, (f (gaussMap^[j] x) - μf)) ^ 2) =
          fun x => ∑ j ∈ Finset.range r, ∑ k ∈ Finset.range r, (f (gaussMap^[j] x) - μf) * (f (gaussMap^[k] x) - μf) :=
        funext fun x => by rw [sq, Finset.sum_mul_sum]
      rw [this, integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hint_prod j k)]
      exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hint_prod j k
    rw [hsq_eq]
    have hcomp_eq : ∀ a b : ℕ,
        ∫ x, (f x - μf) * (f (gaussMap^[b] x) - μf) ∂gaussMeasure =
          ∫ x, (f (gaussMap^[a] x) - μf) * (f (gaussMap^[b] (gaussMap^[a] x)) - μf) ∂gaussMeasure := fun a b => by
      have hm_p : Measurable (fun y => (f y - μf) * (f (gaussMap^[b] y) - μf)) :=
        (hm_f.sub measurable_const).mul ((hm_f.comp (measurable_gaussMap.iterate b)).sub measurable_const)
      have h := integral_map (μ := gaussMeasure) (φ := gaussMap^[a])
        (measurable_gaussMap.iterate a).aemeasurable hm_p.aestronglyMeasurable
      rwa [(gaussMap_measurePreserving.iterate a).map_eq] at h
    have hshift : ∀ j k : ℕ,
        ∫ x, (f (gaussMap^[j] x) - μf) * (f (gaussMap^[k] x) - μf) ∂gaussMeasure =
          ∫ x, (f x - μf) * (f (gaussMap^[if j ≤ k then k - j else j - k] x) - μf) ∂gaussMeasure := fun j k => by
      by_cases hjk : j ≤ k
      · simp only [if_pos hjk]; rw [hcomp_eq j (k - j)]
        exact integral_congr_ae (Eventually.of_forall fun x => by
          dsimp only; rw [← Function.iterate_add_apply, show k - j + j = k by omega])
      · simp only [if_neg hjk]; rw [hcomp_eq k (j - k)]
        exact integral_congr_ae (Eventually.of_forall fun x => by
          dsimp only; rw [← Function.iterate_add_apply, show j - k + k = j by omega]; ring)
    have hdiag : ∫ x, (f x - μf) * (f x - μf) ∂gaussMeasure ≤ (1 + (L : ℝ)) ^ 2 := by
      calc _ ≤ ∫ _, ((1 + (L : ℝ)) ^ 2) ∂gaussMeasure := integral_mono_ae (hint_prod 0 0) (integrable_const _) (by
            filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
            have hgb : |f x - μf| ≤ 1 + (L : ℝ) := abs_le.mpr ⟨by linarith [(hf_b x hx).1], by linarith [(hf_b x hx).2]⟩
            have := mul_le_mul hgb hgb (abs_nonneg _) (by linarith)
            rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _), ← sq] at this
            simpa only [Function.iterate_zero_apply, sq] using this)
        _ = (1 + (L : ℝ)) ^ 2 := by simp
    have hgeom : ∀ N : ℕ, ∑ m ∈ Finset.range N, gaussMixRho ^ m ≤ 1 / (1 - gaussMixRho) := fun N => by
      rw [geom_sum_eq gaussMixRho_lt_one.ne,
        show (gaussMixRho ^ N - 1) / (gaussMixRho - 1) = (1 - gaussMixRho ^ N) / (1 - gaussMixRho) by
          field_simp [show gaussMixRho - 1 ≠ 0 by linarith [gaussMixRho_lt_one],
            show 1 - gaussMixRho ≠ 0 by linarith [gaussMixRho_lt_one]]; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg gaussMixRho_pos.le N]) (by linarith [gaussMixRho_lt_one])
    calc _ ≤ ∑ j ∈ Finset.range r, ∑ k ∈ Finset.range r,
            (if j = k then (1 + (L : ℝ)) ^ 2 else gaussMixC * (1 + (L : ℝ)) ^ 2 *
              gaussMixRho ^ ((if j ≤ k then k - j else j - k) - 1)) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          rw [hshift j k]
          by_cases hjk : j = k
          · subst hjk; simpa using hdiag
          · simp only [if_neg hjk]
            exact (le_abs_self _).trans ((hcov _ (by split_ifs <;> omega)).trans_eq (by ring))
      _ ≤ ∑ _j ∈ Finset.range r, Cvar := Finset.sum_le_sum fun j hj => by
          have hj_lt := Finset.mem_range.mp hj
          have h1 : ∀ k ∈ Finset.range r,
              (if j = k then (1 + (L : ℝ)) ^ 2 else gaussMixC * (1 + (L : ℝ)) ^ 2 *
                gaussMixRho ^ ((if j ≤ k then k - j else j - k) - 1)) ≤
              (if k = j then (1 + (L : ℝ)) ^ 2 else 0) +
              (if j < k then gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ (k - j - 1) else 0) +
              (if k < j then gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ (j - k - 1) else 0) := fun k _ => by
            rcases lt_trichotomy k j with hlt | rfl | hgt
            · simp [show ¬j = k by omega, show ¬k = j by omega, show ¬j < k by omega, show ¬j ≤ k by omega, hlt]
            · simp
            · simp [show ¬j = k by omega, show ¬k = j by omega, show ¬k < j by omega, show j ≤ k by omega, hgt]
          have hsum := Finset.sum_le_sum h1
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
          have ha : ∑ k ∈ Finset.range r, (if k = j then (1 + (L : ℝ)) ^ 2 else 0) = (1 + (L : ℝ)) ^ 2 := by simp [hj_lt]
          have hbd_side : ∀ (P : ℕ → Prop) [DecidablePred P] (φ : ℕ → ℕ),
              (∀ a b, P a → P b → φ a = φ b → a = b) → (∀ k < r, P k → φ k < r) →
              ∑ k ∈ Finset.range r, (if P k then gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ φ k else 0) ≤
                gaussMixC * (1 + (L : ℝ)) ^ 2 * ∑ m ∈ Finset.range r, gaussMixRho ^ m := by
            intro P _ φ hinj hlt
            rw [Finset.mul_sum, ← Finset.sum_filter,
              ← Finset.sum_image (s := (Finset.range r).filter P) (g := φ) (f := fun m => gaussMixC * (1 + (L : ℝ)) ^ 2 * gaussMixRho ^ m)
                fun a ha b hb h => by
                  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
                  exact hinj a b ha.2 hb.2 h]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by
              have := gaussMixC_pos; have := gaussMixRho_pos; positivity
            intro m hm; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
            simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hlt k hk.1 hk.2
          have hb := hbd_side (j < ·) (fun k => k - j - 1) (fun _ _ ha hb h => by omega) (fun _ hk h => by omega)
          have hc := hbd_side (· < j) (fun k => j - k - 1) (fun _ _ ha hb h => by omega) (fun _ hk h => by omega)
          have hC_nn : 0 ≤ gaussMixC * (1 + (L : ℝ)) ^ 2 := by have := gaussMixC_pos; positivity
          have hgm := hgeom r
          calc _ ≤ (1 + (L : ℝ)) ^ 2 + 2 * (gaussMixC * (1 + (L : ℝ)) ^ 2 * (1 / (1 - gaussMixRho))) := by nlinarith
            _ = Cvar := by simp only [Cvar]; ring
      _ = Cvar * (r : ℝ) := by simp [mul_comm]
  set bad := {α : ℝ | ε < |(1 / (r : ℝ)) * Real.log (convQ α r : ℝ) - cKL|}
  set bad1 := {α : ℝ | ε / 2 < |(1 / (r : ℝ)) * (∑ j ∈ Finset.range r, f (gaussMap^[j] α)) - μf|}
  set bad2 := {α : ℝ | ε / 4 < (1 / (r : ℝ)) * ∑ j ∈ Finset.range r,
    ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ))}
  have hm_bad1 : MeasurableSet bad1 :=
    measurableSet_lt measurable_const (((measurable_const.mul
      (Finset.measurable_sum (Finset.range r) fun j _ => hm_f.comp (measurable_gaussMap.iterate j))).sub
      measurable_const).abs)
  have hm_bad2 : MeasurableSet bad2 :=
    measurableSet_lt measurable_const (measurable_const.mul
      (Finset.measurable_sum (Finset.range r) fun j _ =>
        ((Real.measurable_log.neg.sub (Real.measurable_log.neg.min measurable_const)).comp
          (measurable_gaussMap.iterate j))))
  have hm_bad : MeasurableSet bad := by
    have hm_d : ∀ j : ℕ, Measurable (fun α : ℝ => cfDigit α j) := fun j =>
      Nat.measurable_floor.comp (measurable_const.div
        (by rw [show (fun α => cfAlpha α j) = gaussMap^[j] from funext fun α => (gaussMap_iter_eq_cfAlpha α j).symm]
            exact measurable_gaussMap.iterate j))
    have hm_p : ∀ k : ℕ, Measurable (fun α : ℝ => (convPair α k).1) ∧ Measurable (fun α : ℝ => (convPair α k).2) := fun k => by
      induction k using Nat.strongRecOn with
      | ind k ih => cases k with
        | zero => exact ⟨measurable_const, measurable_const⟩
        | succ k => cases k with
          | zero => exact ⟨measurable_const, hm_d 0⟩
          | succ j => exact ⟨((hm_d (j + 1)).mul (ih (j + 1) (by omega)).1).add (ih j (by omega)).1,
              ((hm_d (j + 1)).mul (ih (j + 1) (by omega)).2).add (ih j (by omega)).2⟩
    exact measurableSet_lt measurable_const
      (((measurable_const.mul (Real.measurable_log.comp
        ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (hm_p r).2))).sub measurable_const).abs)
  have hsub_ae : ∀ᵐ α ∂gaussMeasure, α ∈ bad → α ∈ bad1 ∪ bad2 := by
    filter_upwards [ae_mem_Ioo_gaussMeasure, ae_irrational_gaussMeasure] with α hα hi hbad
    by_contra hnot; simp only [Set.mem_union, not_or] at hnot
    have h1 : |(1 / (r : ℝ)) * (∑ j ∈ Finset.range r, f (gaussMap^[j] α)) - μf| ≤ ε / 2 :=
      le_of_not_gt (show ¬ε / 2 < _ from hnot.1)
    have h2 : (1 / (r : ℝ)) * ∑ j ∈ Finset.range r,
        ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ)) ≤ ε / 4 :=
      le_of_not_gt (show ¬ε / 4 < _ from hnot.2)
    have h2_nn : 0 ≤ (1 / (r : ℝ)) * ∑ j ∈ Finset.range r,
        ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (min_le_left _ _))
    have hlogq := log_convQ_approx hα.1 hα.2 hi (r - 1)
    rw [show r - 1 + 1 = r by omega] at hlogq
    have hsum_eq : ∑ j ∈ Finset.range r, (-Real.log (cfAlpha α j)) =
        (∑ j ∈ Finset.range r, f (gaussMap^[j] α)) - (r : ℝ) +
          ∑ j ∈ Finset.range r, ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ)) := by
      rw [show ∑ j ∈ Finset.range r, -Real.log (cfAlpha α j) = ∑ j ∈ Finset.range r, -Real.log (gaussMap^[j] α) from
        Finset.sum_congr rfl fun j _ => by rw [gaussMap_iter_eq_cfAlpha],
        show ∑ j ∈ Finset.range r, -Real.log (gaussMap^[j] α) = ∑ j ∈ Finset.range r, (f (gaussMap^[j] α) - 1 +
          (-Real.log (gaussMap^[j] α) - min (-Real.log (gaussMap^[j] α)) (L : ℝ))) from
          Finset.sum_congr rfl fun j _ => by simp [f, truncNegLog],
        Finset.sum_add_distrib, Finset.sum_sub_distrib]; simp
    have hdiv_log : |(1 / (r : ℝ)) * Real.log (convQ α r : ℝ) -
        (1 / (r : ℝ)) * ∑ j ∈ Finset.range r, (-Real.log (cfAlpha α j))| ≤ Real.log 2 / (r : ℝ) := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / r)]
      calc _ ≤ (1 / (r : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_left hlogq (by positivity)
        _ = Real.log 2 / (r : ℝ) := by ring
    have hμ_diff_abs : |(μf - 1) - cKL| < ε / 8 := by
      rw [abs_lt]; constructor <;> linarith [hμf_diff, htail_nn, htail_le, htail_small]
    have hrew : (1 / (r : ℝ)) * ∑ j ∈ Finset.range r, (-Real.log (cfAlpha α j)) - cKL =
        ((1 / (r : ℝ)) * (∑ j ∈ Finset.range r, f (gaussMap^[j] α)) - μf) +
        ((μf - 1) - cKL) +
        ((1 / (r : ℝ)) * ∑ j ∈ Finset.range r,
          ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ))) := by
      rw [hsum_eq]; field_simp [hr_pos.ne']; ring
    have ha1 := abs_sub_le ((1 / (r : ℝ)) * Real.log (convQ α r : ℝ))
      ((1 / (r : ℝ)) * ∑ j ∈ Finset.range r, (-Real.log (cfAlpha α j))) cKL
    rw [hrew] at ha1
    have ha2 := abs_add_le
      (((1 / (r : ℝ)) * (∑ j ∈ Finset.range r, f (gaussMap^[j] α)) - μf) + ((μf - 1) - cKL))
      ((1 / (r : ℝ)) * ∑ j ∈ Finset.range r,
        ((-Real.log (gaussMap^[j] α)) - min (-Real.log (gaussMap^[j] α)) (L : ℝ)))
    have ha3 := abs_add_le
      ((1 / (r : ℝ)) * (∑ j ∈ Finset.range r, f (gaussMap^[j] α)) - μf) ((μf - 1) - cKL)
    rw [abs_of_nonneg h2_nn] at ha2
    exact (not_lt_of_ge (by linarith : _ ≤ ε)) hbad
  have hbad1_le : gaussMeasure.real bad1 ≤ Cvar / ((r : ℝ) * (ε / 2) ^ 2) := by
    have hhint : Integrable (fun x => (∑ j ∈ Finset.range r, (f (gaussMap^[j] x) - μf)) ^ 2) gaussMeasure :=
      Integrable.of_bound
        ((Finset.measurable_sum (Finset.range r) fun j _ =>
          (hm_f.comp (measurable_gaussMap.iterate j)).sub measurable_const).pow_const 2).aestronglyMeasurable
        (((r : ℝ) * (1 + L)) ^ 2) (by
          filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hs_bd : |∑ j ∈ Finset.range r, (f (gaussMap^[j] x) - μf)| ≤ (r : ℝ) * (1 + (L : ℝ)) := by
            calc _ ≤ ∑ j ∈ Finset.range r, |f (gaussMap^[j] x) - μf| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j ∈ Finset.range r, (1 + (L : ℝ)) := Finset.sum_le_sum fun j _ => by
                  have ⟨hlo, hhi⟩ := truncNegLog_iter_bounds hL_nn j hx
                  exact abs_le.mpr ⟨by linarith, by linarith⟩
              _ = _ := by simp; ring
          have := mul_le_mul hs_bd hs_bd (abs_nonneg _) (by positivity)
          rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _), ← sq] at this
          simpa only [sq] using this)
    have hmarkov : (((r : ℝ) * (ε / 2)) ^ 2) * gaussMeasure.real bad1 ≤
        ∫ x, (∑ j ∈ Finset.range r, (f (gaussMap^[j] x) - μf)) ^ 2 ∂gaussMeasure := by
      rw [show (((r : ℝ) * (ε / 2)) ^ 2) * gaussMeasure.real bad1 =
          ∫ x, bad1.indicator (fun _ => ((r : ℝ) * (ε / 2)) ^ 2) x ∂gaussMeasure by
        rw [integral_indicator_const _ hm_bad1, smul_eq_mul, mul_comm]]
      refine integral_mono_ae ((integrable_const _).indicator hm_bad1) hhint (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ bad1
      · simp only [Set.indicator_of_mem hx]
        have hgt : (r : ℝ) * (ε / 2) < |∑ j ∈ Finset.range r, (f (gaussMap^[j] x) - μf)| := by
          have := mul_lt_mul_of_pos_left hx hr_pos
          have heq : (r : ℝ) * |(1 / (r : ℝ)) * (∑ j ∈ Finset.range r, f (gaussMap^[j] x)) - μf| =
              |∑ j ∈ Finset.range r, (f (gaussMap^[j] x) - μf)| := by
            rw [← abs_of_pos hr_pos, ← abs_mul]; congr 1
            rw [Finset.sum_sub_distrib]; simp; field_simp [hr_pos.ne']
          linarith
        simpa [sq_abs] using sq_le_sq'
          (by linarith [abs_nonneg (∑ j ∈ Finset.range r, (f (gaussMap^[j] x) - μf)), mul_pos hr_pos (half_pos hε)]) hgt.le
      · simp only [Set.indicator_of_notMem hx]; exact sq_nonneg _
    rw [le_div_iff₀ (by positivity : 0 < (r : ℝ) * (ε / 2) ^ 2)]
    nlinarith [hmarkov.trans hvar]
  have hbad2_le : gaussMeasure.real bad2 ≤ (8 / (Real.log 2 * ε)) * Real.exp (-(L : ℝ) / 2) := by
    have htail_int : Integrable (fun x => (-Real.log x) - min (-Real.log x) (L : ℝ)) gaussMeasure :=
      integrable_neg_log_gaussMeasure.sub (Integrable.of_bound
        (Real.measurable_log.neg.min measurable_const).aestronglyMeasurable L (by
          filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
          have hnn : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le)
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min hnn hL_nn)]; exact min_le_right _ _))
    have hint_s : Integrable (fun x => (1 / (r : ℝ)) * ∑ j ∈ Finset.range r,
        ((-Real.log (gaussMap^[j] x)) - min (-Real.log (gaussMap^[j] x)) (L : ℝ))) gaussMeasure :=
      (integrable_finsetSum _ fun j _ => (gaussMap_measurePreserving.iterate j).integrable_comp_of_integrable htail_int).const_mul _
    have hmarkov : (ε / 4) * gaussMeasure.real bad2 ≤
        ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure := by
      have h1 : (ε / 4) * gaussMeasure.real bad2 ≤
          ∫ x, (1 / (r : ℝ)) * ∑ j ∈ Finset.range r,
            ((-Real.log (gaussMap^[j] x)) - min (-Real.log (gaussMap^[j] x)) (L : ℝ)) ∂gaussMeasure := by
        rw [show (ε / 4) * gaussMeasure.real bad2 = ∫ x, bad2.indicator (fun _ => ε / 4) x ∂gaussMeasure by
          rw [integral_indicator_const _ hm_bad2, smul_eq_mul, mul_comm]]
        refine integral_mono_ae ((integrable_const _).indicator hm_bad2) hint_s (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ bad2
        · simp only [Set.indicator_of_mem hx]; exact hx.le
        · simp only [Set.indicator_of_notMem hx]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (min_le_left _ _))
      have hmean : ∫ x, (1 / (r : ℝ)) * ∑ j ∈ Finset.range r,
          ((-Real.log (gaussMap^[j] x)) - min (-Real.log (gaussMap^[j] x)) (L : ℝ)) ∂gaussMeasure =
          ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure := by
        rw [integral_const_mul, integral_finsetSum (Finset.range r)
          (f := fun j x => (-Real.log (gaussMap^[j] x)) - min (-Real.log (gaussMap^[j] x)) (L : ℝ))
          fun j _ => (gaussMap_measurePreserving.iterate j).integrable_comp_of_integrable htail_int]
        have hc : ∑ j ∈ Finset.range r, ∫ x, ((-Real.log (gaussMap^[j] x)) - min (-Real.log (gaussMap^[j] x)) (L : ℝ)) ∂gaussMeasure =
            (r : ℝ) * ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure := by
          calc _ = ∑ _j ∈ Finset.range r, ∫ x, ((-Real.log x) - min (-Real.log x) (L : ℝ)) ∂gaussMeasure :=
                Finset.sum_congr rfl fun j _ => by
                  have h := integral_map (μ := gaussMeasure) (φ := gaussMap^[j])
                    (f := fun x => (-Real.log x) - min (-Real.log x) (L : ℝ))
                    (measurable_gaussMap.iterate j).aemeasurable
                    (Real.measurable_log.neg.sub (Real.measurable_log.neg.min measurable_const)).aestronglyMeasurable
                  rw [(gaussMap_measurePreserving.iterate j).map_eq] at h; exact h.symm
            _ = _ := by simp
        rw [hc]; field_simp [hr_pos.ne']
      rwa [hmean] at h1
    have h2 := hmarkov.trans htail_le
    rw [show (8 / (Real.log 2 * ε)) * Real.exp (-(L : ℝ) / 2) =
      (2 / Real.log 2 * Real.exp (-(L : ℝ) / 2)) / (ε / 4) by field_simp [hlog2.ne', hε.ne']; ring,
      le_div_iff₀ (by linarith)]
    linarith
  have hgauss_le : gaussMeasure.real bad ≤
      Cvar / ((r : ℝ) * (ε / 2) ^ 2) + (8 / (Real.log 2 * ε)) * Real.exp (-(L : ℝ) / 2) := by
    have hle1 : gaussMeasure bad ≤ gaussMeasure (bad1 ∪ bad2) :=
      measure_mono_ae (by filter_upwards [hsub_ae] with α hα h; exact hα h)
    have hle2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (hle1.trans (measure_union_le (μ := gaussMeasure) bad1 bad2))
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hle2
    have hle3 : gaussMeasure.real bad ≤ gaussMeasure.real bad1 + gaussMeasure.real bad2 := by
      simpa only [measureReal_def] using hle2
    linarith
  exact (volume_restrict_Ioo_real_le_gauss hm_bad).trans (mul_le_mul_of_nonneg_left hgauss_le (by positivity))

set_option maxHeartbeats 800000 in
private lemma khinchin_levy_sharp_pow (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          ((n : ℝ) / (Real.log (n : ℝ)) ^ p < (convQ α (rLow n) : ℝ) ∨
           (convQ α (rHigh n) : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ p)})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  set cKL := Real.pi ^ 2 / (12 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcKL : 0 < cKL := by positivity
  have hC0 : 0 < 1 + 2 * gaussMixC / (1 - gaussMixRho) := by
    linarith [div_nonneg (by linarith [gaussMixC_pos] : 0 ≤ 2 * gaussMixC)
      (by linarith [gaussMixRho_lt_one] : 0 ≤ 1 - gaussMixRho)]
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_top : ∀ a : ℝ, 0 < a → Tendsto (fun x : ℝ => x ^ a) atTop atTop :=
    fun a ha => tendsto_rpow_atTop ha
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa [Real.rpow_neg_one] using isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4) |>.tendsto_div_nhds_zero
  have hlog2_div : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using hlog_div.pow 2
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx.le]; norm_num
  have hx_tend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := hlog_top
  set C1 := 1 + 2 * gaussMixC / (1 - gaussMixRho)
  have hev_x : ∀ᶠ x : ℝ in atTop,
      100 * max 1 cKL ≤ x ∧
      (2 * (p : ℝ)) * Real.log x ≤ x ^ (3 / 4 : ℝ) / 2 ∧
      cKL ≤ x ^ (3 / 4 : ℝ) / 4 ∧
      x ^ (3 / 4 : ℝ) ≤ x / 2 ∧
      64 / (Real.log 2 * cKL) * x ^ (-(p : ℝ) + 1 / 4 : ℝ) < 1 ∧
      Real.log 2 / (cKL⁻¹ * (x / 2) - 1) ≤ (cKL / 4) * x ^ (-1 / 4 : ℝ) / 8 ∧
      2 * Real.log 2 * ((1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 * C1 /
        ((cKL⁻¹ * (x / 2) - 1) * ((cKL / 4) * x ^ (-1 / 4 : ℝ) / 2) ^ 2) +
        (8 / (Real.log 2 * ((cKL / 4) * x ^ (-1 / 4 : ℝ)))) * x ^ (-(p : ℝ))) < δ / 2 := by
    have hp_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h1 : ∀ᶠ x : ℝ in atTop, 100 * max 1 cKL ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, (2 * (p : ℝ)) * Real.log x ≤ x ^ (3 / 4 : ℝ) / 2 := by
      have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).bound (by positivity : (0 : ℝ) < 1 / (4 * (p : ℝ)))
      filter_upwards [ht, eventually_gt_atTop (1 : ℝ)] with x hx hx1
      rw [Real.norm_eq_abs, abs_of_pos (Real.log_pos hx1), Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)] at hx
      have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * (p : ℝ))
      have heq : 2 * (p : ℝ) * (1 / (4 * (p : ℝ)) * x ^ (3 / 4 : ℝ)) = x ^ (3 / 4 : ℝ) / 2 := by
        field_simp [(by positivity : (p : ℝ) ≠ 0)]; ring
      linarith
    have h3 : ∀ᶠ x : ℝ in atTop, cKL ≤ x ^ (3 / 4 : ℝ) / 4 := by
      filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).eventually_ge_atTop (4 * cKL)] with x hx
      linarith
    have h4 : ∀ᶠ x : ℝ in atTop, x ^ (3 / 4 : ℝ) ≤ x / 2 := by
      have ht : Tendsto (fun x : ℝ => x ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
        simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), eventually_gt_atTop (0 : ℝ)] with x hx hx0
      have : x ^ (3 / 4 : ℝ) = x ^ (-1 / 4 : ℝ) * x := by
        have hx1 : x ^ (-1 / 4 : ℝ) * x = x ^ (-1 / 4 : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        rw [hx1, ← Real.rpow_add hx0]; norm_num
      rw [this]; nlinarith
    have h5 : ∀ᶠ x : ℝ in atTop, 64 / (Real.log 2 * cKL) * x ^ (-(p : ℝ) + 1 / 4 : ℝ) < 1 := by
      have ht : Tendsto (fun x : ℝ => 64 / (Real.log 2 * cKL) * x ^ (-(p : ℝ) + 1 / 4 : ℝ)) atTop (𝓝 0) := by
        rw [show -(p : ℝ) + 1 / 4 = -((p : ℝ) - 1 / 4) by ring]
        exact by simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < (p : ℝ) - 1 / 4)).const_mul (64 / (Real.log 2 * cKL))
      exact ht.eventually (gt_mem_nhds zero_lt_one)
    have h6 : ∀ᶠ x : ℝ in atTop, Real.log 2 / (cKL⁻¹ * (x / 2) - 1) ≤ (cKL / 4) * x ^ (-1 / 4 : ℝ) / 8 := by
      have ht : Tendsto (fun x : ℝ => x ^ (-3 / 4 : ℝ)) atTop (𝓝 0) := by
        simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)
      have hlin : ∀ᶠ x : ℝ in atTop, cKL⁻¹ * (x / 4) ≤ cKL⁻¹ * (x / 2) - 1 := by
        filter_upwards [eventually_ge_atTop (4 * cKL)] with x hx
        have h1 : 1 ≤ cKL⁻¹ * (x / 4) := by
          have := mul_le_mul_of_nonneg_left hx (inv_pos.mpr hcKL).le
          calc (1 : ℝ) = cKL⁻¹ * (4 * cKL) / 4 := by field_simp [hcKL.ne']
            _ ≤ cKL⁻¹ * x / 4 := div_le_div_of_nonneg_right this (by norm_num)
            _ = cKL⁻¹ * (x / 4) := by ring
        have h2 : cKL⁻¹ * (x / 2) = 2 * (cKL⁻¹ * (x / 4)) := by ring
        linarith
      filter_upwards [ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (128 * Real.log 2))),
        hlin, eventually_gt_atTop (0 : ℝ)] with x hx hl hx0
      have hpos : 0 < cKL⁻¹ * (x / 4) := by positivity
      calc Real.log 2 / (cKL⁻¹ * (x / 2) - 1)
          ≤ Real.log 2 / (cKL⁻¹ * (x / 4)) := div_le_div_of_nonneg_left hlog2.le hpos hl
        _ = (4 * Real.log 2 * cKL) / x := by field_simp [hcKL.ne', hx0.ne']
        _ = (4 * Real.log 2 * cKL) * x ^ (-3 / 4 : ℝ) * x ^ (-1 / 4 : ℝ) := by
            have hxp : x ^ (-3 / 4 : ℝ) * x ^ (-1 / 4 : ℝ) = x⁻¹ := by
              rw [← Real.rpow_add hx0]; norm_num [Real.rpow_neg_one]
            calc (4 * Real.log 2 * cKL) / x = (4 * Real.log 2 * cKL) * x⁻¹ := div_eq_mul_inv _ _
              _ = (4 * Real.log 2 * cKL) * (x ^ (-3 / 4 : ℝ) * x ^ (-1 / 4 : ℝ)) := by rw [hxp]
              _ = _ := by ring
        _ ≤ (cKL / 32) * x ^ (-1 / 4 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
            have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4 * Real.log 2 * cKL)
            calc _ ≤ (4 * Real.log 2 * cKL) * (1 / (128 * Real.log 2)) := this
              _ = cKL / 32 := by field_simp [hlog2.ne']; ring
        _ = (cKL / 4) * x ^ (-1 / 4 : ℝ) / 8 := by ring
    have h7 : ∀ᶠ x : ℝ in atTop,
        2 * Real.log 2 * ((1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 * C1 /
          ((cKL⁻¹ * (x / 2) - 1) * ((cKL / 4) * x ^ (-1 / 4 : ℝ) / 2) ^ 2) +
          (8 / (Real.log 2 * ((cKL / 4) * x ^ (-1 / 4 : ℝ)))) * x ^ (-(p : ℝ))) < δ / 2 := by
      have ht1 : Tendsto (fun x : ℝ => (1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
        have hsq := hlog2_div
        have h0 : Tendsto (fun x : ℝ => (8 : ℝ) / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => (8 : ℝ) * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
            simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 8
          refine h1.congr' (by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            rw [Real.rpow_neg hx.le, ← div_eq_mul_inv])
        refine squeeze_zero' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; positivity) ?_
          (by simpa [one_div] using h0.add (hsq.const_mul (8 * (p : ℝ) ^ 2)))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
        have hnum : (1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 ≤ 8 + 8 * (p : ℝ) ^ 2 * (Real.log x) ^ 2 := by
          nlinarith [sq_nonneg (2 - 2 * (p : ℝ) * Real.log x)]
        calc (1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 / x ^ (1 / 2 : ℝ)
            ≤ (8 + 8 * (p : ℝ) ^ 2 * (Real.log x) ^ 2) / x ^ (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_right hnum (Real.rpow_nonneg (by linarith) _)
          _ = 8 / x ^ (1 / 2 : ℝ) + (8 * (p : ℝ) ^ 2) * ((Real.log x) ^ 2 / x ^ (1 / 2 : ℝ)) := by ring
          _ = 8 / x ^ (2⁻¹ : ℝ) + (8 * (p : ℝ) ^ 2) * ((Real.log x) ^ 2 / x ^ (2⁻¹ : ℝ)) := by norm_num
      have ht2 : Tendsto (fun x : ℝ => x ^ (-(p : ℝ) + 1 / 4 : ℝ)) atTop (𝓝 0) := by
        rw [show -(p : ℝ) + 1 / 4 = -((p : ℝ) - 1 / 4) by ring]
        simpa using tendsto_rpow_neg_atTop (by linarith : 0 < (p : ℝ) - 1 / 4)
      have ht_all : Tendsto (fun x : ℝ =>
          2 * Real.log 2 * ((256 * C1 / cKL) * ((1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 / x ^ (1 / 2 : ℝ)) +
            (32 / (Real.log 2 * cKL)) * x ^ (-(p : ℝ) + 1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using ((ht1.const_mul (256 * C1 / cKL)).add (ht2.const_mul (32 / (Real.log 2 * cKL)))).const_mul (2 * Real.log 2)
      filter_upwards [ht_all.eventually (gt_mem_nhds (half_pos hδ)),
        eventually_ge_atTop (4 * cKL), eventually_gt_atTop (0 : ℝ)] with x hx hxc hx0
      have hlin : cKL⁻¹ * (x / 4) ≤ cKL⁻¹ * (x / 2) - 1 := by
        have h1 : 1 ≤ cKL⁻¹ * (x / 4) := by
          have := mul_le_mul_of_nonneg_left hxc (inv_pos.mpr hcKL).le
          calc (1 : ℝ) = cKL⁻¹ * (4 * cKL) / 4 := by field_simp [hcKL.ne']
            _ ≤ cKL⁻¹ * x / 4 := div_le_div_of_nonneg_right this (by norm_num)
            _ = cKL⁻¹ * (x / 4) := by ring
        have h2 : cKL⁻¹ * (x / 2) = 2 * (cKL⁻¹ * (x / 4)) := by ring
        linarith
      have hterm1 : (1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 * C1 /
          ((cKL⁻¹ * (x / 2) - 1) * ((cKL / 4) * x ^ (-1 / 4 : ℝ) / 2) ^ 2) ≤
          (256 * C1 / cKL) * ((1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 / x ^ (1 / 2 : ℝ)) := by
        have hden : (cKL / 256) * x ^ (1 / 2 : ℝ) ≤
            (cKL⁻¹ * (x / 2) - 1) * ((cKL / 4) * x ^ (-1 / 4 : ℝ) / 2) ^ 2 := by
          have hxsq : x * (x ^ (-1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
            have h1 : (x ^ (-1 / 4 : ℝ)) ^ 2 = x ^ (-1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast (x ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul hx0.le]; norm_num
            have h2 : x * x ^ (-1 / 2 : ℝ) = x ^ (1 : ℝ) * x ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
            rw [h1, h2, ← Real.rpow_add hx0]; norm_num
          calc (cKL / 256) * x ^ (1 / 2 : ℝ)
              = (cKL⁻¹ * (x / 4)) * ((cKL / 4) * x ^ (-1 / 4 : ℝ) / 2) ^ 2 := by
                rw [show (cKL / 4 * x ^ (-1 / 4 : ℝ) / 2) ^ 2 = (cKL ^ 2 / 64) * (x ^ (-1 / 4 : ℝ)) ^ 2 by ring,
                  ← hxsq]; field_simp [hcKL.ne']; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hlin (sq_nonneg _)
        calc _ ≤ (1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 * C1 / ((cKL / 256) * x ^ (1 / 2 : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = _ := by field_simp [hcKL.ne']
      have hterm2 : (8 / (Real.log 2 * ((cKL / 4) * x ^ (-1 / 4 : ℝ)))) * x ^ (-(p : ℝ)) =
          (32 / (Real.log 2 * cKL)) * x ^ (-(p : ℝ) + 1 / 4 : ℝ) := by
        have hxp : x ^ (-(p : ℝ)) / x ^ (-1 / 4 : ℝ) = x ^ (-(p : ℝ) + 1 / 4 : ℝ) := by
          rw [← Real.rpow_sub hx0]; ring_nf
        calc _ = (32 / (Real.log 2 * cKL)) * (x ^ (-(p : ℝ)) / x ^ (-1 / 4 : ℝ)) := by
              field_simp [hlog2.ne', hcKL.ne', (Real.rpow_pos_of_pos hx0 _).ne']; ring
          _ = _ := by rw [hxp]
      calc 2 * Real.log 2 * ((1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 * C1 /
              ((cKL⁻¹ * (x / 2) - 1) * ((cKL / 4) * x ^ (-1 / 4 : ℝ) / 2) ^ 2) +
              (8 / (Real.log 2 * ((cKL / 4) * x ^ (-1 / 4 : ℝ)))) * x ^ (-(p : ℝ)))
          ≤ 2 * Real.log 2 * ((256 * C1 / cKL) * ((1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 / x ^ (1 / 2 : ℝ)) +
              (32 / (Real.log 2 * cKL)) * x ^ (-(p : ℝ) + 1 / 4 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hterm2]; exact add_le_add_left hterm1 _
        _ < δ / 2 := hx
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with x a b c d e f g
    exact ⟨a, b, c, d, e, f, g⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlog_top.eventually hev_x)
  refine ⟨max N₀ 3, fun n hn => ?_⟩
  have ⟨hx100', hlog_le, hcKL_le, hpow_le, htail_k, hlog2_k, hsum_k⟩ := hN₀ n ((le_max_left _ _).trans hn)
  have hx100 : 100 ≤ Real.log (n : ℝ) := (by linarith [le_max_left (1 : ℝ) cKL] : (100 : ℝ) ≤ 100 * max 1 cKL).trans hx100'
  have hxcKL : 100 * cKL ≤ Real.log (n : ℝ) := (by linarith [le_max_right (1 : ℝ) cKL] : 100 * cKL ≤ 100 * max 1 cKL).trans hx100'
  set x := Real.log (n : ℝ)
  have hx_pos : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set L : ℕ := Nat.ceil ((2 * (p : ℝ)) * Real.log x)
  have hp_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    have hle : (2 * (p : ℝ)) * Real.log x ≤ 0 := by
      have hc : (2 * (p : ℝ)) * Real.log x ≤ (L : ℝ) := Nat.le_ceil _
      rwa [h0, Nat.cast_zero] at hc
    have h1x : 1 < x := by linarith
    have hlp : 0 < Real.log x := Real.log_pos h1x
    nlinarith
  have hL_lo : (2 * (p : ℝ)) * Real.log x ≤ (L : ℝ) := Nat.le_ceil _
  have hL_hi : (L : ℝ) ≤ (2 * (p : ℝ)) * Real.log x + 1 := (Nat.ceil_lt_add_one (by
    have : 1 ≤ x := by linarith
    exact mul_nonneg (by positivity) (Real.log_nonneg this))).le
  have hexp_L : Real.exp (-(L : ℝ) / 2) ≤ x ^ (-(p : ℝ)) := by
    calc Real.exp (-(L : ℝ) / 2) ≤ Real.exp (-(p : ℝ) * Real.log x) := Real.exp_le_exp.mpr (by linarith)
      _ = x ^ (-(p : ℝ)) := by rw [Real.rpow_def_of_pos hx_pos]; ring_nf
  set ε : ℝ := (cKL / 4) * x ^ (-1 / 4 : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hr_lo_eq : cKL⁻¹ * (x / 2) - 1 ≤ (rLow n : ℝ) := by
    have h1 : cKL⁻¹ * (x / 2) ≤ cKL⁻¹ * (x - x ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hcKL).le
    have h2 : cKL⁻¹ * (x - x ^ (3 / 4 : ℝ)) - 1 < (rLow n : ℝ) := by
      unfold rLow; rw [show cKL⁻¹ = 12 * Real.log 2 / Real.pi ^ 2 by dsimp [cKL]; field_simp [hlog2.ne']]
      exact Nat.sub_one_lt_floor _
    linarith
  have hr_hi_eq : cKL⁻¹ * (x / 2) - 1 ≤ (rHigh n : ℝ) := by
    have h1 : (rLow n : ℝ) ≤ (rHigh n : ℝ) := by
      exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hx_pos.le (3/4:ℝ)]) (by positivity))
    linarith
  have hpos_d : 0 < cKL⁻¹ * (x / 2) - 1 := by
    have h50 : 50 ≤ cKL⁻¹ * (x / 2) := by
      have := mul_le_mul_of_nonneg_left hxcKL (inv_pos.mpr hcKL).le
      calc (50 : ℝ) = cKL⁻¹ * (100 * cKL) / 2 := by field_simp [hcKL.ne']; ring
        _ ≤ cKL⁻¹ * x / 2 := div_le_div_of_nonneg_right this (by norm_num)
        _ = cKL⁻¹ * (x / 2) := by ring
    linarith
  have hr1_ge2 : 2 ≤ rLow n := by
    have h50 : 50 ≤ cKL⁻¹ * (x / 2) := by
      have := mul_le_mul_of_nonneg_left hxcKL (inv_pos.mpr hcKL).le
      calc (50 : ℝ) = cKL⁻¹ * (100 * cKL) / 2 := by field_simp [hcKL.ne']; ring
        _ ≤ cKL⁻¹ * x / 2 := div_le_div_of_nonneg_right this (by norm_num)
        _ = cKL⁻¹ * (x / 2) := by ring
    have h2 : (2 : ℝ) ≤ (rLow n : ℝ) := by linarith
    exact_mod_cast h2
  have hr2_ge2 : 2 ≤ rHigh n := hr1_ge2.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left
    (by linarith [Real.rpow_nonneg hx_pos.le (3/4:ℝ)]) (by positivity)))
  have htail_s : 2 / Real.log 2 * Real.exp (-(L : ℝ) / 2) < ε / 8 := by
    have h1 : 2 / Real.log 2 * Real.exp (-(L : ℝ) / 2) ≤ 2 / Real.log 2 * x ^ (-(p : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_L (by positivity)
    have h2 : 2 / Real.log 2 * x ^ (-(p : ℝ)) < ε / 8 := by
      have hxp : x ^ (-(p : ℝ)) = x ^ (-(p : ℝ) + 1 / 4 : ℝ) * x ^ (-1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; ring_nf
      rw [hxp]; dsimp [ε]
      have hlhs : 2 / Real.log 2 * (x ^ (-(p : ℝ) + 1 / 4 : ℝ) * x ^ (-1 / 4 : ℝ)) =
          (64 / (Real.log 2 * cKL) * x ^ (-(p : ℝ) + 1 / 4 : ℝ)) * (cKL / 32 * x ^ (-1 / 4 : ℝ)) := by
        field_simp [hlog2.ne', hcKL.ne']; ring
      have hmul := mul_lt_mul_of_pos_right htail_k (by positivity : 0 < cKL / 32 * x ^ (-1 / 4 : ℝ))
      rw [hlhs]; linarith
    exact h1.trans_lt h2
  have hkl1 := khinchin_levy_quant hL1 hr1_ge2 hε_pos htail_s
    ((div_le_div_of_nonneg_left hlog2.le hpos_d hr_lo_eq).trans hlog2_k)
  have hkl2 := khinchin_levy_quant hL1 hr2_ge2 hε_pos htail_s
    ((div_le_div_of_nonneg_left hlog2.le hpos_d hr_hi_eq).trans hlog2_k)
  dsimp only at hkl1 hkl2
  have hbad_sub : {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      ((n : ℝ) / x ^ p < (convQ α (rLow n) : ℝ) ∨ (convQ α (rHigh n) : ℝ) < (n : ℝ) * x ^ p)} ⊆
      {α | ε < |(1 / (rLow n : ℝ)) * Real.log (convQ α (rLow n) : ℝ) - cKL|} ∪
      {α | ε < |(1 / (rHigh n : ℝ)) * Real.log (convQ α (rHigh n) : ℝ) - cKL|} := by
    rintro α ⟨hα, hi, h1 | h2⟩
    · left
      have hr_pos : (0 : ℝ) < rLow n := by exact_mod_cast (by omega : 0 < rLow n)
      have hrl_hi : cKL * (rLow n : ℝ) ≤ x - x ^ (3 / 4 : ℝ) := by
        have hfl := Nat.floor_le (mul_nonneg (by positivity) (by linarith : 0 ≤ x - x ^ (3 / 4 : ℝ)) :
          0 ≤ (12 * Real.log 2 / Real.pi ^ 2) * (x - x ^ (3 / 4 : ℝ)))
        have hml := mul_le_mul_of_nonneg_left hfl hcKL.le
        calc cKL * (rLow n : ℝ) ≤ cKL * ((12 * Real.log 2 / Real.pi ^ 2) * (x - x ^ (3 / 4 : ℝ))) := hml
          _ = _ := by dsimp [cKL]; field_simp [hlog2.ne']
      have hq_pos : (0 : ℝ) < convQ α (rLow n) := by exact_mod_cast convQ_pos hα.1 hα.2 hi (rLow n)
      have hlogq : x - (p : ℝ) * Real.log x < Real.log (convQ α (rLow n) : ℝ) := by
        have h := Real.log_lt_log (by positivity) h1
        rw [Real.log_div hn_pos.ne' (by positivity), Real.log_pow] at h
        linarith
      have hr_bd : (rLow n : ℝ) ≤ 2 * cKL⁻¹ * x := by
        have hfl := Nat.floor_le (mul_nonneg (by positivity) (by linarith : 0 ≤ x - x ^ (3 / 4 : ℝ)) :
          0 ≤ (12 * Real.log 2 / Real.pi ^ 2) * (x - x ^ (3 / 4 : ℝ)))
        calc (rLow n : ℝ) ≤ (12 * Real.log 2 / Real.pi ^ 2) * (x - x ^ (3 / 4 : ℝ)) := hfl
          _ = cKL⁻¹ * (x - x ^ (3 / 4 : ℝ)) := by dsimp [cKL]; field_simp [hlog2.ne']
          _ ≤ 2 * cKL⁻¹ * x := by
              have hx_nn : 0 ≤ x := by linarith
              have hp_nn : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx_nn _
              have hi_nn : 0 ≤ cKL⁻¹ := (inv_pos.mpr hcKL).le
              nlinarith
      have hdiff : ε < (1 / (rLow n : ℝ)) * Real.log (convQ α (rLow n) : ℝ) - cKL := by
        have hnum : x ^ (3 / 4 : ℝ) / 2 < Real.log (convQ α (rLow n) : ℝ) - cKL * (rLow n : ℝ) := by linarith
        have hdiv : (x ^ (3 / 4 : ℝ) / 2) / (2 * cKL⁻¹ * x) <
            (Real.log (convQ α (rLow n) : ℝ) - cKL * (rLow n : ℝ)) / (rLow n : ℝ) :=
          (div_le_div_of_nonneg_left (by positivity) hr_pos hr_bd).trans_lt
            (div_lt_div_of_pos_right hnum hr_pos)
        have hsimp1 : (x ^ (3 / 4 : ℝ) / 2) / (2 * cKL⁻¹ * x) = ε := by
          dsimp [ε]
          have hxp : x ^ (3 / 4 : ℝ) / x = x ^ (-1 / 4 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one x]
            rw [← Real.rpow_sub hx_pos]; norm_num
          calc _ = (cKL / 4) * (x ^ (3 / 4 : ℝ) / x) := by field_simp [hcKL.ne', hx_pos.ne']; ring
            _ = _ := by rw [hxp]
        have hsimp2 : (Real.log (convQ α (rLow n) : ℝ) - cKL * (rLow n : ℝ)) / (rLow n : ℝ) =
            (1 / (rLow n : ℝ)) * Real.log (convQ α (rLow n) : ℝ) - cKL := by field_simp [hr_pos.ne']
        linarith
      exact hdiff.trans_le (le_abs_self _)
    · right
      have hr_pos : (0 : ℝ) < rHigh n := by exact_mod_cast (by omega : 0 < rHigh n)
      have hrh_lo : x + x ^ (3 / 4 : ℝ) - cKL < cKL * (rHigh n : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((12 * Real.log 2 / Real.pi ^ 2) * (x + x ^ (3 / 4 : ℝ)))
        have hml := mul_lt_mul_of_pos_left hfl hcKL
        calc x + x ^ (3 / 4 : ℝ) - cKL = cKL * ((12 * Real.log 2 / Real.pi ^ 2) * (x + x ^ (3 / 4 : ℝ))) - cKL := by
              dsimp [cKL]; field_simp [hlog2.ne']
          _ < cKL * ((rHigh n : ℝ) + 1) - cKL := by
              have : cKL * ((Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (x + x ^ (3 / 4 : ℝ))) : ℝ) + 1) =
                  cKL * ((rHigh n : ℝ) + 1) := rfl
              linarith
          _ = cKL * (rHigh n : ℝ) := by ring
      have hq_pos : (0 : ℝ) < convQ α (rHigh n) := by exact_mod_cast convQ_pos hα.1 hα.2 hi (rHigh n)
      have hlogq : Real.log (convQ α (rHigh n) : ℝ) < x + (p : ℝ) * Real.log x := by
        have h := Real.log_lt_log hq_pos h2
        rw [Real.log_mul hn_pos.ne' (by positivity), Real.log_pow] at h
        linarith
      have hr_bd : (rHigh n : ℝ) ≤ 2 * cKL⁻¹ * x := by
        have hfl := Nat.floor_le (mul_nonneg (by positivity) (by linarith [Real.rpow_nonneg hx_pos.le (3/4:ℝ)]) :
          0 ≤ (12 * Real.log 2 / Real.pi ^ 2) * (x + x ^ (3 / 4 : ℝ)))
        calc (rHigh n : ℝ) ≤ (12 * Real.log 2 / Real.pi ^ 2) * (x + x ^ (3 / 4 : ℝ)) := hfl
          _ = cKL⁻¹ * (x + x ^ (3 / 4 : ℝ)) := by dsimp [cKL]; field_simp [hlog2.ne']
          _ ≤ 2 * cKL⁻¹ * x := by nlinarith [inv_pos.mpr hcKL]
      have hdiff : ε < cKL - (1 / (rHigh n : ℝ)) * Real.log (convQ α (rHigh n) : ℝ) := by
        have hnum : x ^ (3 / 4 : ℝ) / 2 < cKL * (rHigh n : ℝ) - Real.log (convQ α (rHigh n) : ℝ) := by linarith
        have hdiv : (x ^ (3 / 4 : ℝ) / 2) / (2 * cKL⁻¹ * x) <
            (cKL * (rHigh n : ℝ) - Real.log (convQ α (rHigh n) : ℝ)) / (rHigh n : ℝ) :=
          (div_le_div_of_nonneg_left (by positivity) hr_pos hr_bd).trans_lt
            (div_lt_div_of_pos_right hnum hr_pos)
        have hsimp1 : (x ^ (3 / 4 : ℝ) / 2) / (2 * cKL⁻¹ * x) = ε := by
          dsimp [ε]
          have hxp : x ^ (3 / 4 : ℝ) / x = x ^ (-1 / 4 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one x]
            rw [← Real.rpow_sub hx_pos]; norm_num
          calc _ = (cKL / 4) * (x ^ (3 / 4 : ℝ) / x) := by field_simp [hcKL.ne', hx_pos.ne']; ring
            _ = _ := by rw [hxp]
        have hsimp2 : (cKL * (rHigh n : ℝ) - Real.log (convQ α (rHigh n) : ℝ)) / (rHigh n : ℝ) =
            cKL - (1 / (rHigh n : ℝ)) * Real.log (convQ α (rHigh n) : ℝ) := by field_simp [hr_pos.ne']
        linarith
      exact hdiff.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
  have hmono_b : ∀ r : ℕ, cKL⁻¹ * (x / 2) - 1 ≤ (r : ℝ) → 0 < cKL⁻¹ * (x / 2) - 1 →
      2 * Real.log 2 * (((1 + (L : ℝ)) ^ 2 * C1) / ((r : ℝ) * (ε / 2) ^ 2) +
        (8 / (Real.log 2 * ε)) * Real.exp (-(L : ℝ) / 2)) < δ / 2 := fun r hrl hpos => by
    have ht1 : (1 + (L : ℝ)) ^ 2 * C1 / ((r : ℝ) * (ε / 2) ^ 2) ≤
        (1 + ((2 * (p : ℝ)) * Real.log x + 1)) ^ 2 * C1 / ((cKL⁻¹ * (x / 2) - 1) * (ε / 2) ^ 2) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) hC0.le)
        (by positivity) (mul_le_mul_of_nonneg_right hrl (sq_nonneg _))
    have ht2 : (8 / (Real.log 2 * ε)) * Real.exp (-(L : ℝ) / 2) ≤ (8 / (Real.log 2 * ε)) * x ^ (-(p : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_L (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity : 0 ≤ 2 * Real.log 2)
    exact hmul.trans_lt hsum_k
  have hm := (measureReal_mono (μ := volume.restrict (Ioo (0 : ℝ) 1)) hbad_sub (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have hb1 := hkl1.trans_lt (hmono_b (rLow n) hr_lo_eq hpos_d)
  have hb2 := hkl2.trans_lt (hmono_b (rHigh n) hr_hi_eq hpos_d)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

private lemma khinchin_levy_sharp :
    Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 3 < (convQ α (rLow n) : ℝ) ∨
           (convQ α (rHigh n) : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ 3)})
      atTop (𝓝 0) :=
  khinchin_levy_sharp_pow 3 (by norm_num)

private lemma measurable_cfDigit (j : ℕ) : Measurable (fun α : ℝ => cfDigit α j) := by
  have heq : (fun α : ℝ => cfAlpha α j) = gaussMap^[j] :=
    funext fun α => (gaussMap_iter_eq_cfAlpha α j).symm
  exact Nat.measurable_floor.comp (measurable_const.div (by rw [heq]; exact measurable_gaussMap.iterate j))

private lemma convTheta_le_inv_convQ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (k : ℕ) :
    convTheta α k ≤ 1 / (convQ α k : ℝ) := by
  have h1 := convTheta_lt_inv_convQ_succ hα0 hα1 hirr k
  have hq : (0 : ℝ) < convQ α k := by exact_mod_cast convQ_pos hα0 hα1 hirr k
  have hle : (convQ α k : ℝ) ≤ convQ α (k + 1) := by exact_mod_cast convQ_mono hα0 hα1 hirr k
  exact h1.le.trans (one_div_le_one_div_of_le hq hle)

private lemma integral_trunc_digit_le {K : ℝ} (hK : 1 ≤ K) :
    ∫ x, min (cfDigit x 0 : ℝ) K ∂gaussMeasure ≤ (1 + Real.log K) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKpos : 0 < K := by linarith
  have hinv_pos : 0 < 1 / K := by positivity
  have hinv_le : 1 / K ≤ 1 := by rw [div_le_one hKpos]; exact hK
  have hm_d : Measurable (fun x : ℝ => min (cfDigit x 0 : ℝ) K) :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_cfDigit 0)).min measurable_const
  let g : ℝ → ℝ := fun x => if x ≤ 1 / K then K else 1 / x
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) 1) volume := by
    have h1 : IntegrableOn g (Ioc (0 : ℝ) (1 / K)) volume :=
      (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
        (fun x hx => by dsimp only [g]; rw [if_pos hx.2]) measurableSet_Ioc
    have h2 : IntegrableOn g (Ioc (1 / K) 1) volume :=
      ((ContinuousOn.inv₀ continuousOn_id fun x hx =>
        (lt_of_lt_of_le hinv_pos hx.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun x hx => by dsimp only [g]; rw [if_neg (not_le_of_gt hx.1)]; simp [one_div]) measurableSet_Ioc
    rw [show Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / K) ∪ Ioc (1 / K) 1 from (Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le).symm]
    exact h1.union h2
  have hgd_meas : Measurable (fun x : ℝ => (ENNReal.ofReal (gaussDensity x)).toReal) :=
    ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp
      (measurable_const.div (measurable_const.add measurable_id)))
  dsimp only [gaussMeasure]; rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x : ℝ => ENNReal.ofReal (gaussDensity x)) from
      ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_const.add measurable_id)))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hstep : ∫ x in Ioc (0 : ℝ) 1, (ENNReal.ofReal (gaussDensity x)).toReal • min (cfDigit x 0 : ℝ) K ≤
      ∫ x in Ioc (0 : ℝ) 1, (Real.log 2)⁻¹ * g x := by
    refine integral_mono_ae ?_ (hg_int.const_mul _) ?_
    · exact (hg_int.const_mul (Real.log 2)⁻¹).mono' (hgd_meas.mul hm_d).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hgd_nn : 0 ≤ gaussDensity x := (gaussDensity_pos hx.1.le).le
        have hmin_nn : 0 ≤ min (cfDigit x 0 : ℝ) K := le_min (Nat.cast_nonneg _) hKpos.le
        have hmin_le : min (cfDigit x 0 : ℝ) K ≤ g x := by
          dsimp [g]; split_ifs with hle
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (by
              have : (cfDigit x 0 : ℝ) = (Nat.floor (1 / x) : ℝ) := rfl
              rw [this]; exact Nat.floor_le (div_nonneg zero_le_one hx.1.le))
        rw [smul_eq_mul, ENNReal.toReal_ofReal hgd_nn, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hgd_nn hmin_nn)]
        exact mul_le_mul (gaussDensity_le hx.1.le) hmin_le hmin_nn (by positivity))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hgd_nn : 0 ≤ gaussDensity x := (gaussDensity_pos hx.1.le).le
      have hmin_nn : 0 ≤ min (cfDigit x 0 : ℝ) K := le_min (Nat.cast_nonneg _) hKpos.le
      have hmin_le : min (cfDigit x 0 : ℝ) K ≤ g x := by
        dsimp [g]; split_ifs with hle
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (by
            have : (cfDigit x 0 : ℝ) = (Nat.floor (1 / x) : ℝ) := rfl
            rw [this]; exact Nat.floor_le (div_nonneg zero_le_one hx.1.le))
      rw [smul_eq_mul, ENNReal.toReal_ofReal hgd_nn]
      exact mul_le_mul (gaussDensity_le hx.1.le) hmin_le hmin_nn (by positivity)
  have hg_eval : ∫ x in Ioc (0 : ℝ) 1, g x = 1 + Real.log K := by
    have hu : Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / K) ∪ Ioc (1 / K) 1 := (Ioc_union_Ioc_eq_Ioc hinv_pos.le hinv_le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) (1 / K)) (Ioc (1 / K) 1) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_le_of_gt h2.1 h1.2
    rw [hu, setIntegral_union hdisj measurableSet_Ioc
      (hg_int.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hg_int.mono_set (by rw [hu]; exact Set.subset_union_right))]
    have hi1 : ∫ x in Ioc (0 : ℝ) (1 / K), g x = 1 := by
      calc ∫ x in Ioc (0 : ℝ) (1 / K), g x = ∫ _ in Ioc (0 : ℝ) (1 / K), K :=
            setIntegral_congr_fun measurableSet_Ioc fun x hx => by dsimp only [g]; rw [if_pos hx.2]
        _ = (1 / K) * K := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hinv_pos.le]; simp
        _ = 1 := one_div_mul_cancel hKpos.ne'
    have hi2 : ∫ x in Ioc (1 / K) 1, g x = Real.log K := by
      calc ∫ x in Ioc (1 / K) 1, g x = ∫ x in Ioc (1 / K) 1, (1 / x) :=
            setIntegral_congr_fun measurableSet_Ioc fun x hx => by dsimp only [g]; rw [if_neg (not_le_of_gt hx.1)]
        _ = ∫ x in (1 / K)..1, x⁻¹ := by rw [intervalIntegral.integral_of_le hinv_le]; simp [one_div]
        _ = Real.log (1 / (1 / K)) := by rw [integral_inv_of_pos hinv_pos zero_lt_one]
        _ = Real.log K := by rw [one_div_one_div]
    rw [hi1, hi2]
  rw [integral_const_mul, hg_eval] at hstep
  simpa [div_eq_inv_mul] using hstep

private lemma tail_and_rem_in_prob {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          η < (1 / Real.log (n : ℝ)) *
            |(∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (-1 : ℝ) ^ j * recTerm α n j) +
              (-1 : ℝ) ^ (rHigh n + 1) * sawSum (cfAlpha α (rHigh n + 1)) (recN α n (rHigh n + 1))|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hcKL : 0 < Real.pi ^ 2 / (12 * Real.log 2) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set cKL := Real.pi ^ 2 / (12 * Real.log 2)
  have hkl := (Metric.tendsto_atTop.mp khinchin_levy_sharp) (δ / 3) (by linarith)
  obtain ⟨N1, hN1⟩ := hkl
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_x : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have ht1 : Tendsto (fun x : ℝ => (4 * cKL⁻¹) * (Real.exp 2 / Real.log 2) * x ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
  have ht2 : Tendsto (fun x : ℝ => (4 * cKL⁻¹ / η) * (6 * (Real.log x / x ^ (1 / 4 : ℝ)))) atTop (𝓝 0) := by
    simpa using (hlog_x.const_mul 6).const_mul (4 * cKL⁻¹ / η)
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hlog_top.eventually (by
    filter_upwards [eventually_ge_atTop (Real.exp 2),
      eventually_ge_atTop (cKL ^ (4 / 3 : ℝ)),
      ht1.eventually (gt_mem_nhds (by linarith : 0 < δ / 3)),
      ht2.eventually (gt_mem_nhds (by linarith : 0 < δ / 3))] with x hx1 hx2 h1 h2
    exact (⟨hx1, hx2, h1, h2⟩ : Real.exp 2 ≤ x ∧ cKL ^ (4 / 3 : ℝ) ≤ x ∧
      (4 * cKL⁻¹) * (Real.exp 2 / Real.log 2) * x ^ (-(1 / 8 : ℝ)) < δ / 3 ∧
      (4 * cKL⁻¹ / η) * (6 * (Real.log x / x ^ (1 / 4 : ℝ))) < δ / 3)))
  refine ⟨max (max N1 N2) 3, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkl_n := hN1 n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hkl_n ⊢
  have ⟨hx_e, hx_c, hbd1, hbd2⟩ := hN2 n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  set x := Real.log (n : ℝ)
  have hx_ge2 : 2 ≤ x := by
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hx_pos : 0 < x := by linarith
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hx_e; rw [Real.log_exp] at this; linarith
  have hlen_le : ((Finset.Ioc (rLow n) (rHigh n)).card : ℝ) ≤ 4 * cKL⁻¹ * x ^ (3 / 4 : ℝ) := by
    have hrl_lo : cKL⁻¹ * (x - x ^ (3 / 4 : ℝ)) - 1 ≤ (rLow n : ℝ) := by
      unfold rLow; rw [show cKL⁻¹ = 12 * Real.log 2 / Real.pi ^ 2 by dsimp [cKL]; field_simp [hlog2.ne']]
      exact (Nat.sub_one_lt_floor _).le
    have hrh_hi : (rHigh n : ℝ) ≤ cKL⁻¹ * (x + x ^ (3 / 4 : ℝ)) := by
      unfold rHigh; rw [show cKL⁻¹ = 12 * Real.log 2 / Real.pi ^ 2 by dsimp [cKL]; field_simp [hlog2.ne']]
      exact Nat.floor_le (mul_nonneg (by positivity) (by linarith [Real.rpow_nonneg hx_pos.le (3/4:ℝ)]))
    have hdiff : (rHigh n : ℝ) - (rLow n : ℝ) ≤ 2 * cKL⁻¹ * x ^ (3 / 4 : ℝ) + 1 := by linarith
    have h1_le : 1 ≤ cKL⁻¹ * x ^ (3 / 4 : ℝ) := by
      have hp : cKL ≤ x ^ (3 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hx_c (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_mul hcKL.le] at this; simpa using this
      calc (1 : ℝ) = cKL⁻¹ * cKL := (inv_mul_cancel₀ hcKL.ne').symm
        _ ≤ cKL⁻¹ * x ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left hp (inv_pos.mpr hcKL).le
    have hcard_eq : ((Finset.Ioc (rLow n) (rHigh n)).card : ℝ) = (rHigh n : ℝ) - (rLow n : ℝ) := by
      have hle : rLow n ≤ rHigh n := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (by linarith [Real.rpow_nonneg hx_pos.le (3/4:ℝ)]) (by positivity))
      rw [Nat.card_Ioc, Nat.cast_sub hle]
    linarith
  set K := x ^ (7 / 8 : ℝ)
  have hK1 : 1 ≤ K := Real.one_le_rpow (by linarith) (by norm_num)
  let badKL : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
    ((n : ℝ) / x ^ 3 < (convQ α (rLow n) : ℝ) ∨ (convQ α (rHigh n) : ℝ) < (n : ℝ) * x ^ 3)}
  let badDig : Set ℝ := ⋃ j ∈ Finset.Ioc (rLow n) (rHigh n), {α | K < (cfDigit α j : ℝ)}
  let badSum : Set ℝ := {α | η * x < ∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (min (cfDigit α j : ℝ) K + 1)}
  have hsub : {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      η < (1 / x) * |(∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (-1 : ℝ) ^ j * recTerm α n j) +
        (-1 : ℝ) ^ (rHigh n + 1) * sawSum (cfAlpha α (rHigh n + 1)) (recN α n (rHigh n + 1))|} ⊆
      badKL ∪ (badDig ∪ badSum) := by
    rintro α ⟨hα, hi, hlt⟩
    by_cases h1 : α ∈ badKL
    · exact Or.inl h1
    · right
      by_cases h2 : α ∈ badDig
      · exact Or.inl h2
      · right
        have hq_hi : (n : ℝ) * x ^ 3 ≤ (convQ α (rHigh n) : ℝ) :=
          le_of_not_gt fun h => h1 ⟨hα, hi, Or.inr h⟩
        have hrem0 : recN α n (rHigh n + 1) = 0 := by
          have he0 := (recErr_bounds hα.1 hα.2 hi n (rHigh n + 1)).1
          have hle1 : (recN α n (rHigh n + 1) : ℝ) ≤ (n : ℝ) * convTheta α (rHigh n) := by
            simp only [recErr, convThetaPrev] at he0; linarith
          have hth := convTheta_le_inv_convQ hα.1 hα.2 hi (rHigh n)
          have hq_pos : (0 : ℝ) < convQ α (rHigh n) := by exact_mod_cast convQ_pos hα.1 hα.2 hi (rHigh n)
          have hle2 : (n : ℝ) * convTheta α (rHigh n) ≤ 1 / x ^ 3 := by
            calc _ ≤ (n : ℝ) * (1 / (convQ α (rHigh n) : ℝ)) := mul_le_mul_of_nonneg_left hth (Nat.cast_nonneg n)
              _ ≤ (n : ℝ) * (1 / ((n : ℝ) * x ^ 3)) :=
                  mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hq_hi) (Nat.cast_nonneg n)
              _ = 1 / x ^ 3 := by field_simp [(by positivity : (n : ℝ) ≠ 0)]
          have hlt1 : (recN α n (rHigh n + 1) : ℝ) < 1 :=
            (hle1.trans hle2).trans_lt (by rw [div_lt_one (by positivity)]; have : (2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx_ge2 3; linarith)
          have : recN α n (rHigh n + 1) < 1 := by exact_mod_cast hlt1
          omega
        rw [hrem0, show sawSum (cfAlpha α (rHigh n + 1)) 0 = 0 by simp [sawSum], mul_zero, add_zero] at hlt
        have hsum_le : |∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (-1 : ℝ) ^ j * recTerm α n j| ≤
            ∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (min (cfDigit α j : ℝ) K + 1) := by
          calc _ ≤ ∑ j ∈ Finset.Ioc (rLow n) (rHigh n), |(-1 : ℝ) ^ j * recTerm α n j| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ _ := Finset.sum_le_sum fun j hj => by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                have hdj : (cfDigit α j : ℝ) ≤ K := le_of_not_gt fun hgt => h2 (Set.mem_biUnion hj hgt)
                exact (recTerm_abs_le hα.1 hα.2 hi n j).trans (by rw [min_eq_left hdj])
        have hmul := mul_lt_mul_of_pos_left hlt hx_pos
        rw [← mul_assoc, mul_one_div_cancel hx_pos.ne', one_mul] at hmul
        exact show η * x < _ by rw [mul_comm]; exact hmul.trans_le hsum_le
  have hdig_bd : (volume.restrict (Ioo (0 : ℝ) 1)).real badDig < δ / 3 := by
    calc _ ≤ ∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | K < (cfDigit α j : ℝ)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.Ioc (rLow n) (rHigh n), (Real.exp 2 / (Real.log 2 * K)) :=
          Finset.sum_le_sum fun j _ => volume_digit_gt j hK1
      _ = ((Finset.Ioc (rLow n) (rHigh n)).card : ℝ) * (Real.exp 2 / (Real.log 2 * K)) := by simp
      _ ≤ (4 * cKL⁻¹ * x ^ (3 / 4 : ℝ)) * (Real.exp 2 / (Real.log 2 * x ^ (7 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_right hlen_le (by positivity)
      _ = (4 * cKL⁻¹) * (Real.exp 2 / Real.log 2) * x ^ (-(1 / 8 : ℝ)) := by
          have hxp : x ^ (3 / 4 : ℝ) / x ^ (7 / 8 : ℝ) = x ^ (-(1 / 8 : ℝ)) := by
            rw [← Real.rpow_sub hx_pos]; norm_num
          calc _ = (4 * cKL⁻¹) * (Real.exp 2 / Real.log 2) * (x ^ (3 / 4 : ℝ) / x ^ (7 / 8 : ℝ)) := by ring
            _ = _ := by rw [hxp]
      _ < δ / 3 := hbd1
  have hsum_bd : (volume.restrict (Ioo (0 : ℝ) 1)).real badSum < δ / 3 := by
    have hm_s : MeasurableSet badSum :=
      measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ =>
        (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j)).min measurable_const).add measurable_const)
    have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by
      simp [Real.volume_Ioo]⟩
    have hm_f : ∀ j : ℕ, Measurable (fun α : ℝ => min (cfDigit α j : ℝ) K + 1) := fun j =>
      (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j)).min measurable_const).add measurable_const
    have hint_f : ∀ j : ℕ, Integrable (fun α : ℝ => min (cfDigit α j : ℝ) K + 1) (volume.restrict (Ioo (0 : ℝ) 1)) := fun j =>
      Integrable.of_bound (hm_f j).aestronglyMeasurable (K + 1) (Eventually.of_forall fun α => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith [min_le_right (cfDigit α j : ℝ) K])
    have hmarkov : (η * x) * (volume.restrict (Ioo (0 : ℝ) 1)).real badSum ≤
        ∑ j ∈ Finset.Ioc (rLow n) (rHigh n), ∫ α in Ioo (0 : ℝ) 1, (min (cfDigit α j : ℝ) K + 1) := by
      have h1 : (η * x) * (volume.restrict (Ioo (0 : ℝ) 1)).real badSum =
          ∫ α in Ioo (0 : ℝ) 1, badSum.indicator (fun _ => η * x) α := by
        rw [integral_indicator_const _ hm_s, smul_eq_mul, mul_comm]
      rw [h1, ← integral_finsetSum _ fun j _ => hint_f j]
      refine integral_mono_ae ((integrable_const _).indicator hm_s) (integrable_finsetSum _ fun j _ => hint_f j)
        (Eventually.of_forall fun α => by
          by_cases h : α ∈ badSum
          · simp only [Set.indicator_of_mem h]; exact h.le
          · simp only [Set.indicator_of_notMem h]; exact Finset.sum_nonneg fun _ _ => by positivity)
    have hterm_le : ∀ j : ℕ, ∫ α in Ioo (0 : ℝ) 1, (min (cfDigit α j : ℝ) K + 1) ≤
        6 * Real.log x := fun j => by
      have hge : ∫ α in Ioo (0 : ℝ) 1, (min (cfDigit α j : ℝ) K + 1) ≤
          2 * Real.log 2 * ∫ α, (min (cfDigit α j : ℝ) K + 1) ∂gaussMeasure := by
        dsimp only [gaussMeasure]; rw [integral_withDensity_eq_integral_toReal_smul
          (show Measurable (fun x : ℝ => ENNReal.ofReal (gaussDensity x)) from
            ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_const.add measurable_id)))
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
        refine integral_mono_ae (hint_f j)
          ((Integrable.of_bound (by
            have hm1 : Measurable (fun x : ℝ => (ENNReal.ofReal (gaussDensity x)).toReal) :=
              ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp
                (measurable_const.div (measurable_const.add measurable_id)))
            exact (measurable_const.mul (hm1.mul (hm_f j))).aestronglyMeasurable) (2 * (K + 1)) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
            have hgd_nn : 0 ≤ gaussDensity α := (gaussDensity_pos hα.1.le).le
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul, ENNReal.toReal_ofReal hgd_nn]
            have hle1 : 2 * Real.log 2 * gaussDensity α ≤ 2 := by
              have := mul_le_mul_of_nonneg_left (gaussDensity_le hα.1.le) (by positivity : 0 ≤ 2 * Real.log 2)
              calc 2 * Real.log 2 * gaussDensity α ≤ 2 * Real.log 2 * (Real.log 2)⁻¹ := this
                _ = 2 := by field_simp [hlog2.ne']
            have hmn : 0 ≤ min (cfDigit α j : ℝ) K + 1 := by linarith [le_min (Nat.cast_nonneg (cfDigit α j)) (by linarith : (0 : ℝ) ≤ K)]
            have hm_le : min (cfDigit α j : ℝ) K + 1 ≤ K + 1 := by linarith [min_le_right (cfDigit α j : ℝ) K]
            calc 2 * Real.log 2 * (gaussDensity α * (min (cfDigit α j : ℝ) K + 1))
                = (2 * Real.log 2 * gaussDensity α) * (min (cfDigit α j : ℝ) K + 1) := by ring
              _ ≤ 2 * (K + 1) := mul_le_mul hle1 hm_le hmn (by positivity)))) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
          have hgd_nn : 0 ≤ gaussDensity α := (gaussDensity_pos hα.1.le).le
          rw [smul_eq_mul, ENNReal.toReal_ofReal hgd_nn]
          have hge1 : 1 ≤ 2 * Real.log 2 * gaussDensity α := by
            have hd : 1 / (2 * Real.log 2) ≤ gaussDensity α := by
              unfold gaussDensity
              rw [show 1 / (2 * Real.log 2) = (Real.log 2)⁻¹ * (2 : ℝ)⁻¹ by field_simp [hlog2.ne']]
              exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith [hα.1]) (by linarith [hα.2])) (by positivity)
            have := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * Real.log 2)
            rwa [mul_one_div_cancel (by positivity)] at this
          have hm_nn : 0 ≤ min (cfDigit α j : ℝ) K := le_min (Nat.cast_nonneg _) (by linarith)
          nlinarith)
      have hshift : ∫ α, (min (cfDigit α j : ℝ) K + 1) ∂gaussMeasure =
          (∫ α, min (cfDigit α 0 : ℝ) K ∂gaussMeasure) + 1 := by
        have hcomp : (fun α => min (cfDigit α j : ℝ) K + 1) =
            (fun y => min (cfDigit y 0 : ℝ) K + 1) ∘ gaussMap^[j] := funext fun α => by
          simp only [Function.comp_apply]; dsimp only [cfDigit]; rw [show cfAlpha (gaussMap^[j] α) 0 = gaussMap^[j] α from rfl, gaussMap_iter_eq_cfAlpha]
        have hm0 : Measurable (fun y : ℝ => min (cfDigit y 0 : ℝ) K + 1) := hm_f 0
        have hint0 : Integrable (fun y : ℝ => min (cfDigit y 0 : ℝ) K) gaussMeasure :=
          Integrable.of_bound
            (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit 0)).min measurable_const).aestronglyMeasurable
            K (Eventually.of_forall fun α => by
              rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _) (by linarith))]; exact min_le_right _ _)
        have hmap := integral_map (μ := gaussMeasure) (φ := gaussMap^[j]) (f := fun y => min (cfDigit y 0 : ℝ) K + 1)
          (measurable_gaussMap.iterate j).aemeasurable hm0.aestronglyMeasurable
        rw [(gaussMap_measurePreserving.iterate j).map_eq] at hmap
        have hcomp_eq : ∫ x, ((fun y => min (cfDigit y 0 : ℝ) K + 1) ∘ gaussMap^[j]) x ∂gaussMeasure =
            ∫ y, (min (cfDigit y 0 : ℝ) K + 1) ∂gaussMeasure := hmap.symm
        rw [hcomp, hcomp_eq, integral_add hint0 (integrable_const 1)]; simp
      have hlogK : Real.log K = (7 / 8 : ℝ) * Real.log x := Real.log_rpow hx_pos _
      have hint_b := integral_trunc_digit_le hK1
      rw [hlogK] at hint_b
      have htot : ∫ α in Ioo (0 : ℝ) 1, (min (cfDigit α j : ℝ) K + 1) ≤
          2 * Real.log 2 * ((1 + 7 / 8 * Real.log x) / Real.log 2 + 1) := by
        rw [hshift] at hge
        exact hge.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hsimp : 2 * Real.log 2 * ((1 + 7 / 8 * Real.log x) / Real.log 2 + 1) =
          2 + 7 / 4 * Real.log x + 2 * Real.log 2 := by field_simp [hlog2.ne']; ring
      have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hdiv : (volume.restrict (Ioo (0 : ℝ) 1)).real badSum ≤
        (∑ j ∈ Finset.Ioc (rLow n) (rHigh n), (6 * Real.log x)) / (η * x) :=
      (le_div_iff₀ (by positivity : 0 < η * x)).mpr (by rw [mul_comm]; exact hmarkov.trans (Finset.sum_le_sum fun j _ => hterm_le j))
    rw [Finset.sum_const, nsmul_eq_mul] at hdiv
    calc _ ≤ ((Finset.Ioc (rLow n) (rHigh n)).card : ℝ) * (6 * Real.log x) / (η * x) := hdiv
      _ ≤ (4 * cKL⁻¹ * x ^ (3 / 4 : ℝ)) * (6 * Real.log x) / (η * x) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlen_le (by positivity)) (by positivity)
      _ = (4 * cKL⁻¹ / η) * (6 * (Real.log x / x ^ (1 / 4 : ℝ))) := by
          have hxp : x ^ (3 / 4 : ℝ) / x = 1 / x ^ (1 / 4 : ℝ) := by
            have : x = x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
            conv_lhs => rhs; rw [this]
            field_simp [(Real.rpow_pos_of_pos hx_pos _).ne']
          calc _ = (4 * cKL⁻¹ / η) * 6 * Real.log x * (x ^ (3 / 4 : ℝ) / x) := by ring
            _ = _ := by rw [hxp]; ring
      _ < δ / 3 := hbd2
  have hm := (measureReal_mono (μ := volume.restrict (Ioo (0 : ℝ) 1)) hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le badKL (badDig ∪ badSum)).trans
      (add_le_add_right (measureReal_union_le badDig badSum) _))
  linarith

end Erdos1002Proof

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1_H1_R2.H3 := by intro η hη; exact Erdos1002Proof.tail_and_rem_in_prob hη
