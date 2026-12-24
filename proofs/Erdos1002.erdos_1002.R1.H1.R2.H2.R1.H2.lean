import OMAReductions.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1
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
private lemma cfAlpha_rec : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 / cfAlpha α j = (cfDigit α j : ℝ) + cfAlpha α (j + 1) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.1
private lemma conv_error : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, (convQ α j : ℝ) * α - (convP α j : ℝ) = (-1 : ℝ) ^ j * convTheta α j := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma cfAlpha_add : ∀ (α : ℝ) (j k : ℕ), cfAlpha (cfAlpha α j) k = cfAlpha α (j + k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle.1
private lemma recErr_eq_step : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ), recErr α n (j + 1) =
      Int.fract ((n : ℝ) * convTheta α j) -
        (⌊Int.fract ((n : ℝ) * convTheta α j) - recErr α n j * cfAlpha α j⌋ : ℝ) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle.2.2.1
private lemma recErr_bounds : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n : ℕ), ∀ j : ℕ, 0 ≤ recErr α n j ∧ recErr α n j < 4 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle.2.2.2.1
private lemma recTerm_abs_le : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ), |recTerm α n j| ≤ (cfDigit α j : ℝ) + 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle.2.2.2.2.2
private lemma isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.1
private lemma gaussMap_iter_eq_cfAlpha : ∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.1
private lemma ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.1
private lemma cylTuple_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    let (p, q, p', q') := cylTuple w
    0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q') := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.1
private lemma cylTuple_det : ∀ w : List ℕ,
    let (p, q, p', q') := cylTuple w
    (p : ℤ) * q' - (p' : ℤ) * q = (-1 : ℤ) ^ (w.length + 1) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.1
private lemma cylMap_nil : ∀ (y : ℝ), cylMap [] y = y := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.1
private lemma cylMap_singleton : ∀ (d : ℕ) (y : ℝ), cylMap [d] y = 1 / ((d : ℝ) + y) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma cylMap_cons : ∀ {d : ℕ} {w : List ℕ} (hd : 1 ≤ d) (hw : ∀ a ∈ w, 1 ≤ a)
    {y : ℝ} (hy : 0 ≤ y), cylMap (d :: w) y = cylMap [d] (cylMap w y) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma cylMap_mem_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1), cylMap w y ∈ Ioo (0 : ℝ) 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma measurable_gaussMap : Measurable gaussMap := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMap_measurePreserving : MeasurePreserving gaussMap gaussMeasure gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMixRho_pos : 0 < gaussMixRho := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMixRho_lt_one : gaussMixRho < 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMixC_pos : 0 < gaussMixC := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma osc_cyl_ibp : ∀ {a b q₁ q₀ C D : ℝ} (hab : a ≤ b) (hb1 : b ≤ 1)
    (ha0 : 0 ≤ a) (hq₁ : 0 < q₁) (hq₀ : 0 ≤ q₀) (hqle : q₀ ≤ q₁)
    (hΔ : D * q₁ - C * q₀ ≠ 0), ‖∫ y in a..b, ((1 / (q₁ + q₀ * y) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / (q₁ + q₀ * y)))‖ ≤
      4 / |D * q₁ - C * q₀| := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private instance : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
private lemma measurableSet_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), MeasurableSet (cylSet w) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.1
private lemma cylSet_subset_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.1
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
private lemma mem_cylSet_iff_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), α ∈ cylSet w ↔ ∀ i : Fin w.length, cfDigit α i.1 = w.get i := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.1
private lemma psi_mixing_cyl_gauss : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ), |∫ x in cylSet w, h (gaussMap^[w.length + m] x) ∂gaussMeasure -
        (gaussMeasure (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure| ≤
      gaussMixC * gaussMixRho ^ m * (gaussMeasure (cylSet w)).toReal * ∫ x, |h x| ∂gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma volume_digit_gt : ∀ (j : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
      Real.exp 2 / (Real.log 2 * L) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.1
private lemma eChar_add : ∀ (k : ℤ) (u v : ℝ), eChar k (u + v) = eChar k u * eChar k v := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.1
private lemma eChar_add_int : ∀ (k : ℤ) (u : ℝ) (m : ℤ), eChar k (u + m) = eChar k u := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.1
private lemma eChar_zero : ∀ (u : ℝ), eChar 0 u = 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.2.1
private lemma eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.2.2.1
private lemma bump_trig_upper : ∀ {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ < 1 / 8), ∃ (K : ℕ) (c : ℤ → ℂ),
      1 ≤ K ∧ c 0 = ((12 * δ : ℝ) : ℂ) ∧
      (∀ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), ‖c k‖ ≤ 2) ∧
      (∀ t : ℝ, 0 ≤ (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t).re) ∧
      (∀ t : ℝ, min (Int.fract t) (1 - Int.fract t) ≤ δ →
        1 ≤ (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t).re) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma fejer_approx_2d : ∀ {K : ℕ} (hK : 1 ≤ K) {η B ε₀ : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hB : 0 ≤ B) (hε₀ : 0 ≤ ε₀)
    (g : ℝ → ℝ → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_per1 : ∀ x y, g (x + 1) y = g x y) (hg_per2 : ∀ x y, g x (y + 1) = g x y)
    (hg_bd : ∀ x y, |g x y| ≤ B),
    let S := Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ)
    let P : ℝ → ℝ → ℝ := fun x y =>
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g (x - u) (y - v) * fejerKernel K u * fejerKernel K v
    ∃ c : ℤ → ℤ → ℂ,
      c 0 0 = ((∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g u v : ℝ) : ℂ) ∧
      (∀ k₁ ∈ S, ∀ k₂ ∈ S, ‖c k₁ k₂‖ ≤ B) ∧
      (∀ x y : ℝ, P x y = (∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * eChar k₁ x * eChar k₂ y).re) ∧
      (∀ x y : ℝ, |P x y| ≤ B) ∧
      (∀ x y : ℝ,
        (∀ u v : ℝ, min (Int.fract u) (1 - Int.fract u) ≤ η →
          min (Int.fract v) (1 - Int.fract v) ≤ η → |g (x - u) (y - v) - g x y| ≤ ε₀) →
        |P x y - g x y| ≤ ε₀ + B / ((K : ℝ) * η ^ 2)) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma ae_irrational_Ioo : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational α := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.1
private lemma measurable_cfDigit : ∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.1
private lemma measurable_convQ : ∀ (k : ℕ), Measurable (fun α : ℝ => convQ α k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.2.1
private lemma measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.2.2.1
private lemma measurable_recTerm : ∀ (n j : ℕ), Measurable (fun α : ℝ => recTerm α n j) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.2.2.2.2.1
private lemma cylTuple_q_append_ge : ∀ (u v : List ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d), (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_core_bundle.2.2.1
private lemma cylTuple_q_exp_ge : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    2 ^ ((w.length - 1) / 2) ≤ (cylTuple w).2.1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_core_bundle.2.2.2.2.1
private lemma convQ_mono_le : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) {a b : ℕ} (hab : a ≤ b), convQ α a ≤ convQ α b := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_core_bundle.2.2.2.2.2.2.2.2.1
private lemma cyl_mem_of_digits : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), α ∈ cylSet (List.ofFn (fun i : Fin m => cfDigit α i.1)) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_core_bundle.2.2.2.2.2.2.2.2.2.2.1
private lemma cyl_sum_inv_q_le : ∀ {m : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (F : Finset (List ℕ))
    (hF_len : ∀ w ∈ F, w.length = m) (hF_pos : ∀ w ∈ F, ∀ d ∈ w, 1 ≤ d)
    (hF_q : ∀ w ∈ F, ((cylTuple w).2.1 : ℝ) ≤ Q), ∑ w ∈ F, (1 : ℝ) / ((cylTuple w).2.1 : ℝ) ≤ 16 * Q := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_core_bundle.2.2.2.2.2.2.2.2.2.2.2.1
private lemma cyl_integral_change_var_sub : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (_hb1 : b ≤ 1) {F : ℝ → ℂ}, ‖∫ α in cylMap w '' Ioo a b, F α‖ =
      ‖∫ y in a..b,
        ((1 / (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y) ^ 2 : ℝ) : ℂ) *
          F (cylMap w y)‖ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_core_bundle.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma reverse_ratio_bad_measure : ∀ {j K B₀ : ℕ} (hj : 1 ≤ j) (hK : 1 ≤ K) (hB₀ : 1 ≤ B₀)
    {δ' : ℝ} (hδ' : 0 < δ') (hδ'_le : δ' ≤ 1 / ((B₀ : ℝ) + 1))
    (hjq : 1 / δ' ≤ (2 : ℝ) ^ ((j - 1) / 2)), (volume.restrict (Ioo (0 : ℝ) 1)).real (badRatioSet j K B₀ δ') ≤
      Real.exp 2 / (Real.log 2 * (B₀ : ℝ)) + 16 * (K : ℝ) ^ 2 * δ' := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_core_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma khinchin_levy_sharp_pow : ∀ (p : ℕ) (hp : 1 ≤ p), Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          ((n : ℝ) / (Real.log (n : ℝ)) ^ p < (convQ α (rLow n) : ℝ) ∨
           (convQ α (rHigh n) : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ p)})
      atTop (𝓝 0) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_core_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma cylSet_append_Ioo_eq : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1), cylSet w ∩ gaussMap^[w.length] ⁻¹' Ioo a b = cylMap w '' Ioo a b := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_tail_bundle.2.2.1
private lemma ae_irrational_volume : ∀ᵐ α : ℝ ∂volume, Irrational α := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_peel_bundle.2.2.2.1
private lemma cylTuple_q_gap_le : ∀ {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) (k : ℕ)
    (hk : 2 * k ≤ v.length), 2 ^ k * (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_reset_bundle.2.1
private lemma reset_event_avg_tail : ∀ {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1), ∃ L : ℕ, 1 ≤ L ∧
      ∀ᶠ n : ℕ in atTop,
        (1 / (rLow n : ℝ)) * ∑ j ∈ Finset.Ico L (rLow n),
          (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
              ∀ i ∈ Finset.Ico (j - L) j,
                ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
                   Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))} < δ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_reset_bundle.2.2.2.2
private lemma cylTuple_eq_convPair_any : ∀ (α : ℝ), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_small_bundle.1
private lemma cylSet_eq_Ioo_bounds : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ cylSet w = Ioo a b := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_small_bundle.2.1
private lemma integral_vol_le_gauss : ∀ {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x)
    (hfb : Integrable f gaussMeasure), ∫ x in Ioo (0 : ℝ) 1, f x ≤ 2 * Real.log 2 * ∫ x, f x ∂gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.poisson_small_bundle.2.2

open scoped Classical

private lemma osc_phase_top_kill_c {m : ℕ} (_hm : 1 ≤ m) {n : ℕ} (hn : 0 < n) {Q c_Λ : ℝ}
    (hQ : 1 ≤ Q) (hc_Λ : 0 < c_Λ)
    (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < m) (k_top : ℤ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (weight_fn : ℝ → ℂ) (hw_meas : Measurable weight_fn)
    (hw_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖weight_fn α‖ ≤ 1)
    (hw_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (∀ α ∈ cylSet w, Irrational α → weight_fn α = c) ∧
        (c ≠ 0 → c_Λ * ((cylTuple w).2.1 : ℝ) ≤
          |((∑ s ∈ S, (-1 : ℤ) ^ (s.1 + m) * s.2 * ((cylTuple (w.take s.1)).2.1 : ℤ) +
            k_top * ((cylTuple w).2.1 : ℤ) : ℤ) : ℝ)|)) :
    ‖∫ α in Ioo (0 : ℝ) 1,
        (if (convQ α m : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        weight_fn α *
        eChar 1 ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) + (k_top : ℝ) * convTheta α m)) *
        ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[m] α) : ℂ)‖ ≤
      64 * Q / (c_Λ * (n : ℝ)) := by
  let W := {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}
  let F : ℝ → ℂ := fun α =>
    (if (convQ α m : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
    weight_fn α *
    eChar 1 ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) + (k_top : ℝ) * convTheta α m)) *
    ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[m] α) : ℂ)
  let Fgood : Finset W := (Set.Finite.toFinset (by
    have hsub : {w : List ℕ | w.length = m ∧ (∀ d ∈ w, 1 ≤ d) ∧ ((cylTuple w).2.1 : ℝ) ≤ Q} ⊆
        (Fintype.piFinset fun _ : Fin m => Finset.Icc 1 (Nat.floor Q)).image List.ofFn := by
      rintro w ⟨hlen, hpos, hq⟩
      have hd_le : ∀ d ∈ w, d ≤ Nat.floor Q := fun d hd => by
        refine Nat.le_floor ?_
        have hq_ge : d ≤ (cylTuple w).2.1 := by
          clear hq hlen
          induction w with
          | nil => simp at hd
          | cons a rest ih =>
              have hrest : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (by simp [hx])
              have hb := cylTuple_bounds rest hrest
              have ha1 : 1 ≤ a := hpos a (by simp)
              rcases hct : cylTuple rest with ⟨p, q, p', q'⟩
              rw [hct] at hb; dsimp only at hb
              rcases List.mem_cons.mp hd with rfl | hdr
              · simp only [cylTuple_nil_eq, cylTuple_cons_eq, hct]; have := hb.1; nlinarith
              · have := ih hrest hdr; rw [hct] at this; dsimp only at this
                simp only [cylTuple_nil_eq, cylTuple_cons_eq, hct]; nlinarith
        exact (by exact_mod_cast hq_ge : (d : ℝ) ≤ _).trans hq
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun i : Fin m => w[i.1]'(by omega),
        Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨hpos _ (List.getElem_mem _), hd_le _ (List.getElem_mem _)⟩,
        List.ext_get (by simp [hlen]) fun i _ _ => by simp⟩)
    exact ((Finset.finite_toSet _).subset hsub).preimage (Subtype.val_injective.injOn)))
  have hmem_good : ∀ w : W, w ∈ Fgood ↔ ((cylTuple w.1).2.1 : ℝ) ≤ Q := by
    intro w; simp [Fgood, w.2.1]; exact fun _ => w.2.2
  have hq_eq_cyl : ∀ (w : W) {α : ℝ}, α ∈ cylSet w.1 → Irrational α → convQ α m = (cylTuple w.1).2.1 := by
    intro w α hα hαi
    have hα01 := cylSet_subset_Ioo w.2.2 hα
    have hdw := (mem_cylSet_iff_digits w.2.2 hα01.1 hα01.2 hαi).mp hα
    have hof : List.ofFn (fun i : Fin m => cfDigit α i.1) = w.1 :=
      List.ext_get (by simp [w.2.1]) fun i _ h2 => by simpa using hdw ⟨i, h2⟩
    have hpair := cylTuple_eq_convPair hα01.1 hα01.2 hαi m
    rw [hof] at hpair; exact (congrArg (fun t => t.2.1) hpair).symm
  have hdisj : Set.PairwiseDisjoint (Fgood : Set W) (fun w => cylSet w.1) := fun u _ v _ hne =>
    cylSet_disjoint_of_ne u.2.2 v.2.2 (u.2.1.trans v.2.1.symm) (fun heq => hne (Subtype.ext heq))
  have hm_ind : Measurable (fun α : ℝ => if (convQ α m : ℝ) ≤ Q then (1 : ℂ) else 0) :=
    Measurable.ite (measurableSet_le ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ m))
      measurable_const) measurable_const measurable_const
  have hF_m : Measurable F :=
    (((hm_ind.mul hw_meas).mul
      ((eChar_continuous 1).measurable.comp (measurable_const.mul
        ((Finset.measurable_sum S fun s _ => measurable_const.mul (measurable_convTheta s.1)).add
          (measurable_const.mul (measurable_convTheta m)))))).mul
      (show Measurable (fun α => (Ioo a b).indicator (fun _ => (1 : ℂ)) (gaussMap^[m] α)) from
        (measurable_const.indicator measurableSet_Ioo).comp (measurable_gaussMap.iterate m)))
  have hF_ion : IntegrableOn F (Ioo (0 : ℝ) 1) volume :=
    Integrable.of_bound hF_m.aestronglyMeasurable 1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
      dsimp [F]; rw [norm_mul, norm_mul, norm_mul, eChar_norm, mul_one]
      have h1 : ‖(if (convQ α m : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
      have h2 : ‖(Ioo a b).indicator (fun _ => (1 : ℂ)) (gaussMap^[m] α)‖ ≤ 1 := by
        by_cases h : gaussMap^[m] α ∈ Ioo a b <;> simp [Set.indicator, h]
      calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 (hw_bd α hα) (norm_nonneg _) zero_le_one)
              h2 (norm_nonneg _) (by norm_num)
        _ = 1 := by ring)
  have hbound_w : ∀ w ∈ Fgood, ‖∫ α in cylSet w.1, F α‖ ≤ 4 / (c_Λ * (n : ℝ) * ((cylTuple w.1).2.1 : ℝ)) := fun w hw => by
    have hqw := (hmem_good w).mp hw
    obtain ⟨c_w, hcw_bd, hcw_eq, hcw_Λ⟩ := hw_const w.1 w.2.1 w.2.2
    by_cases hc0 : c_w = 0
    · have hzero : ∫ α in cylSet w.1, F α = 0 :=
        integral_eq_zero_of_ae (by
          filter_upwards [ae_restrict_mem (measurableSet_cylSet w.2.2), ae_restrict_of_ae ae_irrational_volume] with α hα hαi
          dsimp [F]; rw [hcw_eq α hα hαi, hc0]; simp)
      rw [hzero, norm_zero]; positivity
    have hb := cylTuple_bounds w.1 w.2.2
    have hdet := cylTuple_det w.1
    rcases hct : cylTuple w.1 with ⟨p, q, p', q'⟩
    rw [hct] at hqw hb hdet; dsimp only at hqw hb
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hb.1
    have hq'0 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have hq'q : (q' : ℝ) ≤ q := by exact_mod_cast hb.2.1
    set Λ : ℤ := ∑ s ∈ S, (-1 : ℤ) ^ (s.1 + m) * s.2 * ((cylTuple (w.1.take s.1)).2.1 : ℤ) +
      k_top * (q : ℤ)
    have hΛ_ge : c_Λ * (q : ℝ) ≤ |(Λ : ℝ)| := by
      have := hcw_Λ hc0; rw [hct] at this; exact this
    have hΛ_ne : Λ ≠ 0 := fun h0 => by
      rw [h0, Int.cast_zero, abs_zero] at hΛ_ge; exact not_lt_of_ge hΛ_ge (mul_pos hc_Λ hq_pos)
    have hrew : ∫ α in cylSet w.1, F α =
        c_w * ∫ α in cylMap w.1 '' Ioo a b,
          Complex.exp (2 * Real.pi * Complex.I *
            ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) + (k_top : ℝ) * convTheta α m))) := by
      rw [← integral_const_mul, ← cylSet_append_Ioo_eq w.2.2 ha0 hb1]
      have hm_pre : MeasurableSet (gaussMap^[w.1.length] ⁻¹' Ioo a b) :=
        measurableSet_Ioo.preimage (measurable_gaussMap.iterate w.1.length)
      rw [← integral_indicator ((measurableSet_cylSet w.2.2).inter hm_pre),
        ← integral_indicator (measurableSet_cylSet w.2.2)]
      refine integral_congr_ae ?_
      filter_upwards [ae_irrational_volume] with α hαi
      by_cases h1 : α ∈ cylSet w.1
      · have hqle : (convQ α m : ℝ) ≤ Q := by rw [hq_eq_cyl w h1 hαi, hct]; exact hqw
        have hweq := hcw_eq α h1 hαi
        by_cases h2 : gaussMap^[w.1.length] α ∈ Ioo a b
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show α ∈ cylSet w.1 ∩ _ from ⟨h1, h2⟩)]
          dsimp only [F, eChar]; rw [hweq, if_pos hqle, ← w.2.1, Set.indicator_of_mem h2]; push_cast; ring_nf
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (show α ∉ cylSet w.1 ∩ _ from fun h => h2 h.2)]
          dsimp only [F]; rw [← w.2.1, Set.indicator_of_notMem h2]; simp
      · simp [Set.indicator_of_notMem h1,
          Set.indicator_of_notMem (show α ∉ cylSet w.1 ∩ _ from fun h => h1 h.1)]
    rw [hrew, norm_mul]
    set C : ℝ := (n : ℝ) * ((∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
      (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.1.take s.1)).1 : ℝ) * q)) +
      (-1 : ℝ) ^ m * (k_top : ℝ) * ((q : ℝ) * p - (p : ℝ) * q))
    set D : ℝ := (n : ℝ) * ((∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
      (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.1.take s.1)).1 : ℝ) * q')) +
      (-1 : ℝ) ^ m * (k_top : ℝ) * ((q : ℝ) * p' - (p : ℝ) * q'))
    have hΔ_eq : D * (q : ℝ) - C * (q' : ℝ) = (n : ℝ) * (Λ : ℝ) := by
      have hdet_r : (p' : ℝ) * q - (p : ℝ) * q' = (-1 : ℝ) ^ m := by
        have hr : (p : ℝ) * q' - (p' : ℝ) * q = (-1 : ℝ) ^ (w.1.length + 1) := by exact_mod_cast hdet
        rw [w.2.1] at hr; have hp : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by ring
        linarith
      have hΛ_r : (Λ : ℝ) = (∑ s ∈ S, (-1 : ℝ) ^ (s.1 + m) * (s.2 : ℝ) *
          ((cylTuple (w.1.take s.1)).2.1 : ℝ)) + (k_top : ℝ) * (q : ℝ) := by
        dsimp only [Λ]; push_cast; rfl
      rw [hΛ_r]; dsimp only [C, D]
      have h1 : (n : ℝ) * (∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.1.take s.1)).1 : ℝ) * q')) * q -
          (n : ℝ) * (∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.1.take s.1)).1 : ℝ) * q)) * q' =
          (n : ℝ) * ∑ s ∈ S, (-1 : ℝ) ^ (s.1 + m) * (s.2 : ℝ) * ((cylTuple (w.1.take s.1)).2.1 : ℝ) := by
        rw [mul_assoc, Finset.sum_mul, mul_assoc, Finset.sum_mul, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun s _ => ?_
        rw [pow_add]
        have : (-1 : ℝ) ^ s.1 * (s.2 : ℝ) * (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p' -
            ((cylTuple (w.1.take s.1)).1 : ℝ) * q') * q -
            (-1 : ℝ) ^ s.1 * (s.2 : ℝ) * (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p -
            ((cylTuple (w.1.take s.1)).1 : ℝ) * q) * q' =
            (-1 : ℝ) ^ s.1 * (s.2 : ℝ) * ((cylTuple (w.1.take s.1)).2.1 : ℝ) *
              ((p' : ℝ) * q - (p : ℝ) * q') := by ring
        rw [this, hdet_r]; ring
      have h2 : (n : ℝ) * ((-1 : ℝ) ^ m * (k_top : ℝ) * ((q : ℝ) * p' - (p : ℝ) * q')) * q -
          (n : ℝ) * ((-1 : ℝ) ^ m * (k_top : ℝ) * ((q : ℝ) * p - (p : ℝ) * q)) * q' =
          (n : ℝ) * ((k_top : ℝ) * (q : ℝ)) := by
        have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
        have : (n : ℝ) * ((-1 : ℝ) ^ m * (k_top : ℝ) * ((q : ℝ) * p' - (p : ℝ) * q')) * q -
            (n : ℝ) * ((-1 : ℝ) ^ m * (k_top : ℝ) * ((q : ℝ) * p - (p : ℝ) * q)) * q' =
            (n : ℝ) * ((-1 : ℝ) ^ m * (k_top : ℝ) * (q : ℝ) * ((p' : ℝ) * q - (p : ℝ) * q')) := by ring
        rw [this, hdet_r]; linear_combination (n : ℝ) * (k_top : ℝ) * (q : ℝ) * hsq
      linarith
    have hΔ_ne : D * (q : ℝ) - C * (q' : ℝ) ≠ 0 := by
      rw [hΔ_eq]; exact mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast hΛ_ne)
    rw [cyl_integral_change_var_sub w.2.2 ha0 hab hb1, hct]
    have hae_ph : ∀ᵐ y ∂(volume.restrict (Ioo a b)),
        (n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w.1 y) s.1) + (k_top : ℝ) * convTheta (cylMap w.1 y) m) =
          (C + D * y) / ((q : ℝ) + (q' : ℝ) * y) := by
      have hq_null : ∀ᵐ y ∂(volume.restrict (Ioo a b)), Irrational y := by
        rw [ae_iff]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq (by
          have : {x : ℝ | ¬Irrational x} = Set.range ((↑) : ℚ → ℝ) := by ext x; simp [Irrational]
          rw [this]; exact (Set.countable_range _).measure_zero volume))
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hq_null] with y hy hyi
      have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hy.1, hy.2.trans_le hb1⟩
      have hαi := cylMap_irrational w.2.2 hy01 hyi
      have hαm := cylMap_mem_Ioo w.2.2 hy01
      have hdig := (cylMap_cfAlpha_and_digits w.2.2 hy01).2
      have hden : 0 < (q : ℝ) + (q' : ℝ) * y := by nlinarith [hy01.1]
      have hterm_s : ∀ s ∈ S, convTheta (cylMap w.1 y) s.1 =
          (-1 : ℝ) ^ s.1 * ((((cylTuple (w.1.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.1.take s.1)).1 : ℝ) * q) +
            (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.1.take s.1)).1 : ℝ) * q') * y) /
            ((q : ℝ) + (q' : ℝ) * y) := fun s hs => by
        have hslt : s.1 < w.1.length := by rw [w.2.1]; exact hS s hs
        have htake : List.ofFn (fun i : Fin s.1 => cfDigit (cylMap w.1 y) i.1) = w.1.take s.1 := by
          refine List.ext_get (by simp [hslt.le]) fun i h1 _ => ?_
          have hi : i < w.1.length := by rw [List.length_ofFn] at h1; omega
          simpa [List.getElem_take] using hdig ⟨i, hi⟩
        have hpair := cylTuple_eq_convPair hαm.1 hαm.2 hαi s.1
        rw [htake] at hpair
        have herr := conv_error hαm.1 hαm.2 hαi s.1
        have hsq : (-1 : ℝ) ^ s.1 * (-1 : ℝ) ^ s.1 = 1 := by rw [← mul_pow]; norm_num
        rw [show convP (cylMap w.1 y) s.1 = (cylTuple (w.1.take s.1)).1 by rw [hpair],
          show convQ (cylMap w.1 y) s.1 = (cylTuple (w.1.take s.1)).2.1 by rw [hpair]] at herr
        calc convTheta (cylMap w.1 y) s.1
            = (-1 : ℝ) ^ s.1 * (((cylTuple (w.1.take s.1)).2.1 : ℝ) * cylMap w.1 y -
                ((cylTuple (w.1.take s.1)).1 : ℝ)) := by
              rw [show convTheta (cylMap w.1 y) s.1 = (-1 : ℝ) ^ s.1 * ((-1 : ℝ) ^ s.1 * convTheta (cylMap w.1 y) s.1) by
                rw [← mul_assoc, hsq, one_mul], herr]
          _ = _ := by simp only [cylMap, hct]; rw [mul_div_assoc', div_sub' hden.ne']; ring
      have hterm_top : convTheta (cylMap w.1 y) m =
          (-1 : ℝ) ^ m * ((((q : ℝ) * p - (p : ℝ) * q) + ((q : ℝ) * p' - (p : ℝ) * q') * y) /
            ((q : ℝ) + (q' : ℝ) * y)) := by
        have htake : List.ofFn (fun i : Fin m => cfDigit (cylMap w.1 y) i.1) = w.1 :=
          List.ext_get (by simp [w.2.1]) fun i _ h2 => by simpa using hdig ⟨i, h2⟩
        have hpair := cylTuple_eq_convPair hαm.1 hαm.2 hαi m
        rw [htake, hct] at hpair
        have herr := conv_error hαm.1 hαm.2 hαi m
        have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
        have hpair' : p = convP (cylMap w.1 y) m ∧ q = convQ (cylMap w.1 y) m := by
          have := congrArg (fun t => (t.1, t.2.1)) hpair
          simpa [Prod.mk.injEq] using this
        rw [← hpair'.1, ← hpair'.2] at herr
        calc convTheta (cylMap w.1 y) m
            = (-1 : ℝ) ^ m * ((q : ℝ) * cylMap w.1 y - (p : ℝ)) := by
              rw [show convTheta (cylMap w.1 y) m = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * convTheta (cylMap w.1 y) m) by
                rw [← mul_assoc, hsq, one_mul], herr]
          _ = _ := by simp only [cylMap, hct]; rw [mul_div_assoc', div_sub' hden.ne']; ring
      have hsum_eq : ∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w.1 y) s.1 =
          ((∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.1.take s.1)).1 : ℝ) * q)) +
           (∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.1.take s.1)).1 : ℝ) * q')) * y) /
          ((q : ℝ) + (q' : ℝ) * y) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun s hs => by rw [hterm_s s hs]; ring
      rw [hsum_eq, hterm_top]; dsimp only [C, D]
      have hLHS : (n : ℝ) * (((∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.1.take s.1)).1 : ℝ) * q)) +
          (∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.1.take s.1)).1 : ℝ) * q')) * y) /
            ((q : ℝ) + (q' : ℝ) * y) +
          (k_top : ℝ) * ((-1 : ℝ) ^ m * ((((q : ℝ) * p - (p : ℝ) * q) +
            ((q : ℝ) * p' - (p : ℝ) * q') * y) / ((q : ℝ) + (q' : ℝ) * y)))) =
        (n : ℝ) * ((∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.1.take s.1)).1 : ℝ) * q)) +
          (∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
            (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.1.take s.1)).1 : ℝ) * q')) * y +
          (-1 : ℝ) ^ m * (k_top : ℝ) * (((q : ℝ) * p - (p : ℝ) * q) +
            ((q : ℝ) * p' - (p : ℝ) * q') * y)) / ((q : ℝ) + (q' : ℝ) * y) := by
        rw [← mul_div_assoc]; field_simp [hden.ne']
        congr 1; congr 1
        · exact Finset.sum_congr rfl fun _ _ => by ring
        · rw [mul_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hLHS]; ring
    have hae_int : ∫ y in a..b,
        ((1 / ((q : ℝ) + (q' : ℝ) * y) ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w.1 y) s.1) +
              (k_top : ℝ) * convTheta (cylMap w.1 y) m))) =
        ∫ y in a..b,
          ((1 / ((q : ℝ) + (q' : ℝ) * y) ^ 2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / ((q : ℝ) + (q' : ℝ) * y))) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      refine integral_congr_ae ?_
      filter_upwards [hae_ph] with y hy
      congr 2
      have hc := congrArg (fun r : ℝ => (2 : ℂ) * Real.pi * Complex.I * (r : ℂ)) hy
      push_cast at hc; simpa using hc
    rw [hae_int]
    have hibp := osc_cyl_ibp hab hb1 ha0 hq_pos hq'0 hq'q hΔ_ne
    rw [hΔ_eq, abs_mul, abs_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)] at hibp
    have hdiv_le : 4 / ((n : ℝ) * |(Λ : ℝ)|) ≤ 4 / (c_Λ * (n : ℝ) * (q : ℝ)) := by
      rw [show c_Λ * (n : ℝ) * (q : ℝ) = (n : ℝ) * (c_Λ * (q : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hΛ_ge (Nat.cast_nonneg n))
    calc ‖c_w‖ * _ ≤ 1 * (4 / ((n : ℝ) * |(Λ : ℝ)|)) :=
          mul_le_mul hcw_bd hibp (norm_nonneg _) zero_le_one
      _ ≤ 4 / (c_Λ * (n : ℝ) * (q : ℝ)) := by linarith
  have hsum_Fgood : ‖∫ α in Ioo (0 : ℝ) 1, F α‖ ≤ ∑ w ∈ Fgood, ‖∫ α in cylSet w.1, F α‖ := by
    have heq : ∫ α in Ioo (0 : ℝ) 1, F α = ∑ w ∈ Fgood, ∫ α in cylSet w.1, F α := by
      rw [← integral_biUnion_finset Fgood (fun w _ => measurableSet_cylSet w.2.2) hdisj
        (fun w _ => hF_ion.mono_set (cylSet_subset_Ioo w.2.2))]
      rw [← integral_indicator (Finset.measurableSet_biUnion _ fun w _ => measurableSet_cylSet w.2.2),
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_irrational_volume] with α hαi
      by_cases hα01 : α ∈ Ioo (0 : ℝ) 1
      · by_cases hq : (convQ α m : ℝ) ≤ Q
        · let w0 : W := ⟨List.ofFn fun i : Fin m => cfDigit α i.1, by simp,
            fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα01.1 hα01.2 hαi i.1⟩
          have hm0 : α ∈ cylSet w0.1 := cyl_mem_of_digits hα01.1 hα01.2 hαi m
          have hg0 : w0 ∈ Fgood := (hmem_good w0).mpr (by rwa [← hq_eq_cyl w0 hm0 hαi])
          rw [Set.indicator_of_mem hα01, Set.indicator_of_mem (Set.mem_iUnion₂.mpr ⟨w0, hg0, hm0⟩)]
        · have hnot : α ∉ ⋃ w ∈ Fgood, cylSet w.1 := by
            intro hmem; obtain ⟨w, hw, hαw⟩ := Set.mem_iUnion₂.mp hmem
            exact hq (by rw [hq_eq_cyl w hαw hαi]; exact (hmem_good w).mp hw)
          rw [Set.indicator_of_mem hα01, Set.indicator_of_notMem hnot]; simp [F, hq]
      · have hnot : α ∉ ⋃ w ∈ Fgood, cylSet w.1 := fun hmem =>
          hα01 (let ⟨w, _, hαw⟩ := Set.mem_iUnion₂.mp hmem; cylSet_subset_Ioo w.2.2 hαw)
        rw [Set.indicator_of_notMem hα01, Set.indicator_of_notMem hnot]
    rw [heq]; exact norm_sum_le _ _
  calc ‖∫ α in Ioo (0 : ℝ) 1, F α‖
      ≤ ∑ w ∈ Fgood, (4 / (c_Λ * (n : ℝ) * ((cylTuple w.1).2.1 : ℝ))) := hsum_Fgood.trans (Finset.sum_le_sum hbound_w)
    _ = (4 / (c_Λ * (n : ℝ))) * ∑ w ∈ Fgood.image Subtype.val, (1 / ((cylTuple w).2.1 : ℝ)) := by
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (4 / (c_Λ * (n : ℝ))) * (16 * Q) := mul_le_mul_of_nonneg_left
        (cyl_sum_inv_q_le hQ (Fgood.image Subtype.val)
          (fun w hw => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw; exact u.2.1)
          (fun w hw => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw; exact u.2.2)
          (fun w hw => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact (hmem_good u).mp hu))
        (by positivity)
    _ = 64 * Q / (c_Λ * (n : ℝ)) := by ring

private noncomputable def distInt (t : ℝ) : ℝ := min (Int.fract t) (1 - Int.fract t)

private lemma distInt_nonneg (t : ℝ) : 0 ≤ distInt t :=
  le_min (Int.fract_nonneg t) (by linarith [Int.fract_lt_one t])

private lemma distInt_le_half (t : ℝ) : distInt t ≤ 1 / 2 := by
  dsimp [distInt]; rcases le_total (Int.fract t) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private lemma distInt_add_one (t : ℝ) : distInt (t + 1) = distInt t := by
  simp [distInt, Int.fract_add_one]

private lemma distInt_add_int (t : ℝ) (k : ℤ) : distInt (t + (k : ℝ)) = distInt t := by
  simp [distInt, Int.fract_add_intCast]

private lemma distInt_le_abs (t : ℝ) : distInt t ≤ |t| := by
  rcases le_or_gt 0 t with h | h
  · rcases lt_or_ge t 1 with h1 | h1
    · rw [distInt, Int.fract_eq_self.mpr ⟨h, h1⟩, abs_of_nonneg h]; exact min_le_left _ _
    · exact (distInt_le_half t).trans (by rw [abs_of_nonneg h]; linarith)
  · rcases le_or_gt (-1) t with h1 | h1
    · have : Int.fract t = t + 1 := by
        rw [show Int.fract t = Int.fract ((t + 1) + ((-1 : ℤ) : ℝ)) by congr 1; push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [distInt, this, abs_of_neg h]; exact (min_le_right _ _).trans (by linarith)
    · exact (distInt_le_half t).trans (by rw [abs_of_neg h]; linarith)

private lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  have hrep : ∀ z : ℝ, ∃ k : ℤ, |z - (k : ℝ)| = distInt z := fun z => by
    rcases le_total (Int.fract z) (1 - Int.fract z) with h | h
    · refine ⟨⌊z⌋, ?_⟩
      rw [show z - (⌊z⌋ : ℝ) = Int.fract z by linarith [Int.fract_add_floor z],
        abs_of_nonneg (Int.fract_nonneg z), distInt, min_eq_left h]
    · refine ⟨⌊z⌋ + 1, ?_⟩
      rw [show z - ((⌊z⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract z) by push_cast; linarith [Int.fract_add_floor z],
        abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one z]), distInt, min_eq_right h]
  obtain ⟨kx, hkx⟩ := hrep x; obtain ⟨ky, hky⟩ := hrep y
  calc distInt (x - y) = distInt ((x - y) - ((kx - ky : ℤ) : ℝ)) := by
        rw [show (x - y) - ((kx - ky : ℤ) : ℝ) = (x - y) + ((ky - kx : ℤ) : ℝ) by push_cast; ring, distInt_add_int]
    _ ≤ |(x - y) - ((kx - ky : ℤ) : ℝ)| := distInt_le_abs _
    _ = |(x - (kx : ℝ)) - (y - (ky : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (kx : ℝ)| + |y - (ky : ℝ)| := abs_sub _ _
    _ = distInt x + distInt y := by rw [hkx, hky]

private lemma distInt_abs_sub (x y : ℝ) : |distInt x - distInt y| ≤ distInt (x - y) := by
  have hs : ∀ a b : ℝ, distInt (b - a) = distInt (a - b) := fun a b => by
    have h1 : distInt (-(a - b)) ≤ distInt (a - b) := by
      have := distInt_sub_le 0 (a - b); simpa [distInt] using this
    have h2 : distInt (a - b) ≤ distInt (-(a - b)) := by
      have := distInt_sub_le 0 (-(a - b)); simpa [distInt] using this
    rw [show b - a = -(a - b) by ring]; linarith
  have h1 : distInt x ≤ distInt y + distInt (x - y) := by
    have h := distInt_sub_le y (y - x)
    rw [show y - (y - x) = x by ring, hs] at h; exact h
  have h2 : distInt y ≤ distInt x + distInt (x - y) := by
    have h := distInt_sub_le x (x - y)
    rw [show x - (x - y) = y by ring] at h; exact h
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma fract_sub_eq_of_distInt_gt {x u η : ℝ} (hη : 0 ≤ η) (hη4 : η < 1 / 4)
    (hx : η < distInt x) (hu : distInt u ≤ η) :
    ∃ s : ℝ, |s| ≤ η ∧ Int.fract (x - u) = Int.fract x - s := by
  have ⟨s, hs_abs, hs_eq⟩ : ∃ s : ℝ, |s| ≤ η ∧ Int.fract (x - u) = Int.fract (x - s) := by
    rcases le_total (Int.fract u) (1 - Int.fract u) with h | h
    · refine ⟨Int.fract u, by rw [abs_of_nonneg (Int.fract_nonneg u)]; exact (min_eq_left h).symm.trans_le (by simpa [distInt] using hu), ?_⟩
      rw [show x - u = (x - Int.fract u) + ((-⌊u⌋ : ℤ) : ℝ) by push_cast; linarith [Int.fract_add_floor u],
        Int.fract_add_intCast]
    · refine ⟨-(1 - Int.fract u), by rw [abs_neg, abs_of_nonneg (by linarith [Int.fract_lt_one u])]; exact (min_eq_right h).symm.trans_le (by simpa [distInt] using hu), ?_⟩
      rw [show x - u = (x - (-(1 - Int.fract u))) + ((-(⌊u⌋ + 1) : ℤ) : ℝ) by push_cast; linarith [Int.fract_add_floor u],
        Int.fract_add_intCast]
  refine ⟨s, hs_abs, ?_⟩
  rw [hs_eq]
  have hlo : 0 ≤ Int.fract x - s := by
    have := (abs_le.mp hs_abs).2; have : η < Int.fract x := lt_of_lt_of_le hx (min_le_left _ _); linarith
  have hhi : Int.fract x - s < 1 := by
    have := (abs_le.mp hs_abs).1; have : η < 1 - Int.fract x := lt_of_lt_of_le hx (min_le_right _ _); linarith
  rw [show x - s = (Int.fract x - s) + (⌊x⌋ : ℝ) by linarith [Int.fract_add_floor x],
    Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hlo, hhi⟩]

private noncomputable def tentFn (δ t : ℝ) : ℝ := max 0 (1 - distInt t / (2 * δ))

private lemma tentFn_meas (δ : ℝ) : Measurable (tentFn δ) :=
  measurable_const.max (measurable_const.sub ((measurable_fract.min (measurable_const.sub measurable_fract)).div_const _))

private lemma tentFn_bounds {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ tentFn δ t ∧ tentFn δ t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg (distInt_nonneg t) (by linarith : 0 ≤ 2 * δ)])⟩

private lemma tentFn_per (δ t : ℝ) : tentFn δ (t + 1) = tentFn δ t := by simp [tentFn, distInt_add_one]

private lemma tentFn_ge_half {δ t : ℝ} (hδ : 0 < δ) (ht : distInt t ≤ δ) : 1 / 2 ≤ tentFn δ t := by
  dsimp [tentFn]; refine le_trans ?_ (le_max_right _ _)
  have : distInt t / (2 * δ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

private lemma tentFn_lip {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) : |tentFn δ x - tentFn δ y| ≤ distInt (x - y) / (2 * δ) := by
  dsimp [tentFn]
  have hm : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  calc _ ≤ |(1 - distInt x / (2 * δ)) - (1 - distInt y / (2 * δ))| := hm _ _
    _ = |distInt x - distInt y| / (2 * δ) := by
        rw [show (1 - distInt x / (2 * δ)) - (1 - distInt y / (2 * δ)) = -(distInt x - distInt y) / (2 * δ) by ring,
          abs_div, abs_neg, abs_of_pos (by linarith : 0 < 2 * δ)]
    _ ≤ distInt (x - y) / (2 * δ) := div_le_div_of_nonneg_right (distInt_abs_sub x y) (by linarith)

private lemma tentFn_integral_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ < 1 / 4) (c : ℝ) :
    ∫ t in (0 : ℝ)..1, tentFn δ (t - c) ≤ 4 * δ := by
  have h1 : ∫ t in (0 : ℝ)..1, tentFn δ (t - c) = ∫ t in (0 : ℝ)..1, tentFn δ t := by
    have hper : Function.Periodic (tentFn δ) 1 := tentFn_per δ
    have hsh := hper.intervalIntegral_add_eq (-c) 0
    have hrew : (fun t => tentFn δ (t - c)) = fun t => tentFn δ (t + (-c)) := funext fun t => by ring_nf
    rw [hrew, intervalIntegral.integral_comp_add_right (tentFn δ) (-c), zero_add, add_comm 1 (-c)]
    rw [zero_add] at hsh; exact hsh
  rw [h1, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hsub : ∀ t ∈ Ioo (0 : ℝ) 1,
      tentFn δ t ≤ (Ioo (0 : ℝ) (2 * δ)).indicator (fun _ => (1 : ℝ)) t +
        (Ioo (1 - 2 * δ) 1).indicator (fun _ => (1 : ℝ)) t := fun t ht => by
    have ⟨h0, h1'⟩ := ht
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨h0.le, h1'⟩
    by_cases ha : t < 2 * δ
    · rw [Set.indicator_of_mem (show t ∈ Ioo (0 : ℝ) (2 * δ) from ⟨h0, ha⟩)]
      have : 0 ≤ (Ioo (1 - 2 * δ) 1).indicator (fun _ => (1 : ℝ)) t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
      linarith [(tentFn_bounds hδ t).2]
    · by_cases hb : 1 - 2 * δ < t
      · rw [Set.indicator_of_mem (show t ∈ Ioo (1 - 2 * δ) 1 from ⟨hb, h1'⟩)]
        have : 0 ≤ (Ioo (0 : ℝ) (2 * δ)).indicator (fun _ => (1 : ℝ)) t := Set.indicator_nonneg (fun _ _ => zero_le_one) _
        linarith [(tentFn_bounds hδ t).2]
      · have hd : 2 * δ ≤ distInt t := by
          dsimp [distInt]; rw [hfr]; exact le_min (by linarith) (by linarith)
        have hz : tentFn δ t = 0 := max_eq_left (by
          have : 1 ≤ distInt t / (2 * δ) := (le_div_iff₀ (by linarith)).mpr (by linarith); linarith)
        rw [hz]; exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  calc ∫ t in Ioo (0 : ℝ) 1, tentFn δ t
      ≤ ∫ t in Ioo (0 : ℝ) 1, ((Ioo (0 : ℝ) (2 * δ)).indicator (fun _ => (1 : ℝ)) t +
          (Ioo (1 - 2 * δ) 1).indicator (fun _ => (1 : ℝ)) t) :=
        setIntegral_mono_on
          (Integrable.of_bound (tentFn_meas δ).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (tentFn_bounds hδ t).1]; exact (tentFn_bounds hδ t).2))
          (((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).indicator measurableSet_Ioo).add
            ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).indicator measurableSet_Ioo))
          measurableSet_Ioo hsub
    _ = (∫ t in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) (2 * δ)).indicator (fun _ => (1 : ℝ)) t) +
          ∫ t in Ioo (0 : ℝ) 1, (Ioo (1 - 2 * δ) 1).indicator (fun _ => (1 : ℝ)) t :=
        integral_add ((integrableOn_const (hs := by simp)).indicator measurableSet_Ioo)
          ((integrableOn_const (hs := by simp)).indicator measurableSet_Ioo)
    _ = 4 * δ := by
        have hI1 : Ioo (0 : ℝ) (2 * δ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (2 * δ) :=
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl (by linarith))
        have hI2 : Ioo (1 - 2 * δ) 1 ∩ Ioo (0 : ℝ) 1 = Ioo (1 - 2 * δ) 1 :=
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by linarith) le_rfl)
        rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          hI1, hI2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
          Real.volume_real_Ioo_of_le (by linarith), Real.volume_real_Ioo_of_le (by linarith)]
        ring

private lemma alt_cf_sum_l2_bd {Wlen : ℕ} (hW : 1 ≤ Wlen) {B : ℝ} (hB : 0 ≤ B)
    (g : ℝ → ℝ) (hg_meas : Measurable g) (hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ B)
    (hg_const : ∀ w : List ℕ, w.length = Wlen → (∀ d ∈ w, 1 ≤ d) →
      ∃ c : ℝ, ∀ α ∈ cylSet w, g α = c)
    (N : ℕ) {x : ℝ} (hx : 0 < x) :
    let μ := ∫ α, g α ∂gaussMeasure
    ∫ α in Ioo (0 : ℝ) 1, ((1 / x) * ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (g (gaussMap^[j] α) - μ)) ^ 2 ≤
      2 * Real.log 2 * (N : ℝ) * B ^ 2 * (2 * (Wlen : ℝ) + 4 * gaussMixC / (1 - gaussMixRho)) / x ^ 2 := by
  intro μ
  have hμ0 : 0 ≤ μ := integral_nonneg fun α => (hg_bd α).1
  have hμB : μ ≤ B := by
    calc ∫ α, g α ∂gaussMeasure ≤ ∫ _, B ∂gaussMeasure :=
          integral_mono (Integrable.of_bound hg_meas.aestronglyMeasurable B (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_bd α).1]; exact (hg_bd α).2))
            (integrable_const B) fun α => (hg_bd α).2
      _ = B := by simp
  let Z : ℝ → ℝ := fun α => (1 / x) * ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (g (gaussMap^[j] α) - μ)
  have hm_Z : Measurable Z := measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul ((hg_meas.comp (measurable_gaussMap.iterate j)).sub measurable_const))
  have hZ_bd : ∀ α, |Z α| ≤ (N : ℝ) * (2 * B) / x := fun α => by
    dsimp [Z]; rw [abs_mul, abs_of_pos (by positivity)]
    calc (1 / x) * |∑ j ∈ Finset.range N, _|
        ≤ (1 / x) * ∑ j ∈ Finset.range N, |(-1 : ℝ) ^ j * (g (gaussMap^[j] α) - μ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / x) * ∑ _ ∈ Finset.range N, (2 * B) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have ⟨hg0, hgB⟩ := hg_bd (gaussMap^[j] α)
            exact (abs_sub _ _).trans (by rw [abs_of_nonneg hg0, abs_of_nonneg hμ0]; linarith)) (by positivity)
      _ = (N : ℝ) * (2 * B) / x := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hi_Z : Integrable (fun α => (Z α) ^ 2) gaussMeasure :=
    Integrable.of_bound (hm_Z.pow_const 2).aestronglyMeasurable (((N : ℝ) * (2 * B) / x) ^ 2)
      (Eventually.of_forall fun α => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hZ_bd α) 2).trans_eq' (sq_abs _))
  have hvol_g := integral_vol_le_gauss (hm_Z.pow_const 2) (fun _ _ => sq_nonneg _) hi_Z
  have hcov : ∀ d : ℕ, Wlen ≤ d →
      |∫ α, (g α - μ) * (g (gaussMap^[d] α) - μ) ∂gaussMeasure| ≤
        gaussMixC * gaussMixRho ^ (d - Wlen) * B ^ 2 := fun d hd => by
    have hi_g : Integrable g gaussMeasure :=
      Integrable.of_bound hg_meas.aestronglyMeasurable B (Eventually.of_forall fun α => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_bd α).1]; exact (hg_bd α).2)
    have hm_gd : Measurable (fun α => g (gaussMap^[d] α)) := hg_meas.comp (measurable_gaussMap.iterate d)
    have hi_gd : Integrable (fun α => g (gaussMap^[d] α)) gaussMeasure :=
      Integrable.of_bound hm_gd.aestronglyMeasurable B (Eventually.of_forall fun α => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_bd _).1]; exact (hg_bd _).2)
    have hgd_int : ∫ α, g (gaussMap^[d] α) ∂gaussMeasure = μ := by
      have hmap := integral_map (μ := gaussMeasure) (φ := gaussMap^[d]) (f := g)
        (measurable_gaussMap.iterate d).aemeasurable hg_meas.aestronglyMeasurable
      rw [(gaussMap_measurePreserving.iterate d).map_eq] at hmap
      exact hmap.symm
    have hi_prod : Integrable (fun α => g α * (g (gaussMap^[d] α) - μ)) gaussMeasure :=
      Integrable.of_bound (hg_meas.mul (hm_gd.sub measurable_const)).aestronglyMeasurable (B * (2 * B))
        (Eventually.of_forall fun α => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bd α).1]
          have ⟨hgd0, hgdB⟩ := hg_bd (gaussMap^[d] α)
          exact mul_le_mul (hg_bd α).2 ((abs_sub _ _).trans (by rw [abs_of_nonneg hgd0, abs_of_nonneg hμ0]; linarith)) (abs_nonneg _) hB)
    have hcent : ∫ α, (g α - μ) * (g (gaussMap^[d] α) - μ) ∂gaussMeasure =
        ∫ α, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure := by
      have hi_sub : Integrable (fun α => g (gaussMap^[d] α) - μ) gaussMeasure := hi_gd.sub (integrable_const μ)
      rw [show (fun α => (g α - μ) * (g (gaussMap^[d] α) - μ)) =
          fun α => g α * (g (gaussMap^[d] α) - μ) - μ * (g (gaussMap^[d] α) - μ) by funext; ring,
        integral_sub hi_prod (hi_sub.const_mul μ),
        integral_const_mul, integral_sub hi_gd (integrable_const μ), hgd_int, integral_const]
      simp
    rw [hcent]
    let Wset := {w : List ℕ // w.length = Wlen ∧ ∀ a ∈ w, 1 ≤ a}
    have hdisj : Pairwise fun u v : Wset => Disjoint (cylSet u.1) (cylSet v.1) :=
      fun u v hne => cylSet_disjoint_of_ne u.2.2 v.2.2 (u.2.1.trans v.2.1.symm) fun h => hne (Subtype.ext h)
    have hae : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[gaussMeasure] ⋃ w : Wset, cylSet w.1 := by
      have hvol : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ⋃ w : Wset, cylSet w.1 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
        exact propext ⟨fun _ => Set.mem_iUnion.mpr
          ⟨⟨List.ofFn fun i : Fin Wlen => cfDigit α i.1, by simp,
            fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact cfDigit_pos hα.1 hα.2 hαi i.1⟩,
            cyl_mem_of_digits hα.1 hα.2 hαi Wlen⟩,
          fun h => by rcases Set.mem_iUnion.mp h with ⟨w, hw⟩; exact cylSet_subset_Ioo w.2.2 hw⟩
      exact (withDensity_absolutelyContinuous _ _).ae_eq hvol
    have hsumm_g : Summable (fun w : Wset => (gaussMeasure (cylSet w.1)).toReal) :=
      ENNReal.summable_toReal (by
        rw [← measure_iUnion hdisj fun w => measurableSet_cylSet w.2.2, ← measure_congr hae]
        have : gaussMeasure (Ioo (0 : ℝ) 1) = gaussMeasure univ := by
          refine measure_congr ?_; filter_upwards [ae_mem_Ioo_gaussMeasure] with α hα; exact propext ⟨fun _ => trivial, fun _ => hα⟩
        rw [this, measure_univ]; exact ENNReal.one_ne_top)
    have hrew : ∫ α, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure =
        ∑' w : Wset, ∫ α in cylSet w.1, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure := by
      have h1 : ∫ α, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure =
          ∫ α in Ioo (0 : ℝ) 1, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure := by
        rw [← setIntegral_univ]; refine setIntegral_congr_set ?_
        filter_upwards [ae_mem_Ioo_gaussMeasure] with α hα; exact propext ⟨fun _ => hα, fun _ => trivial⟩
      rw [h1, setIntegral_congr_set hae,
        integral_iUnion (fun w => measurableSet_cylSet w.2.2) hdisj hi_prod.integrableOn]
    have hper : ∀ w : Wset, |∫ α in cylSet w.1, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure| ≤
        gaussMixC * gaussMixRho ^ (d - Wlen) * B ^ 2 * (gaussMeasure (cylSet w.1)).toReal := fun w => by
      obtain ⟨cw, hcw⟩ := hg_const w.1 w.2.1 w.2.2
      have hα_ex : ∃ α ∈ cylSet w.1, True := ⟨cylMap w.1 (1 / 2), ⟨1 / 2, by norm_num, rfl⟩, trivial⟩
      obtain ⟨α₀, hα₀, _⟩ := hα_ex
      have hcw0 : 0 ≤ cw := by rw [← hcw α₀ hα₀]; exact (hg_bd α₀).1
      have hcwB : cw ≤ B := by rw [← hcw α₀ hα₀]; exact (hg_bd α₀).2
      have h1 : ∫ α in cylSet w.1, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure =
          cw * ((∫ α in cylSet w.1, g (gaussMap^[d] α) ∂gaussMeasure) - (gaussMeasure (cylSet w.1)).toReal * μ) := by
        calc _ = ∫ α in cylSet w.1, cw * (g (gaussMap^[d] α) - μ) ∂gaussMeasure :=
              setIntegral_congr_fun (measurableSet_cylSet w.2.2) fun α hα => by rw [hcw α hα]
          _ = cw * ∫ α in cylSet w.1, (g (gaussMap^[d] α) - μ) ∂gaussMeasure := integral_const_mul _ _
          _ = _ := by rw [integral_sub hi_gd.integrableOn (integrable_const μ), setIntegral_const, smul_eq_mul]; rfl
      have hψ := psi_mixing_cyl_gauss w.2.2 hg_meas hB
        (fun α _ => by rw [abs_of_nonneg (hg_bd α).1]; exact (hg_bd α).2) (d - Wlen)
      rw [show w.1.length + (d - Wlen) = d by rw [w.2.1]; omega] at hψ
      have habs : ∫ α, |g α| ∂gaussMeasure = μ := integral_congr_ae (Eventually.of_forall fun α => abs_of_nonneg (hg_bd α).1)
      rw [habs] at hψ
      rw [h1, abs_mul, abs_of_nonneg hcw0]
      calc cw * _ ≤ cw * (gaussMixC * gaussMixRho ^ (d - Wlen) * (gaussMeasure (cylSet w.1)).toReal * μ) :=
            mul_le_mul_of_nonneg_left hψ hcw0
        _ ≤ B * (gaussMixC * gaussMixRho ^ (d - Wlen) * (gaussMeasure (cylSet w.1)).toReal * B) :=
            mul_le_mul hcwB (mul_le_mul_of_nonneg_left hμB (mul_nonneg (mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le _)) ENNReal.toReal_nonneg))
              (by have := gaussMixC_pos; have := gaussMixRho_pos; positivity) hB
        _ = gaussMixC * gaussMixRho ^ (d - Wlen) * B ^ 2 * (gaussMeasure (cylSet w.1)).toReal := by ring
    have hts : ∑' w : Wset, (gaussMeasure (cylSet w.1)).toReal = 1 := by
      have h1 := MeasureTheory.measure_iUnion (μ := gaussMeasure) hdisj fun w => measurableSet_cylSet w.2.2
      rw [← measure_congr hae, show gaussMeasure (Ioo (0 : ℝ) 1) = gaussMeasure univ from
        measure_congr (by filter_upwards [ae_mem_Ioo_gaussMeasure] with α hα; exact propext ⟨fun _ => trivial, fun _ => hα⟩), measure_univ] at h1
      rw [← ENNReal.tsum_toReal_eq (fun w => (measure_lt_top _ _).ne), ← h1]; simp
    have hsumm_abs : Summable (fun w : Wset => |∫ α in cylSet w.1, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hper (hsumm_g.mul_left _)
    rw [hrew]
    have hs1 : |∑' w : Wset, ∫ α in cylSet w.1, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure| ≤
        ∑' w : Wset, |∫ α in cylSet w.1, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure| := by
      have hsn : Summable (fun w : Wset => ‖∫ α in cylSet w.1, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure‖) := by
        simpa only [Real.norm_eq_abs] using hsumm_abs
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsn
    have hs2 : ∑' w : Wset, |∫ α in cylSet w.1, g α * (g (gaussMap^[d] α) - μ) ∂gaussMeasure| ≤
        ∑' w : Wset, gaussMixC * gaussMixRho ^ (d - Wlen) * B ^ 2 * (gaussMeasure (cylSet w.1)).toReal :=
      hsumm_abs.tsum_le_tsum hper (hsumm_g.mul_left _)
    have hs3 : ∑' w : Wset, gaussMixC * gaussMixRho ^ (d - Wlen) * B ^ 2 * (gaussMeasure (cylSet w.1)).toReal =
        gaussMixC * gaussMixRho ^ (d - Wlen) * B ^ 2 := by
      rw [tsum_mul_left, hts, mul_one]
    exact (hs1.trans hs2).trans_eq hs3
  have hp : ∀ j₁ j₂ : ℕ, Integrable (fun α => (g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ)) gaussMeasure :=
    fun j₁ j₂ => Integrable.of_bound
      (((hg_meas.comp (measurable_gaussMap.iterate j₁)).sub measurable_const).mul
        ((hg_meas.comp (measurable_gaussMap.iterate j₂)).sub measurable_const)).aestronglyMeasurable
      (B ^ 2) (Eventually.of_forall fun α => by
        have ⟨hg10, hg1B⟩ := hg_bd (gaussMap^[j₁] α)
        have ⟨hg20, hg2B⟩ := hg_bd (gaussMap^[j₂] α)
        have hb1 : |g (gaussMap^[j₁] α) - μ| ≤ B := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        have hb2 : |g (gaussMap^[j₂] α) - μ| ≤ B := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs, abs_mul, sq]; exact mul_le_mul hb1 hb2 (abs_nonneg _) hB)
  have hexp : ∫ α, (Z α) ^ 2 ∂gaussMeasure =
      (1 / x ^ 2) * ∑ j₁ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N,
        (-1 : ℝ) ^ (j₁ + j₂) * ∫ α, (g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ) ∂gaussMeasure := by
    have heq : (fun α => (Z α) ^ 2) = fun α => (1 / x ^ 2) *
        ∑ j₁ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N,
          (-1 : ℝ) ^ (j₁ + j₂) * ((g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ)) :=
      funext fun α => by
        dsimp [Z]; rw [mul_pow, one_div_pow, sq (∑ j ∈ Finset.range N, _), Finset.sum_mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by rw [pow_add]; ring
    rw [heq, integral_const_mul, integral_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => (hp j₁ j₂).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [integral_finsetSum _ fun j₂ _ => (hp j₁ j₂).const_mul _]
    exact Finset.sum_congr rfl fun j₂ _ => integral_const_mul _ _
  have hrow : ∀ j₁ ∈ Finset.range N,
      ∑ j₂ ∈ Finset.range N, |∫ α, (g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ) ∂gaussMeasure| ≤
        B ^ 2 * (2 * (Wlen : ℝ) + 4 * gaussMixC / (1 - gaussMixRho)) := fun j₁ hj₁ => by
    have hbd_pair : ∀ j₂ : ℕ, |∫ α, (g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ) ∂gaussMeasure| ≤
        if j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1) then B ^ 2
        else gaussMixC * gaussMixRho ^ (max j₁ j₂ - min j₁ j₂ - Wlen) * B ^ 2 := fun j₂ => by
      by_cases hc : j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1)
      · rw [if_pos hc]
        calc _ ≤ ∫ α, |(g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ)| ∂gaussMeasure := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := gaussMeasure)
                (fun α => (g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ))
          _ ≤ ∫ _, B ^ 2 ∂gaussMeasure := integral_mono (hp j₁ j₂).norm (integrable_const _) fun α => by
              have ⟨hg10, hg1B⟩ := hg_bd (gaussMap^[j₁] α)
              have ⟨hg20, hg2B⟩ := hg_bd (gaussMap^[j₂] α)
              have hb1 : |g (gaussMap^[j₁] α) - μ| ≤ B := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
              have hb2 : |g (gaussMap^[j₂] α) - μ| ≤ B := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
              rw [abs_mul, sq]; exact mul_le_mul hb1 hb2 (abs_nonneg _) hB
          _ = B ^ 2 := by simp
      · rw [if_neg hc]
        rcases le_or_gt j₁ j₂ with hle | hgt
        · have hdiff : Wlen ≤ j₂ - j₁ := by omega
          have hcomp : ∫ α, (g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ) ∂gaussMeasure =
              ∫ α, (g α - μ) * (g (gaussMap^[j₂ - j₁] α) - μ) ∂gaussMeasure := by
            have hmap := integral_map (μ := gaussMeasure) (φ := gaussMap^[j₁])
              (f := fun α => (g α - μ) * (g (gaussMap^[j₂ - j₁] α) - μ))
              (measurable_gaussMap.iterate j₁).aemeasurable
              ((hg_meas.sub measurable_const).mul ((hg_meas.comp (measurable_gaussMap.iterate (j₂ - j₁))).sub measurable_const)).aestronglyMeasurable
            rw [(gaussMap_measurePreserving.iterate j₁).map_eq] at hmap
            refine (integral_congr_ae (Eventually.of_forall fun α => ?_)).trans hmap.symm
            rw [← Function.iterate_add_apply, show (j₂ - j₁) + j₁ = j₂ by omega]
          rw [hcomp, max_eq_right hle, min_eq_left hle]; exact hcov (j₂ - j₁) hdiff
        · have hdiff : Wlen ≤ j₁ - j₂ := by omega
          have hcomp : ∫ α, (g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ) ∂gaussMeasure =
              ∫ α, (g α - μ) * (g (gaussMap^[j₁ - j₂] α) - μ) ∂gaussMeasure := by
            have hmap := integral_map (μ := gaussMeasure) (φ := gaussMap^[j₂])
              (f := fun α => (g α - μ) * (g (gaussMap^[j₁ - j₂] α) - μ))
              (measurable_gaussMap.iterate j₂).aemeasurable
              ((hg_meas.sub measurable_const).mul ((hg_meas.comp (measurable_gaussMap.iterate (j₁ - j₂))).sub measurable_const)).aestronglyMeasurable
            rw [(gaussMap_measurePreserving.iterate j₂).map_eq] at hmap
            refine (integral_congr_ae (Eventually.of_forall fun α => ?_)).trans hmap.symm
            rw [← Function.iterate_add_apply, show (j₁ - j₂) + j₂ = j₁ by omega, mul_comm]
          rw [hcomp, max_eq_left hgt.le, min_eq_right hgt.le]; exact hcov (j₁ - j₂) hdiff
    have hsplit_s : ∑ j₂ ∈ Finset.range N, |∫ α, (g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ) ∂gaussMeasure| ≤
        (∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1)), B ^ 2) +
        (∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₁ + Wlen ≤ j₂), gaussMixC * gaussMixRho ^ (j₂ - j₁ - Wlen) * B ^ 2) +
        (∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₂ + Wlen ≤ j₁), gaussMixC * gaussMixRho ^ (j₁ - j₂ - Wlen) * B ^ 2) := by
      have hsub := Finset.sum_le_sum fun j₂ (_ : j₂ ∈ Finset.range N) => hbd_pair j₂
      refine hsub.trans ?_
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j₂ => j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1))]
      have h1 : ∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1)),
          (if j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1) then B ^ 2
            else gaussMixC * gaussMixRho ^ (max j₁ j₂ - min j₁ j₂ - Wlen) * B ^ 2) =
          ∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1)), B ^ 2 :=
        Finset.sum_congr rfl fun j₂ hj₂ => if_pos (Finset.mem_filter.mp hj₂).2
      have h2_eq : (Finset.range N).filter (fun j₂ => ¬ (j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1))) =
          (Finset.range N).filter (fun j₂ => j₁ + Wlen ≤ j₂) ∪
          (Finset.range N).filter (fun j₂ => j₂ + Wlen ≤ j₁) := by
        ext j₂; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · intro ⟨h1, h2⟩; by_cases ha : j₁ + Wlen ≤ j₂
          · exact Or.inl ⟨h1, ha⟩
          · exact Or.inr ⟨h1, by omega⟩
        · rintro (⟨h1, ha⟩ | ⟨h1, hb⟩) <;> exact ⟨h1, by omega⟩
      have hdisj2 : Disjoint ((Finset.range N).filter (fun j₂ => j₁ + Wlen ≤ j₂))
          ((Finset.range N).filter (fun j₂ => j₂ + Wlen ≤ j₁)) :=
        Finset.disjoint_left.mpr fun j₂ ha hb => by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
      have h2_val : ∑ j₂ ∈ (Finset.range N).filter (fun j₂ => ¬ (j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1))),
          (if j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1) then B ^ 2
            else gaussMixC * gaussMixRho ^ (max j₁ j₂ - min j₁ j₂ - Wlen) * B ^ 2) =
          (∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₁ + Wlen ≤ j₂), gaussMixC * gaussMixRho ^ (j₂ - j₁ - Wlen) * B ^ 2) +
          (∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₂ + Wlen ≤ j₁), gaussMixC * gaussMixRho ^ (j₁ - j₂ - Wlen) * B ^ 2) := by
        rw [Finset.sum_congr rfl fun j₂ hj₂ => if_neg (Finset.mem_filter.mp hj₂).2,
          h2_eq, Finset.sum_union hdisj2]
        congr 1
        · exact Finset.sum_congr rfl fun j₂ hj₂ => by
            have := (Finset.mem_filter.mp hj₂).2; rw [max_eq_right (by omega), min_eq_left (by omega)]
        · exact Finset.sum_congr rfl fun j₂ hj₂ => by
            have := (Finset.mem_filter.mp hj₂).2; rw [max_eq_left (by omega), min_eq_right (by omega)]
      rw [h1, h2_val, add_assoc]
    have hdiag_card : ((Finset.range N).filter (fun j₂ => j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1))).card ≤ 2 * Wlen - 1 := by
      have hsub : (Finset.range N).filter (fun j₂ => j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1)) ⊆
          Finset.Icc (j₁ - (Wlen - 1)) (j₁ + (Wlen - 1)) := fun j₂ hj₂ => by
        have := (Finset.mem_filter.mp hj₂).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc]; omega)
    have hgeom_sum : ∀ (S : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f (S : Set ℕ) →
        (∀ a ∈ S, f a < N) → ∑ a ∈ S, gaussMixRho ^ f a ≤ 1 / (1 - gaussMixRho) := fun S f hinj hlt => by
      rw [← Finset.sum_image (f := fun k => gaussMixRho ^ k) hinj]
      calc ∑ k ∈ S.image f, gaussMixRho ^ k
          ≤ ∑ k ∈ Finset.range N, gaussMixRho ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (hlt a ha))
              fun _ _ _ => pow_nonneg gaussMixRho_pos.le _
        _ = (1 - gaussMixRho ^ N) / (1 - gaussMixRho) := by
              rw [geom_sum_eq gaussMixRho_lt_one.ne N]
              field_simp [show gaussMixRho - 1 ≠ 0 by linarith [gaussMixRho_lt_one],
                show 1 - gaussMixRho ≠ 0 by linarith [gaussMixRho_lt_one]]; ring
        _ ≤ 1 / (1 - gaussMixRho) := div_le_div_of_nonneg_right
            (by linarith [pow_nonneg gaussMixRho_pos.le N]) (by linarith [gaussMixRho_lt_one])
    have ht_lo : ∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₁ + Wlen ≤ j₂),
        gaussMixC * gaussMixRho ^ (j₂ - j₁ - Wlen) * B ^ 2 ≤ gaussMixC * B ^ 2 / (1 - gaussMixRho) := by
      have : ∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₁ + Wlen ≤ j₂),
          gaussMixC * gaussMixRho ^ (j₂ - j₁ - Wlen) * B ^ 2 =
          gaussMixC * B ^ 2 * ∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₁ + Wlen ≤ j₂),
            gaussMixRho ^ (j₂ - j₁ - Wlen) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
      calc _ ≤ gaussMixC * B ^ 2 * (1 / (1 - gaussMixRho)) := mul_le_mul_of_nonneg_left
            (hgeom_sum _ (fun j₂ => j₂ - j₁ - Wlen)
              (fun a ha b hb heq => by
                dsimp only at heq
                have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega)
              (fun a ha => by have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; omega))
            (mul_nonneg gaussMixC_pos.le (sq_nonneg B))
        _ = gaussMixC * B ^ 2 / (1 - gaussMixRho) := by ring
    have ht_hi : ∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₂ + Wlen ≤ j₁),
        gaussMixC * gaussMixRho ^ (j₁ - j₂ - Wlen) * B ^ 2 ≤ gaussMixC * B ^ 2 / (1 - gaussMixRho) := by
      have : ∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₂ + Wlen ≤ j₁),
          gaussMixC * gaussMixRho ^ (j₁ - j₂ - Wlen) * B ^ 2 =
          gaussMixC * B ^ 2 * ∑ j₂ ∈ (Finset.range N).filter (fun j₂ => j₂ + Wlen ≤ j₁),
            gaussMixRho ^ (j₁ - j₂ - Wlen) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
      calc _ ≤ gaussMixC * B ^ 2 * (1 / (1 - gaussMixRho)) := mul_le_mul_of_nonneg_left
            (hgeom_sum _ (fun j₂ => j₁ - j₂ - Wlen)
              (fun a ha b hb heq => by
                dsimp only at heq
                have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega)
              (fun a ha => by
                have ha1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
                have ha2 := (Finset.mem_filter.mp ha).2
                have hj1' := Finset.mem_range.mp hj₁; omega))
            (mul_nonneg gaussMixC_pos.le (sq_nonneg B))
        _ = gaussMixC * B ^ 2 / (1 - gaussMixRho) := by ring
    have hdiag_le : ∑ _ ∈ (Finset.range N).filter (fun j₂ => j₁ ≤ j₂ + (Wlen - 1) ∧ j₂ ≤ j₁ + (Wlen - 1)), B ^ 2 ≤
        (2 * (Wlen : ℝ)) * B ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast hdiag_card.trans (by omega : 2 * Wlen - 1 ≤ 2 * Wlen)) (sq_nonneg B)
    have hrhs : B ^ 2 * (2 * (Wlen : ℝ) + 4 * gaussMixC / (1 - gaussMixRho)) =
        2 * (Wlen : ℝ) * B ^ 2 + 4 * (gaussMixC * B ^ 2 / (1 - gaussMixRho)) := by ring
    rw [hrhs]
    linarith [hsplit_s, hdiag_le, ht_lo, ht_hi, show 0 ≤ gaussMixC * B ^ 2 / (1 - gaussMixRho) by
      exact div_nonneg (mul_nonneg gaussMixC_pos.le (sq_nonneg B)) (by linarith [gaussMixRho_lt_one])]
  have hgauss : ∫ α, (Z α) ^ 2 ∂gaussMeasure ≤
      (1 / x ^ 2) * ((N : ℝ) * (B ^ 2 * (2 * (Wlen : ℝ) + 4 * gaussMixC / (1 - gaussMixRho)))) := by
    rw [hexp]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ j₁ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N, _
        ≤ ∑ j₁ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N,
            |∫ α, (g (gaussMap^[j₁] α) - μ) * (g (gaussMap^[j₂] α) - μ) ∂gaussMeasure| :=
          Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ =>
            (le_abs_self _).trans_eq (by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])
      _ ≤ ∑ _ ∈ Finset.range N, (B ^ 2 * (2 * (Wlen : ℝ) + 4 * gaussMixC / (1 - gaussMixRho))) :=
          Finset.sum_le_sum hrow
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ∫ α in Ioo (0 : ℝ) 1, (Z α) ^ 2
      ≤ 2 * Real.log 2 * ((1 / x ^ 2) * ((N : ℝ) * (B ^ 2 * (2 * (Wlen : ℝ) + 4 * gaussMixC / (1 - gaussMixRho))))) :=
        hvol_g.trans (mul_le_mul_of_nonneg_left hgauss (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity))
    _ = _ := by ring

private noncomputable def bwdR (a : ℕ → ℕ) (x y : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => y
  | r + 2 => (a (r + 1) : ℝ) * bwdR a x y (r + 1) + bwdR a x y r

private noncomputable def bwdV (a : ℕ → ℕ) (x y : ℝ) (r : ℕ) : ℝ := Int.fract (bwdR a x y r)

private lemma bwdV_add_int_left (a : ℕ → ℕ) (x y : ℝ) (k : ℤ) : ∀ r : ℕ,
    bwdV a (x + (k : ℝ)) y r = bwdV a x y r := by
  suffices h : ∀ r, ∃ m : ℤ, bwdR a (x + (k : ℝ)) y r = bwdR a x y r + (m : ℝ) by
    intro r; obtain ⟨m, hm⟩ := h r; simp [bwdV, hm, Int.fract_add_intCast]
  intro r; induction r using Nat.strong_induction_on with
  | h r ih =>
      match r with
      | 0 => exact ⟨k, by simp [bwdR]⟩
      | 1 => exact ⟨0, by simp [bwdR]⟩
      | s + 2 =>
          obtain ⟨m1, hm1⟩ := ih (s + 1) (by omega)
          obtain ⟨m0, hm0⟩ := ih s (by omega)
          exact ⟨(a (s + 1) : ℤ) * m1 + m0, by simp [bwdR, hm1, hm0]; ring⟩

private lemma bwdV_add_int_right (a : ℕ → ℕ) (x y : ℝ) (k : ℤ) : ∀ r : ℕ,
    bwdV a x (y + (k : ℝ)) r = bwdV a x y r := by
  suffices h : ∀ r, ∃ m : ℤ, bwdR a x (y + (k : ℝ)) r = bwdR a x y r + (m : ℝ) by
    intro r; obtain ⟨m, hm⟩ := h r; simp [bwdV, hm, Int.fract_add_intCast]
  intro r; induction r using Nat.strong_induction_on with
  | h r ih =>
      match r with
      | 0 => exact ⟨0, by simp [bwdR]⟩
      | 1 => exact ⟨k, by simp [bwdR]⟩
      | s + 2 =>
          obtain ⟨m1, hm1⟩ := ih (s + 1) (by omega)
          obtain ⟨m0, hm0⟩ := ih s (by omega)
          exact ⟨(a (s + 1) : ℤ) * m1 + m0, by simp [bwdR, hm1, hm0]; ring⟩

private lemma bwdR_meas (a : ℕ → ℕ) : ∀ r : ℕ, Measurable (fun p : ℝ × ℝ => bwdR a p.1 p.2 r)
  | 0 => measurable_fst
  | 1 => measurable_snd
  | r + 2 => (measurable_const.mul (bwdR_meas a (r + 1))).add (bwdR_meas a r)

private lemma bwdV_meas (a : ℕ → ℕ) (r : ℕ) : Measurable (fun p : ℝ × ℝ => bwdV a p.1 p.2 r) :=
  measurable_fract.comp (bwdR_meas a r)

private lemma bwdR_sub_le (a : ℕ → ℕ) (M₀ : ℕ) (ha : ∀ r, a r ≤ M₀) (x y x' y' : ℝ) {η : ℝ}
    (hx : |x' - x| ≤ η) (hy : |y' - y| ≤ η) (hη : 0 ≤ η) :
    ∀ r : ℕ, |bwdR a x' y' r - bwdR a x y r| ≤ ((M₀ : ℝ) + 1) ^ r * η := by
  intro r; induction r using Nat.strong_induction_on with
  | h r ih =>
      match r with
      | 0 => simpa [bwdR] using hx
      | 1 =>
          simp only [bwdR, pow_one]
          exact hy.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) M₀])
      | s + 2 =>
          have h1 := ih (s + 1) (by omega)
          have h0 := ih s (by omega)
          have ha_r : (a (s + 1) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast ha (s + 1)
          have hpow : ((M₀ : ℝ) + 1) ^ s ≤ ((M₀ : ℝ) + 1) ^ (s + 1) :=
            pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) M₀]) (by omega)
          simp only [bwdR]
          calc |(a (s + 1) : ℝ) * bwdR a x' y' (s + 1) + bwdR a x' y' s -
                  ((a (s + 1) : ℝ) * bwdR a x y (s + 1) + bwdR a x y s)|
              = |(a (s + 1) : ℝ) * (bwdR a x' y' (s + 1) - bwdR a x y (s + 1)) +
                  (bwdR a x' y' s - bwdR a x y s)| := by ring_nf
            _ ≤ (a (s + 1) : ℝ) * |bwdR a x' y' (s + 1) - bwdR a x y (s + 1)| +
                  |bwdR a x' y' s - bwdR a x y s| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)])
            _ ≤ (M₀ : ℝ) * (((M₀ : ℝ) + 1) ^ (s + 1) * η) + ((M₀ : ℝ) + 1) ^ s * η :=
                add_le_add (mul_le_mul ha_r h1 (abs_nonneg _) (Nat.cast_nonneg _)) h0
            _ ≤ ((M₀ : ℝ) + 1) * (((M₀ : ℝ) + 1) ^ (s + 1) * η) := by nlinarith
            _ = ((M₀ : ℝ) + 1) ^ (s + 2) * η := by ring

private lemma convTheta_bwd_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    (n j : ℕ) : ∀ r ≤ j,
    bwdV (fun k => cfDigit α (j - k))
      (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r =
      Int.fract ((n : ℝ) * convTheta α (j - r)) := by
  intro r hr; induction r using Nat.strong_induction_on with
  | h r ih =>
      match r with
      | 0 => simp [bwdV, bwdR, Int.fract_fract]
      | 1 => simp [bwdV, bwdR, Int.fract_fract]
      | s + 2 =>
          have h1 := ih (s + 1) (by omega) (by omega)
          have h0 := ih s (by omega) (by omega)
          have ht_eq : convTheta α (j - (s + 2)) =
              (cfDigit α (j - (s + 1)) : ℝ) * convTheta α (j - (s + 1)) + convTheta α (j - s) := by
            have hrec := cfAlpha_rec hα0 hα1 hirr (j - (s + 1))
            have ⟨ha0, _, _⟩ := cfAlpha_irrational hα0 hα1 hirr (j - (s + 1))
            have hmul : convTheta α (j - (s + 1)) = cfAlpha α (j - (s + 1)) * convTheta α (j - (s + 2)) := by
              rw [show j - (s + 1) = (j - (s + 2)) + 1 by omega]; rfl
            have hnxt : convTheta α (j - s) = cfAlpha α (j - (s + 1) + 1) * convTheta α (j - (s + 1)) := by
              rw [show j - s = (j - (s + 1)) + 1 by omega]; rfl
            rw [hnxt]
            have := congrArg (· * convTheta α (j - (s + 1))) hrec
            have hlhs : 1 / cfAlpha α (j - (s + 1)) * convTheta α (j - (s + 1)) = convTheta α (j - (s + 2)) := by
              rw [hmul]; field_simp [ha0.ne']
            linarith
          have hb_step : ∀ u v : ℝ, ∀ d : ℕ,
              Int.fract ((d : ℝ) * u + v) = Int.fract ((d : ℝ) * Int.fract u + Int.fract v) := fun u v d => by
            have hu := Int.fract_add_floor u; have hv := Int.fract_add_floor v
            have heq : (d : ℝ) * u + v = ((d : ℝ) * Int.fract u + Int.fract v) + (((d : ℤ) * ⌊u⌋ + ⌊v⌋ : ℤ) : ℝ) := by
              calc (d : ℝ) * u + v = (d : ℝ) * (Int.fract u + (⌊u⌋ : ℝ)) + (Int.fract v + (⌊v⌋ : ℝ)) := by rw [hu, hv]
                _ = ((d : ℝ) * Int.fract u + Int.fract v) + (((d : ℤ) * ⌊u⌋ + ⌊v⌋ : ℤ) : ℝ) := by push_cast; ring
            rw [heq, Int.fract_add_intCast]
          have hstep : ∀ k : ℕ, bwdV (fun t => cfDigit α (j - t))
              (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) (k + 2) =
              Int.fract ((cfDigit α (j - (k + 1)) : ℝ) *
                bwdV (fun t => cfDigit α (j - t)) (Int.fract ((n : ℝ) * convTheta α j))
                  (Int.fract ((n : ℝ) * convTheta α (j - 1))) (k + 1) +
                bwdV (fun t => cfDigit α (j - t)) (Int.fract ((n : ℝ) * convTheta α j))
                  (Int.fract ((n : ℝ) * convTheta α (j - 1))) k) := fun k => by
            dsimp [bwdV, bwdR]
            exact hb_step _ _ _
          rw [hstep s, h1, h0, ← hb_step, ht_eq]; congr 1; ring

private lemma cylMap_diam_le {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Ioo (0 : ℝ) 1) :
    |cylMap w y₁ - cylMap w y₂| ≤ 1 / ((cylTuple w).2.1 : ℝ) ^ 2 := by
  have hb := cylTuple_bounds w hw
  have hdet := cylTuple_det w
  rcases hct : cylTuple w with ⟨p, q, p', q'⟩
  rw [hct] at hb hdet; dsimp only at hb
  have hq : (0 : ℝ) < q := by exact_mod_cast hb.1
  have h1 : (0 : ℝ) < (q : ℝ) + (q' : ℝ) * y₁ := by nlinarith [Nat.cast_nonneg (α := ℝ) q', hy₁.1]
  have h2 : (0 : ℝ) < (q : ℝ) + (q' : ℝ) * y₂ := by nlinarith [Nat.cast_nonneg (α := ℝ) q', hy₂.1]
  simp only [cylMap, hct]
  have hdet_r : |(p' : ℝ) * (q : ℝ) - (p : ℝ) * (q' : ℝ)| = 1 := by
    have hr : (p : ℝ) * (q' : ℝ) - (p' : ℝ) * (q : ℝ) = (-1 : ℝ) ^ (w.length + 1) := by exact_mod_cast hdet
    rw [show (p' : ℝ) * (q : ℝ) - (p : ℝ) * (q' : ℝ) = -((p : ℝ) * (q' : ℝ) - (p' : ℝ) * (q : ℝ)) by ring,
      abs_neg, hr, abs_pow, abs_neg, abs_one, one_pow]
  rw [div_sub_div _ _ h1.ne' h2.ne', abs_div,
    abs_of_pos (mul_pos h1 h2),
    show ((p : ℝ) + (p' : ℝ) * y₁) * ((q : ℝ) + (q' : ℝ) * y₂) -
      ((q : ℝ) + (q' : ℝ) * y₁) * ((p : ℝ) + (p' : ℝ) * y₂) =
      ((p' : ℝ) * (q : ℝ) - (p : ℝ) * (q' : ℝ)) * (y₁ - y₂) by ring,
    abs_mul, hdet_r, one_mul]
  calc |y₁ - y₂| / (((q : ℝ) + (q' : ℝ) * y₁) * ((q : ℝ) + (q' : ℝ) * y₂))
      ≤ 1 / (((q : ℝ) + (q' : ℝ) * y₁) * ((q : ℝ) + (q' : ℝ) * y₂)) :=
        div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩) (mul_pos h1 h2).le
    _ ≤ 1 / (q : ℝ) ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hq)
        (by
          have hq1 : 0 ≤ (q' : ℝ) * y₁ := mul_nonneg (Nat.cast_nonneg _) hy₁.1.le
          have hq2 : 0 ≤ (q' : ℝ) * y₂ := mul_nonneg (Nat.cast_nonneg _) hy₂.1.le
          nlinarith)

private lemma cylTuple_q_ge_pow_half {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) :
    (2 : ℝ) ^ ((w.length - 1) / 2) ≤ ((cylTuple w).2.1 : ℝ) := by
  have h := cylTuple_q_exp_ge w hw
  exact_mod_cast h

private noncomputable def fwdStep (αw v : ℝ) (st : Bool × ℝ) : Bool × ℝ :=
  if 4 * αw ≤ v ∧ v ∈ Icc (4 / 10 : ℝ) (9 / 10) then (true, v)
  else if st.1 then (true, v - (⌊v - st.2 * αw⌋ : ℝ))
  else (false, 0)

private noncomputable def fwdState (αw_fn : ℕ → ℝ) (v_fn : ℕ → ℝ) : ℕ → Bool × ℝ
  | 0 => (false, 0)
  | s + 1 => fwdStep (αw_fn s) (v_fn s) (fwdState αw_fn v_fn s)

private lemma fwdState_bounds (αw_fn v_fn : ℕ → ℝ)
    (hα_bd : ∀ s, 0 < αw_fn s ∧ αw_fn s < 1)
    (hα_prod : ∀ s, αw_fn s * αw_fn (s + 1) < 1 / 2)
    (hv_bd : ∀ s, 0 ≤ v_fn s ∧ v_fn s < 1) :
    ∀ s, (fwdState αw_fn v_fn s).1 = false → (fwdState αw_fn v_fn s).2 = 0 ∧ True := by
  intro s; induction s with
  | zero => simp [fwdState]
  | succ s _ =>
      intro hf; simp only [fwdState, fwdStep] at hf ⊢
      split_ifs at hf ⊢ <;> simp_all

private lemma fwdState_e_lt_four (αw_fn v_fn : ℕ → ℝ)
    (hα_bd : ∀ s, 0 < αw_fn s ∧ αw_fn s < 1)
    (hα_prod : ∀ s, αw_fn s * αw_fn (s + 1) < 1 / 2)
    (hv_bd : ∀ s, 0 ≤ v_fn s ∧ v_fn s < 1) :
    ∀ s, 0 ≤ (fwdState αw_fn v_fn s).2 ∧ (fwdState αw_fn v_fn s).2 < 4 ∧
      (∀ t, s = t + 1 → (fwdState αw_fn v_fn s).2 < 1 + 4 * αw_fn t) := by
  intro s; induction s with
  | zero => simp [fwdState]
  | succ s ih =>
      have ⟨h0, h4, hprev⟩ := ih
      have ⟨hv0, hv1⟩ := hv_bd s
      have ⟨ha0, ha1⟩ := hα_bd s
      simp only [fwdState, fwdStep]
      split_ifs with hres hact
      · exact ⟨hv0, by linarith, fun t ht => by have := hα_bd t; linarith⟩
      · have he_ub : (fwdState αw_fn v_fn s).2 * αw_fn s < 3 := by
          cases s with
          | zero => simp [fwdState] at hact
          | succ s0 =>
              have hp := hprev s0 rfl
              have hpr := hα_prod s0
              nlinarith
        have hfl_le : (⌊v_fn s - (fwdState αw_fn v_fn s).2 * αw_fn s⌋ : ℝ) ≤ 0 := by
          have : v_fn s - (fwdState αw_fn v_fn s).2 * αw_fn s < 1 := by nlinarith
          have : ⌊v_fn s - (fwdState αw_fn v_fn s).2 * αw_fn s⌋ < 1 := Int.floor_lt.mpr (by simpa using this)
          exact_mod_cast (by omega : ⌊v_fn s - (fwdState αw_fn v_fn s).2 * αw_fn s⌋ ≤ 0)
        have hfl_gt : v_fn s - (fwdState αw_fn v_fn s).2 * αw_fn s - 1 <
            (⌊v_fn s - (fwdState αw_fn v_fn s).2 * αw_fn s⌋ : ℝ) := Int.sub_one_lt_floor _
        have hfl_ge : (-3 : ℝ) ≤ (⌊v_fn s - (fwdState αw_fn v_fn s).2 * αw_fn s⌋ : ℝ) := by
          have : (-3 : ℝ) < v_fn s - (fwdState αw_fn v_fn s).2 * αw_fn s := by linarith
          exact_mod_cast (Int.le_floor.mpr (by simpa using this.le) : (-3 : ℤ) ≤ _)
        refine ⟨by linarith, by linarith, fun t ht => ?_⟩
        cases ht; dsimp only; nlinarith
      · exact ⟨le_rfl, by norm_num, fun t _ => by have := hα_bd t; linarith⟩

private noncomputable def fwdModelPhi (L : ℕ) (αw_fn : ℕ → ℝ) (a_fn : ℕ → ℕ) (α_next : ℝ) (x y : ℝ) : ℝ :=
  let v_fn : ℕ → ℝ := fun s => bwdV a_fn x y (L - s)
  let st := fwdState αw_fn v_fn L
  if st.1 then
    let u := Int.fract (v_fn L - st.2 * αw_fn L)
    (1 / 2 : ℝ) * ((a_fn 0 : ℝ) + α_next) * u * (1 - u) - u / 2
  else 0

private lemma fwdState_meas (L : ℕ) (αw_fn : ℕ → ℝ) (a_fn : ℕ → ℕ) :
    ∀ s : ℕ, Measurable (fun p : ℝ × ℝ => (fwdState αw_fn (fun k => bwdV a_fn p.1 p.2 (L - k)) s).1) ∧
      Measurable (fun p : ℝ × ℝ => (fwdState αw_fn (fun k => bwdV a_fn p.1 p.2 (L - k)) s).2)
  | 0 => ⟨measurable_const, measurable_const⟩
  | s + 1 => by
      have ⟨hm1, hm2⟩ := fwdState_meas L αw_fn a_fn s
      have hmv := bwdV_meas a_fn (L - s)
      have hms : MeasurableSet {p : ℝ × ℝ |
          4 * αw_fn s ≤ bwdV a_fn p.1 p.2 (L - s) ∧ bwdV a_fn p.1 p.2 (L - s) ∈ Icc (4 / 10 : ℝ) (9 / 10)} :=
        (measurableSet_le measurable_const hmv).inter (hmv measurableSet_Icc)
      have hm_act : MeasurableSet {p : ℝ × ℝ |
          (fwdState αw_fn (fun k => bwdV a_fn p.1 p.2 (L - k)) s).1 = true} :=
        hm1 (measurableSet_singleton true)
      have hm_step : Measurable (fun p : ℝ × ℝ =>
          bwdV a_fn p.1 p.2 (L - s) -
            (⌊bwdV a_fn p.1 p.2 (L - s) - (fwdState αw_fn (fun k => bwdV a_fn p.1 p.2 (L - k)) s).2 * αw_fn s⌋ : ℝ)) :=
        hmv.sub ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
          (Int.measurable_floor.comp (hmv.sub (hm2.mul measurable_const))))
      refine ⟨?_, ?_⟩
      · simp only [fwdState, fwdStep, apply_ite Prod.fst]
        exact Measurable.ite hms measurable_const (Measurable.ite hm_act measurable_const measurable_const)
      · simp only [fwdState, fwdStep, apply_ite Prod.snd]
        exact Measurable.ite hms hmv (Measurable.ite hm_act hm_step measurable_const)

private lemma fwdModelPhi_meas (L : ℕ) (αw_fn : ℕ → ℝ) (a_fn : ℕ → ℕ) (α_next : ℝ) :
    Measurable (Function.uncurry (fwdModelPhi L αw_fn a_fn α_next)) := by
  have ⟨hm1, hm2⟩ := fwdState_meas L αw_fn a_fn L
  have hmv := bwdV_meas a_fn (L - L)
  have hm_u : Measurable (fun p : ℝ × ℝ =>
      Int.fract (bwdV a_fn p.1 p.2 (L - L) - (fwdState αw_fn (fun k => bwdV a_fn p.1 p.2 (L - k)) L).2 * αw_fn L)) :=
    measurable_fract.comp (hmv.sub (hm2.mul measurable_const))
  exact Measurable.ite (hm1 (measurableSet_singleton true))
    (((measurable_const.mul hm_u).mul (measurable_const.sub hm_u)).sub (hm_u.div_const 2))
    measurable_const

private lemma fwdModelPhi_abs_le (L M : ℕ) (αw_fn : ℕ → ℝ) (a_fn : ℕ → ℕ) (α_next : ℝ)
    (ha0 : a_fn 0 ≤ M) (hαn0 : 0 ≤ α_next) (hαn1 : α_next ≤ 1) (x y : ℝ) :
    |fwdModelPhi L αw_fn a_fn α_next x y| ≤ (M : ℝ) + 1 := by
  dsimp [fwdModelPhi]; split_ifs
  · set u := Int.fract (bwdV a_fn x y (L - L) - (fwdState αw_fn (fun k => bwdV a_fn x y (L - k)) L).2 * αw_fn L)
    have hu0 : 0 ≤ u := Int.fract_nonneg _
    have hu1 : u < 1 := Int.fract_lt_one _
    have hq0 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
    have hq1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
    have ha0r : (a_fn 0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast ha0
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · simp; positivity

private def isBadXY (L : ℕ) (δ_b : ℝ) (αw_fn : ℕ → ℝ) (a_fn : ℕ → ℕ) (x y : ℝ) : Prop :=
  let v := bwdV a_fn x y
  (∃ r ∈ Finset.range (L + 1),
    distInt (v r) ≤ δ_b ∨ distInt (v r - 4 / 10) ≤ δ_b ∨
    distInt (v r - 9 / 10) ≤ δ_b ∨ distInt (v r - 4 * αw_fn (L - r)) ≤ δ_b) ∨
  (∃ r ∈ Finset.range L, ∃ m ∈ Finset.range 4,
    distInt (v r - (v (r + 1) + (m : ℝ)) * αw_fn (L - r)) ≤ δ_b)

private lemma fwdModelPhi_per1 (L : ℕ) (αw_fn : ℕ → ℝ) (a_fn : ℕ → ℕ) (α_next : ℝ) (x y : ℝ) :
    fwdModelPhi L αw_fn a_fn α_next (x + 1) y = fwdModelPhi L αw_fn a_fn α_next x y := by
  simp only [fwdModelPhi]
  have hv : (fun s => bwdV a_fn (x + 1) y (L - s)) = fun s => bwdV a_fn x y (L - s) :=
    funext fun s => by simpa using bwdV_add_int_left a_fn x y 1 (L - s)
  have hvL : bwdV a_fn (x + 1) y (L - L) = bwdV a_fn x y (L - L) := by
    simpa using bwdV_add_int_left a_fn x y 1 (L - L)
  rw [hv, hvL]

private lemma fwdModelPhi_per2 (L : ℕ) (αw_fn : ℕ → ℝ) (a_fn : ℕ → ℕ) (α_next : ℝ) (x y : ℝ) :
    fwdModelPhi L αw_fn a_fn α_next x (y + 1) = fwdModelPhi L αw_fn a_fn α_next x y := by
  simp only [fwdModelPhi]
  have hv : (fun s => bwdV a_fn x (y + 1) (L - s)) = fun s => bwdV a_fn x y (L - s) :=
    funext fun s => by simpa using bwdV_add_int_right a_fn x y 1 (L - s)
  have hvL : bwdV a_fn x (y + 1) (L - L) = bwdV a_fn x y (L - L) := by
    simpa using bwdV_add_int_right a_fn x y 1 (L - L)
  rw [hv, hvL]

private lemma fwdState_e_sub_v (αw_fn v_fn : ℕ → ℝ)
    (hα_bd : ∀ s, 0 < αw_fn s ∧ αw_fn s < 1)
    (hα_prod : ∀ s, αw_fn s * αw_fn (s + 1) < 1 / 2)
    (hv_bd : ∀ s, 0 ≤ v_fn s ∧ v_fn s < 1) :
    ∀ s : ℕ, (fwdState αw_fn v_fn (s + 1)).1 = true →
      ∃ m ∈ Finset.range 4, (fwdState αw_fn v_fn (s + 1)).2 = v_fn s + (m : ℝ) := by
  intro s hact
  have ⟨h0, h4, _⟩ := fwdState_e_lt_four αw_fn v_fn hα_bd hα_prod hv_bd (s + 1)
  have ⟨hv0, hv1⟩ := hv_bd s
  simp only [fwdState, fwdStep] at hact h0 h4 ⊢
  split_ifs with hres hprev
  · exact ⟨0, by simp, by simp⟩
  · set k : ℤ := -⌊v_fn s - (fwdState αw_fn v_fn s).2 * αw_fn s⌋
    have hk_eq : v_fn s - (⌊v_fn s - (fwdState αw_fn v_fn s).2 * αw_fn s⌋ : ℝ) = v_fn s + (k : ℝ) := by
      dsimp [k]; push_cast; ring
    have hlo : (0 : ℝ) ≤ v_fn s + (k : ℝ) := by
      rw [← hk_eq]; simp only [hres, hprev, ↓reduceIte] at h0; exact h0
    have hhi : v_fn s + (k : ℝ) < 4 := by
      rw [← hk_eq]; simp only [hres, hprev, ↓reduceIte] at h4; exact h4
    have hk0 : 0 ≤ k := by
      have : (-1 : ℝ) < (k : ℝ) := by linarith
      have : (-1 : ℤ) < k := by exact_mod_cast this
      omega
    have hk4 : k < 4 := by
      have : (k : ℝ) < 4 := by linarith
      exact_mod_cast this
    exact ⟨k.toNat, Finset.mem_range.mpr (by omega), by
      rw [hk_eq, show (k.toNat : ℝ) = (k : ℝ) by exact_mod_cast Int.toNat_of_nonneg hk0]⟩
  · simp only [Set.mem_Icc] at hres; exact absurd hact (by simp [hres, hprev])

private lemma floor_eq_of_abs_sub_lt_distInt {a b δ : ℝ} (hδ : 0 < δ) (hd : δ < distInt a) (hab : |b - a| ≤ δ) :
    ⌊b⌋ = ⌊a⌋ := by
  have h1 : δ < Int.fract a := lt_of_lt_of_le hd (min_le_left _ _)
  have h2 : δ < 1 - Int.fract a := lt_of_lt_of_le hd (min_le_right _ _)
  have hfl : (⌊a⌋ : ℝ) ≤ b ∧ b < (⌊a⌋ : ℝ) + 1 := by
    have ⟨hl, hh⟩ := abs_le.mp hab
    have haf := Int.fract_add_floor a
    exact ⟨by linarith, by linarith⟩
  exact Int.floor_eq_iff.mpr hfl

private lemma fract_sub_of_abs_sub_lt_distInt {a b δ : ℝ} (hδ : 0 < δ) (hd : δ < distInt a) (hab : |b - a| ≤ δ) :
    |Int.fract b - Int.fract a| ≤ δ := by
  have hf := floor_eq_of_abs_sub_lt_distInt hδ hd hab
  have hsub : Int.fract b - Int.fract a = b - a := by
    linarith [Int.fract_add_floor a, Int.fract_add_floor b, congrArg (fun k : ℤ => (k : ℝ)) hf]
  rwa [hsub]

private lemma fwdModelPhi_approx_recTerm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    {n j L M : ℕ} (hjL : L ≤ j) (hL : 1 ≤ L) (haM : cfDigit α j ≤ M)
    {δ_b : ℝ} (hδb : 0 < δ_b) (hδb4 : δ_b < 1 / 4)
    (αw_fn : ℕ → ℝ) (α_next : ℝ) (a_fn : ℕ → ℕ)
    (ha_eq : ∀ r ≤ L, a_fn r = cfDigit α (j - r))
    (hα_bd : ∀ s ≤ L, 0 < αw_fn s ∧ αw_fn s < 1)
    (hα_prod : ∀ s, αw_fn s * αw_fn (s + 1) < 1 / 2)
    (hα_close : ∀ s ≤ L, |αw_fn s - cfAlpha α (j - (L - s))| ≤ δ_b / 16)
    (hαn_bd : 0 < α_next ∧ α_next < 1)
    (hαn_close : |α_next - cfAlpha α (j + 1)| ≤ δ_b)
    (hgood : ¬ isBadXY L δ_b αw_fn a_fn (Int.fract ((n : ℝ) * convTheta α j))
      (Int.fract ((n : ℝ) * convTheta α (j - 1)))) :
    let x := Int.fract ((n : ℝ) * convTheta α j)
    let y := Int.fract ((n : ℝ) * convTheta α (j - 1))
    let v_fn : ℕ → ℝ := fun s => bwdV a_fn x y (L - s)
    ((fwdState αw_fn v_fn L).1 = false →
      ∀ i ∈ Finset.Ico (j - L) j,
        ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
           Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))) ∧
    ((fwdState αw_fn v_fn L).1 = true →
      |fwdModelPhi L αw_fn a_fn α_next x y - recTerm α n j| ≤ ((M : ℝ) + 2) * δ_b) := by
  intro x y v_fn
  have hv_eq : ∀ r ≤ L, bwdV a_fn x y r = Int.fract ((n : ℝ) * convTheta α (j - r)) := fun r hr => by
    have h1 := convTheta_bwd_eq hα0 hα1 hirr n j r (hr.trans hjL)
    have hcong : ∀ k ≤ L, bwdR a_fn x y k = bwdR (fun t => cfDigit α (j - t)) x y k := by
      intro k hk; induction k using Nat.strong_induction_on with
      | h k ih =>
          match k with
          | 0 => rfl
          | 1 => rfl
          | s + 2 =>
              simp only [bwdR, ha_eq (s + 1) (by omega), ih (s + 1) (by omega) (by omega), ih s (by omega) (by omega)]
    rw [bwdV, hcong r hr]; exact h1
  have hnb1 : ∀ r ≤ L, δ_b < distInt (bwdV a_fn x y r) ∧ δ_b < distInt (bwdV a_fn x y r - 4 / 10) ∧
      δ_b < distInt (bwdV a_fn x y r - 9 / 10) ∧ δ_b < distInt (bwdV a_fn x y r - 4 * αw_fn (L - r)) := fun r hr => by
    by_contra h; push Not at h; apply hgood; left
    refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    by_cases h1 : distInt (bwdV a_fn x y r) ≤ δ_b; · exact Or.inl h1
    by_cases h2 : distInt (bwdV a_fn x y r - 4 / 10) ≤ δ_b; · exact Or.inr (Or.inl h2)
    by_cases h3 : distInt (bwdV a_fn x y r - 9 / 10) ≤ δ_b; · exact Or.inr (Or.inr (Or.inl h3))
    exact Or.inr (Or.inr (Or.inr (h (lt_of_not_ge h1) (lt_of_not_ge h2) (lt_of_not_ge h3))))
  have hnb2 : ∀ r < L, ∀ m : ℕ, m < 4 → δ_b < distInt (bwdV a_fn x y r - (bwdV a_fn x y (r + 1) + (m : ℝ)) * αw_fn (L - r)) :=
    fun r hr m hm => by
      by_contra h; push Not at h; apply hgood; right
      exact ⟨r, Finset.mem_range.mpr hr, m, Finset.mem_range.mpr hm, h⟩
  have hres_iff : ∀ s < L,
      (4 * αw_fn s ≤ v_fn s ∧ v_fn s ∈ Icc (4 / 10 : ℝ) (9 / 10)) ↔
      (4 * cfAlpha α (j - (L - s)) ≤ Int.fract ((n : ℝ) * convTheta α (j - (L - s))) ∧
       Int.fract ((n : ℝ) * convTheta α (j - (L - s))) ∈ Icc (4 / 10 : ℝ) (9 / 10)) := fun s hs => by
    have hvs : v_fn s = Int.fract ((n : ℝ) * convTheta α (j - (L - s))) := hv_eq (L - s) (by omega)
    have hcl := hα_close s (by omega)
    have hd4 := (hnb1 (L - s) (by omega)).2.2.2
    rw [show L - (L - s) = s by omega] at hd4
    have hdiff_ne : δ_b < |v_fn s - 4 * αw_fn s| := by
      have hvs0 : 0 ≤ v_fn s := Int.fract_nonneg _
      have hvs1 : v_fn s < 1 := Int.fract_lt_one _
      have hdist_le : distInt (v_fn s - 4 * αw_fn s) ≤ |v_fn s - 4 * αw_fn s| := distInt_le_abs _
      exact lt_of_lt_of_le hd4 hdist_le
    have hcl4 : |4 * αw_fn s - 4 * cfAlpha α (j - (L - s))| ≤ δ_b / 4 := by
      have := abs_le.mp hcl; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hvs]
    have hcmp : 4 * αw_fn s ≤ Int.fract ((n : ℝ) * convTheta α (j - (L - s))) ↔
        4 * cfAlpha α (j - (L - s)) ≤ Int.fract ((n : ℝ) * convTheta α (j - (L - s))) := by
      have := abs_le.mp hcl4
      rw [hvs] at hdiff_ne
      rcases le_or_gt (4 * αw_fn s) (Int.fract ((n : ℝ) * convTheta α (j - (L - s)))) with h | h
      · rw [abs_of_nonneg (by linarith)] at hdiff_ne
        exact ⟨fun _ => by linarith, fun _ => h⟩
      · rw [abs_of_neg (by linarith)] at hdiff_ne
        exact ⟨fun hc => absurd hc (not_le_of_gt h), fun hc => by linarith⟩
    exact and_congr hcmp Iff.rfl
  have hsync : ∀ s ≤ L,
      ((fwdState αw_fn v_fn s).1 = false → ∀ t < s,
        ¬ (4 * cfAlpha α (j - (L - t)) ≤ Int.fract ((n : ℝ) * convTheta α (j - (L - t))) ∧
           Int.fract ((n : ℝ) * convTheta α (j - (L - t))) ∈ Icc (4 / 10 : ℝ) (9 / 10))) ∧
      ((fwdState αw_fn v_fn s).1 = true →
        (fwdState αw_fn v_fn s).2 = recErr α n (j - (L - s))) := by
    intro s hs; induction s with
    | zero => exact ⟨fun _ t ht => by omega, fun h => by simp [fwdState] at h⟩
    | succ s ih =>
        have ⟨ihf, iht⟩ := ih (by omega)
        have hidx_eq : j - (L - (s + 1)) = (j - (L - s)) + 1 := by omega
        have hvs : v_fn s = Int.fract ((n : ℝ) * convTheta α (j - (L - s))) := hv_eq (L - s) (by omega)
        simp only [fwdState, fwdStep]
        split_ifs with hres hprev
        · refine ⟨fun h => by simp at h, fun _ => ?_⟩
          rw [hidx_eq, hvs, recErr_eq_step hα0 hα1 hirr n (j - (L - s))]
          have htrue := (hres_iff s (by omega)).mp hres
          have ⟨he0, he4⟩ := recErr_bounds hα0 hα1 hirr n (j - (L - s))
          have ⟨ha0, _, _⟩ := cfAlpha_irrational hα0 hα1 hirr (j - (L - s))
          have hfl : ⌊Int.fract ((n : ℝ) * convTheta α (j - (L - s))) -
              recErr α n (j - (L - s)) * cfAlpha α (j - (L - s))⌋ = 0 :=
            Int.floor_eq_iff.mpr ⟨by simp; nlinarith, by simp; linarith [Int.fract_lt_one ((n : ℝ) * convTheta α (j - (L - s))), mul_nonneg he0 ha0.le]⟩
          simp [hfl]
        · refine ⟨fun h => by simp at h, fun _ => ?_⟩
          have he_eq := iht hprev
          rw [hidx_eq, hvs, recErr_eq_step hα0 hα1 hirr n (j - (L - s)), he_eq]
          cases s with
          | zero => simp [fwdState] at hprev
          | succ s0 =>
              have hα_bd' : ∀ k, 0 < (if k ≤ L then αw_fn k else 1 / 2) ∧ (if k ≤ L then αw_fn k else 1 / 2) < 1 :=
                fun k => by
                  by_cases hk : k ≤ L
                  · simp only [hk, ↓reduceIte]; exact hα_bd k hk
                  · simp only [hk, ↓reduceIte]; norm_num
              have hα_prod' : ∀ k, (if k ≤ L then αw_fn k else 1 / 2) * (if k + 1 ≤ L then αw_fn (k + 1) else 1 / 2) < 1 / 2 :=
                fun k => by
                  by_cases hk : k < L
                  · simp only [hk.le, show k + 1 ≤ L by omega, ↓reduceIte]; exact hα_prod k
                  · by_cases heq : k = L
                    · subst heq; simp only [le_rfl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]
                      have := (hα_bd k le_rfl).2; linarith
                    · simp only [show ¬ k ≤ L by omega, show ¬ k + 1 ≤ L by omega, ↓reduceIte]; norm_num
              have hst_eq : ∀ t ≤ L, fwdState (fun k => if k ≤ L then αw_fn k else 1 / 2) v_fn t = fwdState αw_fn v_fn t := by
                intro t ht; induction t with
                | zero => rfl
                | succ t iht => simp only [fwdState, iht (by omega), if_pos (by omega : t ≤ L)]
              have ⟨m, hm, hm_eq⟩ := fwdState_e_sub_v (fun k => if k ≤ L then αw_fn k else 1 / 2) v_fn hα_bd'
                hα_prod' (fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) s0
                (by rw [hst_eq (s0 + 1) (by omega)]; exact hprev)
              rw [hst_eq (s0 + 1) (by omega)] at hm_eq
              have hd := hnb2 (L - (s0 + 1)) (by omega) m (Finset.mem_range.mp hm)
              rw [show L - (L - (s0 + 1)) = s0 + 1 by omega, show L - (s0 + 1) + 1 = L - s0 by omega] at hd
              change δ_b < distInt (v_fn (s0 + 1) - (v_fn s0 + (m : ℝ)) * αw_fn (s0 + 1)) at hd
              rw [← hm_eq] at hd
              have hcl := hα_close (s0 + 1) (by omega)
              have ⟨he0, he4⟩ := recErr_bounds hα0 hα1 hirr n (j - (L - (s0 + 1)))
              rw [← he_eq] at he0 he4
              have hdiff : |(v_fn (s0 + 1) - (fwdState αw_fn v_fn (s0 + 1)).2 * cfAlpha α (j - (L - (s0 + 1)))) -
                  (v_fn (s0 + 1) - (fwdState αw_fn v_fn (s0 + 1)).2 * αw_fn (s0 + 1))| ≤ δ_b := by
                rw [show _ - _ = (fwdState αw_fn v_fn (s0 + 1)).2 * (αw_fn (s0 + 1) - cfAlpha α (j - (L - (s0 + 1)))) by ring,
                  abs_mul, abs_of_nonneg he0]
                have := mul_le_mul he4.le hcl (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
                linarith
              have hfl := floor_eq_of_abs_sub_lt_distInt hδb hd hdiff
              rw [hvs] at hfl
              dsimp only; rw [← he_eq, hfl]
        · refine ⟨fun _ t ht => ?_, fun h => by simp at h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact ihf (by cases hv : (fwdState αw_fn v_fn s).1 <;> simp_all) t hlt
          · exact fun hc => hres ((hres_iff t (by omega)).mpr hc)
  refine ⟨fun hf i hi => ?_, fun ht => ?_⟩
  · have ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    have := (hsync L le_rfl).1 hf (i - (j - L)) (by omega)
    simpa [show j - (L - (i - (j - L))) = i by omega] using this
  · have he_eq := (hsync L le_rfl).2 ht
    rw [Nat.sub_self, Nat.sub_zero] at he_eq
    have hvL : v_fn L = Int.fract ((n : ℝ) * convTheta α j) := by
      dsimp only [v_fn]; rw [Nat.sub_self]; simpa using hv_eq 0 (Nat.zero_le L)
    have hm_ex : ∃ m ∈ Finset.range 4, (fwdState αw_fn v_fn L).2 = v_fn (L - 1) + (m : ℝ) := by
      have hα_bd' : ∀ k, 0 < (if k ≤ L then αw_fn k else 1 / 2) ∧ (if k ≤ L then αw_fn k else 1 / 2) < 1 :=
        fun k => by
          by_cases hk : k ≤ L
          · simp only [hk, ↓reduceIte]; exact hα_bd k hk
          · simp only [hk, ↓reduceIte]; norm_num
      have hα_prod' : ∀ k, (if k ≤ L then αw_fn k else 1 / 2) * (if k + 1 ≤ L then αw_fn (k + 1) else 1 / 2) < 1 / 2 :=
        fun k => by
          by_cases hk : k < L
          · simp only [hk.le, show k + 1 ≤ L by omega, ↓reduceIte]; exact hα_prod k
          · by_cases heq : k = L
            · subst heq; simp only [le_rfl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]
              have := (hα_bd k le_rfl).2; linarith
            · simp only [show ¬ k ≤ L by omega, show ¬ k + 1 ≤ L by omega, ↓reduceIte]; norm_num
      have hst_eq : ∀ t ≤ L, fwdState (fun k => if k ≤ L then αw_fn k else 1 / 2) v_fn t = fwdState αw_fn v_fn t := by
        intro t ht; induction t with
        | zero => rfl
        | succ t iht => simp only [fwdState, iht (by omega), if_pos (by omega : t ≤ L)]
      obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
      have hL'_eq : L' + 1 = L := hL'.symm
      have hm0 := fwdState_e_sub_v (fun k => if k ≤ L then αw_fn k else 1 / 2) v_fn hα_bd'
        hα_prod' (fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) L'
        (by rw [hL'_eq, hst_eq L le_rfl]; exact ht)
      rw [hL'_eq, hst_eq L le_rfl, show L' = L - 1 by omega] at hm0; exact hm0
    obtain ⟨m, hm, hm_eq⟩ := hm_ex
    have hd := hnb2 0 (by omega) m (Finset.mem_range.mp hm)
    simp only [Nat.sub_zero, zero_add] at hd
    rw [show bwdV a_fn x y 0 = v_fn L by dsimp [v_fn]; simp,
        show bwdV a_fn x y 1 = v_fn (L - 1) by dsimp [v_fn]; congr 1; omega] at hd
    rw [← hm_eq] at hd
    have hcl := hα_close L le_rfl
    have ⟨he0, he4⟩ := recErr_bounds hα0 hα1 hirr n j
    rw [← he_eq] at he0 he4
    have hu_diff : |Int.fract (v_fn L - (fwdState αw_fn v_fn L).2 * αw_fn L) - recU α n j| ≤ δ_b / 4 := by
      have hru : recU α n j = Int.fract (v_fn L - (fwdState αw_fn v_fn L).2 * cfAlpha α j) := by
        dsimp [recU]; rw [he_eq, hvL]
        have hth : convTheta α j = convThetaPrev α j * cfAlpha α j := by
          cases j with
          | zero => simp [convTheta, convThetaPrev, cfAlpha]
          | succ k => simp [convTheta, convThetaPrev, mul_comm]
        have h1 : Nat.cast (recN α n j) * cfAlpha α j = (n : ℝ) * convTheta α j - recErr α n j * cfAlpha α j := by
          simp only [recErr]; rw [hth]; ring
        rw [h1, show (n : ℝ) * convTheta α j - recErr α n j * cfAlpha α j =
          (Int.fract ((n : ℝ) * convTheta α j) - recErr α n j * cfAlpha α j) + (⌊(n : ℝ) * convTheta α j⌋ : ℝ) by
            linarith [Int.fract_add_floor ((n : ℝ) * convTheta α j)], Int.fract_add_intCast]
      rw [hru]
      have harg : |(v_fn L - (fwdState αw_fn v_fn L).2 * cfAlpha α j) -
          (v_fn L - (fwdState αw_fn v_fn L).2 * αw_fn L)| ≤ δ_b / 4 := by
        rw [show _ - _ = (fwdState αw_fn v_fn L).2 * (αw_fn L - cfAlpha α j) by ring, abs_mul, abs_of_nonneg he0]
        have := mul_le_mul he4.le (by simpa using hcl) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
        linarith
      simpa [abs_sub_comm] using fract_sub_of_abs_sub_lt_distInt (by linarith) (by linarith) harg
    have hinv : 1 / cfAlpha α j = (cfDigit α j : ℝ) + cfAlpha α (j + 1) := cfAlpha_rec hα0 hα1 hirr j
    have hrec_eq : recTerm α n j = (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * (recU α n j * (1 - recU α n j)) - recU α n j / 2 := by
      dsimp [recTerm]; rw [show recU α n j / cfAlpha α j = recU α n j * (1 / cfAlpha α j) by ring, hinv]; ring
    dsimp [fwdModelPhi]; rw [if_pos ht, hrec_eq, ha_eq 0 (Nat.zero_le L), Nat.sub_zero]
    set uw := Int.fract (v_fn L - (fwdState αw_fn v_fn L).2 * αw_fn L)
    set ut := recU α n j
    have huw0 : 0 ≤ uw := Int.fract_nonneg _; have huw1 : uw < 1 := Int.fract_lt_one _
    have hut0 : 0 ≤ ut := Int.fract_nonneg _; have hut1 : ut < 1 := Int.fract_lt_one _
    have hq_diff : |uw * (1 - uw) - ut * (1 - ut)| ≤ |uw - ut| := by
      rw [show uw * (1 - uw) - ut * (1 - ut) = (uw - ut) * (1 - uw - ut) by ring, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hq_bd : |uw * (1 - uw)| ≤ 1 / 4 := by
      rw [abs_of_nonneg (mul_nonneg huw0 (by linarith))]; nlinarith [sq_nonneg (uw - 1 / 2)]
    have haMr : (cfDigit α j : ℝ) ≤ (M : ℝ) := by exact_mod_cast haM
    have hca := cfAlpha_irrational hα0 hα1 hirr (j + 1)
    have h1 : |(1 / 2 : ℝ) * ((cfDigit α j : ℝ) + α_next) * (uw * (1 - uw)) -
        (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * (ut * (1 - ut))| ≤
        (1 / 2 : ℝ) * ((M : ℝ) + 1) * (δ_b / 4) + (1 / 2 : ℝ) * (1 / 4) * δ_b := by
      rw [show (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + α_next) * (uw * (1 - uw)) -
          (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * (ut * (1 - ut)) =
          (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * (uw * (1 - uw) - ut * (1 - ut)) +
          (1 / 2 : ℝ) * (α_next - cfAlpha α (j + 1)) * (uw * (1 - uw)) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith [hca.1, Nat.cast_nonneg (α := ℝ) (cfDigit α j)]))]
        exact mul_le_mul (by linarith [hca.2.1]) (hq_diff.trans hu_diff) (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) M])
      · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hhalf : (1 / 2 : ℝ) * |α_next - cfAlpha α (j + 1)| ≤ (1 / 2 : ℝ) * δ_b :=
          mul_le_mul_of_nonneg_left hαn_close (by norm_num : (0 : ℝ) ≤ 1 / 2)
        exact (mul_le_mul hhalf hq_bd (abs_nonneg _) (mul_nonneg (by norm_num) hδb.le)).trans_eq (by ring)
    have h2 : |uw / 2 - ut / 2| ≤ δ_b / 8 := by
      rw [show uw / 2 - ut / 2 = (uw - ut) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hrew_l : (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + α_next) * uw * (1 - uw) - uw / 2 -
        ((1 / 2 : ℝ) * ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * (ut * (1 - ut)) - ut / 2) =
        ((1 / 2 : ℝ) * ((cfDigit α j : ℝ) + α_next) * (uw * (1 - uw)) -
          (1 / 2 : ℝ) * ((cfDigit α j : ℝ) + cfAlpha α (j + 1)) * (ut * (1 - ut))) - (uw / 2 - ut / 2) := by ring
    rw [hrew_l]
    have hMδ : 0 ≤ (M : ℝ) * δ_b := mul_nonneg (Nat.cast_nonneg M) hδb.le
    exact (abs_sub _ _).trans (by linarith)

private lemma fwdModelPhi_osc {L M M₀ : ℕ} (hL : 1 ≤ L) {δ_b η : ℝ} (hδb : 0 < δ_b) (hδb4 : δ_b < 1 / 4)
    (hη : 0 < η) (hη_bd : ((M₀ : ℝ) + 1) ^ L * η ≤ δ_b / 8)
    (αw_fn : ℕ → ℝ) (a_fn : ℕ → ℕ) (α_next : ℝ)
    (ha_le : ∀ r, a_fn r ≤ M₀) (ha0 : a_fn 0 ≤ M)
    (hα_bd : ∀ s ≤ L, 0 < αw_fn s ∧ αw_fn s < 1)
    (hα_prod : ∀ s, αw_fn s * αw_fn (s + 1) < 1 / 2)
    (hαn_bd : 0 < α_next ∧ α_next < 1)
    {x y u v : ℝ} (hgood : ¬ isBadXY L δ_b αw_fn a_fn x y)
    (hu : distInt u ≤ η) (hv : distInt v ≤ η) :
    |fwdModelPhi L αw_fn a_fn α_next (x - u) (y - v) - fwdModelPhi L αw_fn a_fn α_next x y| ≤
      ((M : ℝ) + 2) * (2 * ((M₀ : ℝ) + 1) ^ L * η) := by
  have hnb1 : ∀ r ≤ L, δ_b < distInt (bwdV a_fn x y r) ∧ δ_b < distInt (bwdV a_fn x y r - 4 / 10) ∧
      δ_b < distInt (bwdV a_fn x y r - 9 / 10) ∧ δ_b < distInt (bwdV a_fn x y r - 4 * αw_fn (L - r)) := fun r hr => by
    by_contra h; push Not at h; apply hgood; left
    refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
    by_cases h1 : distInt (bwdV a_fn x y r) ≤ δ_b; · exact Or.inl h1
    by_cases h2 : distInt (bwdV a_fn x y r - 4 / 10) ≤ δ_b; · exact Or.inr (Or.inl h2)
    by_cases h3 : distInt (bwdV a_fn x y r - 9 / 10) ≤ δ_b; · exact Or.inr (Or.inr (Or.inl h3))
    exact Or.inr (Or.inr (Or.inr (h (lt_of_not_ge h1) (lt_of_not_ge h2) (lt_of_not_ge h3))))
  have hnb2 : ∀ r < L, ∀ m : ℕ, m < 4 → δ_b < distInt (bwdV a_fn x y r - (bwdV a_fn x y (r + 1) + (m : ℝ)) * αw_fn (L - r)) :=
    fun r hr m hm => by
      by_contra h; push Not at h; apply hgood; right
      exact ⟨r, Finset.mem_range.mpr hr, m, Finset.mem_range.mpr hm, h⟩
  have hη_lt_δ : η < δ_b := by
    have hpow : 1 ≤ ((M₀ : ℝ) + 1) ^ L := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M₀])
    nlinarith
  have hd_x : η < distInt x := by
    have h0 := (hnb1 0 (Nat.zero_le L)).1; simpa [bwdV, bwdR, distInt] using lt_trans hη_lt_δ h0
  have hd_y : η < distInt y := by
    have h1 := (hnb1 1 hL).1; simpa [bwdV, bwdR, distInt] using lt_trans hη_lt_δ h1
  obtain ⟨su, hsu_abs, hsu_eq⟩ := fract_sub_eq_of_distInt_gt hη.le (by linarith) hd_x hu
  obtain ⟨sv, hsv_abs, hsv_eq⟩ := fract_sub_eq_of_distInt_gt hη.le (by linarith) hd_y hv
  have hper_eq : ∀ r, bwdV a_fn (x - u) (y - v) r = bwdV a_fn (x - su) (y - sv) r := fun r => by
    have hx_e : Int.fract (x - u) = Int.fract (x - su) := by
      rw [hsu_eq, show x - su = (Int.fract x - su) + (⌊x⌋ : ℝ) by linarith [Int.fract_add_floor x],
        Int.fract_add_intCast]
      have h1 : 0 ≤ Int.fract x - su := by
        have := (abs_le.mp hsu_abs).2; have := lt_of_lt_of_le hd_x (min_le_left _ _); linarith
      have h2 : Int.fract x - su < 1 := by
        have := (abs_le.mp hsu_abs).1; have := lt_of_lt_of_le hd_x (min_le_right _ _); linarith
      exact (Int.fract_eq_self.mpr ⟨h1, h2⟩).symm
    have hy_e : Int.fract (y - v) = Int.fract (y - sv) := by
      rw [hsv_eq, show y - sv = (Int.fract y - sv) + (⌊y⌋ : ℝ) by linarith [Int.fract_add_floor y],
        Int.fract_add_intCast]
      have h1 : 0 ≤ Int.fract y - sv := by
        have := (abs_le.mp hsv_abs).2; have := lt_of_lt_of_le hd_y (min_le_left _ _); linarith
      have h2 : Int.fract y - sv < 1 := by
        have := (abs_le.mp hsv_abs).1; have := lt_of_lt_of_le hd_y (min_le_right _ _); linarith
      exact (Int.fract_eq_self.mpr ⟨h1, h2⟩).symm
    have hk1 : x - u = (x - su) + ((⌊x - u⌋ - ⌊x - su⌋ : ℤ) : ℝ) := by
      push_cast; linarith [Int.fract_add_floor (x - u), Int.fract_add_floor (x - su), hx_e]
    have hk2 : y - v = (y - sv) + ((⌊y - v⌋ - ⌊y - sv⌋ : ℤ) : ℝ) := by
      push_cast; linarith [Int.fract_add_floor (y - v), Int.fract_add_floor (y - sv), hy_e]
    rw [hk1, hk2, bwdV_add_int_left, bwdV_add_int_right]
  set Δ : ℝ := ((M₀ : ℝ) + 1) ^ L * η
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_nn : 0 ≤ Δ := hΔ_pos.le
  have hv_diff : ∀ r ≤ L, |bwdV a_fn (x - u) (y - v) r - bwdV a_fn x y r| ≤ Δ := fun r hr => by
    rw [hper_eq r]
    have hR := bwdR_sub_le a_fn M₀ ha_le x y (x - su) (y - sv)
      (by simpa using hsu_abs) (by simpa using hsv_abs) hη.le r
    have hRp : |bwdR a_fn (x - su) (y - sv) r - bwdR a_fn x y r| ≤ Δ :=
      hR.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) M₀]) hr) hη.le)
    have hd_r : distInt (bwdR a_fn x y r) = distInt (bwdV a_fn x y r) := by simp [bwdV, distInt, Int.fract_fract]
    have hf := fract_sub_of_abs_sub_lt_distInt (by linarith) (by rw [hd_r]; linarith [(hnb1 r hr).1]) hRp
    exact hf
  let v1 : ℕ → ℝ := fun s => bwdV a_fn x y (L - s)
  let v2 : ℕ → ℝ := fun s => bwdV a_fn (x - u) (y - v) (L - s)
  have hsync : ∀ s ≤ L,
      (fwdState αw_fn v2 s).1 = (fwdState αw_fn v1 s).1 ∧
      ((fwdState αw_fn v2 s).1 = true →
        (fwdState αw_fn v2 s).2 - (fwdState αw_fn v1 s).2 = v2 (s - 1) - v1 (s - 1)) := by
    intro s hs; induction s with
    | zero => simp [fwdState]
    | succ s ih =>
        have ⟨ihb, ihe⟩ := ih (by omega)
        have hvd := hv_diff (L - s) (by omega)
        have hnb := hnb1 (L - s) (by omega)
        rw [show L - (L - s) = s by omega] at hnb
        have hres_eq : (4 * αw_fn s ≤ v2 s ∧ v2 s ∈ Icc (4 / 10 : ℝ) (9 / 10)) ↔
            (4 * αw_fn s ≤ v1 s ∧ v1 s ∈ Icc (4 / 10 : ℝ) (9 / 10)) := by
          have ⟨hl, hh⟩ := abs_le.mp hvd
          have h4a : δ_b < |v1 s - 4 * αw_fn s| := lt_of_lt_of_le hnb.2.2.2 (distInt_le_abs _)
          have h410 : δ_b < |v1 s - 4 / 10| := lt_of_lt_of_le hnb.2.1 (distInt_le_abs _)
          have h910 : δ_b < |v1 s - 9 / 10| := lt_of_lt_of_le hnb.2.2.1 (distInt_le_abs _)
          have hiff : ∀ c : ℝ, δ_b < |v1 s - c| → (c ≤ v2 s ↔ c ≤ v1 s) ∧ (v2 s ≤ c ↔ v1 s ≤ c) := fun c hc => by
            rcases le_or_gt c (v1 s) with h | h
            · rw [abs_of_nonneg (by linarith)] at hc
              exact ⟨⟨fun _ => h, fun _ => by linarith⟩, ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
            · rw [abs_of_neg (by linarith)] at hc
              exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, ⟨fun _ => h.le, fun _ => by linarith⟩⟩
          exact and_congr (hiff _ h4a).1 (and_congr (hiff _ h410).1 (hiff _ h910).2)
        simp only [fwdState, fwdStep, Nat.succ_sub_one]
        by_cases hres : 4 * αw_fn s ≤ v1 s ∧ v1 s ∈ Icc (4 / 10 : ℝ) (9 / 10)
        · rw [if_pos (hres_eq.mpr hres), if_pos hres]; exact ⟨rfl, fun _ => rfl⟩
        · rw [if_neg (mt hres_eq.mp hres), if_neg hres]
          by_cases hp : (fwdState αw_fn v1 s).1 = true
          · rw [if_pos (ihb.trans hp), if_pos hp]
            refine ⟨rfl, fun _ => ?_⟩
            cases s with
            | zero => simp [fwdState] at hp
            | succ s0 =>
                have hα_bd' : ∀ k, 0 < (if k ≤ L then αw_fn k else 1 / 2) ∧ (if k ≤ L then αw_fn k else 1 / 2) < 1 :=
                  fun k => by
                    by_cases hk : k ≤ L
                    · simp only [hk, ↓reduceIte]; exact hα_bd k hk
                    · simp only [hk, ↓reduceIte]; norm_num
                have hα_prod' : ∀ k, (if k ≤ L then αw_fn k else 1 / 2) * (if k + 1 ≤ L then αw_fn (k + 1) else 1 / 2) < 1 / 2 :=
                  fun k => by
                    by_cases hk : k < L
                    · simp only [hk.le, show k + 1 ≤ L by omega, ↓reduceIte]; exact hα_prod k
                    · by_cases heq : k = L
                      · subst heq; simp only [le_rfl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]
                        have := (hα_bd k le_rfl).2; linarith
                      · simp only [show ¬ k ≤ L by omega, show ¬ k + 1 ≤ L by omega, ↓reduceIte]; norm_num
                have hst_eq : ∀ t ≤ L, fwdState (fun k => if k ≤ L then αw_fn k else 1 / 2) v1 t = fwdState αw_fn v1 t := by
                  intro t ht; induction t with
                  | zero => rfl
                  | succ t iht => simp only [fwdState, iht (by omega), if_pos (by omega : t ≤ L)]
                obtain ⟨m, hm, hm_eq⟩ := fwdState_e_sub_v (fun k => if k ≤ L then αw_fn k else 1 / 2) v1 hα_bd'
                  hα_prod' (fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) s0
                  (by rw [hst_eq (s0 + 1) (by omega)]; exact hp)
                rw [hst_eq (s0 + 1) (by omega)] at hm_eq
                have hd := hnb2 (L - (s0 + 1)) (by omega) m (Finset.mem_range.mp hm)
                rw [show L - (L - (s0 + 1)) = s0 + 1 by omega, show L - (s0 + 1) + 1 = L - s0 by omega] at hd
                change δ_b < distInt (v1 (s0 + 1) - (v1 s0 + (m : ℝ)) * αw_fn (s0 + 1)) at hd
                rw [← hm_eq] at hd
                have hde : |(v2 (s0 + 1) - (fwdState αw_fn v2 (s0 + 1)).2 * αw_fn (s0 + 1)) -
                    (v1 (s0 + 1) - (fwdState αw_fn v1 (s0 + 1)).2 * αw_fn (s0 + 1))| ≤ 2 * Δ := by
                  have h1 := hv_diff (L - (s0 + 1)) (by omega)
                  have h2 := hv_diff (L - s0) (by omega)
                  have he' := ihe (ihb.trans hp); simp only [Nat.succ_sub_one] at he'
                  have hα1 := (hα_bd (s0 + 1) (by omega)).2
                  have hα0 := (hα_bd (s0 + 1) (by omega)).1
                  rw [show _ - _ = (v2 (s0 + 1) - v1 (s0 + 1)) - ((fwdState αw_fn v2 (s0 + 1)).2 - (fwdState αw_fn v1 (s0 + 1)).2) * αw_fn (s0 + 1) by ring, he']
                  exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hα0]; nlinarith)
                have hfl := floor_eq_of_abs_sub_lt_distInt (by linarith) (by linarith) hde
                rw [hfl]; ring
          · have hp2 : (fwdState αw_fn v2 s).1 ≠ true := by rwa [ihb]
            rw [if_neg hp2, if_neg hp]; exact ⟨rfl, fun h => by simp at h⟩
  have ⟨hbe, hee⟩ := hsync L le_rfl
  dsimp [fwdModelPhi]
  by_cases hp : (fwdState αw_fn v1 L).1 = true
  · rw [if_pos (hbe.trans hp), if_pos hp]
    have hα_bd' : ∀ k, 0 < (if k ≤ L then αw_fn k else 1 / 2) ∧ (if k ≤ L then αw_fn k else 1 / 2) < 1 :=
      fun k => by
        by_cases hk : k ≤ L
        · simp only [hk, ↓reduceIte]; exact hα_bd k hk
        · simp only [hk, ↓reduceIte]; norm_num
    have hα_prod' : ∀ k, (if k ≤ L then αw_fn k else 1 / 2) * (if k + 1 ≤ L then αw_fn (k + 1) else 1 / 2) < 1 / 2 :=
      fun k => by
        by_cases hk : k < L
        · simp only [hk.le, show k + 1 ≤ L by omega, ↓reduceIte]; exact hα_prod k
        · by_cases heq : k = L
          · subst heq; simp only [le_rfl, show ¬ k + 1 ≤ k by omega, ↓reduceIte]
            have := (hα_bd k le_rfl).2; linarith
          · simp only [show ¬ k ≤ L by omega, show ¬ k + 1 ≤ L by omega, ↓reduceIte]; norm_num
    have hst_eq : ∀ t ≤ L, fwdState (fun k => if k ≤ L then αw_fn k else 1 / 2) v1 t = fwdState αw_fn v1 t := by
      intro t ht; induction t with
      | zero => rfl
      | succ t iht => simp only [fwdState, iht (by omega), if_pos (by omega : t ≤ L)]
    obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    have hL'_eq : L' + 1 = L := hL'.symm
    obtain ⟨m, hm, hm_eq⟩ := fwdState_e_sub_v (fun k => if k ≤ L then αw_fn k else 1 / 2) v1 hα_bd'
      hα_prod' (fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) L'
      (by rw [hL'_eq, hst_eq L le_rfl]; exact hp)
    rw [hL'_eq, hst_eq L le_rfl, show L' = L - 1 by omega] at hm_eq
    have hd := hnb2 0 (by omega) m (Finset.mem_range.mp hm)
    simp only [Nat.sub_zero, zero_add] at hd
    rw [show bwdV a_fn x y 0 = v1 L by dsimp [v1]; simp,
        show bwdV a_fn x y 1 = v1 (L - 1) by dsimp [v1]; congr 1; omega] at hd
    rw [← hm_eq] at hd
    have harg : |(v2 L - (fwdState αw_fn v2 L).2 * αw_fn L) - (v1 L - (fwdState αw_fn v1 L).2 * αw_fn L)| ≤ 2 * Δ := by
      have h1 := hv_diff 0 (Nat.zero_le L)
      have h2 := hv_diff 1 hL
      have he' := hee (hbe.trans hp)
      have hα1 := (hα_bd L le_rfl).2; have hα0 := (hα_bd L le_rfl).1
      rw [show _ - _ = (v2 L - v1 L) - ((fwdState αw_fn v2 L).2 - (fwdState αw_fn v1 L).2) * αw_fn L by ring, he']
      have h1' : |v2 L - v1 L| ≤ Δ := by simpa [v1, v2] using h1
      have h2' : |v2 (L - 1) - v1 (L - 1)| ≤ Δ := by simpa [v1, v2, show L - (L - 1) = 1 by omega] using h2
      exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hα0]; nlinarith)
    have hu_diff := fract_sub_of_abs_sub_lt_distInt (by linarith) (by linarith) harg
    set u2 := Int.fract (v2 L - (fwdState αw_fn v2 L).2 * αw_fn L)
    set u1 := Int.fract (v1 L - (fwdState αw_fn v1 L).2 * αw_fn L)
    have hu20 : 0 ≤ u2 := Int.fract_nonneg _; have hu21 : u2 < 1 := Int.fract_lt_one _
    have hu10 : 0 ≤ u1 := Int.fract_nonneg _; have hu11 : u1 < 1 := Int.fract_lt_one _
    have hq_diff : |u2 * (1 - u2) - u1 * (1 - u1)| ≤ |u2 - u1| := by
      rw [show u2 * (1 - u2) - u1 * (1 - u1) = (u2 - u1) * (1 - u2 - u1) by ring, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have ha0r : (a_fn 0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast ha0
    have hrew : (1 / 2 : ℝ) * ((a_fn 0 : ℝ) + α_next) * u2 * (1 - u2) - u2 / 2 -
        ((1 / 2 : ℝ) * ((a_fn 0 : ℝ) + α_next) * u1 * (1 - u1) - u1 / 2) =
        (1 / 2 : ℝ) * ((a_fn 0 : ℝ) + α_next) * (u2 * (1 - u2) - u1 * (1 - u1)) - (u2 - u1) / 2 := by ring
    change |(1 / 2 : ℝ) * ((a_fn 0 : ℝ) + α_next) * u2 * (1 - u2) - u2 / 2 -
        ((1 / 2 : ℝ) * ((a_fn 0 : ℝ) + α_next) * u1 * (1 - u1) - u1 / 2)| ≤ _
    rw [hrew]
    refine (abs_sub _ _).trans ?_
    have h1 : |(1 / 2 : ℝ) * ((a_fn 0 : ℝ) + α_next) * (u2 * (1 - u2) - u1 * (1 - u1))| ≤
        (1 / 2 : ℝ) * ((M : ℝ) + 1) * (2 * Δ) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by linarith [hαn_bd.1, Nat.cast_nonneg (α := ℝ) (a_fn 0)]))]
      exact mul_le_mul (by linarith [hαn_bd.2]) (hq_diff.trans hu_diff) (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) M])
    have h2 : |(u2 - u1) / 2| ≤ Δ := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hMΔ : 0 ≤ (M : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg M) hΔ_nn
    linarith
  · rw [if_neg (by rwa [hbe]), if_neg hp, sub_self, abs_zero]
    exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M₀] : (0 : ℝ) ≤ (M₀ : ℝ) + 1) L)) hη.le)

private lemma cyl_split_weight_osc {j r L D n : ℕ} {Q δ' : ℝ} (hQ : 1 ≤ Q) (hδ' : 0 < δ') (hn : 0 < n)
    (hLj : L ≤ j) (hrL : r ≤ L) (hj_pos : 1 ≤ j - r) {w : List ℕ} (hwlen : w.length = L + 1 + D)
    (hwpos : ∀ d ∈ w, 1 ≤ d) {K_b B_r : ℕ} {k₁ k₂ : ℤ}
    (hk1 : |k₁| ≤ K_b) (hk2 : |k₂| ≤ K_b) (hne : k₁ ≠ 0 ∨ k₂ ≠ 0)
    (h1d : r = L → k₁ = 0) :
    let t := j - r
    let w_pre := w.take (L - r)
    let w_tail := w.drop (L - r)
    ‖∫ α in Ioo (0 : ℝ) 1,
      (if (convQ α t : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
      (if α ∉ badRatioSet t K_b B_r δ' then (1 : ℝ) else 0 : ℂ) *
      (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 : ℂ) *
      eChar k₁ ((n : ℝ) * convTheta α (t - 1)) * eChar k₂ ((n : ℝ) * convTheta α t)‖ ≤
    64 * Q / (δ' * (n : ℝ)) := by
  intro t w_pre w_tail
  have hpre_pos : ∀ d ∈ w_pre, 1 ≤ d := fun d hd => hwpos d (List.mem_of_mem_take hd)
  have htail_pos : ∀ d ∈ w_tail, 1 ≤ d := fun d hd => hwpos d (List.mem_of_mem_drop hd)
  obtain ⟨a, b, ha0, hab, hb1, htail_eq⟩ := cylSet_eq_Ioo_bounds htail_pos
  have hlen_pre : w_pre.length = L - r := by simp [w_pre, Nat.min_eq_left (by omega : L - r ≤ w.length)]
  have hwt_eq : ∀ α ∈ Ioo (0 : ℝ) 1, Irrational α →
      (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 : ℂ) =
      (if gaussMap^[j - L] α ∈ cylSet w_pre then (1 : ℝ) else 0 : ℂ) *
        ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[t] α) : ℂ) := fun α hα hαi => by
    have hsplit : gaussMap^[j - L] α ∈ cylSet w ↔ gaussMap^[j - L] α ∈ cylSet w_pre ∧ gaussMap^[t] α ∈ cylSet w_tail := by
      have ⟨hg0, hg1, hgi⟩ := cfAlpha_irrational hα.1 hα.2 hαi (j - L)
      rw [← gaussMap_iter_eq_cfAlpha α (j - L)] at hg0 hg1 hgi
      have ⟨ht0, ht1, hti⟩ := cfAlpha_irrational hα.1 hα.2 hαi t
      rw [← gaussMap_iter_eq_cfAlpha α t] at ht0 ht1 hti
      rw [mem_cylSet_iff_digits hwpos hg0 hg1 hgi, mem_cylSet_iff_digits hpre_pos hg0 hg1 hgi,
        mem_cylSet_iff_digits htail_pos ht0 ht1 hti]
      constructor
      · intro hall; refine ⟨fun i => ?_, fun i => ?_⟩
        · have := hall ⟨i.1, by omega⟩; simpa [w_pre, List.getElem_take] using this
        · have := hall ⟨L - r + i.1, by have := i.2; simp [w_tail] at this; omega⟩
          simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add] at this ⊢
          rw [show t + i.1 = j - L + (L - r + i.1) by omega]
          simpa [w_tail, List.getElem_drop] using this
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i.1 < L - r
        · have := h1 ⟨i.1, by omega⟩; simpa [w_pre, List.getElem_take] using this
        · have := h2 ⟨i.1 - (L - r), by simp [w_tail]; omega⟩
          simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add] at this ⊢
          rw [show j - L + i.1 = t + (i.1 - (L - r)) by omega]
          simpa [w_tail, List.getElem_drop, show L - r + (i.1 - (L - r)) = i.1 by omega] using this
    rw [htail_eq] at hsplit
    by_cases hp : gaussMap^[j - L] α ∈ cylSet w_pre <;> by_cases ht : gaussMap^[t] α ∈ Ioo a b
    · rw [if_pos (hsplit.mpr ⟨hp, ht⟩), if_pos hp, Set.indicator_of_mem ht]; norm_num
    · rw [if_neg (fun h => ht (hsplit.mp h).2), if_pos hp, Set.indicator_of_notMem ht]; norm_num
    · rw [if_neg (fun h => hp (hsplit.mp h).1), if_neg hp]; norm_num
    · rw [if_neg (fun h => hp (hsplit.mp h).1), if_neg hp]; norm_num
  let S : Finset (ℕ × ℤ) := if k₁ = 0 then ∅ else {(t - 1, k₁)}
  have hS : ∀ s ∈ S, s.1 < t := fun s hs => by
    dsimp [S] at hs; split_ifs at hs; · simp at hs
    · simp at hs; subst hs; omega
  let wfn : ℝ → ℂ := fun α =>
    (if α ∉ badRatioSet t K_b B_r δ' then (1 : ℝ) else 0 : ℂ) *
    (if gaussMap^[j - L] α ∈ cylSet w_pre then (1 : ℝ) else 0 : ℂ)
  have hm_br : MeasurableSet (badRatioSet t K_b B_r δ') := by
    have hq_r : Measurable (fun α => (convQ α t : ℝ)) := (measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ t)
    have hqp_r : Measurable (fun α => (Nat.cast (convQPrev α t) : ℝ)) := by
      cases t with
      | zero => change Measurable (fun _ : ℝ => ((0 : ℕ) : ℝ)); exact measurable_const
      | succ k => exact (measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ k)
    have heq : badRatioSet t K_b B_r δ' =
        (Ioo (0 : ℝ) 1 ∩ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∩
        ({α | (B_r : ℝ) < (cfDigit α (t - 1) : ℝ)} ∪
          ⋃ k₁ ∈ Finset.Icc (-(K_b : ℤ)) K_b, ⋃ k₂ ∈ Finset.Icc (-(K_b : ℤ)) K_b,
            if k₁ ≠ 0 ∨ k₂ ≠ 0 then
              {α | |(k₂ : ℝ) * (convQ α t : ℝ) - (k₁ : ℝ) * Nat.cast (convQPrev α t)| < δ' * (convQ α t : ℝ)}
            else ∅) := by
      ext α; simp only [badRatioSet, Irrational, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_range, not_exists, Set.mem_union, Set.mem_iUnion, Finset.mem_Icc, exists_prop, abs_le]
      constructor
      · rintro ⟨h1, h2, h3 | ⟨a1, a2, hne, ha1, ha2, hlt⟩⟩
        · exact ⟨⟨h1, h2⟩, Or.inl h3⟩
        · exact ⟨⟨h1, h2⟩, Or.inr ⟨a1, ha1, a2, ha2, by simp [hne, hlt]⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3 | ⟨a1, ha1, a2, ha2, hmem⟩⟩
        · exact ⟨h1, h2, Or.inl h3⟩
        · by_cases hne : a1 ≠ 0 ∨ a2 ≠ 0
          · simp only [hne, ↓reduceIte, Set.mem_ofPred_eq] at hmem
            exact ⟨h1, h2, Or.inr ⟨a1, a2, hne, ha1, ha2, hmem⟩⟩
          · simp [hne] at hmem
    rw [heq]
    refine (measurableSet_Ioo.inter (MeasurableSet.compl (Set.countable_range _).measurableSet)).inter ?_
    refine (measurableSet_lt measurable_const ((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_cfDigit (t - 1)))).union ?_
    refine Finset.measurableSet_biUnion _ fun a1 _ => Finset.measurableSet_biUnion _ fun a2 _ => ?_
    split_ifs
    · exact measurableSet_lt (((measurable_const.mul hq_r).sub (measurable_const.mul hqp_r)).abs) (measurable_const.mul hq_r)
    · exact MeasurableSet.empty
  have hm_wfn : Measurable wfn :=
    (Measurable.ite hm_br.compl (measurable_const (a := ((1 : ℝ) : ℂ))) (measurable_const (a := (0 : ℂ)))).mul
      (Measurable.ite ((measurableSet_cylSet hpre_pos).preimage
        (measurable_gaussMap.iterate (j - L))) (measurable_const (a := ((1 : ℝ) : ℂ))) (measurable_const (a := (0 : ℂ))))
  have hbd_wfn : ∀ α ∈ Ioo (0 : ℝ) 1, ‖wfn α‖ ≤ 1 := fun α _ => by
    dsimp [wfn]; rw [norm_mul]; exact mul_le_one₀ (by split_ifs <;> norm_num) (norm_nonneg _) (by split_ifs <;> norm_num)
  have hw_const : ∀ u : List ℕ, u.length = t → (∀ d ∈ u, 1 ≤ d) →
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (∀ α ∈ cylSet u, Irrational α → wfn α = c) ∧
        (c ≠ 0 → δ' * ((cylTuple u).2.1 : ℝ) ≤
          |((∑ s ∈ S, (-1 : ℤ) ^ (s.1 + t) * s.2 * ((cylTuple (u.take s.1)).2.1 : ℤ) +
            k₂ * ((cylTuple u).2.1 : ℤ) : ℤ) : ℝ)|) := by
    classical
    intro u hulen hupos
    let inPre : Prop := u.drop (j - L) = w_pre
    let inBr : Prop := (B_r : ℝ) < (u[t - 1]'(by omega) : ℝ) ∨
      ∃ a1 a2 : ℤ, (a1 ≠ 0 ∨ a2 ≠ 0) ∧ |a1| ≤ K_b ∧ |a2| ≤ K_b ∧
        |(a2 : ℝ) * ((cylTuple u).2.1 : ℝ) - (a1 : ℝ) * ((cylTuple (u.take (t - 1))).2.1 : ℝ)| <
          δ' * ((cylTuple u).2.1 : ℝ)
    refine ⟨if ¬inBr ∧ inPre then 1 else 0, by split_ifs <;> norm_num, fun α hα hαi => ?_, fun hc => ?_⟩
    · have hα01 := cylSet_subset_Ioo hupos hα
      have hdu := (mem_cylSet_iff_digits hupos hα01.1 hα01.2 hαi).mp hα
      have hpre_iff : gaussMap^[j - L] α ∈ cylSet w_pre ↔ inPre := by
        have ⟨hg0, hg1, hgi⟩ := cfAlpha_irrational hα01.1 hα01.2 hαi (j - L)
        rw [← gaussMap_iter_eq_cfAlpha α (j - L)] at hg0 hg1 hgi
        rw [mem_cylSet_iff_digits hpre_pos hg0 hg1 hgi]
        constructor
        · intro hall
          refine List.ext_getElem (by simp [List.length_drop, hulen, hlen_pre]; omega) fun i hi1 hi2 => ?_
          have h1 := hall ⟨i, hi2⟩
          have h2 := hdu ⟨j - L + i, by simp [List.length_drop] at hi1; omega⟩
          simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add] at h1
          simp only [List.getElem_drop]; exact h2.symm.trans h1
        · intro heq i
          have hi_lt : j - L + i.1 < u.length := by
            have hi2 : i.1 < L - r := hlen_pre ▸ i.2
            omega
          have h2 := hdu ⟨j - L + i.1, hi_lt⟩
          simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add]
          change cfDigit α (j - L + i.1) = w_pre.get i
          rw [show cfDigit α (j - L + i.1) = cfDigit α (↑(⟨j - L + i.1, hi_lt⟩ : Fin u.length)) from rfl, h2]
          have hget := congrArg (fun l : List ℕ => l.getD i.1 0) heq
          have hlen_d : i.1 < (u.drop (j - L)).length := by simp [List.length_drop]; omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_d, List.getElem?_eq_getElem i.2,
            Option.getD_some, List.getElem_drop] at hget
          exact hget
      have hbr_iff : α ∈ badRatioSet t K_b B_r δ' ↔ inBr := by
        have hdig_last : cfDigit α (t - 1) = u[t - 1]'(by omega) := hdu ⟨t - 1, by omega⟩
        have hof_t : List.ofFn (fun i : Fin t => cfDigit α i.1) = u :=
          List.ext_getElem (by simp [hulen]) fun i hi1 hi2 => by simpa using hdu ⟨i, hi2⟩
        have hof_tm : List.ofFn (fun i : Fin (t - 1) => cfDigit α i.1) = u.take (t - 1) :=
          List.ext_getElem (by simp [Nat.min_eq_left (by omega : t - 1 ≤ u.length)]) fun i hi1 hi2 => by
            simp only [List.getElem_ofFn, List.getElem_take]
            have hi' : i < t - 1 := by simp at hi1; exact hi1
            exact hdu ⟨i, by omega⟩
        have hqt : convQ α t = (cylTuple u).2.1 := by
          have := cylTuple_eq_convPair_any α t; rw [hof_t] at this; exact (congrArg (fun p => p.2.1) this).symm
        have hqpt : convQPrev α t = (cylTuple (u.take (t - 1))).2.1 := by
          have ht1 : t = (t - 1) + 1 := by omega
          rw [ht1, convQPrev]
          have := cylTuple_eq_convPair_any α (t - 1); rw [hof_tm] at this; exact (congrArg (fun p => p.2.1) this).symm
        simp only [badRatioSet, Set.mem_ofPred_eq, hα01, hαi, true_and, hdig_last, hqt, hqpt, inBr]
      dsimp only [wfn]
      by_cases hb : inBr <;> by_cases hp : inPre
      · simp [hbr_iff, hpre_iff, hb, hp]
      · simp [hbr_iff, hpre_iff, hb, hp]
      · simp [hbr_iff, hpre_iff, hb, hp]
      · simp [hbr_iff, hpre_iff, hb, hp]
    · have hnotBr : ¬inBr := by
        by_contra hb; apply hc; simp [hb]
      have hno : ∀ a1 a2 : ℤ, (a1 ≠ 0 ∨ a2 ≠ 0) → |a1| ≤ K_b → |a2| ≤ K_b →
          δ' * ((cylTuple u).2.1 : ℝ) ≤
            |(a2 : ℝ) * ((cylTuple u).2.1 : ℝ) - (a1 : ℝ) * ((cylTuple (u.take (t - 1))).2.1 : ℝ)| := by
        intro a1 a2 hne' ha1 ha2
        by_contra hlt; push Not at hlt; exact hnotBr (Or.inr ⟨a1, a2, hne', ha1, ha2, hlt⟩)
      have hΛ_val : ((∑ s ∈ S, (-1 : ℤ) ^ (s.1 + t) * s.2 * ((cylTuple (u.take s.1)).2.1 : ℤ) +
          k₂ * ((cylTuple u).2.1 : ℤ) : ℤ) : ℝ) =
          (k₂ : ℝ) * ((cylTuple u).2.1 : ℝ) - (k₁ : ℝ) * ((cylTuple (u.take (t - 1))).2.1 : ℝ) := by
        dsimp [S]; by_cases h0 : k₁ = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte, Finset.sum_singleton]
          have hsgn : (-1 : ℤ) ^ (t - 1 + t) = -1 := by
            rw [show t - 1 + t = 2 * (t - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
          rw [hsgn]; push_cast; ring
      rw [hΛ_val]; exact hno k₁ k₂ hne hk1 hk2
  have hosc := osc_phase_top_kill_c hj_pos hn hQ hδ' S hS k₂ ha0 hab.le hb1 wfn hm_wfn hbd_wfn hw_const
  have heq_int : ∫ α in Ioo (0 : ℝ) 1,
      (if (convQ α t : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
      (if α ∉ badRatioSet t K_b B_r δ' then (1 : ℝ) else 0 : ℂ) *
      (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 : ℂ) *
      eChar k₁ ((n : ℝ) * convTheta α (t - 1)) * eChar k₂ ((n : ℝ) * convTheta α t) =
      ∫ α in Ioo (0 : ℝ) 1,
        (if (convQ α t : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        wfn α *
        eChar 1 ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) + (k₂ : ℝ) * convTheta α t)) *
        ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[t] α) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
    rw [hwt_eq α hα hαi]
    have hph : eChar k₁ ((n : ℝ) * convTheta α (t - 1)) * eChar k₂ ((n : ℝ) * convTheta α t) =
        eChar 1 ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) + (k₂ : ℝ) * convTheta α t)) := by
      dsimp [S]; by_cases h0 : k₁ = 0
      · simp only [h0, ↓reduceIte, Finset.sum_empty, zero_add, eChar, Int.cast_zero, zero_mul, mul_zero,
          Complex.exp_zero, one_mul]; congr 1; push_cast; ring
      · simp only [h0, ↓reduceIte, Finset.sum_singleton, eChar, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hph]; dsimp only [wfn]; ring
  rwa [heq_int]
open scoped Classical in

set_option maxHeartbeats 1600000 in
private lemma avg_badSet_le (fejer_tent_2d_trig : OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.H1) {L D M₀ : ℕ} (hL : 1 ≤ L) (hD : 1 ≤ D) (hM₀ : 1 ≤ M₀)
    {δ_b ε_b : ℝ} (hδb : 0 < δ_b) (hδb8 : δ_b < 1 / 8) (hεb : 0 < ε_b) :
    ∀ᶠ n : ℕ in atTop,
      (1 / (rLow n : ℝ)) * ∑ j ∈ Finset.Ico L (rLow n),
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
            (∀ t ∈ Finset.Icc (j - L) (j + D), cfDigit α t ≤ M₀) ∧
            let w := List.ofFn fun i : Fin (L + 1 + D) => cfDigit α (j - L + i.1)
            isBadXY L δ_b (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
              (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1)))} ≤
        112 * ((L : ℝ) + 1) * δ_b + ε_b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_d : ℝ := Real.exp 2 / Real.log 2
  set η_b : ℝ := δ_b / 16
  set K_b : ℕ := Nat.ceil (8 / η_b ^ 2) + 1
  obtain ⟨K_1, c_1, hK1_pos, hc1_0, hc1_bd, hc1_nn, hc1_ge⟩ := bump_trig_upper hδb hδb8
  set K_max : ℕ := max K_b K_1
  set B_r : ℕ := Nat.ceil (8 * ((L : ℝ) + 1) * C_d / ε_b) + 1
  have hBr1 : 1 ≤ B_r := by omega
  have hBr_bd : ((L : ℝ) + 1) * (C_d / (B_r : ℝ)) < ε_b / 8 := by
    have h1 : 8 * ((L : ℝ) + 1) * C_d / ε_b < (B_r : ℝ) := by dsimp [B_r]; push_cast; linarith [Nat.le_ceil (8 * ((L : ℝ) + 1) * C_d / ε_b)]
    have hBrp : (0 : ℝ) < B_r := by exact_mod_cast hBr1
    rw [show ((L : ℝ) + 1) * (C_d / (B_r : ℝ)) = ((L : ℝ) + 1) * C_d / (B_r : ℝ) by ring, div_lt_iff₀ hBrp]
    have := (div_lt_iff₀ hεb).mp h1; linarith
  set δ' : ℝ := min (1 / ((B_r : ℝ) + 1)) (ε_b / (128 * ((L : ℝ) + 1) * (K_max : ℝ) ^ 2 + 1))
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδ'_le : δ' ≤ 1 / ((B_r : ℝ) + 1) := min_le_left _ _
  have hδ'_bd : ((L : ℝ) + 1) * (16 * (K_max : ℝ) ^ 2 * δ') < ε_b / 8 := by
    have h2 : δ' ≤ ε_b / (128 * ((L : ℝ) + 1) * (K_max : ℝ) ^ 2 + 1) := min_le_right _ _
    have h1 : ((L : ℝ) + 1) * (16 * (K_max : ℝ) ^ 2 * δ') =
        (16 * ((L : ℝ) + 1) * (K_max : ℝ) ^ 2) * δ' := by ring
    rw [h1]
    calc _ ≤ (16 * ((L : ℝ) + 1) * (K_max : ℝ) ^ 2) * (ε_b / (128 * ((L : ℝ) + 1) * (K_max : ℝ) ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((16 * ((L : ℝ) + 1) * (K_max : ℝ) ^ 2) / (128 * ((L : ℝ) + 1) * (K_max : ℝ) ^ 2 + 1)) * ε_b := by ring
      _ < (1 / 8 : ℝ) * ε_b := mul_lt_mul_of_pos_right (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith) hεb
      _ = ε_b / 8 := by ring
  set J₀ : ℕ := 2 * Nat.ceil (Real.log (1 / δ') / Real.log 2) + 3
  have hJ₀_q : ∀ t ≥ J₀, 1 / δ' ≤ (2 : ℝ) ^ ((t - 1) / 2) := fun t ht => by
    have h1 : Real.log (1 / δ') / Real.log 2 ≤ (((t - 1) / 2 : ℕ) : ℝ) := by
      have : Nat.ceil (Real.log (1 / δ') / Real.log 2) ≤ (t - 1) / 2 := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have h2 : Real.log (1 / δ') ≤ (((t - 1) / 2 : ℕ) : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp h1
    rw [← Real.log_pow] at h2
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h2
  set W_all : Finset (List ℕ) := (Fintype.piFinset fun _ : Fin (L + 1 + D) => Finset.Icc 1 M₀).image List.ofFn
  set S_b := Finset.Icc (-((K_b - 1 : ℕ) : ℤ)) ((K_b - 1 : ℕ) : ℤ)
  set S_1 := Finset.Icc (-((K_1 - 1 : ℕ) : ℤ)) ((K_1 - 1 : ℕ) : ℤ)
  set C_osc : ℝ := (W_all.card : ℝ) * (4 * ((L : ℝ) + 1) * (S_1.card : ℝ) * 2 +
    4 * (L : ℝ) * (S_b.card : ℝ) ^ 2 * 4) * (64 / δ')
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hkl4 : Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / (Real.log (n : ℝ)) ^ 4 < (convQ α (rLow n) : ℝ)}) atTop (𝓝 0) :=
    Tendsto.squeeze' tendsto_const_nhds (khinchin_levy_sharp_pow 4 (by norm_num))
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun n => measureReal_mono (fun α h => ⟨h.1, h.2.1, Or.inl h.2.2⟩) (measure_ne_top _ _))
  have hQ4_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
      refine (by simpa using ht.pow 4 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 4 : ℝ)) ^ 4) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx.le]; norm_num
    have hinf : Tendsto (fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 4) atTop atTop :=
      Tendsto.congr' (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n _; dsimp [Function.comp]; rw [inv_div])
        (Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (h1.comp tendsto_natCast_atTop_atTop)
          (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
              have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
              exact Set.mem_Ioi.mpr (div_pos (pow_pos (Real.log_pos h1n) 4) (by linarith)))))
    exact hinf.eventually_ge_atTop 1
  have hrL_lb : ∀ᶠ n : ℕ in atTop, (6 * Real.log 2 / Real.pi ^ 2) * Real.log (n : ℝ) ≤ (rLow n : ℝ) := by
    have ht : Tendsto (fun x : ℝ => x ^ (3 / 4 : ℝ) / x) atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [show x ^ (3 / 4 : ℝ) / x = x ^ (3 / 4 - 1 : ℝ) by rw [← Real.rpow_sub_one hx.ne']]; norm_num
    filter_upwards [(ht.comp hlog_inf).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hlog_inf.eventually_ge_atTop (max 2 (2 * Real.pi ^ 2 / (3 * Real.log 2)))] with n h34 hx
    have hxp : 0 < Real.log (n : ℝ) := by linarith [(le_max_left _ _).trans hx]
    have hsub : Real.log (n : ℝ) ^ (3 / 4 : ℝ) ≤ Real.log (n : ℝ) / 4 := by
      have := (div_lt_iff₀ hxp).mp h34; linarith
    have hc_hi : 0 < 12 * Real.log 2 / Real.pi ^ 2 := by positivity
    have hfl := Nat.lt_floor_add_one ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - Real.log (n : ℝ) ^ (3 / 4 : ℝ)))
    have hlo : (6 * Real.log 2 / Real.pi ^ 2) * Real.log (n : ℝ) ≤
        (12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - Real.log (n : ℝ) ^ (3 / 4 : ℝ)) - 1 := by
      have h1 : 3 * Real.log 2 / Real.pi ^ 2 * Real.log (n : ℝ) ≥ 2 := by
        have := (le_max_right _ _).trans hx
        have hpos : 0 < 3 * Real.log 2 := by positivity
        have := (div_le_iff₀ hpos).mp this
        rw [ge_iff_le, show 3 * Real.log 2 / Real.pi ^ 2 * Real.log (n : ℝ) =
          (Real.log (n : ℝ) * (3 * Real.log 2)) / Real.pi ^ 2 by ring,
          le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith
      have hmul : 12 * Real.log 2 / Real.pi ^ 2 * ((3 / 4 : ℝ) * Real.log (n : ℝ)) ≤
          12 * Real.log 2 / Real.pi ^ 2 * (Real.log (n : ℝ) - Real.log (n : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc_hi.le
      have heq : 12 * Real.log 2 / Real.pi ^ 2 * ((3 / 4 : ℝ) * Real.log (n : ℝ)) =
          6 * Real.log 2 / Real.pi ^ 2 * Real.log (n : ℝ) +
          3 * Real.log 2 / Real.pi ^ 2 * Real.log (n : ℝ) := by ring
      linarith
    have : (rLow n : ℝ) = (Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - Real.log (n : ℝ) ^ (3 / 4 : ℝ))) : ℝ) := rfl
    linarith
  have hCosc_ev : ∀ᶠ n : ℕ in atTop, C_osc / (Real.log (n : ℝ)) ^ 4 < ε_b / 4 := by
    have ht : Tendsto (fun n : ℕ => C_osc * ((Real.log (n : ℝ))⁻¹) ^ 4) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hlog_inf).pow 4).const_mul C_osc
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < ε_b / 4))] with n hn
    simpa [div_eq_mul_inv, inv_pow] using hn
  have hJ0_ev : ∀ᶠ n : ℕ in atTop, ((J₀ : ℝ) / (rLow n : ℝ)) < ε_b / 4 ∧ 1 ≤ rLow n := by
    have hinf_r : Tendsto (fun n : ℕ => (rLow n : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop hrL_lb (hlog_inf.const_mul_atTop (by positivity))
    filter_upwards [((tendsto_inv_atTop_zero.comp hinf_r).const_mul (J₀ : ℝ)).eventually
      (gt_mem_nhds (by rw [mul_zero]; exact div_pos hεb (by norm_num) : (J₀ : ℝ) * 0 < ε_b / 4)),
      hinf_r.eventually_ge_atTop 1] with n hn hr1
    exact ⟨by simpa [div_eq_mul_inv] using hn, by exact_mod_cast hr1⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ), hQ4_ev,
    hkl4.eventually (gt_mem_nhds (by positivity : 0 < ε_b / 4)), hCosc_ev, hJ0_ev]
    with n hn3 hQ1 hkl hosc_lt ⟨hJ0_lt, hrL1⟩
  set Q : ℝ := (n : ℝ) / (Real.log (n : ℝ)) ^ 4
  have hrLp : (0 : ℝ) < (rLow n : ℝ) := by exact_mod_cast hrL1
  have hper_j : ∀ j ∈ Finset.Ico (L + J₀) (rLow n),
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          (∀ t ∈ Finset.Icc (j - L) (j + D), cfDigit α t ≤ M₀) ∧
          let w := List.ofFn fun i : Fin (L + 1 + D) => cfDigit α (j - L + i.1)
          isBadXY L δ_b (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
            (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1)))} ≤
      112 * ((L : ℝ) + 1) * δ_b +
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)} +
        ε_b / 4 + C_osc / (Real.log (n : ℝ)) ^ 4 := fun j hj => by
    have ⟨hj_lo, hj_hi⟩ := Finset.mem_Ico.mp hj
    let E_Q : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)}
    let E_B : Set ℝ := ⋃ r ∈ Finset.range (L + 1), badRatioSet (j - r) K_max B_r δ'
    have hE_B_le : (volume.restrict (Ioo (0 : ℝ) 1)).real E_B ≤ ε_b / 4 := by
      calc (volume.restrict (Ioo (0 : ℝ) 1)).real E_B
          ≤ ∑ r ∈ Finset.range (L + 1), (volume.restrict (Ioo (0 : ℝ) 1)).real (badRatioSet (j - r) K_max B_r δ') :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ Finset.range (L + 1), (C_d / (B_r : ℝ) + 16 * (K_max : ℝ) ^ 2 * δ') :=
            Finset.sum_le_sum fun r hr => by
              have hrL : r ≤ L := by have := Finset.mem_range.mp hr; omega
              have hrb := reverse_ratio_bad_measure (j := j - r) (K := K_max) (B₀ := B_r)
                (by omega) (by dsimp [K_max]; omega) hBr1 hδ'_pos hδ'_le (hJ₀_q (j - r) (by omega))
              simpa [C_d, div_div] using hrb
        _ = ((L : ℝ) + 1) * (C_d / (B_r : ℝ)) + ((L : ℝ) + 1) * (16 * (K_max : ℝ) ^ 2 * δ') := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ε_b / 4 := by linarith [hBr_bd, hδ'_bd]
    have hc2_ex : ∀ (w : List ℕ) (r : ℕ) (m : ℕ),
        ∃ c : ℤ → ℤ → ℂ, (c 0 0).re ≤ 8 * δ_b ∧ 0 ≤ (c 0 0).re ∧
          (∀ k₁ ∈ S_b, ∀ k₂ ∈ S_b, ‖c k₁ k₂‖ ≤ 2) ∧
          (∀ u v : ℝ, 0 ≤ (∑ k₁ ∈ S_b, ∑ k₂ ∈ S_b, c k₁ k₂ * eChar k₁ u * eChar k₂ v).re) ∧
          (w ∈ W_all ∧ r ∈ Finset.range L ∧ m ∈ Finset.range 4 →
            ∀ u v : ℝ, η_b < distInt u ∧ distInt (v - (Int.fract u + (m : ℝ)) * cylMap (w.drop (L - r)) (1 / 2)) ≤ δ_b →
              1 ≤ 2 * (∑ k₁ ∈ S_b, ∑ k₂ ∈ S_b, c k₁ k₂ * eChar k₁ u * eChar k₂ v).re) := fun w r m => by
      by_cases hmem : w ∈ W_all ∧ r ∈ Finset.range L ∧ m ∈ Finset.range 4
      · have hwpos : ∀ d ∈ w, 1 ≤ d := by
          obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hmem.1
          intro d hd; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
          exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)).1
        have hαm := cylMap_mem_Ioo (w := w.drop (L - r)) (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (y := (1 / 2 : ℝ)) (by norm_num)
        obtain ⟨c, h1, h2, h3, h4, h5⟩ := fejer_tent_2d_trig hδb hδb8 hαm.1.le hαm.2.le true (m : ℝ)
        exact ⟨c, h1, h2, h3, h4, fun _ u v h => h5 u v (by simp only [↓reduceIte]; exact h)⟩
      · exact ⟨fun _ _ => 0, by simp; linarith, by simp, by simp, by simp, fun hc => absurd hc hmem⟩
    choose c2 hc2_0le hc2_0nn hc2_bd hc2_nn hc2_ge using hc2_ex
    let U_1d (w : List ℕ) (r : ℕ) (α : ℝ) : ℝ :=
      let v := Int.fract ((n : ℝ) * convTheta α (j - r))
      let αw := cylMap (w.drop (L - r)) (1 / 2)
      (∑ k ∈ S_1, c_1 k * eChar k v).re +
      (∑ k ∈ S_1, c_1 k * eChar k (v - 4 / 10)).re +
      (∑ k ∈ S_1, c_1 k * eChar k (v - 9 / 10)).re +
      (∑ k ∈ S_1, c_1 k * eChar k (v - 4 * αw)).re
    let U_2d (w : List ℕ) (r m : ℕ) (α : ℝ) : ℝ :=
      2 * (∑ k₁ ∈ S_b, ∑ k₂ ∈ S_b, c2 w r m k₁ k₂ *
        eChar k₁ ((n : ℝ) * convTheta α (j - r - 1)) * eChar k₂ ((n : ℝ) * convTheta α (j - r))).re
    let U_tot (α : ℝ) : ℝ :=
      ∑ w ∈ W_all, (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
        ((∑ r ∈ Finset.range (L + 1), (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0)) +
         (∑ r ∈ Finset.range L, ∑ m ∈ Finset.range 4,
           (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0)))
    have hU1d_nn : ∀ w r α, 0 ≤ U_1d w r α := fun w r α => by
      dsimp [U_1d]; linarith [hc1_nn (Int.fract ((n : ℝ) * convTheta α (j - r))),
        hc1_nn (Int.fract ((n : ℝ) * convTheta α (j - r)) - 4 / 10),
        hc1_nn (Int.fract ((n : ℝ) * convTheta α (j - r)) - 9 / 10),
        hc1_nn (Int.fract ((n : ℝ) * convTheta α (j - r)) - 4 * cylMap (w.drop (L - r)) (1 / 2))]
    have hU2d_nn : ∀ w r m α, 0 ≤ U_2d w r m α := fun w r m α =>
      mul_nonneg (by norm_num) (hc2_nn w r m _ _)
    have hU_nn : ∀ α, 0 ≤ U_tot α := fun α => Finset.sum_nonneg fun w _ =>
      mul_nonneg (by split_ifs <;> norm_num) (add_nonneg
        (Finset.sum_nonneg fun r _ => by split_ifs; exact hU1d_nn w r α; exact le_rfl)
        (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun m _ => by split_ifs; exact hU2d_nn w r m α; exact le_rfl))
    have hbad_pt : ∀ α ∈ Ioo (0 : ℝ) 1, Irrational α → α ∉ E_Q → α ∉ E_B →
        (∀ t ∈ Finset.Icc (j - L) (j + D), cfDigit α t ≤ M₀) →
        isBadXY L δ_b
          (fun s => cylMap ((List.ofFn fun i : Fin (L + 1 + D) => cfDigit α (j - L + i.1)).drop s) (1 / 2))
          (fun r => (List.ofFn fun i : Fin (L + 1 + D) => cfDigit α (j - L + i.1)).getD (L - r) 1)
          (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) →
        1 ≤ U_tot α := fun α hα hαi hnQ hnB hdig_le hbad => by
      let w0 := List.ofFn fun i : Fin (L + 1 + D) => cfDigit α (j - L + i.1)
      have hw0_mem : w0 ∈ W_all := Finset.mem_image.mpr
        ⟨fun i => cfDigit α (j - L + i.1), Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_Icc.mpr ⟨cfDigit_pos hα.1 hα.2 hαi _, hdig_le _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩, rfl⟩
      have hα_in : gaussMap^[j - L] α ∈ cylSet w0 := by
        have ⟨hg0, hg1, hgi⟩ := cfAlpha_irrational hα.1 hα.2 hαi (j - L)
        rw [← gaussMap_iter_eq_cfAlpha α (j - L)] at hg0 hg1 hgi
        exact (mem_cylSet_iff_digits (fun d hd => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hαi (j - L + i.1)) hg0 hg1 hgi).mpr fun i => by
            rw [gaussMap_iter_eq_cfAlpha, List.get_eq_getElem]
            simp only [w0, List.getElem_ofFn, cfDigit, cfAlpha_add, one_div]
      have hq_all : ∀ r ≤ L, (convQ α (j - r) : ℝ) ≤ Q := fun r _ => by
        have hqR : (convQ α (rLow n) : ℝ) ≤ Q := by by_contra h; push Not at h; exact hnQ ⟨hα, hαi, h⟩
        exact (by exact_mod_cast convQ_mono_le hα.1 hα.2 hαi (by omega : j - r ≤ rLow n) : (convQ α (j - r) : ℝ) ≤ _).trans hqR
      have hbr_all : ∀ r ≤ L, α ∉ badRatioSet (j - r) K_max B_r δ' := fun r hr hb =>
        hnB (Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr (by omega), hb⟩)
      have hv_eq : ∀ r ≤ L, bwdV (fun k => w0.getD (L - k) 1)
          (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r =
          Int.fract ((n : ℝ) * convTheta α (j - r)) := fun r hr => by
        have hcong : ∀ k ≤ L, bwdR (fun t => w0.getD (L - t) 1)
            (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) k =
            bwdR (fun t => cfDigit α (j - t))
            (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) k := by
          intro k hk; induction k using Nat.strong_induction_on with
          | h k ih =>
              match k with
              | 0 => rfl
              | 1 => rfl
              | s + 2 =>
                  have hdg : w0.getD (L - (s + 1)) 1 = cfDigit α (j - (s + 1)) := by
                    have hlt : L - (s + 1) < w0.length := by simp [w0]; omega
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                    simp [w0, show j - L + (L - (s + 1)) = j - (s + 1) by omega]
                  simp only [bwdR, hdg, ih (s + 1) (by omega) (by omega), ih s (by omega) (by omega)]
        rw [bwdV, hcong r hr]; exact convTheta_bwd_eq hα.1 hα.2 hαi n j r (by omega)
      have hterm_ge : 1 ≤ (∑ r ∈ Finset.range (L + 1),
          (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w0 r α else 0)) +
          (∑ r ∈ Finset.range L, ∑ m ∈ Finset.range 4,
            (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w0 r m α else 0)) := by
        have hnn1 : ∀ r, 0 ≤ (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w0 r α else 0) :=
          fun r => by split_ifs; exact hU1d_nn w0 r α; exact le_rfl
        have hnn2 : ∀ r m, 0 ≤ (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w0 r m α else 0) :=
          fun r m => by split_ifs; exact hU2d_nn w0 r m α; exact le_rfl
        rcases hbad with ⟨r, hr, hcase⟩ | ⟨r, hr, m, hm, hdist⟩
        · have hrL : r ≤ L := by have := Finset.mem_range.mp hr; omega
          have h1d_ge : 1 ≤ U_1d w0 r α := by
            dsimp [U_1d]; rw [← hv_eq r hrL]
            set v := bwdV (fun k => w0.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r
            set αw := cylMap (w0.drop (L - r)) (1 / 2)
            rcases hcase with h1 | h2 | h3 | h4
            · linarith [hc1_ge v (by simpa [distInt] using h1), hc1_nn (v - 4 / 10), hc1_nn (v - 9 / 10), hc1_nn (v - 4 * αw)]
            · linarith [hc1_ge (v - 4 / 10) (by simpa [distInt] using h2), hc1_nn v, hc1_nn (v - 9 / 10), hc1_nn (v - 4 * αw)]
            · linarith [hc1_ge (v - 9 / 10) (by simpa [distInt] using h3), hc1_nn v, hc1_nn (v - 4 / 10), hc1_nn (v - 4 * αw)]
            · linarith [hc1_ge (v - 4 * αw) (by simpa [distInt, w0, αw, one_div] using h4), hc1_nn v, hc1_nn (v - 4 / 10), hc1_nn (v - 9 / 10)]
          have hle := Finset.single_le_sum (fun r' _ => hnn1 r') hr
          rw [if_pos ⟨hq_all r hrL, hbr_all r hrL⟩] at hle
          linarith [Finset.sum_nonneg (s := Finset.range L) fun r' _ => Finset.sum_nonneg (s := Finset.range 4) fun m' _ => hnn2 r' m']
        · have hrL : r < L := Finset.mem_range.mp hr
          by_cases hu_sm : distInt (Int.fract ((n : ℝ) * convTheta α (j - r - 1))) ≤ δ_b
          · have h1d_ge : 1 ≤ U_1d w0 (r + 1) α := by
              dsimp [U_1d]; rw [show j - (r + 1) = j - r - 1 by omega]
              set v := Int.fract ((n : ℝ) * convTheta α (j - r - 1))
              set αw := cylMap (w0.drop (L - (r + 1))) (1 / 2)
              linarith [hc1_ge v (by simpa [distInt] using hu_sm), hc1_nn (v - 4 / 10), hc1_nn (v - 9 / 10), hc1_nn (v - 4 * αw)]
            have hle := Finset.single_le_sum (fun r' _ => hnn1 r') (Finset.mem_range.mpr (by omega : r + 1 < L + 1))
            rw [if_pos ⟨hq_all (r + 1) (by omega), hbr_all (r + 1) (by omega)⟩] at hle
            linarith [Finset.sum_nonneg (s := Finset.range L) fun r' _ => Finset.sum_nonneg (s := Finset.range 4) fun m' _ => hnn2 r' m']
          · push Not at hu_sm
            have hu_gt : η_b < distInt (Int.fract ((n : ℝ) * convTheta α (j - r - 1))) := by dsimp [η_b]; linarith
            have hv0 := hv_eq r (by omega)
            have hv1 := hv_eq (r + 1) (by omega)
            rw [show j - (r + 1) = j - r - 1 by omega] at hv1
            have h2d_ge : 1 ≤ U_2d w0 r m α := by
              dsimp [U_2d]
              have hper : ∀ u v : ℝ,
                  (∑ k₁ ∈ S_b, ∑ k₂ ∈ S_b, c2 w0 r m k₁ k₂ * eChar k₁ (Int.fract u) * eChar k₂ (Int.fract v)) =
                  (∑ k₁ ∈ S_b, ∑ k₂ ∈ S_b, c2 w0 r m k₁ k₂ * eChar k₁ u * eChar k₂ v) := fun u v =>
                Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by
                  have hf : ∀ (k : ℤ) (z : ℝ), eChar k (Int.fract z) = eChar k z := fun k z => by
                    conv_rhs => rw [(Int.fract_add_floor z).symm]
                    exact (eChar_add_int k _ _).symm
                  rw [hf, hf]
              rw [← hper]
              have harg : distInt (Int.fract ((n : ℝ) * convTheta α (j - r)) -
                  (Int.fract (Int.fract ((n : ℝ) * convTheta α (j - r - 1))) + (m : ℝ)) *
                    cylMap (w0.drop (L - r)) (1 / 2)) ≤ δ_b := by
                rw [Int.fract_fract, ← hv0, ← hv1]; exact hdist
              exact hc2_ge w0 r m ⟨hw0_mem, hr, hm⟩ _ _ ⟨hu_gt, harg⟩
            have hle := (Finset.single_le_sum (fun m' _ => hnn2 r m') hm).trans
              (Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun m' _ => hnn2 r' m') hr)
            rw [if_pos ⟨hq_all r (by omega), hbr_all r (by omega)⟩] at hle
            linarith [Finset.sum_nonneg (s := Finset.range (L + 1)) fun r' _ => hnn1 r']
      have hsingle := Finset.single_le_sum (f := fun w =>
        (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
          ((∑ r ∈ Finset.range (L + 1), if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0) +
           (∑ r ∈ Finset.range L, ∑ m ∈ Finset.range 4,
             if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0)))
        (fun w _ =>
          mul_nonneg (by by_cases hwm : gaussMap^[j - L] α ∈ cylSet w <;> simp [hwm]) (add_nonneg
            (Finset.sum_nonneg fun r _ => by
              by_cases hc : (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ'
              · rw [if_pos hc]; exact hU1d_nn w r α
              · rw [if_neg hc])
            (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun m _ => by
              by_cases hc : (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ'
              · rw [if_pos hc]; exact hU2d_nn w r m α
              · rw [if_neg hc]))) hw0_mem
      rw [if_pos hα_in, one_mul] at hsingle
      linarith
    have hW_pos : ∀ w ∈ W_all, w.length = L + 1 + D ∧ ∀ d ∈ w, 1 ≤ d := fun w hw => by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨List.length_ofFn, fun d hd => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
        exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)).1⟩
    have hW_disj : Set.PairwiseDisjoint (W_all : Set (List ℕ)) (fun w => gaussMap^[j - L] ⁻¹' cylSet w) :=
      fun u hu v hv hne => Set.disjoint_left.mpr fun α h1 h2 =>
        Set.disjoint_left.mp (cylSet_disjoint_of_ne (hW_pos u hu).2 (hW_pos v hv).2
          ((hW_pos u hu).1.trans (hW_pos v hv).1.symm) hne) h1 h2
    have hsum_ind_le1 : ∀ α : ℝ, ∑ w ∈ W_all, (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) ≤ 1 := fun α => by
      by_cases hex : ∃ w ∈ W_all, gaussMap^[j - L] α ∈ cylSet w
      · obtain ⟨w0, hw0, hα0⟩ := hex
        have heq := Finset.sum_eq_single w0 (f := fun w => if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0)
          (fun w hw hne => if_neg fun hαw => Set.disjoint_left.mp (hW_disj hw hw0 hne) hαw hα0)
          (fun h => absurd hw0 h)
        rw [heq, if_pos hα0]
      · push Not at hex; rw [Finset.sum_eq_zero fun w hw => if_neg (hex w hw)]; exact zero_le_one
    have hm_br : ∀ r ≤ L, MeasurableSet (badRatioSet (j - r) K_max B_r δ') := fun r _ => by
      set t := j - r
      have hq_r : Measurable (fun α => (convQ α t : ℝ)) := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ t)
      have hqp_r : Measurable (fun α => (Nat.cast (convQPrev α t) : ℝ)) := by
        cases t with
        | zero => change Measurable (fun _ : ℝ => ((0 : ℕ) : ℝ)); exact measurable_const
        | succ k => exact (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ k)
      have heq : badRatioSet t K_max B_r δ' =
          (Ioo (0 : ℝ) 1 ∩ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∩
          ({α | (B_r : ℝ) < (cfDigit α (t - 1) : ℝ)} ∪
            ⋃ a1 ∈ Finset.Icc (-(K_max : ℤ)) K_max, ⋃ a2 ∈ Finset.Icc (-(K_max : ℤ)) K_max,
              if a1 ≠ 0 ∨ a2 ≠ 0 then
                {α | |(a2 : ℝ) * (convQ α t : ℝ) - (a1 : ℝ) * Nat.cast (convQPrev α t)| < δ' * (convQ α t : ℝ)}
              else ∅) := by
        ext α; simp only [badRatioSet, Irrational, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_range, not_exists, Set.mem_union, Set.mem_iUnion, Finset.mem_Icc, exists_prop, abs_le]
        constructor
        · rintro ⟨h1, h2, h3 | ⟨a1, a2, hne, ha1, ha2, hlt⟩⟩
          · exact ⟨⟨h1, h2⟩, Or.inl h3⟩
          · exact ⟨⟨h1, h2⟩, Or.inr ⟨a1, ha1, a2, ha2, by simp [hne, hlt]⟩⟩
        · rintro ⟨⟨h1, h2⟩, h3 | ⟨a1, ha1, a2, ha2, hmem⟩⟩
          · exact ⟨h1, h2, Or.inl h3⟩
          · by_cases hne : a1 ≠ 0 ∨ a2 ≠ 0
            · simp only [hne, ↓reduceIte, Set.mem_ofPred_eq] at hmem; exact ⟨h1, h2, Or.inr ⟨a1, a2, hne, ha1, ha2, hmem⟩⟩
            · simp [hne] at hmem
      rw [heq]
      refine (measurableSet_Ioo.inter (MeasurableSet.compl (Set.countable_range _).measurableSet)).inter ?_
      refine (measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit (t - 1)))).union ?_
      refine Finset.measurableSet_biUnion _ fun a1 _ => Finset.measurableSet_biUnion _ fun a2 _ => ?_
      split_ifs
      · exact measurableSet_lt (((measurable_const.mul hq_r).sub (measurable_const.mul hqp_r)).abs) (measurable_const.mul hq_r)
      · exact MeasurableSet.empty
    have h0_mem1 : (0 : ℤ) ∈ S_1 := by simp [S_1]
    have h0_memb : (0 : ℤ) ∈ S_b := by simp [S_b]
    have hn_pos_n : 0 < n := by omega
    have h1d_int : ∀ w ∈ W_all, ∀ r ∈ Finset.range (L + 1),
        ∫ α in Ioo (0 : ℝ) 1,
          (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
          (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0) ≤
        48 * δ_b * (∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) +
          4 * (S_1.card : ℝ) * 2 * (64 * Q / (δ' * (n : ℝ))) := fun w hw r hr => by
      have hrL : r ≤ L := by have := Finset.mem_range.mp hr; omega
      have hterm : ∀ sh : ℝ,
          ∫ α in Ioo (0 : ℝ) 1,
            (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
            (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then
              (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)) - sh)).re else 0) ≤
          12 * δ_b * (∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) +
            (S_1.card : ℝ) * 2 * (64 * Q / (δ' * (n : ℝ))) := fun sh => by
        let G : ℤ → ℝ → ℂ := fun k α =>
          (if (convQ α (j - r) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
          (if α ∉ badRatioSet (j - r) K_max B_r δ' then (1 : ℝ) else 0 : ℂ) *
          (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 : ℂ) *
          eChar 0 ((n : ℝ) * convTheta α (j - r - 1)) * eChar k ((n : ℝ) * convTheta α (j - r))
        have hi_G : ∀ k ∈ S_1, IntegrableOn (fun α => ((c_1 k * eChar k (-sh)) * G k α).re) (Ioo (0 : ℝ) 1) volume := fun k hk => by
          have hm_q : Measurable (fun α => (if (convQ α (j - r) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)) :=
            Measurable.ite (measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ _)) measurable_const) measurable_const measurable_const
          have hm_b : Measurable (fun α => (if α ∉ badRatioSet (j - r) K_max B_r δ' then (1 : ℝ) else 0 : ℂ)) :=
            Measurable.ite (hm_br r hrL).compl measurable_const measurable_const
          have hm_w : Measurable (fun α => (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 : ℂ)) :=
            Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage (measurable_gaussMap.iterate _)) measurable_const measurable_const
          have hm_e0 : Measurable (fun α => eChar 0 ((n : ℝ) * convTheta α (j - r - 1))) :=
            (eChar_continuous 0).measurable.comp (measurable_const.mul (measurable_convTheta _))
          have hm_ek : Measurable (fun α => eChar k ((n : ℝ) * convTheta α (j - r))) :=
            (eChar_continuous k).measurable.comp (measurable_const.mul (measurable_convTheta _))
          have hm_G : Measurable (G k) := (((hm_q.mul hm_b).mul hm_w).mul hm_e0).mul hm_ek
          have hm : Measurable (fun α => ((c_1 k * eChar k (-sh)) * G k α).re) :=
            Complex.continuous_re.measurable.comp (measurable_const.mul hm_G)
          exact Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs]
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, norm_mul, eChar_norm, mul_one]
            have hGbd : ‖G k α‖ ≤ 1 := by
              dsimp [G]; simp only [norm_mul, eChar_norm, mul_one]
              exact mul_le_one₀ (mul_le_one₀ (by split_ifs <;> norm_num) (norm_nonneg _) (by split_ifs <;> norm_num))
                (norm_nonneg _) (by split_ifs <;> norm_num)
            exact (mul_le_mul (hc1_bd k hk) hGbd (norm_nonneg _) (by norm_num)).trans_eq (mul_one 2))
        have hrew : (fun α => (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
            (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then
              (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)) - sh)).re else 0)) =
            fun α => ∑ k ∈ S_1, ((c_1 k * eChar k (-sh)) * G k α).re := funext fun α => by
          rw [← Complex.re_sum]
          have hfe : ∀ k : ℤ, eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)) - sh) =
              eChar k (-sh) * eChar k ((n : ℝ) * convTheta α (j - r)) := fun k => by
            have hfe_eq : eChar k (Int.fract ((n : ℝ) * convTheta α (j - r))) = eChar k ((n : ℝ) * convTheta α (j - r)) := by
              have hfl : (n : ℝ) * convTheta α (j - r) =
                  Int.fract ((n : ℝ) * convTheta α (j - r)) + (⌊(n : ℝ) * convTheta α (j - r)⌋ : ℝ) :=
                (Int.fract_add_floor _).symm
              conv_rhs => rw [hfl]
              exact (eChar_add_int k _ _).symm
            rw [sub_eq_add_neg, eChar_add, mul_comm, hfe_eq]
          by_cases h1 : gaussMap^[j - L] α ∈ cylSet w <;>
          by_cases h2 : (convQ α (j - r) : ℝ) ≤ Q <;>
          by_cases h3 : α ∉ badRatioSet (j - r) K_max B_r δ'
          · simp only [h1, h2, h3, and_self, not_false_eq_true, ↓reduceIte, Complex.ofReal_one, one_mul, mul_one, G, eChar_zero]
            congr 1; exact Finset.sum_congr rfl fun k _ => by rw [hfe k]; ring
          · simp only [h1, h2, h3, and_false, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re, G]
          · simp only [h1, h2, h3, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re, G]
          · simp only [h1, h2, h3, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re, G]
          · simp only [h1, h2, h3, and_self, not_false_eq_true, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, Complex.zero_re, G]
          · simp only [h1, h2, h3, and_false, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, Complex.zero_re, G]
          · simp only [h1, h2, h3, false_and, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, Complex.zero_re, G]
          · simp only [h1, h2, h3, false_and, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, Complex.zero_re, G]
        rw [hrew, integral_finsetSum S_1 hi_G, ← Finset.add_sum_erase _ _ h0_mem1]
        have h0_le : ∫ α in Ioo (0 : ℝ) 1, ((c_1 0 * eChar 0 (-sh)) * G 0 α).re ≤
            12 * δ_b * ∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on (hi_G 0 h0_mem1)
            ((Integrable.of_bound (Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage
              (measurable_gaussMap.iterate _)) measurable_const measurable_const).aestronglyMeasurable 1
              (Eventually.of_forall fun α => by split_ifs <;> norm_num)).const_mul _)
            measurableSet_Ioo fun α _ => by
              dsimp [G]; rw [hc1_0, eChar_zero, eChar_zero, eChar_zero, mul_one, mul_one, mul_one]
              by_cases h1 : gaussMap^[j - L] α ∈ cylSet w <;>
              by_cases h2 : (convQ α (j - r) : ℝ) ≤ Q <;>
              by_cases h3 : α ∉ badRatioSet (j - r) K_max B_r δ'
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]; linarith
              · simp [h1, h2, h3]; linarith
              · simp [h1, h2, h3]; linarith
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
        have hnz_le : ∑ k ∈ S_1.erase 0, ∫ α in Ioo (0 : ℝ) 1, ((c_1 k * eChar k (-sh)) * G k α).re ≤
            (S_1.card : ℝ) * 2 * (64 * Q / (δ' * (n : ℝ))) := by
          calc _ ≤ ∑ k ∈ S_1.erase 0, 2 * (64 * Q / (δ' * (n : ℝ))) := Finset.sum_le_sum fun k hk => by
                have hk_ne : k ≠ 0 := Finset.ne_of_mem_erase hk
                have hk_mem := Finset.mem_of_mem_erase hk
                have hk_abs : |k| ≤ (K_max : ℤ) := by
                  have ⟨hl, hh⟩ := Finset.mem_Icc.mp hk_mem
                  have : K_1 ≤ K_max := le_max_right _ _
                  rw [abs_le]; omega
                have hosc := cyl_split_weight_osc (j := j) (r := r) (L := L) (D := D) (n := n)
                  hQ1 hδ'_pos hn_pos_n (by omega) hrL (by omega) (hW_pos w hw).1 (hW_pos w hw).2
                  (K_b := K_max) (B_r := B_r) (k₁ := 0) (k₂ := k) (by simp) hk_abs (Or.inr hk_ne) (fun _ => rfl)
                have hi_c : IntegrableOn (fun α => (c_1 k * eChar k (-sh)) * G k α) (Ioo (0 : ℝ) 1) volume := by
                  have hm_q : Measurable (fun α => (if (convQ α (j - r) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)) :=
                    Measurable.ite (measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ _)) measurable_const) measurable_const measurable_const
                  have hm_b : Measurable (fun α => (if α ∉ badRatioSet (j - r) K_max B_r δ' then (1 : ℝ) else 0 : ℂ)) :=
                    Measurable.ite (hm_br r hrL).compl measurable_const measurable_const
                  have hm_w : Measurable (fun α => (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 : ℂ)) :=
                    Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage (measurable_gaussMap.iterate _)) measurable_const measurable_const
                  have hm_e0 : Measurable (fun α => eChar 0 ((n : ℝ) * convTheta α (j - r - 1))) :=
                    (eChar_continuous 0).measurable.comp (measurable_const.mul (measurable_convTheta _))
                  have hm_ek : Measurable (fun α => eChar k ((n : ℝ) * convTheta α (j - r))) :=
                    (eChar_continuous k).measurable.comp (measurable_const.mul (measurable_convTheta _))
                  have hm_c : Measurable (fun α => (c_1 k * eChar k (-sh)) * G k α) :=
                    measurable_const.mul ((((hm_q.mul hm_b).mul hm_w).mul hm_e0).mul hm_ek)
                  exact Integrable.of_bound hm_c.aestronglyMeasurable 2
                    (Eventually.of_forall fun α => by
                      rw [norm_mul, norm_mul, eChar_norm, mul_one]
                      exact (mul_le_mul (hc1_bd k hk_mem) (by dsimp [G]; simp only [norm_mul, eChar_norm, mul_one]; exact mul_le_one₀ (mul_le_one₀ (by split_ifs <;> norm_num) (norm_nonneg _) (by split_ifs <;> norm_num)) (norm_nonneg _) (by split_ifs <;> norm_num)) (norm_nonneg _) (by norm_num)).trans_eq (mul_one 2))
                calc ∫ α in Ioo (0 : ℝ) 1, ((c_1 k * eChar k (-sh)) * G k α).re
                    = (∫ α in Ioo (0 : ℝ) 1, (c_1 k * eChar k (-sh)) * G k α).re := by simpa using integral_re hi_c
                  _ ≤ ‖∫ α in Ioo (0 : ℝ) 1, (c_1 k * eChar k (-sh)) * G k α‖ := Complex.re_le_norm _
                  _ = ‖c_1 k * eChar k (-sh)‖ * ‖∫ α in Ioo (0 : ℝ) 1, G k α‖ := by rw [integral_const_mul, norm_mul]
                  _ ≤ 2 * (64 * Q / (δ' * (n : ℝ))) := mul_le_mul
                      (by rw [norm_mul, eChar_norm, mul_one]; exact hc1_bd k hk_mem) hosc (norm_nonneg _) (by norm_num)
            _ = ((S_1.erase 0).card : ℝ) * (2 * (64 * Q / (δ' * (n : ℝ)))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (S_1.card : ℝ) * 2 * (64 * Q / (δ' * (n : ℝ))) := by
                have hc : ((S_1.erase 0).card : ℝ) ≤ (S_1.card : ℝ) := by exact_mod_cast Finset.card_erase_le
                have hnn : 0 ≤ 64 * Q / (δ' * (n : ℝ)) := by positivity
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 2)) hnn
        exact add_le_add h0_le hnz_le
      have h1 := hterm 0; have h2 := hterm (4 / 10); have h3 := hterm (9 / 10)
      have h4 := hterm (4 * cylMap (w.drop (L - r)) (1 / 2))
      have hi_sh : ∀ sh : ℝ, IntegrableOn (fun α =>
          (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
          (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then
            (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)) - sh)).re else 0)) (Ioo (0 : ℝ) 1) volume := fun sh =>
        Integrable.of_bound ((Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage (measurable_gaussMap.iterate _)) measurable_const measurable_const).mul
          (Measurable.ite ((measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ _)) measurable_const).inter (hm_br r hrL).compl)
            (Complex.continuous_re.measurable.comp (Finset.measurable_sum S_1 fun k _ =>
              measurable_const.mul ((eChar_continuous k).measurable.comp ((measurable_fract.comp (measurable_const.mul (measurable_convTheta _))).sub measurable_const))))
            measurable_const)).aestronglyMeasurable ((S_1.card : ℝ) * 2) (Eventually.of_forall fun α => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by split_ifs <;> norm_num)]
          refine (mul_le_of_le_one_left (abs_nonneg _) (by split_ifs <;> norm_num)).trans ?_
          split_ifs
          · refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
            exact (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun k hk => by
              rw [norm_mul, eChar_norm, mul_one]; exact hc1_bd k hk).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
          · exact by simp only [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (by norm_num))
      have hsp : (fun α => (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
          (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0)) =
          fun α => ((if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
            (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then
              (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)) - 0)).re else 0) +
            (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
            (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then
              (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)) - 4 / 10)).re else 0)) +
            ((if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
            (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then
              (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)) - 9 / 10)).re else 0) +
            (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
            (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then
              (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)) - 4 * cylMap (w.drop (L - r)) (1 / 2))).re else 0)) :=
        funext fun α => by
          dsimp [U_1d]
          by_cases h1 : gaussMap^[j - L] α ∈ cylSet w <;>
          by_cases h2 : (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ'
          · simp only [h1, h2.1, h2.2, and_self, not_false_eq_true, ↓reduceIte, one_mul, sub_zero, add_assoc]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
      rw [hsp]
      have hia12 := integral_add (hi_sh 0) (hi_sh (4 / 10))
      have hia34 := integral_add (hi_sh (9 / 10)) (hi_sh (4 * cylMap (w.drop (L - r)) (1 / 2)))
      have hia1234 := integral_add ((hi_sh 0).add (hi_sh (4 / 10))) ((hi_sh (9 / 10)).add (hi_sh (4 * cylMap (w.drop (L - r)) (1 / 2))))
      dsimp only [Pi.add_apply] at hia1234
      rw [hia1234, hia12, hia34]
      linarith
    have h2d_int : ∀ w ∈ W_all, ∀ r ∈ Finset.range L, ∀ m ∈ Finset.range 4,
        ∫ α in Ioo (0 : ℝ) 1,
          (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
          (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0) ≤
        16 * δ_b * (∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) +
          (S_b.card : ℝ) ^ 2 * 4 * (64 * Q / (δ' * (n : ℝ))) := fun w hw r hr m hm => by
      have hrL : r < L := Finset.mem_range.mp hr
      let G2 : ℤ × ℤ → ℝ → ℂ := fun p α =>
        (if (convQ α (j - r) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        (if α ∉ badRatioSet (j - r) K_max B_r δ' then (1 : ℝ) else 0 : ℂ) *
        (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 : ℂ) *
        eChar p.1 ((n : ℝ) * convTheta α (j - r - 1)) * eChar p.2 ((n : ℝ) * convTheta α (j - r))
      have hi_G2 : ∀ p ∈ S_b ×ˢ S_b, IntegrableOn (fun α => ((2 * c2 w r m p.1 p.2) * G2 p α).re) (Ioo (0 : ℝ) 1) volume := fun p hp => by
        have ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        have hm2 : Measurable (fun α => ((2 * c2 w r m p.1 p.2) * G2 p α).re) :=
          Complex.continuous_re.measurable.comp (measurable_const.mul
            ((((Measurable.ite (measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ _)) measurable_const) measurable_const measurable_const).mul
              (Measurable.ite (hm_br r hrL.le).compl measurable_const measurable_const)).mul
              (Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage (measurable_gaussMap.iterate _)) measurable_const measurable_const)).mul
              ((eChar_continuous p.1).measurable.comp (measurable_const.mul (measurable_convTheta _))) |>.mul
              ((eChar_continuous p.2).measurable.comp (measurable_const.mul (measurable_convTheta _)))))
        exact Integrable.of_bound hm2.aestronglyMeasurable 4 (Eventually.of_forall fun α => by
          rw [Real.norm_eq_abs]; refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          have hbd := hc2_bd w r m p.1 hp1 p.2 hp2
          have hGbd : ‖G2 p α‖ ≤ 1 := by
            dsimp [G2]; simp only [norm_mul, eChar_norm, mul_one]
            exact mul_le_one₀ (mul_le_one₀ (by split_ifs <;> norm_num) (norm_nonneg _) (by split_ifs <;> norm_num))
              (norm_nonneg _) (by split_ifs <;> norm_num)
          exact (mul_le_mul (by linarith) hGbd (norm_nonneg _) (by norm_num)).trans_eq (mul_one 4))
      have hrew : (fun α => (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
          (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0)) =
          fun α => ∑ p ∈ S_b ×ˢ S_b, ((2 * c2 w r m p.1 p.2) * G2 p α).re := funext fun α => by
        rw [← Complex.re_sum, Finset.sum_product]
        by_cases h1 : gaussMap^[j - L] α ∈ cylSet w <;>
        by_cases h2 : (convQ α (j - r) : ℝ) ≤ Q <;>
        by_cases h3 : α ∉ badRatioSet (j - r) K_max B_r δ'
        · simp only [h1, h2, h3, and_self, not_false_eq_true, ↓reduceIte, Complex.ofReal_one, one_mul, mul_one, U_2d, G2]
          rw [show 2 * (∑ k₁ ∈ S_b, ∑ k₂ ∈ S_b, c2 w r m k₁ k₂ * eChar k₁ ((n : ℝ) * convTheta α (j - r - 1)) * eChar k₂ ((n : ℝ) * convTheta α (j - r))).re =
            (2 * ∑ k₁ ∈ S_b, ∑ k₂ ∈ S_b, c2 w r m k₁ k₂ * eChar k₁ ((n : ℝ) * convTheta α (j - r - 1)) * eChar k₂ ((n : ℝ) * convTheta α (j - r))).re by
              rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]]
          congr 1; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
        · simp only [h1, h2, h3, and_false, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re, G2]
        · simp only [h1, h2, h3, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re, G2]
        · simp only [h1, h2, h3, false_and, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re, G2]
        · simp only [h1, h2, h3, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, Complex.zero_re, G2]
        · simp only [h1, h2, h3, and_false, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, Complex.zero_re, G2]
        · simp only [h1, h2, h3, false_and, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, Complex.zero_re, G2]
        · simp only [h1, h2, h3, false_and, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, Complex.zero_re, G2]
      have h00_mem : ((0 : ℤ), (0 : ℤ)) ∈ S_b ×ˢ S_b := Finset.mem_product.mpr ⟨h0_memb, h0_memb⟩
      rw [hrew, integral_finsetSum (S_b ×ˢ S_b) hi_G2, ← Finset.add_sum_erase _ _ h00_mem]
      have h00_le : ∫ α in Ioo (0 : ℝ) 1, ((2 * c2 w r m 0 0) * G2 (0, 0) α).re ≤
          16 * δ_b * ∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hi_G2 (0, 0) h00_mem)
          ((Integrable.of_bound (Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage
            (measurable_gaussMap.iterate _)) measurable_const measurable_const).aestronglyMeasurable 1
            (Eventually.of_forall fun α => by split_ifs <;> norm_num)).const_mul _)
          measurableSet_Ioo fun α _ => by
            dsimp [G2]; rw [eChar_zero, eChar_zero, mul_one, mul_one]
            have h0le := hc2_0le w r m; have h0nn := hc2_0nn w r m
            by_cases h1 : gaussMap^[j - L] α ∈ cylSet w <;>
            by_cases h2 : (convQ α (j - r) : ℝ) ≤ Q <;>
            by_cases h3 : α ∉ badRatioSet (j - r) K_max B_r δ' <;>
              simp [h1, h2, h3, show (2 * c2 w r m 0 0).re = 2 * (c2 w r m 0 0).re by
                rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]] <;> linarith
      have hnz_le : ∑ p ∈ (S_b ×ˢ S_b).erase (0, 0), ∫ α in Ioo (0 : ℝ) 1, ((2 * c2 w r m p.1 p.2) * G2 p α).re ≤
          (S_b.card : ℝ) ^ 2 * 4 * (64 * Q / (δ' * (n : ℝ))) := by
        calc _ ≤ ∑ _ ∈ (S_b ×ˢ S_b).erase (0, 0), 4 * (64 * Q / (δ' * (n : ℝ))) := Finset.sum_le_sum fun p hp => by
              have hp_ne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
                have := Finset.ne_of_mem_erase hp; by_contra h; push Not at h; exact this (Prod.ext h.1 h.2)
              have ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_of_mem_erase hp)
              have hk1 : |p.1| ≤ (K_max : ℤ) := by have ⟨hl, hh⟩ := Finset.mem_Icc.mp hp1; have : K_b ≤ K_max := le_max_left _ _; rw [abs_le]; omega
              have hk2 : |p.2| ≤ (K_max : ℤ) := by have ⟨hl, hh⟩ := Finset.mem_Icc.mp hp2; have : K_b ≤ K_max := le_max_left _ _; rw [abs_le]; omega
              have hosc := cyl_split_weight_osc (j := j) (r := r) (L := L) (D := D) (n := n)
                hQ1 hδ'_pos hn_pos_n (by omega) hrL.le (by omega) (hW_pos w hw).1 (hW_pos w hw).2
                (K_b := K_max) (B_r := B_r) hk1 hk2 hp_ne (fun h => by omega)
              have hi_c : IntegrableOn (fun α => (2 * c2 w r m p.1 p.2) * G2 p α) (Ioo (0 : ℝ) 1) volume := by
                have hm_q : Measurable (fun α => (if (convQ α (j - r) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)) :=
                  Measurable.ite (measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ _)) measurable_const) measurable_const measurable_const
                have hm_b : Measurable (fun α => (if α ∉ badRatioSet (j - r) K_max B_r δ' then (1 : ℝ) else 0 : ℂ)) :=
                  Measurable.ite (hm_br r hrL.le).compl measurable_const measurable_const
                have hm_w : Measurable (fun α => (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 : ℂ)) :=
                  Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage (measurable_gaussMap.iterate _)) measurable_const measurable_const
                have hm_e1 : Measurable (fun α => eChar p.1 ((n : ℝ) * convTheta α (j - r - 1))) :=
                  (eChar_continuous p.1).measurable.comp (measurable_const.mul (measurable_convTheta _))
                have hm_e2 : Measurable (fun α => eChar p.2 ((n : ℝ) * convTheta α (j - r))) :=
                  (eChar_continuous p.2).measurable.comp (measurable_const.mul (measurable_convTheta _))
                have hm_c : Measurable (fun α => (2 * c2 w r m p.1 p.2) * G2 p α) :=
                  measurable_const.mul ((((hm_q.mul hm_b).mul hm_w).mul hm_e1).mul hm_e2)
                exact Integrable.of_bound hm_c.aestronglyMeasurable 4
                  (Eventually.of_forall fun α => by
                    rw [norm_mul, norm_mul, Complex.norm_ofNat]
                    exact (mul_le_mul (by linarith [hc2_bd w r m p.1 hp1 p.2 hp2])
                      (by dsimp [G2]; simp only [norm_mul, eChar_norm, mul_one]; exact mul_le_one₀ (mul_le_one₀ (by split_ifs <;> norm_num) (norm_nonneg _) (by split_ifs <;> norm_num)) (norm_nonneg _) (by split_ifs <;> norm_num))
                      (norm_nonneg _) (by norm_num)).trans_eq (mul_one 4))
              calc ∫ α in Ioo (0 : ℝ) 1, ((2 * c2 w r m p.1 p.2) * G2 p α).re
                  = (∫ α in Ioo (0 : ℝ) 1, (2 * c2 w r m p.1 p.2) * G2 p α).re := by simpa using integral_re hi_c
                _ ≤ ‖∫ α in Ioo (0 : ℝ) 1, (2 * c2 w r m p.1 p.2) * G2 p α‖ := Complex.re_le_norm _
                _ = ‖2 * c2 w r m p.1 p.2‖ * ‖∫ α in Ioo (0 : ℝ) 1, G2 p α‖ := by rw [integral_const_mul, norm_mul]
                _ ≤ 4 * (64 * Q / (δ' * (n : ℝ))) := mul_le_mul
                    (by rw [norm_mul, Complex.norm_ofNat]; linarith [hc2_bd w r m p.1 hp1 p.2 hp2]) hosc (norm_nonneg _) (by norm_num)
          _ = (((S_b ×ˢ S_b).erase (0, 0)).card : ℝ) * (4 * (64 * Q / (δ' * (n : ℝ)))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (S_b.card : ℝ) ^ 2 * 4 * (64 * Q / (δ' * (n : ℝ))) := by
              have hc : (((S_b ×ˢ S_b).erase (0, 0)).card : ℝ) ≤ (S_b.card : ℝ) ^ 2 := by
                exact_mod_cast (Finset.card_erase_le.trans (by rw [Finset.card_product, sq]))
              have hnn : 0 ≤ 64 * Q / (δ' * (n : ℝ)) := by positivity
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 4)) hnn
      exact add_le_add h00_le hnz_le
    have hi_U1d : ∀ w ∈ W_all, ∀ r ∈ Finset.range (L + 1), IntegrableOn (fun α =>
        (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
        (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0)) (Ioo (0 : ℝ) 1) volume :=
      fun w hw r hr => Integrable.of_bound ((Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage (measurable_gaussMap.iterate _)) measurable_const measurable_const).mul
        (Measurable.ite ((measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ _)) measurable_const).inter
          (hm_br r (by have := Finset.mem_range.mp hr; omega)).compl)
          (by
            dsimp [U_1d]
            have hm_s : ∀ sh : ℝ, Measurable (fun α => (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)) - sh)).re) :=
              fun sh => Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun k _ =>
                measurable_const.mul ((eChar_continuous k).measurable.comp ((measurable_fract.comp (measurable_const.mul (measurable_convTheta _))).sub measurable_const)))
            have hm_s0 : Measurable (fun α => (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)))).re) :=
              Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun k _ =>
                measurable_const.mul ((eChar_continuous k).measurable.comp (measurable_fract.comp (measurable_const.mul (measurable_convTheta _)))))
            exact ((hm_s0.add (hm_s (4 / 10))).add (hm_s (9 / 10))).add (hm_s (4 * cylMap (w.drop (L - r)) (1 / 2))))
          measurable_const)).aestronglyMeasurable (8 * (S_1.card : ℝ)) (Eventually.of_forall fun α => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by split_ifs <;> norm_num)]
        refine (mul_le_of_le_one_left (abs_nonneg _) (by split_ifs <;> norm_num)).trans ?_
        split_ifs
        · have hb1 : ∀ sh : ℝ, |(∑ k ∈ S_1, c_1 k * eChar k sh).re| ≤ 2 * (S_1.card : ℝ) := fun sh =>
            (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun k hk => by
              rw [norm_mul, eChar_norm, mul_one]; exact hc1_bd k hk).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)))
          dsimp [U_1d]
          set v := Int.fract ((n : ℝ) * convTheta α (j - r))
          set αw := cylMap (w.drop (L - r)) (1 / 2)
          have t1 := hb1 v
          have t2 := hb1 (v - 4 / 10)
          have t3 := hb1 (v - 9 / 10)
          have t4 := hb1 (v - 4 * αw)
          have a1 := abs_add_le ((∑ k ∈ S_1, c_1 k * eChar k v).re + (∑ k ∈ S_1, c_1 k * eChar k (v - 4 / 10)).re + (∑ k ∈ S_1, c_1 k * eChar k (v - 9 / 10)).re) (∑ k ∈ S_1, c_1 k * eChar k (v - 4 * αw)).re
          have a2 := abs_add_le ((∑ k ∈ S_1, c_1 k * eChar k v).re + (∑ k ∈ S_1, c_1 k * eChar k (v - 4 / 10)).re) (∑ k ∈ S_1, c_1 k * eChar k (v - 9 / 10)).re
          have a3 := abs_add_le (∑ k ∈ S_1, c_1 k * eChar k v).re (∑ k ∈ S_1, c_1 k * eChar k (v - 4 / 10)).re
          linarith
        · exact by simp only [abs_zero]; exact mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hi_U2d : ∀ w ∈ W_all, ∀ r ∈ Finset.range L, ∀ m ∈ Finset.range 4, IntegrableOn (fun α =>
        (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
        (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0)) (Ioo (0 : ℝ) 1) volume :=
      fun w hw r hr m _ => Integrable.of_bound ((Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage (measurable_gaussMap.iterate _)) measurable_const measurable_const).mul
        (Measurable.ite ((measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ _)) measurable_const).inter
          (hm_br r (by have := Finset.mem_range.mp hr; omega)).compl)
          (measurable_const.mul (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ =>
            (measurable_const.mul ((eChar_continuous k₁).measurable.comp (measurable_const.mul (measurable_convTheta _)))).mul
              ((eChar_continuous k₂).measurable.comp (measurable_const.mul (measurable_convTheta _))))))
          measurable_const)).aestronglyMeasurable (4 * (S_b.card : ℝ) ^ 2) (Eventually.of_forall fun α => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1_le : |if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0| ≤ 1 := by
          by_cases hw_m : gaussMap^[j - L] α ∈ cylSet w <;> simp [hw_m]
        have h2_le : |if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0| ≤
            4 * (S_b.card : ℝ) ^ 2 := by
          by_cases hc : (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ'
          · rw [if_pos hc]; dsimp [U_2d]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hbd : |(∑ k₁ ∈ S_b, ∑ k₂ ∈ S_b,
                c2 w r m k₁ k₂ * eChar k₁ ((n : ℝ) * convTheta α (j - r - 1)) * eChar k₂ ((n : ℝ) * convTheta α (j - r))).re| ≤
                (S_b.card : ℝ) * ((S_b.card : ℝ) * 2) := by
              refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
              refine (Finset.sum_le_sum (g := fun _ => (S_b.card : ℝ) * 2) fun k₁ hk₁ => ?_).trans_eq
                (by rw [Finset.sum_const, nsmul_eq_mul])
              refine (norm_sum_le _ _).trans ?_
              refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun k₂ hk₂ => ?_).trans_eq
                (by rw [Finset.sum_const, nsmul_eq_mul])
              rw [norm_mul, norm_mul, eChar_norm, eChar_norm, mul_one, mul_one]
              exact hc2_bd w r m k₁ hk₁ k₂ hk₂
            have heq : 2 * ((S_b.card : ℝ) * ((S_b.card : ℝ) * 2)) = 4 * (S_b.card : ℝ) ^ 2 := by ring
            linarith
          · rw [if_neg hc, abs_zero]; exact mul_nonneg (by norm_num) (sq_nonneg _)
        exact (mul_le_mul h1_le h2_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hU_int_le : ∫ α in Ioo (0 : ℝ) 1, U_tot α ≤ 112 * ((L : ℝ) + 1) * δ_b + C_osc / (Real.log (n : ℝ)) ^ 4 := by
      have hi_ind_w : ∀ w ∈ W_all, IntegrableOn (fun α => if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) (Ioo (0 : ℝ) 1) volume :=
        fun w hw => Integrable.of_bound (Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage (measurable_gaussMap.iterate _))
          measurable_const measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun α => by split_ifs <;> norm_num)
      have heq_f : ∀ α, U_tot α = ∑ w ∈ W_all,
            ((∑ r ∈ Finset.range (L + 1), (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
                (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0)) +
              (∑ r ∈ Finset.range L, ∑ m ∈ Finset.range 4, (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
                (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0))) :=
          fun α => Finset.sum_congr rfl fun w _ => by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      have hi_U1s : ∀ w ∈ W_all, IntegrableOn (fun α => ∑ r ∈ Finset.range (L + 1),
          (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
          (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0)) (Ioo (0 : ℝ) 1) volume :=
        fun w hw => integrable_finsetSum (Finset.range (L + 1)) fun r hr => hi_U1d w hw r hr
      have hi_U2s : ∀ w ∈ W_all, IntegrableOn (fun α => ∑ r ∈ Finset.range L, ∑ m ∈ Finset.range 4,
          (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
          (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0)) (Ioo (0 : ℝ) 1) volume :=
        fun w hw => integrable_finsetSum (Finset.range L) fun r hr => integrable_finsetSum (Finset.range 4) fun m hm => hi_U2d w hw r hr m hm
      have hrew_U : ∫ α in Ioo (0 : ℝ) 1, U_tot α =
          ∑ w ∈ W_all, ((∑ r ∈ Finset.range (L + 1), ∫ α in Ioo (0 : ℝ) 1,
              (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
              (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0)) +
            (∑ r ∈ Finset.range L, ∑ m ∈ Finset.range 4, ∫ α in Ioo (0 : ℝ) 1,
              (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
              (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0))) := by
        simp_rw [heq_f]
        have hi_ws : ∀ w ∈ W_all, IntegrableOn (fun α =>
            (∑ r ∈ Finset.range (L + 1), (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
              (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0)) +
            (∑ r ∈ Finset.range L, ∑ m ∈ Finset.range 4, (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
              (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0))) (Ioo (0 : ℝ) 1) volume :=
          fun w hw => (hi_U1s w hw).add (hi_U2s w hw)
        rw [integral_finsetSum W_all hi_ws]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hia := integral_add (hi_U1s w hw) (hi_U2s w hw)
        rw [hia, integral_finsetSum (Finset.range (L + 1)) fun r hr => hi_U1d w hw r hr,
          integral_finsetSum (Finset.range L) fun r hr => integrable_finsetSum (Finset.range 4) fun m hm => hi_U2d w hw r hr m hm]
        congr 1; exact Finset.sum_congr rfl fun r hr => integral_finsetSum (Finset.range 4) fun m hm => hi_U2d w hw r hr m hm
      rw [hrew_U]
      calc _ ≤ ∑ w ∈ W_all, (112 * ((L : ℝ) + 1) * δ_b * (∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) +
              (4 * ((L : ℝ) + 1) * (S_1.card : ℝ) * 2 + 4 * (L : ℝ) * (S_b.card : ℝ) ^ 2 * 4) * (64 * Q / (δ' * (n : ℝ)))) :=
            Finset.sum_le_sum fun w hw => by
              have h1 := (Finset.sum_le_sum fun r hr => h1d_int w hw r hr).trans_eq
                (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one])
              have h2 := (Finset.sum_le_sum fun r hr => (Finset.sum_le_sum fun m hm => h2d_int w hw r hr m hm).trans_eq
                (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans_eq
                (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
              have hnn_iw : 0 ≤ ∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0 :=
                setIntegral_nonneg measurableSet_Ioo fun _ _ => by split_ifs <;> norm_num
              have h1' : (∑ r ∈ Finset.range (L + 1), ∫ α in Ioo (0 : ℝ) 1,
                  (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
                  (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0)) ≤
                  48 * ((L : ℝ) + 1) * δ_b * (∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) +
                  4 * ((L : ℝ) + 1) * (S_1.card : ℝ) * 2 * (64 * Q / (δ' * (n : ℝ))) := by linarith
              have h2' : (∑ r ∈ Finset.range L, ∑ m ∈ Finset.range 4, ∫ α in Ioo (0 : ℝ) 1,
                  (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
                  (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0)) ≤
                  64 * ((L : ℝ) + 1) * δ_b * (∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) +
                  4 * (L : ℝ) * (S_b.card : ℝ) ^ 2 * 4 * (64 * Q / (δ' * (n : ℝ))) := by
                have hL_le : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
                have h64 : 64 * (L : ℝ) * δ_b * (∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) ≤
                    64 * ((L : ℝ) + 1) * δ_b * (∫ α in Ioo (0 : ℝ) 1, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hδb.le) hnn_iw
                linarith
              linarith
        _ = 112 * ((L : ℝ) + 1) * δ_b * (∫ α in Ioo (0 : ℝ) 1, ∑ w ∈ W_all, if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) +
              C_osc / (Real.log (n : ℝ)) ^ 4 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← integral_finsetSum W_all hi_ind_w, Finset.sum_const, nsmul_eq_mul]
            congr 1; dsimp [C_osc, Q]; field_simp [(Nat.cast_pos.mpr hn_pos_n).ne', hδ'_pos.ne']
        _ ≤ 112 * ((L : ℝ) + 1) * δ_b + C_osc / (Real.log (n : ℝ)) ^ 4 := by
            have hle1 : ∫ α in Ioo (0 : ℝ) 1, ∑ w ∈ W_all, (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) ≤ 1 := by
              calc _ ≤ ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) :=
                    setIntegral_mono_on (integrable_finsetSum W_all hi_ind_w) (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo]))
                      measurableSet_Ioo fun α _ => hsum_ind_le1 α
                _ = 1 := by rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]; norm_num
            exact add_le_add_left (mul_le_of_le_one_right (by positivity) hle1) _
    let B_j : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      (∀ t ∈ Finset.Icc (j - L) (j + D), cfDigit α t ≤ M₀) ∧
      let w := List.ofFn fun i : Fin (L + 1 + D) => cfDigit α (j - L + i.1)
      isBadXY L δ_b (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
        (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1)))}
    have hsub : B_j ⊆ E_Q ∪ E_B ∪ {α | 1 ≤ U_tot α} := fun α hα => by
      by_cases hq : α ∈ E_Q; · exact Or.inl (Or.inl hq)
      by_cases hb : α ∈ E_B; · exact Or.inl (Or.inr hb)
      exact Or.inr (hbad_pt α hα.1 hα.2.1 hq hb hα.2.2.1 hα.2.2.2)
    have hmk_U : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | 1 ≤ U_tot α} ≤ ∫ α in Ioo (0 : ℝ) 1, U_tot α := by
      have hm_U : Measurable U_tot := Finset.measurable_sum W_all fun w hw => by
        have hm_ind : Measurable (fun α => if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) :=
          Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage (measurable_gaussMap.iterate _)) measurable_const measurable_const
        have hm_1 : Measurable (fun α => ∑ r ∈ Finset.range (L + 1),
            if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0) :=
          Finset.measurable_sum _ fun r hr => by
            have hm_cond : MeasurableSet {α | (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ'} :=
              (measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ _)) measurable_const).inter
                (hm_br r (by have := Finset.mem_range.mp hr; omega)).compl
            have hm_s : ∀ sh : ℝ, Measurable (fun α => (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)) - sh)).re) :=
              fun sh => Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun k _ =>
                measurable_const.mul ((eChar_continuous k).measurable.comp ((measurable_fract.comp (measurable_const.mul (measurable_convTheta _))).sub measurable_const)))
            have hm_s0 : Measurable (fun α => (∑ k ∈ S_1, c_1 k * eChar k (Int.fract ((n : ℝ) * convTheta α (j - r)))).re) :=
              Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun k _ =>
                measurable_const.mul ((eChar_continuous k).measurable.comp (measurable_fract.comp (measurable_const.mul (measurable_convTheta _)))))
            exact Measurable.ite hm_cond (((hm_s0.add (hm_s (4 / 10))).add (hm_s (9 / 10))).add (hm_s (4 * cylMap (w.drop (L - r)) (1 / 2)))) measurable_const
        have hm_2 : Measurable (fun α => ∑ r ∈ Finset.range L, ∑ m ∈ Finset.range 4,
            if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0) :=
          Finset.measurable_sum _ fun r hr => Finset.measurable_sum _ fun m _ => by
            have hm_cond : MeasurableSet {α | (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ'} :=
              (measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ _)) measurable_const).inter
                (hm_br r (by have := Finset.mem_range.mp hr; omega)).compl
            have hm_2d : Measurable (U_2d w r m) :=
              measurable_const.mul (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ =>
                (measurable_const.mul ((eChar_continuous k₁).measurable.comp (measurable_const.mul (measurable_convTheta _)))).mul
                  ((eChar_continuous k₂).measurable.comp (measurable_const.mul (measurable_convTheta _)))))
            exact Measurable.ite hm_cond hm_2d measurable_const
        exact hm_ind.mul (hm_1.add hm_2)
      have hm_s : MeasurableSet {α : ℝ | 1 ≤ U_tot α} := measurableSet_le measurable_const hm_U
      have hi_U : IntegrableOn U_tot (Ioo (0 : ℝ) 1) volume := by
        have heq_u : ∀ α, U_tot α = ∑ w ∈ W_all,
            ((∑ r ∈ Finset.range (L + 1), (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
                (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_1d w r α else 0)) +
              (∑ r ∈ Finset.range L, ∑ m ∈ Finset.range 4, (if gaussMap^[j - L] α ∈ cylSet w then (1 : ℝ) else 0) *
                (if (convQ α (j - r) : ℝ) ≤ Q ∧ α ∉ badRatioSet (j - r) K_max B_r δ' then U_2d w r m α else 0))) :=
          fun α => Finset.sum_congr rfl fun w _ => by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
        refine (integrable_finsetSum W_all fun w hw =>
          (integrable_finsetSum (Finset.range (L + 1)) fun r hr => hi_U1d w hw r hr).add
            (integrable_finsetSum (Finset.range L) fun r hr => integrable_finsetSum (Finset.range 4) fun m hm => hi_U2d w hw r hr m hm)).congr
          (Eventually.of_forall fun α => (heq_u α).symm)
      calc (volume.restrict (Ioo (0 : ℝ) 1)).real {α | 1 ≤ U_tot α}
          = ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | 1 ≤ U_tot α}).indicator (fun _ => (1 : ℝ)) α := by
            rw [integral_indicator hm_s, setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ ∫ α in Ioo (0 : ℝ) 1, U_tot α :=
            setIntegral_mono_on ((integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).indicator hm_s)
              hi_U measurableSet_Ioo fun α _ => by
                by_cases h1 : 1 ≤ U_tot α
                · rw [Set.indicator_of_mem (show α ∈ {a : ℝ | 1 ≤ U_tot a} from h1)]; exact h1
                · rw [Set.indicator_of_notMem (show α ∉ {a : ℝ | 1 ≤ U_tot a} from h1)]; exact hU_nn α
    have hm1 := (measureReal_mono (μ := volume.restrict (Ioo (0 : ℝ) 1)) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have hm2 := measureReal_union_le (μ := volume.restrict (Ioo (0 : ℝ) 1)) E_Q E_B
    linarith [hE_B_le, hmk_U, hU_int_le]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico L (rLow n)) (fun j => j < L + J₀)]
  have hhead : ∑ j ∈ (Finset.Ico L (rLow n)).filter (fun j => j < L + J₀),
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          (∀ t ∈ Finset.Icc (j - L) (j + D), cfDigit α t ≤ M₀) ∧
          let w := List.ofFn fun i : Fin (L + 1 + D) => cfDigit α (j - L + i.1)
          isBadXY L δ_b (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
            (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1)))} ≤ (J₀ : ℝ) := by
    calc _ ≤ ∑ _ ∈ (Finset.Ico L (rLow n)).filter (fun j => j < L + J₀), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by
            rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num)
      _ = (((Finset.Ico L (rLow n)).filter (fun j => j < L + J₀)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (J₀ : ℝ) := by
          have hsub : (Finset.Ico L (rLow n)).filter (fun j => j < L + J₀) ⊆ Finset.Ico L (L + J₀) :=
            fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1, (Finset.mem_filter.mp hj).2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Ico])
  have htail_sub : (Finset.Ico L (rLow n)).filter (fun j => ¬ j < L + J₀) ⊆ Finset.Ico (L + J₀) (rLow n) :=
    fun j hj => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hj).2; omega, (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2⟩
  have htail : ∑ j ∈ (Finset.Ico L (rLow n)).filter (fun j => ¬ j < L + J₀),
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          (∀ t ∈ Finset.Icc (j - L) (j + D), cfDigit α t ≤ M₀) ∧
          let w := List.ofFn fun i : Fin (L + 1 + D) => cfDigit α (j - L + i.1)
          isBadXY L δ_b (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
            (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1)))} ≤
      (rLow n : ℝ) * (112 * ((L : ℝ) + 1) * δ_b + 3 * ε_b / 4) := by
    calc _ ≤ ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
            (∀ t ∈ Finset.Icc (j - L) (j + D), cfDigit α t ≤ M₀) ∧
            let w := List.ofFn fun i : Fin (L + 1 + D) => cfDigit α (j - L + i.1)
            isBadXY L δ_b (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
              (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1)))} :=
          Finset.sum_le_sum_of_subset_of_nonneg htail_sub fun _ _ _ => measureReal_nonneg
      _ ≤ ∑ _ ∈ Finset.Ico (L + J₀) (rLow n), (112 * ((L : ℝ) + 1) * δ_b + 3 * ε_b / 4) :=
          Finset.sum_le_sum fun j hj => (hper_j j hj).trans (by linarith [hkl, hosc_lt])
      _ = ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (112 * ((L : ℝ) + 1) * δ_b + 3 * ε_b / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (rLow n : ℝ) * (112 * ((L : ℝ) + 1) * δ_b + 3 * ε_b / 4) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by simp [Nat.card_Ico] : (Finset.Ico (L + J₀) (rLow n)).card ≤ rLow n)) (by positivity)
  have hrew : (1 / (rLow n : ℝ)) * ((J₀ : ℝ) + (rLow n : ℝ) * (112 * ((L : ℝ) + 1) * δ_b + 3 * ε_b / 4)) =
      (J₀ : ℝ) / (rLow n : ℝ) + 112 * ((L : ℝ) + 1) * δ_b + 3 * ε_b / 4 := by field_simp [hrLp.ne']; ring
  have htot := mul_le_mul_of_nonneg_left (add_le_add hhead htail) (by positivity : 0 ≤ 1 / (rLow n : ℝ))
  linarith [htot, hrew, hJ0_lt]

private lemma measurableSet_badRatioSet (t K B₀ : ℕ) (δ' : ℝ) : MeasurableSet (badRatioSet t K B₀ δ') := by
  have hq_r : Measurable (fun α => (convQ α t : ℝ)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ t)
  have hqp_r : Measurable (fun α => (Nat.cast (convQPrev α t) : ℝ)) := by
    cases t with
    | zero => change Measurable (fun _ : ℝ => ((0 : ℕ) : ℝ)); exact measurable_const
    | succ k => exact (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ k)
  have heq : badRatioSet t K B₀ δ' =
      (Ioo (0 : ℝ) 1 ∩ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∩
      ({α | (B₀ : ℝ) < (cfDigit α (t - 1) : ℝ)} ∪
        ⋃ a1 ∈ Finset.Icc (-(K : ℤ)) K, ⋃ a2 ∈ Finset.Icc (-(K : ℤ)) K,
          if a1 ≠ 0 ∨ a2 ≠ 0 then
            {α | |(a2 : ℝ) * (convQ α t : ℝ) - (a1 : ℝ) * Nat.cast (convQPrev α t)| < δ' * (convQ α t : ℝ)}
          else ∅) := by
    ext α; simp only [badRatioSet, Irrational, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_range, not_exists, Set.mem_union, Set.mem_iUnion, Finset.mem_Icc, exists_prop, abs_le]
    constructor
    · rintro ⟨h1, h2, h3 | ⟨a1, a2, hne, ha1, ha2, hlt⟩⟩
      · exact ⟨⟨h1, h2⟩, Or.inl h3⟩
      · exact ⟨⟨h1, h2⟩, Or.inr ⟨a1, ha1, a2, ha2, by simp [hne, hlt]⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3 | ⟨a1, ha1, a2, ha2, hmem⟩⟩
      · exact ⟨h1, h2, Or.inl h3⟩
      · by_cases hne : a1 ≠ 0 ∨ a2 ≠ 0
        · simp only [hne, ↓reduceIte, Set.mem_ofPred_eq] at hmem; exact ⟨h1, h2, Or.inr ⟨a1, a2, hne, ha1, ha2, hmem⟩⟩
        · simp [hne] at hmem
  rw [heq]
  refine (measurableSet_Ioo.inter (MeasurableSet.compl (Set.countable_range _).measurableSet)).inter ?_
  refine (measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit (t - 1)))).union ?_
  refine Finset.measurableSet_biUnion _ fun a1 _ => Finset.measurableSet_biUnion _ fun a2 _ => ?_
  split_ifs
  · exact measurableSet_lt (((measurable_const.mul hq_r).sub (measurable_const.mul hqp_r)).abs) (measurable_const.mul hq_r)
  · exact MeasurableSet.empty
open scoped Classical in

private lemma small_nonzero_mode_l2 {L D M₀ K_f B_r J₀ n : ℕ} (hL : 1 ≤ L) (hD : 1 ≤ D)
    {B_p δ' Q : ℝ} (hBp : 0 < B_p) (hδ' : 0 < δ') (hQ : 1 ≤ Q) (hn : 0 < n)
    (hW_all : Finset (List ℕ))
    (hW_pos : ∀ w ∈ hW_all, w.length = L + 1 + D ∧ ∀ d ∈ w, 1 ≤ d)
    (coeff : List ℕ → ℂ) (hcoeff_bd : ∀ w ∈ hW_all, ‖coeff w‖ ≤ B_p)
    {k₁ k₂ : ℤ} (hk1 : |k₁| ≤ K_f) (hk2 : |k₂| ≤ K_f) (hne : k₁ ≠ 0 ∨ k₂ ≠ 0) :
    let h_k : ℝ → ℂ := fun α => ∑ w ∈ hW_all, if α ∈ cylSet w then coeff w else 0
    let Y : ℕ → ℝ → ℂ := fun j α =>
      (if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
      (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
      ((-1 : ℝ) ^ j : ℂ) * h_k (gaussMap^[j - L] α) *
      eChar k₁ ((n : ℝ) * convTheta α (j - 1)) * eChar k₂ ((n : ℝ) * convTheta α j)
    let sep : ℕ := L + D + 2 + 2 * Nat.ceil (Real.log (4 * (K_f : ℝ) / δ' + 1) / Real.log 2) + 4
    ∫ α in Ioo (0 : ℝ) 1, ‖∑ j ∈ Finset.Ico (L + J₀) (rLow n), Y j α‖ ^ 2 ≤
      (rLow n : ℝ) * (2 * (sep : ℝ) + 1) * B_p ^ 2 +
        (rLow n : ℝ) ^ 2 * (hW_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ))) := by
  intro h_k Y sep
  have hW_disj : Set.PairwiseDisjoint (hW_all : Set (List ℕ)) cylSet := fun u hu v hv hne' =>
    cylSet_disjoint_of_ne (hW_pos u hu).2 (hW_pos v hv).2 ((hW_pos u hu).1.trans (hW_pos v hv).1.symm) hne'
  have hhk_bd : ∀ α, ‖h_k α‖ ≤ B_p := fun α => by
    dsimp [h_k]
    by_cases hex : ∃ w ∈ hW_all, α ∈ cylSet w
    · obtain ⟨w0, hw0, hα0⟩ := hex
      rw [Finset.sum_eq_single w0 (fun w hw hne' => if_neg fun hαw =>
        Set.disjoint_left.mp (hW_disj hw hw0 hne') hαw hα0) (fun h => absurd hw0 h), if_pos hα0]
      exact hcoeff_bd w0 hw0
    · push Not at hex; rw [Finset.sum_eq_zero fun w hw => if_neg (hex w hw), norm_zero]; exact hBp.le
  have hhk_m : Measurable h_k := Finset.measurable_sum hW_all fun w hw =>
    Measurable.ite (measurableSet_cylSet (hW_pos w hw).2) measurable_const measurable_const
  have hY_m : ∀ j, Measurable (Y j) := fun j =>
    (((((Measurable.ite (measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ j)) measurable_const) measurable_const measurable_const).mul
      (Measurable.ite (measurableSet_badRatioSet j K_f B_r δ').compl measurable_const measurable_const)).mul
      measurable_const).mul (hhk_m.comp (measurable_gaussMap.iterate (j - L)))).mul
      ((eChar_continuous k₁).measurable.comp (measurable_const.mul (measurable_convTheta (j - 1))))).mul
      ((eChar_continuous k₂).measurable.comp (measurable_const.mul (measurable_convTheta j)))
  have hY_bd : ∀ j α, ‖Y j α‖ ≤ B_p := fun j α => by
    dsimp [Y]; simp only [norm_mul, eChar_norm, mul_one, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖(if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
    have h2 : ‖(if α ∉ badRatioSet j K_f B_r δ' then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
    calc _ ≤ 1 * 1 * B_p := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) (hhk_bd _) (norm_nonneg _) (by norm_num)
      _ = B_p := by ring
  have hsep_pair : ∀ j₁ j₂ : ℕ, L + J₀ ≤ j₁ → j₁ + sep < j₂ →
      ‖∫ α in Ioo (0 : ℝ) 1, Y j₁ α * starRingEnd ℂ (Y j₂ α)‖ ≤
        (hW_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ))) := fun j₁ j₂ hj1 hsep => by
    have hj1_lt : j₁ + D + 1 < j₂ - L := by dsimp [sep] at hsep; omega
    have hq_gap_fac : 4 * (K_f : ℝ) / δ' ≤ (2 : ℝ) ^ ((j₂ - j₁ - 2) / 2) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : Real.log (4 * (K_f : ℝ) / δ' + 1) / Real.log 2 ≤ (((j₂ - j₁ - 2) / 2 : ℕ) : ℝ) := by
        have : Nat.ceil (Real.log (4 * (K_f : ℝ) / δ' + 1) / Real.log 2) ≤ (j₂ - j₁ - 2) / 2 := by
          dsimp [sep] at hsep; omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have h2 := (div_le_iff₀ hlog2).mp h1
      rw [← Real.log_pow] at h2
      have h3 := (Real.log_le_log_iff (by positivity) (by positivity)).mp h2
      linarith
    have hrew : ∫ α in Ioo (0 : ℝ) 1, Y j₁ α * starRingEnd ℂ (Y j₂ α) =
        ∑ w ∈ hW_all, ∫ α in Ioo (0 : ℝ) 1,
          (Y j₁ α * (if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            (if α ∉ badRatioSet j₂ K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
            ((-1 : ℝ) ^ j₂ : ℂ) * (if gaussMap^[j₂ - L] α ∈ cylSet w then starRingEnd ℂ (coeff w) else 0) *
            eChar (-k₁) ((n : ℝ) * convTheta α (j₂ - 1)) * eChar (-k₂) ((n : ℝ) * convTheta α j₂)) := by
      have hi_w : ∀ w ∈ hW_all, IntegrableOn (fun α =>
          Y j₁ α * (if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            (if α ∉ badRatioSet j₂ K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
            ((-1 : ℝ) ^ j₂ : ℂ) * (if gaussMap^[j₂ - L] α ∈ cylSet w then starRingEnd ℂ (coeff w) else 0) *
            eChar (-k₁) ((n : ℝ) * convTheta α (j₂ - 1)) * eChar (-k₂) ((n : ℝ) * convTheta α j₂)) (Ioo (0 : ℝ) 1) volume :=
        fun w hw => Integrable.of_bound
          (((((((hY_m j₁).mul (Measurable.ite (measurableSet_le ((measurable_of_countable (fun a : ℕ => (a : ℝ))).comp (measurable_convQ j₂)) measurable_const) measurable_const measurable_const)).mul
            (Measurable.ite (measurableSet_badRatioSet j₂ K_f B_r δ').compl measurable_const measurable_const)).mul
            measurable_const).mul
            (Measurable.ite ((measurableSet_cylSet (hW_pos w hw).2).preimage (measurable_gaussMap.iterate _)) measurable_const measurable_const)).mul
            ((eChar_continuous (-k₁)).measurable.comp (measurable_const.mul (measurable_convTheta _)))).mul
            ((eChar_continuous (-k₂)).measurable.comp (measurable_const.mul (measurable_convTheta _)))).aestronglyMeasurable
          (B_p ^ 2) (Eventually.of_forall fun α => by
            simp only [norm_mul, eChar_norm, mul_one, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real, Real.norm_eq_abs]
            have h1 := hY_bd j₁ α
            have h2 : ‖(if gaussMap^[j₂ - L] α ∈ cylSet w then starRingEnd ℂ (coeff w) else 0)‖ ≤ B_p := by
              by_cases hc : gaussMap^[j₂ - L] α ∈ cylSet w
              · simp only [hc, ↓reduceIte, Complex.norm_conj]; exact hcoeff_bd w hw
              · simp only [hc, ↓reduceIte, norm_zero]; exact hBp.le
            have h3 : ‖(if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
            have h4 : ‖(if α ∉ badRatioSet j₂ K_f B_r δ' then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
            rw [sq]
            have h13 : ‖Y j₁ α‖ * ‖(if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ≤ B_p := by
              have := mul_le_mul h1 h3 (norm_nonneg _) hBp.le; linarith
            have h134 : ‖Y j₁ α‖ * ‖(if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ *
                ‖(if α ∉ badRatioSet j₂ K_f B_r δ' then (1 : ℝ) else 0 : ℂ)‖ ≤ B_p := by
              have := mul_le_mul h13 h4 (norm_nonneg _) hBp.le; linarith
            exact mul_le_mul h134 h2 (norm_nonneg _) hBp.le)
      rw [← integral_finsetSum hW_all hi_w]
      refine setIntegral_congr_fun measurableSet_Ioo fun α _ => ?_
      have he_c : ∀ (k : ℤ) (t : ℝ), starRingEnd ℂ (eChar k t) = eChar (-k) t := fun k t => by
        simp only [eChar, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat, Int.cast_neg]
        congr 1; ring
      dsimp [Y, h_k]; rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_sum, he_c, he_c]
      have hcr : ∀ p : Prop, ∀ [Decidable p], starRingEnd ℂ (if p then (1 : ℂ) else 0) = (if p then (1 : ℂ) else 0) := by
        intro p _; split_ifs <;> simp
      have hcsgn : starRingEnd ℂ ((-1 : ℝ) ^ j₂ : ℂ) = ((-1 : ℝ) ^ j₂ : ℂ) := by simp
      rw [hcr, hcr, hcsgn]
      simp_rw [apply_ite (starRingEnd ℂ), map_zero]
      have hpull : ∀ (A B C D : ℂ) (f : List ℕ → ℂ),
          A * ((B * ∑ i ∈ hW_all, f i) * C * D) = ∑ i ∈ hW_all, (A * B * f i) * C * D := fun A B C D f => by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hrew]
    have hper_w : ∀ w ∈ hW_all, ‖∫ α in Ioo (0 : ℝ) 1,
        Y j₁ α * (if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
          (if α ∉ badRatioSet j₂ K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
          ((-1 : ℝ) ^ j₂ : ℂ) * (if gaussMap^[j₂ - L] α ∈ cylSet w then starRingEnd ℂ (coeff w) else 0) *
          eChar (-k₁) ((n : ℝ) * convTheta α (j₂ - 1)) * eChar (-k₂) ((n : ℝ) * convTheta α j₂)‖ ≤
        B_p ^ 2 * (128 * Q / (δ' * (n : ℝ))) := fun w hw => by
          obtain ⟨hwlen, hwpos⟩ := hW_pos w hw
          let w_pre := w.take L
          let w_tail := w.drop L
          have hpre_pos : ∀ d ∈ w_pre, 1 ≤ d := fun d hd => hwpos d (List.mem_of_mem_take hd)
          have htail_pos : ∀ d ∈ w_tail, 1 ≤ d := fun d hd => hwpos d (List.mem_of_mem_drop hd)
          have hlen_pre : w_pre.length = L := by simp [w_pre, Nat.min_eq_left (by omega : L ≤ w.length)]
          obtain ⟨a, b, ha0, hab, hb1, htail_eq⟩ := cylSet_eq_Ioo_bounds htail_pos
          let S : Finset (ℕ × ℤ) := {(j₁ - 1, k₁), (j₁, k₂), (j₂ - 1, -k₁)}
          have hS : ∀ s ∈ S, s.1 < j₂ := fun s hs => by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl <;> (dsimp [sep] at hsep; omega)
          let c_inv : ℂ := ((B_p ^ 2)⁻¹ : ℝ)
          let wfn : ℝ → ℂ := fun α => c_inv * (
            (if (convQ α j₁ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            (if α ∉ badRatioSet j₁ K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
            ((-1 : ℝ) ^ j₁ : ℂ) * h_k (gaussMap^[j₁ - L] α) *
            (if α ∉ badRatioSet j₂ K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
            ((-1 : ℝ) ^ j₂ : ℂ) *
            (if gaussMap^[j₂ - L] α ∈ cylSet w_pre then starRingEnd ℂ (coeff w) else 0))
          have hm_wfn : Measurable wfn := measurable_const.mul
            ((((((Measurable.ite (measurableSet_le ((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ j₁)) measurable_const) measurable_const measurable_const).mul
              (Measurable.ite (measurableSet_badRatioSet j₁ K_f B_r δ').compl measurable_const measurable_const)).mul
              measurable_const).mul (hhk_m.comp (measurable_gaussMap.iterate (j₁ - L)))).mul
              (Measurable.ite (measurableSet_badRatioSet j₂ K_f B_r δ').compl measurable_const measurable_const)).mul
              measurable_const |>.mul
              (Measurable.ite ((measurableSet_cylSet hpre_pos).preimage (measurable_gaussMap.iterate (j₂ - L))) measurable_const measurable_const))
          have hbd_wfn : ∀ α ∈ Ioo (0 : ℝ) 1, ‖wfn α‖ ≤ 1 := fun α _ => by
            dsimp [wfn, c_inv]
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hBp)),
              norm_pow, norm_neg, norm_one, one_pow, mul_one]
            have h1 : ‖(if (convQ α j₁ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
            have h2 : ‖(if α ∉ badRatioSet j₁ K_f B_r δ' then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
            have h3 := hhk_bd (gaussMap^[j₁ - L] α)
            have h4 : ‖(if α ∉ badRatioSet j₂ K_f B_r δ' then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
            have h5 : ‖(if gaussMap^[j₂ - L] α ∈ cylSet w_pre then starRingEnd ℂ (coeff w) else 0)‖ ≤ B_p := by
              by_cases hc : gaussMap^[j₂ - L] α ∈ cylSet w_pre
              · simp only [hc, ↓reduceIte, Complex.norm_conj]; exact hcoeff_bd w hw
              · simp only [hc, ↓reduceIte, norm_zero]; exact hBp.le
            have hprod : ‖(if (convQ α j₁ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ *
                ‖(if α ∉ badRatioSet j₁ K_f B_r δ' then (1 : ℝ) else 0 : ℂ)‖ *
                ‖h_k (gaussMap^[j₁ - L] α)‖ *
                ‖(if α ∉ badRatioSet j₂ K_f B_r δ' then (1 : ℝ) else 0 : ℂ)‖ *
                ‖(if gaussMap^[j₂ - L] α ∈ cylSet w_pre then starRingEnd ℂ (coeff w) else 0)‖ ≤ B_p ^ 2 := by
              calc _ ≤ 1 * 1 * B_p * 1 * B_p := by gcongr
                _ = B_p ^ 2 := by ring
            calc (B_p ^ 2)⁻¹ * _ ≤ (B_p ^ 2)⁻¹ * B_p ^ 2 := mul_le_mul_of_nonneg_left hprod (by positivity)
              _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos hBp).ne'
          have hw_const : ∀ u : List ℕ, u.length = j₂ → (∀ d ∈ u, 1 ≤ d) →
              ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (∀ α ∈ cylSet u, Irrational α → wfn α = c) ∧
                (c ≠ 0 → (δ' / 2) * ((cylTuple u).2.1 : ℝ) ≤
                  |((∑ s ∈ S, (-1 : ℤ) ^ (s.1 + j₂) * s.2 * ((cylTuple (u.take s.1)).2.1 : ℤ) +
                    (-k₂) * ((cylTuple u).2.1 : ℤ) : ℤ) : ℝ)|) := by
            classical
            intro u hulen hupos
            let inPre : Prop := u.drop (j₂ - L) = w_pre
            let inBr2 : Prop := (B_r : ℝ) < (u[j₂ - 1]'(by dsimp [sep] at hsep; omega) : ℝ) ∨
              ∃ a1 a2 : ℤ, (a1 ≠ 0 ∨ a2 ≠ 0) ∧ |a1| ≤ K_f ∧ |a2| ≤ K_f ∧
                |(a2 : ℝ) * ((cylTuple u).2.1 : ℝ) - (a1 : ℝ) * ((cylTuple (u.take (j₂ - 1))).2.1 : ℝ)| <
                  δ' * ((cylTuple u).2.1 : ℝ)
            let q1_ok : Prop := ((cylTuple (u.take j₁)).2.1 : ℝ) ≤ Q
            let inBr1 : Prop := (B_r : ℝ) < (u[j₁ - 1]'(by dsimp [sep] at hsep; omega) : ℝ) ∨
              ∃ a1 a2 : ℤ, (a1 ≠ 0 ∨ a2 ≠ 0) ∧ |a1| ≤ K_f ∧ |a2| ≤ K_f ∧
                |(a2 : ℝ) * ((cylTuple (u.take j₁)).2.1 : ℝ) - (a1 : ℝ) * ((cylTuple (u.take (j₁ - 1))).2.1 : ℝ)| <
                  δ' * ((cylTuple (u.take j₁)).2.1 : ℝ)
            let h1_val : ℂ := ∑ v ∈ hW_all, if (u.drop (j₁ - L)).take (L + 1 + D) = v then coeff v else 0
            let c_u : ℂ := c_inv * (
              (if q1_ok then (1 : ℝ) else 0 : ℂ) * (if ¬inBr1 then (1 : ℝ) else 0 : ℂ) * ((-1 : ℝ) ^ j₁ : ℂ) *
              h1_val * (if ¬inBr2 then (1 : ℝ) else 0 : ℂ) * ((-1 : ℝ) ^ j₂ : ℂ) *
              (if inPre then starRingEnd ℂ (coeff w) else 0))
            refine ⟨c_u, ?_, ?_, ?_⟩
            · dsimp [c_u, c_inv]
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hBp)),
                norm_pow, norm_neg, norm_one, one_pow, mul_one]
              have hh1 : ‖h1_val‖ ≤ B_p := by
                dsimp [h1_val]
                by_cases hex : ∃ v ∈ hW_all, (u.drop (j₁ - L)).take (L + 1 + D) = v
                · obtain ⟨v0, hv0, heq0⟩ := hex
                  rw [Finset.sum_eq_single v0 (fun v _ hne' => if_neg (by rw [heq0]; exact Ne.symm hne')) (fun h => absurd hv0 h), if_pos heq0]
                  exact hcoeff_bd v0 hv0
                · push Not at hex; rw [Finset.sum_eq_zero fun v hv => if_neg (hex v hv), norm_zero]; exact hBp.le
              have hprod : ‖(if q1_ok then (1 : ℝ) else 0 : ℂ)‖ * ‖(if ¬inBr1 then (1 : ℝ) else 0 : ℂ)‖ * ‖h1_val‖ *
                  ‖(if ¬inBr2 then (1 : ℝ) else 0 : ℂ)‖ * ‖(if inPre then starRingEnd ℂ (coeff w) else 0)‖ ≤ B_p ^ 2 := by
                have h5 : ‖(if inPre then starRingEnd ℂ (coeff w) else 0)‖ ≤ B_p := by
                  by_cases hc : inPre
                  · simp only [hc, ↓reduceIte, Complex.norm_conj]; exact hcoeff_bd w hw
                  · simp only [hc, ↓reduceIte, norm_zero]; exact hBp.le
                calc _ ≤ 1 * 1 * B_p * 1 * B_p := by
                      have : ‖(if q1_ok then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
                      have : ‖(if ¬inBr1 then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
                      have : ‖(if ¬inBr2 then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
                      gcongr
                  _ = B_p ^ 2 := by ring
              calc (B_p ^ 2)⁻¹ * _ ≤ (B_p ^ 2)⁻¹ * B_p ^ 2 := mul_le_mul_of_nonneg_left hprod (by positivity)
                _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos hBp).ne'
            · intro α hα hαi
              have hα01 := cylSet_subset_Ioo hupos hα
              have hdu := (mem_cylSet_iff_digits hupos hα01.1 hα01.2 hαi).mp hα
              have htake_q : ∀ k ≤ j₂, convQ α k = (cylTuple (u.take k)).2.1 := fun k hk => by
                have hof : List.ofFn (fun i : Fin k => cfDigit α i.1) = u.take k :=
                  List.ext_getElem (by simp [Nat.min_eq_left (by omega : k ≤ u.length)]) fun i hi1 hi2 => by
                    simp only [List.getElem_ofFn, List.getElem_take]
                    have hi' : i < k := by simp at hi1; exact hi1
                    exact hdu ⟨i, by omega⟩
                have := cylTuple_eq_convPair_any α k; rw [hof] at this; exact (congrArg (fun p => p.2.1) this).symm
              have hq1_e : convQ α j₁ = (cylTuple (u.take j₁)).2.1 := htake_q j₁ (by omega)
              have hq1p_e : convQPrev α j₁ = (cylTuple (u.take (j₁ - 1))).2.1 := by
                have : j₁ = (j₁ - 1) + 1 := by omega
                rw [this, convQPrev]; exact htake_q (j₁ - 1) (by omega)
              have hq2_e : convQ α j₂ = (cylTuple u).2.1 := by simpa [List.take_of_length_le hulen.le] using htake_q j₂ le_rfl
              have hq2p_e : convQPrev α j₂ = (cylTuple (u.take (j₂ - 1))).2.1 := by
                have : j₂ = (j₂ - 1) + 1 := by dsimp [sep] at hsep; omega
                rw [this, convQPrev]; exact htake_q (j₂ - 1) (by omega)
              have hbr1_e : α ∈ badRatioSet j₁ K_f B_r δ' ↔ inBr1 := by
                simp only [badRatioSet, Set.mem_ofPred_eq, hα01, hαi, true_and, hdu ⟨j₁ - 1, by dsimp [sep] at hsep; omega⟩, List.get_eq_getElem, hq1_e, hq1p_e, inBr1]
              have hbr2_e : α ∈ badRatioSet j₂ K_f B_r δ' ↔ inBr2 := by
                simp only [badRatioSet, Set.mem_ofPred_eq, hα01, hαi, true_and, hdu ⟨j₂ - 1, by dsimp [sep] at hsep; omega⟩, List.get_eq_getElem, hq2_e, hq2p_e, inBr2]
              have hpre_e : gaussMap^[j₂ - L] α ∈ cylSet w_pre ↔ inPre := by
                have ⟨hg0, hg1, hgi⟩ := cfAlpha_irrational hα01.1 hα01.2 hαi (j₂ - L)
                rw [← gaussMap_iter_eq_cfAlpha α (j₂ - L)] at hg0 hg1 hgi
                rw [mem_cylSet_iff_digits hpre_pos hg0 hg1 hgi]
                constructor
                · intro hall
                  refine List.ext_getElem (by simp [List.length_drop, hulen, hlen_pre]; dsimp [sep] at hsep; omega) fun i hi1 hi2 => ?_
                  have h1 := hall ⟨i, hi2⟩; have h2 := hdu ⟨j₂ - L + i, by simp [List.length_drop] at hi1; omega⟩
                  simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add] at h1
                  simp only [List.getElem_drop]; exact h2.symm.trans h1
                · intro heq i
                  have h2 := hdu ⟨j₂ - L + i.1, by have hi2 : i.1 < L := hlen_pre ▸ i.2; dsimp [sep] at hsep; omega⟩
                  simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add]
                  change cfDigit α (j₂ - L + i.1) = w_pre.get i
                  rw [show cfDigit α (j₂ - L + i.1) = cfDigit α (↑(⟨j₂ - L + i.1, by have hi2 : i.1 < L := hlen_pre ▸ i.2; dsimp [sep] at hsep; omega⟩ : Fin u.length)) from rfl, h2]
                  have hget := congrArg (fun l : List ℕ => l.getD i.1 0) heq
                  have hld : i.1 < (u.drop (j₂ - L)).length := by simp [List.length_drop]; have hi2 : i.1 < L := hlen_pre ▸ i.2; dsimp [sep] at hsep; omega
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hld, List.getElem?_eq_getElem i.2, Option.getD_some, List.getElem_drop] at hget
                  exact hget
              have hh1_e : h_k (gaussMap^[j₁ - L] α) = h1_val := by
                dsimp [h_k, h1_val]; refine Finset.sum_congr rfl fun v hv => ?_
                have ⟨hvlen, hvpos⟩ := hW_pos v hv
                have ⟨hg0, hg1, hgi⟩ := cfAlpha_irrational hα01.1 hα01.2 hαi (j₁ - L)
                rw [← gaussMap_iter_eq_cfAlpha α (j₁ - L)] at hg0 hg1 hgi
                have hiff : gaussMap^[j₁ - L] α ∈ cylSet v ↔ (u.drop (j₁ - L)).take (L + 1 + D) = v := by
                  rw [mem_cylSet_iff_digits hvpos hg0 hg1 hgi]
                  constructor
                  · intro hall
                    refine List.ext_getElem (by simp [List.length_take, List.length_drop, hulen, hvlen]; omega) fun i hi1 hi2 => ?_
                    have h1 := hall ⟨i, by omega⟩; have h2 := hdu ⟨j₁ - L + i, by omega⟩
                    simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add] at h1
                    simp only [List.getElem_take, List.getElem_drop]; exact h2.symm.trans h1
                  · intro heq i
                    have hi_lt : j₁ - L + i.1 < u.length := by have hi2 : i.1 < L + 1 + D := hvlen ▸ i.2; omega
                    have h2 := hdu ⟨j₁ - L + i.1, hi_lt⟩
                    simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add]
                    change cfDigit α (j₁ - L + i.1) = v.get i
                    rw [show cfDigit α (j₁ - L + i.1) = cfDigit α (↑(⟨j₁ - L + i.1, hi_lt⟩ : Fin u.length)) from rfl, h2]
                    have hget := congrArg (fun l : List ℕ => l.getD i.1 0) heq
                    have hlt : i.1 < ((u.drop (j₁ - L)).take (L + 1 + D)).length := by simp [List.length_take, List.length_drop, hulen]; have hi2 : i.1 < L + 1 + D := hvlen ▸ i.2; omega
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem i.2, Option.getD_some, List.getElem_take, List.getElem_drop] at hget
                    exact hget
                by_cases hm : (u.drop (j₁ - L)).take (L + 1 + D) = v
                · rw [if_pos (hiff.mpr hm), if_pos hm]
                · rw [if_neg (mt hiff.mp hm), if_neg hm]
              dsimp [wfn, c_u, q1_ok]; rw [hq1_e, hbr1_e, hbr2_e, hpre_e, hh1_e]; convert rfl
            · intro hc
              have hnotBr2 : ¬inBr2 := by by_contra hb; apply hc; simp [c_u, hb]
              have htop : δ' * ((cylTuple u).2.1 : ℝ) ≤
                  |((-k₂ : ℤ) : ℝ) * ((cylTuple u).2.1 : ℝ) - ((-k₁ : ℤ) : ℝ) * ((cylTuple (u.take (j₂ - 1))).2.1 : ℝ)| := by
                by_contra hlt; push Not at hlt
                exact hnotBr2 (Or.inr ⟨-k₁, -k₂, by rcases hne with h | h <;> [exact Or.inl (neg_ne_zero.mpr h); exact Or.inr (neg_ne_zero.mpr h)],
                  by simpa using hk1, by simpa using hk2, hlt⟩)
              have hΛ_eq : ((∑ s ∈ S, (-1 : ℤ) ^ (s.1 + j₂) * s.2 * ((cylTuple (u.take s.1)).2.1 : ℤ) +
                  (-k₂) * ((cylTuple u).2.1 : ℤ) : ℤ) : ℝ) =
                  (((-k₂ : ℤ) : ℝ) * ((cylTuple u).2.1 : ℝ) - ((-k₁ : ℤ) : ℝ) * ((cylTuple (u.take (j₂ - 1))).2.1 : ℝ)) +
                  ((-1 : ℝ) ^ (j₁ - 1 + j₂) * (k₁ : ℝ) * ((cylTuple (u.take (j₁ - 1))).2.1 : ℝ) +
                   (-1 : ℝ) ^ (j₁ + j₂) * (k₂ : ℝ) * ((cylTuple (u.take j₁)).2.1 : ℝ)) := by
                have hd12 : (j₁ - 1, k₁) ∉ ({(j₁, k₂), (j₂ - 1, -k₁)} : Finset (ℕ × ℤ)) := by simp; omega
                have hd23 : (j₁, k₂) ∉ ({(j₂ - 1, -k₁)} : Finset (ℕ × ℤ)) := by simp; dsimp [sep] at hsep; omega
                dsimp [S]; rw [Finset.sum_insert hd12, Finset.sum_insert hd23, Finset.sum_singleton]
                have hsgn : (-1 : ℝ) ^ (j₂ - 1 + j₂) = -1 := by
                  rw [show j₂ - 1 + j₂ = 2 * (j₂ - 1) + 1 by dsimp [sep] at hsep; omega, pow_succ, pow_mul]; norm_num
                push_cast; rw [hsgn]; ring
              have hlow_bd : |(-1 : ℝ) ^ (j₁ - 1 + j₂) * (k₁ : ℝ) * ((cylTuple (u.take (j₁ - 1))).2.1 : ℝ) +
                  (-1 : ℝ) ^ (j₁ + j₂) * (k₂ : ℝ) * ((cylTuple (u.take j₁)).2.1 : ℝ)| ≤ (δ' / 2) * ((cylTuple u).2.1 : ℝ) := by
                have hqm : ((cylTuple (u.take (j₁ - 1))).2.1 : ℝ) ≤ ((cylTuple (u.take j₁)).2.1 : ℝ) := by
                  have hsp : u.take j₁ = u.take (j₁ - 1) ++ [u[j₁ - 1]'(by dsimp [sep] at hsep; omega)] := by
                    conv_lhs => rw [show j₁ = (j₁ - 1) + 1 by omega]
                    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
                  rw [hsp]; exact_mod_cast cylTuple_q_append_ge _ _
                    (fun d hd => hupos d (List.mem_of_mem_take hd))
                    (fun d hd => by simp at hd; subst hd; exact hupos _ (List.getElem_mem _))
                have hgap : (2 : ℝ) ^ ((j₂ - j₁ - 2) / 2) * ((cylTuple (u.take j₁)).2.1 : ℝ) ≤ ((cylTuple u).2.1 : ℝ) := by
                  have hsp : u = u.take j₁ ++ u.drop j₁ := (List.take_append_drop j₁ u).symm
                  have := cylTuple_q_gap_le (u := u.take j₁) (v := u.drop j₁)
                    (fun d hd => hupos d (List.mem_of_mem_take hd))
                    (fun d hd => hupos d (List.mem_of_mem_drop hd)) ((j₂ - j₁ - 2) / 2)
                    (by rw [List.length_drop, hulen]; dsimp [sep] at hsep; omega)
                  rw [← hsp] at this; exact_mod_cast this
                have hk1r : |(k₁ : ℝ)| ≤ (K_f : ℝ) := by exact_mod_cast hk1
                have hk2r : |(k₂ : ℝ)| ≤ (K_f : ℝ) := by exact_mod_cast hk2
                calc _ ≤ |(k₁ : ℝ)| * ((cylTuple (u.take (j₁ - 1))).2.1 : ℝ) + |(k₂ : ℝ)| * ((cylTuple (u.take j₁)).2.1 : ℝ) := by
                      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
                        simp [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
                  _ ≤ 2 * (K_f : ℝ) * ((cylTuple (u.take j₁)).2.1 : ℝ) := by nlinarith
                  _ = (δ' / 2) * ((4 * (K_f : ℝ) / δ') * ((cylTuple (u.take j₁)).2.1 : ℝ)) := by field_simp [hδ'.ne']; ring
                  _ ≤ (δ' / 2) * ((cylTuple u).2.1 : ℝ) := mul_le_mul_of_nonneg_left
                      ((mul_le_mul_of_nonneg_right hq_gap_fac (Nat.cast_nonneg _)).trans hgap) (by positivity)
              rw [hΛ_eq]
              have hrev := abs_sub_abs_le_abs_sub
                (((-k₂ : ℤ) : ℝ) * ((cylTuple u).2.1 : ℝ) - ((-k₁ : ℤ) : ℝ) * ((cylTuple (u.take (j₂ - 1))).2.1 : ℝ))
                (-((-1 : ℝ) ^ (j₁ - 1 + j₂) * (k₁ : ℝ) * ((cylTuple (u.take (j₁ - 1))).2.1 : ℝ) +
                  (-1 : ℝ) ^ (j₁ + j₂) * (k₂ : ℝ) * ((cylTuple (u.take j₁)).2.1 : ℝ)))
              rw [sub_neg_eq_add, abs_neg] at hrev; linarith
          have hosc := osc_phase_top_kill_c (by dsimp [sep] at hsep; omega : 1 ≤ j₂) hn hQ (by positivity : 0 < δ' / 2)
            S hS (-k₂) ha0 hab.le hb1 wfn hm_wfn hbd_wfn hw_const
          have heq_i : ∫ α in Ioo (0 : ℝ) 1,
              (Y j₁ α * (if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                (if α ∉ badRatioSet j₂ K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
                ((-1 : ℝ) ^ j₂ : ℂ) * (if gaussMap^[j₂ - L] α ∈ cylSet w then starRingEnd ℂ (coeff w) else 0) *
                eChar (-k₁) ((n : ℝ) * convTheta α (j₂ - 1)) * eChar (-k₂) ((n : ℝ) * convTheta α j₂)) =
              ((B_p ^ 2 : ℝ) : ℂ) * ∫ α in Ioo (0 : ℝ) 1,
                (if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * wfn α *
                eChar 1 ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) + ((-k₂ : ℤ) : ℝ) * convTheta α j₂)) *
                ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[j₂] α) : ℂ) := by
            rw [← integral_const_mul]; refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
            have hsplit : gaussMap^[j₂ - L] α ∈ cylSet w ↔ gaussMap^[j₂ - L] α ∈ cylSet w_pre ∧ gaussMap^[j₂] α ∈ Ioo a b := by
              rw [← htail_eq]
              have ⟨hg0, hg1, hgi⟩ := cfAlpha_irrational hα.1 hα.2 hαi (j₂ - L)
              rw [← gaussMap_iter_eq_cfAlpha α (j₂ - L)] at hg0 hg1 hgi
              have ⟨ht0, ht1, hti⟩ := cfAlpha_irrational hα.1 hα.2 hαi j₂
              rw [← gaussMap_iter_eq_cfAlpha α j₂] at ht0 ht1 hti
              rw [mem_cylSet_iff_digits hwpos hg0 hg1 hgi, mem_cylSet_iff_digits hpre_pos hg0 hg1 hgi,
                mem_cylSet_iff_digits htail_pos ht0 ht1 hti]
              constructor
              · intro hall; refine ⟨fun i => by simpa [w_pre, List.getElem_take] using hall ⟨i.1, by omega⟩,
                  fun i => by
                    have := hall ⟨L + i.1, by have := i.2; simp [w_tail] at this; omega⟩
                    simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add] at this ⊢
                    rw [show j₂ + i.1 = j₂ - L + (L + i.1) by omega]
                    simpa [w_tail, List.getElem_drop] using this⟩
              · rintro ⟨h1, h2⟩ i
                by_cases hi : i.1 < L
                · simpa [w_pre, List.getElem_take] using h1 ⟨i.1, by omega⟩
                · have := h2 ⟨i.1 - L, by simp [w_tail]; omega⟩
                  simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add] at this ⊢
                  rw [show j₂ - L + i.1 = j₂ + (i.1 - L) by omega]
                  simpa [w_tail, List.getElem_drop, show L + (i.1 - L) = i.1 by omega] using this
            have hph : eChar k₁ ((n : ℝ) * convTheta α (j₁ - 1)) * eChar k₂ ((n : ℝ) * convTheta α j₁) *
                eChar (-k₁) ((n : ℝ) * convTheta α (j₂ - 1)) * eChar (-k₂) ((n : ℝ) * convTheta α j₂) =
                eChar 1 ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) + ((-k₂ : ℤ) : ℝ) * convTheta α j₂)) := by
              have hd12 : (j₁ - 1, k₁) ∉ ({(j₁, k₂), (j₂ - 1, -k₁)} : Finset (ℕ × ℤ)) := by simp; omega
              have hd23 : (j₁, k₂) ∉ ({(j₂ - 1, -k₁)} : Finset (ℕ × ℤ)) := by simp; dsimp [sep] at hsep; omega
              dsimp [S]; rw [Finset.sum_insert hd12, Finset.sum_insert hd23, Finset.sum_singleton]
              simp only [eChar, ← Complex.exp_add]; congr 1; push_cast; ring
            have hcan : ((B_p ^ 2 : ℝ) : ℂ) * c_inv = 1 := by
              dsimp [c_inv]; push_cast; exact mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hBp.ne'))
            dsimp [Y, wfn]; rw [← hph]
            by_cases h1 : gaussMap^[j₂ - L] α ∈ cylSet w_pre <;> by_cases h2 : gaussMap^[j₂] α ∈ Ioo a b
            · simp only [hsplit.mpr ⟨h1, h2⟩, h1, Set.indicator_of_mem h2, ↓reduceIte]
              linear_combination (if (convQ α j₁ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                (if α ∉ badRatioSet j₁ K_f B_r δ' then (1 : ℝ) else 0 : ℂ) * ((-1 : ℝ) ^ j₁ : ℂ) *
                h_k (gaussMap^[j₁ - L] α) * (if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                (if α ∉ badRatioSet j₂ K_f B_r δ' then (1 : ℝ) else 0 : ℂ) * ((-1 : ℝ) ^ j₂ : ℂ) *
                starRingEnd ℂ (coeff w) *
                (eChar k₁ ((n : ℝ) * convTheta α (j₁ - 1)) * eChar k₂ ((n : ℝ) * convTheta α j₁) *
                  eChar (-k₁) ((n : ℝ) * convTheta α (j₂ - 1)) * eChar (-k₂) ((n : ℝ) * convTheta α j₂)) * hcan.symm
            · simp [show gaussMap^[j₂ - L] α ∉ cylSet w from fun h => h2 (hsplit.mp h).2, h1, Set.indicator_of_notMem h2]
            · simp [show gaussMap^[j₂ - L] α ∉ cylSet w from fun h => h1 (hsplit.mp h).1, h1]
            · simp [show gaussMap^[j₂ - L] α ∉ cylSet w from fun h => h1 (hsplit.mp h).1, h1]
          rw [heq_i, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hBp)]
          calc B_p ^ 2 * _ ≤ B_p ^ 2 * (64 * Q / (δ' / 2 * (n : ℝ))) := mul_le_mul_of_nonneg_left hosc (sq_nonneg _)
            _ = B_p ^ 2 * (128 * Q / (δ' * (n : ℝ))) := by congr 1; ring
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_w).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring))
  have hp_int : ∀ j₁ j₂, IntegrableOn (fun α => Y j₁ α * starRingEnd ℂ (Y j₂ α)) (Ioo (0 : ℝ) 1) volume :=
    fun j₁ j₂ => Integrable.of_bound ((hY_m j₁).mul (Complex.continuous_conj.measurable.comp (hY_m j₂))).aestronglyMeasurable
      (B_p ^ 2) (Eventually.of_forall fun α => by
        rw [norm_mul, Complex.norm_conj, sq]; exact mul_le_mul (hY_bd j₁ α) (hY_bd j₂ α) (norm_nonneg _) hBp.le)
  have hexp : ∫ α in Ioo (0 : ℝ) 1, ‖∑ j ∈ Finset.Ico (L + J₀) (rLow n), Y j α‖ ^ 2 =
      ∑ j₁ ∈ Finset.Ico (L + J₀) (rLow n), ∑ j₂ ∈ Finset.Ico (L + J₀) (rLow n),
        (∫ α in Ioo (0 : ℝ) 1, Y j₁ α * starRingEnd ℂ (Y j₂ α)).re := by
    have hsq : ∀ α, (‖∑ j ∈ Finset.Ico (L + J₀) (rLow n), Y j α‖ ^ 2 : ℝ) =
        ∑ j₁ ∈ Finset.Ico (L + J₀) (rLow n), ∑ j₂ ∈ Finset.Ico (L + J₀) (rLow n),
          (Y j₁ α * starRingEnd ℂ (Y j₂ α)).re := fun α => by
      rw [← Complex.ofReal_re (‖_‖ ^ 2), ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      change ((∑ j ∈ Finset.Ico (L + J₀) (rLow n), Y j α) * starRingEnd ℂ (∑ j ∈ Finset.Ico (L + J₀) (rLow n), Y j α)).re = _
      rw [map_sum, Finset.sum_mul_sum, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ => Complex.re_sum _ _
    simp_rw [hsq]
    change ∫ α in Ioo (0 : ℝ) 1,
        ∑ j₁ ∈ Finset.Ico (L + J₀) (rLow n), ∑ j₂ ∈ Finset.Ico (L + J₀) (rLow n),
          Complex.reCLM (Y j₁ α * starRingEnd ℂ (Y j₂ α)) = _
    rw [integral_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => Complex.reCLM.integrable_comp (hp_int j₁ j₂)]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [integral_finsetSum _ fun j₂ _ => Complex.reCLM.integrable_comp (hp_int j₁ j₂)]
    exact Finset.sum_congr rfl fun j₂ _ => by simpa using integral_re (hp_int j₁ j₂)
  rw [hexp]
  have hterm : ∀ j₁ ∈ Finset.Ico (L + J₀) (rLow n), ∀ j₂ ∈ Finset.Ico (L + J₀) (rLow n),
      (∫ α in Ioo (0 : ℝ) 1, Y j₁ α * starRingEnd ℂ (Y j₂ α)).re ≤
        (if j₁ ≤ j₂ + sep ∧ j₂ ≤ j₁ + sep then B_p ^ 2 else 0) +
        (hW_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ))) := fun j₁ hj₁ j₂ hj₂ => by
    have hnn_sep : 0 ≤ (hW_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ))) := by positivity
    by_cases hcl : j₁ ≤ j₂ + sep ∧ j₂ ≤ j₁ + sep
    · rw [if_pos hcl]
      have h1 : (∫ α in Ioo (0 : ℝ) 1, Y j₁ α * starRingEnd ℂ (Y j₂ α)).re ≤ B_p ^ 2 := by
        calc _ ≤ ∫ α in Ioo (0 : ℝ) 1, ‖Y j₁ α * starRingEnd ℂ (Y j₂ α)‖ :=
              (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)
          _ ≤ ∫ _ in Ioo (0 : ℝ) 1, B_p ^ 2 :=
              setIntegral_mono_on (hp_int j₁ j₂).norm (integrableOn_const (C := B_p ^ 2) (hs := by simp [Real.volume_Ioo]))
                measurableSet_Ioo fun α _ => by
                  rw [norm_mul, Complex.norm_conj, sq]; exact mul_le_mul (hY_bd j₁ α) (hY_bd j₂ α) (norm_nonneg _) hBp.le
          _ = B_p ^ 2 := by rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]; norm_num
      linarith
    · rw [if_neg hcl, zero_add]
      rcases lt_or_gt_of_ne (show j₁ ≠ j₂ by omega) with hlt | hgt
      · exact (Complex.re_le_norm _).trans (hsep_pair j₁ j₂ (Finset.mem_Ico.mp hj₁).1 (by omega))
      · have hsym : (∫ α in Ioo (0 : ℝ) 1, Y j₁ α * starRingEnd ℂ (Y j₂ α)).re =
            (∫ α in Ioo (0 : ℝ) 1, Y j₂ α * starRingEnd ℂ (Y j₁ α)).re := by
          rw [show (fun α => Y j₁ α * starRingEnd ℂ (Y j₂ α)) = fun α => starRingEnd ℂ (Y j₂ α * starRingEnd ℂ (Y j₁ α)) by
            funext α
            calc Y j₁ α * starRingEnd ℂ (Y j₂ α)
                = starRingEnd ℂ (starRingEnd ℂ (Y j₁ α)) * starRingEnd ℂ (Y j₂ α) := by rw [Complex.conj_conj]
              _ = starRingEnd ℂ (Y j₂ α * starRingEnd ℂ (Y j₁ α)) := by rw [← map_mul, mul_comm],
            integral_conj, Complex.conj_re]
        rw [hsym]; exact (Complex.re_le_norm _).trans (hsep_pair j₂ j₁ (Finset.mem_Ico.mp hj₂).1 (by omega))
  calc _ ≤ ∑ j₁ ∈ Finset.Ico (L + J₀) (rLow n), ∑ j₂ ∈ Finset.Ico (L + J₀) (rLow n),
          ((if j₁ ≤ j₂ + sep ∧ j₂ ≤ j₁ + sep then B_p ^ 2 else 0) +
            (hW_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ)))) :=
        Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hterm j₁ hj₁ j₂ hj₂
    _ = (∑ j₁ ∈ Finset.Ico (L + J₀) (rLow n), ∑ j₂ ∈ Finset.Ico (L + J₀) (rLow n),
          if j₁ ≤ j₂ + sep ∧ j₂ ≤ j₁ + sep then B_p ^ 2 else 0) +
        ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) ^ 2 * ((hW_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ)))) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (rLow n : ℝ) * (2 * (sep : ℝ) + 1) * B_p ^ 2 +
        (rLow n : ℝ) ^ 2 * (hW_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ))) := by
        have hcr : ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) ≤ (rLow n : ℝ) := by
          exact_mod_cast (by simp [Nat.card_Ico] : (Finset.Ico (L + J₀) (rLow n)).card ≤ rLow n)
        have hcr_nn : 0 ≤ ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) := Nat.cast_nonneg _
        have hcr_sq : ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) ^ 2 ≤ (rLow n : ℝ) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hcr_sq
          (show 0 ≤ (hW_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ))) by positivity)
        have heq_r : (rLow n : ℝ) ^ 2 * ((hW_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ)))) =
            (rLow n : ℝ) ^ 2 * (hW_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ))) := by ring
        rw [heq_r] at hmul
        refine add_le_add ?_ hmul
        calc _ ≤ ∑ _ ∈ Finset.Ico (L + J₀) (rLow n), ((2 * (sep : ℝ) + 1) * B_p ^ 2) :=
              Finset.sum_le_sum fun j₁ _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                have hsub : (Finset.Ico (L + J₀) (rLow n)).filter (fun j₂ => j₁ ≤ j₂ + sep ∧ j₂ ≤ j₁ + sep) ⊆
                    Finset.Icc (j₁ - sep) (j₁ + sep) := fun j₂ hj₂ => by
                  have := (Finset.mem_filter.mp hj₂).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                have hc : (((Finset.Ico (L + J₀) (rLow n)).filter (fun j₂ => j₁ ≤ j₂ + sep ∧ j₂ ≤ j₁ + sep)).card : ℝ) ≤ 2 * (sep : ℝ) + 1 := by
                  exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc]; omega)
                exact mul_le_mul_of_nonneg_right hc (sq_nonneg B_p)
          _ = ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * ((2 * (sep : ℝ) + 1) * B_p ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (rLow n : ℝ) * (2 * (sep : ℝ) + 1) * B_p ^ 2 := by
                have := mul_le_mul_of_nonneg_right hcr (by positivity : 0 ≤ (2 * (sep : ℝ) + 1) * B_p ^ 2)
                linarith
open scoped Classical in

set_option maxHeartbeats 1600000 in
private lemma small_digits_l2 (fejer_tent_2d_trig : OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.H1) {M : ℕ} (hM : 1 ≤ M) {η₀ δ : ℝ} (hη₀ : 0 < η₀) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          η₀ < |(1 / Real.log (n : ℝ)) *
            ∑ j ∈ Finset.range (rLow n),
              (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0)|} < δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_hi : ℝ := 12 * Real.log 2 / Real.pi ^ 2
  have hc_hi : 0 < c_hi := by positivity
  set C_d : ℝ := Real.exp 2 / Real.log 2
  have hCd : 0 < C_d := by positivity
  set B_p : ℝ := (M : ℝ) + 1
  have hBp : 0 < B_p := by positivity
  set δ_r : ℝ := min (1 / 2) (η₀ * δ / (256 * c_hi * B_p))
  obtain ⟨L, hL1, hreset_ev⟩ := reset_event_avg_tail (δ := δ_r)
    (lt_min (by norm_num) (by positivity)) ((min_le_left _ _).trans_lt (by norm_num))
  have hδr_bd : c_hi * (2 * B_p) * δ_r ≤ (η₀ / 8) * (δ / 16) := by
    have h1 : δ_r ≤ η₀ * δ / (256 * c_hi * B_p) := min_le_right _ _
    calc c_hi * (2 * B_p) * δ_r ≤ c_hi * (2 * B_p) * (η₀ * δ / (256 * c_hi * B_p)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (η₀ / 8) * (δ / 16) := by field_simp [hc_hi.ne', hBp.ne']; ring
  set δ_b : ℝ := min (1 / 16) (η₀ * δ / (200000 * c_hi * ((L : ℝ) + 1) * ((M : ℝ) + 2)))
  have hδb : 0 < δ_b := lt_min (by norm_num) (by positivity)
  have hδb8 : δ_b < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hδb_app : c_hi * ((M : ℝ) + 2) * δ_b < (η₀ / 8) * (δ / 16) := by
    have h1 : δ_b ≤ η₀ * δ / (200000 * c_hi * ((L : ℝ) + 1) * ((M : ℝ) + 2)) := min_le_right _ _
    calc _ ≤ c_hi * ((M : ℝ) + 2) * (η₀ * δ / (200000 * c_hi * ((L : ℝ) + 1) * ((M : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / (200000 * ((L : ℝ) + 1))) * (η₀ * δ) := by field_simp [hc_hi.ne', (by positivity : (M : ℝ) + 2 ≠ 0)]
      _ < (1 / 128 : ℝ) * (η₀ * δ) := mul_lt_mul_of_pos_right
          (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) L]) (by positivity)
      _ = (η₀ / 8) * (δ / 16) := by ring
  have hδb_bad : c_hi * (2 * B_p) * (112 * ((L : ℝ) + 1) * δ_b) < (η₀ / 8) * (δ / 64) := by
    have h1 : δ_b ≤ η₀ * δ / (200000 * c_hi * ((L : ℝ) + 1) * ((M : ℝ) + 2)) := min_le_right _ _
    have hBp_le : B_p ≤ (M : ℝ) + 2 := by dsimp [B_p]; linarith
    calc c_hi * (2 * B_p) * (112 * ((L : ℝ) + 1) * δ_b)
        ≤ c_hi * (2 * ((M : ℝ) + 2)) * (112 * ((L : ℝ) + 1) * (η₀ * δ / (200000 * c_hi * ((L : ℝ) + 1) * ((M : ℝ) + 2)))) := by gcongr
      _ = (224 / 200000 : ℝ) * (η₀ * δ) := by field_simp [hc_hi.ne', (by positivity : (L : ℝ) + 1 ≠ 0), (by positivity : (M : ℝ) + 2 ≠ 0)]; ring
      _ < (1 / 512 : ℝ) * (η₀ * δ) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = (η₀ / 8) * (δ / 64) := by ring
  set D : ℕ := 2 * Nat.ceil (Real.log (64 / δ_b) / Real.log 2) + 4
  have hD1 : 1 ≤ D := by omega
  have hD_diam : ∀ u : List ℕ, D ≤ u.length → (∀ d ∈ u, 1 ≤ d) →
      ∀ y₁ ∈ Ioo (0 : ℝ) 1, ∀ y₂ ∈ Ioo (0 : ℝ) 1, |cylMap u y₁ - cylMap u y₂| ≤ δ_b / 16 := fun u hulen hupos y₁ hy₁ y₂ hy₂ => by
    have hq := cylTuple_q_ge_pow_half hupos
    have h1 : Real.log (64 / δ_b) / Real.log 2 ≤ (((u.length - 1) / 2 : ℕ) : ℝ) := by
      have : Nat.ceil (Real.log (64 / δ_b) / Real.log 2) ≤ (u.length - 1) / 2 := by dsimp [D] at hulen; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have h2 := (div_le_iff₀ hlog2).mp h1
    rw [← Real.log_pow] at h2
    have h3 : 64 / δ_b ≤ (2 : ℝ) ^ ((u.length - 1) / 2) := (Real.log_le_log_iff (by positivity) (by positivity)).mp h2
    have hq_ge : 64 / δ_b ≤ ((cylTuple u).2.1 : ℝ) := h3.trans hq
    have hq_ge1 : 1 ≤ 64 / δ_b := (one_le_div hδb).mpr (by linarith)
    have hq2 : 16 / δ_b ≤ ((cylTuple u).2.1 : ℝ) ^ 2 := by
      have hsq : ((cylTuple u).2.1 : ℝ) ≤ ((cylTuple u).2.1 : ℝ) ^ 2 := by nlinarith
      have h16 : 16 / δ_b ≤ 64 / δ_b := div_le_div_of_nonneg_right (by norm_num) hδb.le
      linarith
    have hq_pos : (0 : ℝ) < ((cylTuple u).2.1 : ℝ) := lt_of_lt_of_le (by positivity) hq_ge
    exact (cylMap_diam_le hupos hy₁ hy₂).trans ((div_le_div_iff₀ (sq_pos_of_pos hq_pos) (by norm_num : (0 : ℝ) < 16)).mpr (by
      have := (div_le_iff₀ hδb).mp hq2; linarith))
  set M₀ : ℕ := max M (Nat.ceil (512 * c_hi * B_p * ((L : ℝ) + D + 1) * C_d / (η₀ * δ)) + 1)
  have hM₀_1 : 1 ≤ M₀ := le_trans hM (le_max_left _ _)
  have hM₀_bd : c_hi * (2 * B_p) * ((L : ℝ) + D + 1) * C_d / (M₀ : ℝ) < (η₀ / 8) * (δ / 8) := by
    have hmr : Nat.ceil (512 * c_hi * B_p * ((L : ℝ) + D + 1) * C_d / (η₀ * δ)) + 1 ≤ M₀ := le_max_right M _
    have h1 : 512 * c_hi * B_p * ((L : ℝ) + D + 1) * C_d / (η₀ * δ) < (M₀ : ℝ) :=
      (Nat.le_ceil _).trans_lt ((by linarith : (Nat.ceil _ : ℝ) < (Nat.ceil _ : ℝ) + 1).trans_le (by exact_mod_cast hmr))
    rw [div_lt_iff₀ (by exact_mod_cast hM₀_1 : (0 : ℝ) < M₀)]
    have h2 := (div_lt_iff₀ (by positivity : 0 < η₀ * δ)).mp h1
    have h3 : c_hi * (2 * B_p) * ((L : ℝ) + D + 1) * C_d = (512 * c_hi * B_p * ((L : ℝ) + D + 1) * C_d) / 256 := by ring
    have h4 : (η₀ / 8) * (δ / 8) * (M₀ : ℝ) = ((M₀ : ℝ) * (η₀ * δ)) / 64 := by ring
    have hXp : 0 < 512 * c_hi * B_p * ((L : ℝ) + D + 1) * C_d := by positivity
    rw [h3, h4]; linarith [h2, hXp]
  set ε₀ : ℝ := (η₀ / 8) * (δ / 32) / c_hi
  have hε₀ : 0 < ε₀ := by positivity
  set powM : ℝ := ((M₀ : ℝ) + 1) ^ L
  have hpowM : 1 ≤ powM := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M₀])
  set η : ℝ := min (1 / 2) (min (δ_b / (8 * powM)) (ε₀ / (4 * ((M : ℝ) + 2) * powM)))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hη_δ : powM * η ≤ δ_b / 8 := by
    have h1 : η ≤ δ_b / (8 * powM) := (min_le_right _ _).trans (min_le_left _ _)
    calc powM * η ≤ powM * (δ_b / (8 * powM)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ_b / 8 := by field_simp [(by positivity : powM ≠ 0)]
  have hη_osc : ((M : ℝ) + 2) * (2 * powM * η) ≤ ε₀ := by
    have h1 : η ≤ ε₀ / (4 * ((M : ℝ) + 2) * powM) := (min_le_right _ _).trans (min_le_right _ _)
    calc _ ≤ ((M : ℝ) + 2) * (2 * powM * (ε₀ / (4 * ((M : ℝ) + 2) * powM))) := by gcongr
      _ = ε₀ / 2 := by field_simp [(by positivity : (M : ℝ) + 2 ≠ 0), (by positivity : powM ≠ 0)]; ring
      _ ≤ ε₀ := by linarith
  set K_f : ℕ := Nat.ceil (B_p / (ε₀ * η ^ 2)) + 1
  have hKf1 : 1 ≤ K_f := by omega
  have hKf_err : B_p / ((K_f : ℝ) * η ^ 2) ≤ ε₀ := by
    have h1 : B_p / (ε₀ * η ^ 2) ≤ (K_f : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity : 0 < ε₀ * η ^ 2)).mp h1; linarith
  set S_f := Finset.Icc (-((K_f - 1 : ℕ) : ℤ)) ((K_f - 1 : ℕ) : ℤ)
  set W_all : Finset (List ℕ) := (Fintype.piFinset fun _ : Fin (L + 1 + D) => Finset.Icc 1 M₀).image List.ofFn
  have hW_pos : ∀ w ∈ W_all, w.length = L + 1 + D ∧ ∀ d ∈ w, 1 ≤ d ∧ d ≤ M₀ := fun w hw => by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨List.length_ofFn, fun d hd => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)⟩
  set ε_rat : ℝ := (η₀ / 8) * (δ / 32) / (c_hi * (2 * B_p) * ((S_f.card : ℝ) ^ 2))
  have hεr : 0 < ε_rat := by
    have : 0 < S_f.card := Finset.card_pos.mpr ⟨0, by simp [S_f]⟩
    positivity
  set B_r : ℕ := Nat.ceil (2 * C_d / ε_rat) + 1
  have hBr1 : 1 ≤ B_r := by omega
  set δ' : ℝ := min (1 / ((B_r : ℝ) + 1)) (ε_rat / (32 * (K_f : ℝ) ^ 2 + 1))
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by positivity)
  have hδ'_le : δ' ≤ 1 / ((B_r : ℝ) + 1) := min_le_left _ _
  have hrat_bd : C_d / (B_r : ℝ) + 16 * (K_f : ℝ) ^ 2 * δ' < ε_rat := by
    have h1 : C_d / (B_r : ℝ) < ε_rat / 2 := by
      have ha : 2 * C_d / ε_rat < (B_r : ℝ) := by dsimp [B_r]; push_cast; linarith [Nat.le_ceil (2 * C_d / ε_rat)]
      rw [div_lt_iff₀ (by exact_mod_cast hBr1 : (0 : ℝ) < B_r)]
      have := (div_lt_iff₀ hεr).mp ha; linarith
    have h2 : 16 * (K_f : ℝ) ^ 2 * δ' < ε_rat / 2 := by
      have hb : δ' ≤ ε_rat / (32 * (K_f : ℝ) ^ 2 + 1) := min_le_right _ _
      calc 16 * (K_f : ℝ) ^ 2 * δ' ≤ 16 * (K_f : ℝ) ^ 2 * (ε_rat / (32 * (K_f : ℝ) ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (16 * (K_f : ℝ) ^ 2 / (32 * (K_f : ℝ) ^ 2 + 1)) * ε_rat := by ring
        _ < (1 / 2 : ℝ) * ε_rat := mul_lt_mul_of_pos_right (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith) hεr
        _ = ε_rat / 2 := by ring
    linarith
  set J₀ : ℕ := 2 * Nat.ceil (Real.log (1 / δ') / Real.log 2) + 3
  have hJ₀_q : ∀ t ≥ J₀, 1 / δ' ≤ (2 : ℝ) ^ ((t - 1) / 2) := fun t ht => by
    have h1 : Real.log (1 / δ') / Real.log 2 ≤ (((t - 1) / 2 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.log (1 / δ') / Real.log 2) ≤ (t - 1) / 2))
    have h2 := (div_le_iff₀ hlog2).mp h1; rw [← Real.log_pow] at h2
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h2
  have hc_ex : ∀ w : List ℕ, w ∈ W_all → w.getD L 0 ≤ M →
      ∃ c : ℤ → ℤ → ℂ,
        c 0 0 = ((∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
          fwdModelPhi L (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
            (cylMap (w.drop (L + 1)) (1 / 2)) u v : ℝ) : ℂ) ∧
        (∀ k₁ ∈ S_f, ∀ k₂ ∈ S_f, ‖c k₁ k₂‖ ≤ B_p) ∧
        (∀ x y : ℝ, |(∑ k₁ ∈ S_f, ∑ k₂ ∈ S_f, c k₁ k₂ * eChar k₁ x * eChar k₂ y).re| ≤ B_p) ∧
        (∀ x y : ℝ, |fwdModelPhi L (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
            (cylMap (w.drop (L + 1)) (1 / 2)) x y -
          (∑ k₁ ∈ S_f, ∑ k₂ ∈ S_f, c k₁ k₂ * eChar k₁ x * eChar k₂ y).re| ≤
          if isBadXY L δ_b (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1) x y
          then 2 * B_p else 2 * ε₀) := fun w hw hwM => by
    have ⟨hwlen, hwbd⟩ := hW_pos w hw
    have hwpos : ∀ d ∈ w, 1 ≤ d := fun d hd => (hwbd d hd).1
    have ha0_eq : w.getD (L - 0) 1 = w.getD L 0 := by
      have hlt : L < w.length := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have ha_le : ∀ r, w.getD (L - r) 1 ≤ M₀ := fun r => by
      by_cases hlt : L - r < w.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact (hwbd _ (List.getElem_mem hlt)).2
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ L - r), hM₀_1]
    have hαn := cylMap_mem_Ioo (w := w.drop (L + 1)) (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (y := (1 / 2 : ℝ)) (by norm_num)
    have hα_bd : ∀ s ≤ L, 0 < cylMap (w.drop s) (1 / 2) ∧ cylMap (w.drop s) (1 / 2) < 1 :=
      fun s _ => cylMap_mem_Ioo (w := w.drop s) (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (by norm_num)
    have hα_prod : ∀ s, cylMap (w.drop s) (1 / 2) * cylMap (w.drop (s + 1)) (1 / 2) < 1 / 2 := fun s => by
      by_cases hlt : s < w.length
      · have hdrop : w.drop s = w[s]'hlt :: w.drop (s + 1) := List.drop_eq_getElem_cons hlt
        have hd1 : (1 : ℝ) ≤ (w[s]'hlt : ℝ) := by exact_mod_cast (hwbd _ (List.getElem_mem hlt)).1
        have hrec : cylMap (w.drop s) (1 / 2) = 1 / ((w[s]'hlt : ℝ) + cylMap (w.drop (s + 1)) (1 / 2)) := by
          rw [hdrop, cylMap_cons (hwbd _ (List.getElem_mem hlt)).1 (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (by norm_num), cylMap_singleton]
        have hb2 := cylMap_mem_Ioo (w := w.drop (s + 1)) (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (y := (1 / 2 : ℝ)) (by norm_num)
        rw [hrec]
        by_cases hlt2 : s + 1 < w.length
        · have hdrop2 : w.drop (s + 1) = w[s + 1]'hlt2 :: w.drop (s + 2) := List.drop_eq_getElem_cons hlt2
          have hd2 : (1 : ℝ) ≤ (w[s + 1]'hlt2 : ℝ) := by exact_mod_cast (hwbd _ (List.getElem_mem hlt2)).1
          have hb3 := cylMap_mem_Ioo (w := w.drop (s + 2)) (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (y := (1 / 2 : ℝ)) (by norm_num)
          have h2le : cylMap (w.drop (s + 1)) (1 / 2) = 1 / ((w[s + 1]'hlt2 : ℝ) + cylMap (w.drop (s + 2)) (1 / 2)) := by
            rw [hdrop2, cylMap_cons (hwbd _ (List.getElem_mem hlt2)).1 (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (by norm_num), cylMap_singleton]
          have hd_pos : 0 < (w[s]'hlt : ℝ) + cylMap (w.drop (s + 1)) (1 / 2) := by linarith [hb2.1]
          have h2_pos : 0 < (w[s + 1]'hlt2 : ℝ) + cylMap (w.drop (s + 2)) (1 / 2) := by linarith [hb3.1]
          rw [h2le, one_div_mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          set d1 : ℝ := (w[s]'hlt : ℝ)
          set d2 : ℝ := (w[s + 1]'hlt2 : ℝ)
          set a3 : ℝ := cylMap (w.drop (s + 2)) (1 / 2)
          have h12 : 1 ≤ d1 * d2 := one_le_mul_of_one_le_of_one_le hd1 hd2
          have h13 : 0 < d1 * a3 := mul_pos (by linarith) hb3.1
          have hmul_eq : (d1 + 1 / (d2 + a3)) * (d2 + a3) = d1 * d2 + d1 * a3 + 1 := by
            field_simp [h2_pos.ne']
          linarith
        · have he : w.drop (s + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [he, cylMap_nil]
          have hstep : (1 : ℝ) / ((w[s]'hlt : ℝ) + 1 / 2) * (1 / 2) ≤ (1 / (3 / 2 : ℝ)) * (1 / 2) :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) (by linarith)) (by norm_num)
          linarith
      · have he1 : w.drop s = [] := List.drop_eq_nil_of_le (by omega)
        have he2 : w.drop (s + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [he1, he2, cylMap_nil]; norm_num
    obtain ⟨c, hc00, hck, hPeq, hPbd, hPerr⟩ := fejer_approx_2d hKf1 hη_pos hη2 hBp.le hε₀.le
      (fwdModelPhi L (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1) (cylMap (w.drop (L + 1)) (1 / 2)))
      (fwdModelPhi_meas _ _ _ _) (fwdModelPhi_per1 _ _ _ _) (fwdModelPhi_per2 _ _ _ _)
      (fwdModelPhi_abs_le L M _ _ _ (by rw [ha0_eq]; exact hwM) hαn.1.le hαn.2.le)
    refine ⟨c, hc00, hck, fun x y => by rw [← hPeq x y]; exact hPbd x y, fun x y => ?_⟩
    rw [← hPeq x y, abs_sub_comm]
    split_ifs with hbad
    · exact (abs_sub _ _).trans (by linarith [hPbd x y, fwdModelPhi_abs_le L M (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1) (cylMap (w.drop (L + 1)) (1 / 2)) (by rw [ha0_eq]; exact hwM) hαn.1.le hαn.2.le x y])
    · have hosc : ∀ u v : ℝ, min (Int.fract u) (1 - Int.fract u) ≤ η → min (Int.fract v) (1 - Int.fract v) ≤ η →
          |fwdModelPhi L (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1) (cylMap (w.drop (L + 1)) (1 / 2)) (x - u) (y - v) -
            fwdModelPhi L (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1) (cylMap (w.drop (L + 1)) (1 / 2)) x y| ≤ ε₀ :=
        fun u v hu hv => (fwdModelPhi_osc hL1 hδb (by linarith) hη_pos hη_δ _ _ _ ha_le
          (by rw [ha0_eq]; exact hwM) hα_bd hα_prod hαn hbad hu hv).trans hη_osc
      exact (hPerr x y hosc).trans (by linarith [hKf_err])
  have hc_ex' : ∀ w : List ℕ,
      ∃ c : ℤ → ℤ → ℂ,
        (w ∈ W_all ∧ w.getD L 0 ≤ M →
          c 0 0 = ((∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
            fwdModelPhi L (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
              (cylMap (w.drop (L + 1)) (1 / 2)) u v : ℝ) : ℂ)) ∧
        (∀ k₁ ∈ S_f, ∀ k₂ ∈ S_f, ‖c k₁ k₂‖ ≤ B_p) ∧
        (∀ x y : ℝ, |(∑ k₁ ∈ S_f, ∑ k₂ ∈ S_f, c k₁ k₂ * eChar k₁ x * eChar k₂ y).re| ≤ B_p) ∧
        (w ∈ W_all ∧ w.getD L 0 ≤ M →
          ∀ x y : ℝ, |fwdModelPhi L (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
              (cylMap (w.drop (L + 1)) (1 / 2)) x y -
            (∑ k₁ ∈ S_f, ∑ k₂ ∈ S_f, c k₁ k₂ * eChar k₁ x * eChar k₂ y).re| ≤
            if isBadXY L δ_b (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1) x y
            then 2 * B_p else 2 * ε₀) := fun w => by
    by_cases h : w ∈ W_all ∧ w.getD L 0 ≤ M
    · obtain ⟨c, h1, h2, h3, h4⟩ := hc_ex w h.1 h.2
      exact ⟨c, fun _ => h1, h2, h3, fun _ => h4⟩
    · exact ⟨fun _ _ => 0, fun hc => absurd hc h, fun _ _ _ _ => by simp [hBp.le],
        fun _ _ => by simp [hBp.le], fun hc => absurd hc h⟩
  choose cW hcW_00 hcW_bd hcW_pbd hcW_err using hc_ex'
  set ε_b : ℝ := (η₀ / 8) * (δ / 64) / (c_hi * (2 * B_p))
  have hbad_ev := avg_badSet_le fejer_tent_2d_trig hL1 hD1 hM₀_1 hδb hδb8 (by positivity : 0 < ε_b)
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hkl4 : Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / (Real.log (n : ℝ)) ^ 4 < (convQ α (rLow n) : ℝ)}) atTop (𝓝 0) :=
    Tendsto.squeeze' tendsto_const_nhds (khinchin_levy_sharp_pow 4 (by norm_num))
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun n => measureReal_mono (fun α h => ⟨h.1, h.2.1, Or.inl h.2.2⟩) (measure_ne_top _ _))
  have hQ4_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (𝓝 0) := by
      have ht := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
      refine (by simpa using ht.pow 4 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 4 : ℝ)) ^ 4) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hx.le]; norm_num
    have hinf : Tendsto (fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 4) atTop atTop :=
      Tendsto.congr' (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n _; dsimp [Function.comp]; rw [inv_div])
        (Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (h1.comp tendsto_natCast_atTop_atTop)
          (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
              have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
              exact Set.mem_Ioi.mpr (div_pos (pow_pos (Real.log_pos h1n) 4) (by linarith)))))
    exact hinf.eventually_ge_atTop 1
  set h0_shift : ℝ → ℝ := fun α =>
    B_p + ∑ w ∈ W_all.filter (fun w => w.getD L 0 ≤ M), if α ∈ cylSet w then (cW w 0 0).re else 0
  have hh0_m : Measurable h0_shift := measurable_const.add (Finset.measurable_sum _ fun w hw =>
    Measurable.ite (measurableSet_cylSet (fun d hd => ((hW_pos w (Finset.mem_filter.mp hw).1).2 d hd).1))
      measurable_const measurable_const)
  have hh0_bd : ∀ α, 0 ≤ h0_shift α ∧ h0_shift α ≤ 2 * B_p := fun α => by
    have hW_disj : Set.PairwiseDisjoint (W_all : Set (List ℕ)) cylSet := fun u hu v hv hne =>
      cylSet_disjoint_of_ne (fun d hd => ((hW_pos u hu).2 d hd).1) (fun d hd => ((hW_pos v hv).2 d hd).1)
        ((hW_pos u hu).1.trans (hW_pos v hv).1.symm) hne
    have hs_bd : |∑ w ∈ W_all.filter (fun w => w.getD L 0 ≤ M), if α ∈ cylSet w then (cW w 0 0).re else 0| ≤ B_p := by
      by_cases hex : ∃ w ∈ W_all.filter (fun w => w.getD L 0 ≤ M), α ∈ cylSet w
      · obtain ⟨w0, hw0, hα0⟩ := hex
        rw [Finset.sum_eq_single w0 (fun w hw hne => if_neg fun hαw =>
          Set.disjoint_left.mp (hW_disj (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw0).1 hne) hαw hα0)
          (fun h => absurd hw0 h), if_pos hα0]
        exact (Complex.abs_re_le_norm _).trans (hcW_bd w0 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      · push Not at hex; rw [Finset.sum_eq_zero fun w hw => if_neg (hex w hw), abs_zero]; exact hBp.le
    have ⟨hl, hh⟩ := abs_le.mp hs_bd; exact ⟨by linarith, by linarith⟩
  have hh0_const : ∀ u : List ℕ, u.length = L + 1 + D → (∀ d ∈ u, 1 ≤ d) →
      ∃ c : ℝ, ∀ α ∈ cylSet u, h0_shift α = c := fun u hulen hupos => by
    classical
    refine ⟨B_p + ∑ w ∈ W_all.filter (fun w => w.getD L 0 ≤ M), if u = w then (cW w 0 0).re else 0, fun α hα => ?_⟩
    dsimp [h0_shift]; congr 1; refine Finset.sum_congr rfl fun w hw => ?_
    have hwpos : ∀ d ∈ w, 1 ≤ d := fun d hd => ((hW_pos w (Finset.mem_filter.mp hw).1).2 d hd).1
    have hwlen := (hW_pos w (Finset.mem_filter.mp hw).1).1
    by_cases heq : u = w
    · subst heq; simp [hα]
    · simp [heq, show α ∉ cylSet w from fun hαw => Set.disjoint_left.mp (cylSet_disjoint_of_ne hupos hwpos (hulen.trans hwlen.symm) heq) hα hαw]
  set K_nz := (S_f ×ˢ S_f).erase (0, 0)
  set sep : ℕ := L + D + 2 + 2 * Nat.ceil (Real.log (4 * (K_f : ℝ) / δ' + 1) / Real.log 2) + 4
  set C_z : ℝ := 2 * Real.log 2 * c_hi * (2 * B_p) ^ 2 * (2 * ((L : ℝ) + 1 + D) + 4 * gaussMixC / (1 - gaussMixRho))
  set C_nz1 : ℝ := (K_nz.card : ℝ) * c_hi * (2 * (sep : ℝ) + 1) * B_p ^ 2
  set C_nz2 : ℝ := (K_nz.card : ℝ) * c_hi ^ 2 * (W_all.card : ℝ) * B_p ^ 2 * (128 / δ')
  have hη8_nz : 0 < η₀ / 8 := by positivity
  have hδ16_nz : 0 < δ / 16 := by positivity
  have hKnz_pos : (0 : ℝ) < (K_nz.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K_nz.card]
  have hnz_rhs_pos : 0 < (η₀ / 8) ^ 2 * (δ / 32) / ((K_nz.card : ℝ) + 1) :=
    div_pos (mul_pos (sq_pos_of_pos hη8_nz) (by positivity)) hKnz_pos
  filter_upwards [eventually_ge_atTop (3 : ℕ), hreset_ev, hbad_ev, hQ4_ev,
    hkl4.eventually (gt_mem_nhds hδ16_nz),
    hlog_inf.eventually_ge_atTop (max 2 (max (32 * ((L : ℝ) + J₀) * B_p / η₀ + 1) (32 * B_p / η₀ + 1))),
    ((tendsto_inv_atTop_zero.comp hlog_inf).const_mul C_z).eventually
      (gt_mem_nhds (by rw [mul_zero]; exact mul_pos (sq_pos_of_pos (by positivity)) hδ16_nz : C_z * 0 < (η₀ / 16) ^ 2 * (δ / 16))),
    ((tendsto_inv_atTop_zero.comp hlog_inf).const_mul C_nz1).eventually
      (gt_mem_nhds (by rw [mul_zero]; exact hnz_rhs_pos : C_nz1 * 0 < (η₀ / 8) ^ 2 * (δ / 32) / ((K_nz.card : ℝ) + 1))),
    (((tendsto_inv_atTop_zero.comp hlog_inf).pow 2).const_mul C_nz2).eventually
      (gt_mem_nhds (by rw [zero_pow (by decide : 2 ≠ 0), mul_zero]; exact hnz_rhs_pos : C_nz2 * 0 ^ 2 < (η₀ / 8) ^ 2 * (δ / 32) / ((K_nz.card : ℝ) + 1)))]
    with n hn3 hres hbad hQ1 hkl hx_big hz_lt hnz1_lt hnz2_lt
  set x : ℝ := Real.log (n : ℝ)
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx_big
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx2
  have hn_pos : 0 < n := by omega
  have hrL_le : (rLow n : ℝ) ≤ c_hi * x := by
    have h34 : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx_pos.le _
    by_cases hnn : 0 ≤ c_hi * (x - x ^ (3 / 4 : ℝ))
    · exact (Nat.floor_le hnn).trans (mul_le_mul_of_nonneg_left (sub_le_self x h34) hc_hi.le)
    · have h0 : rLow n = 0 := Nat.floor_eq_zero.mpr (lt_trans (lt_of_not_ge hnn) zero_lt_one)
      rw [h0, Nat.cast_zero]; exact mul_nonneg hc_hi.le hx_pos.le
  set Q : ℝ := (n : ℝ) / x ^ 4
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  let W_ok := W_all.filter (fun w => w.getD L 0 ≤ M)
  have hW_disj : Set.PairwiseDisjoint (W_all : Set (List ℕ)) cylSet := fun u hu v hv hne =>
    cylSet_disjoint_of_ne (fun d hd => ((hW_pos u hu).2 d hd).1) (fun d hd => ((hW_pos v hv).2 d hd).1)
      ((hW_pos u hu).1.trans (hW_pos v hv).1.symm) hne
  let wOf (j : ℕ) (α : ℝ) : List ℕ := List.ofFn fun i : Fin (L + 1 + D) => cfDigit α (j - L + i.1)
  let noRes (j : ℕ) (α : ℝ) : Prop :=
    ∀ i ∈ Finset.Ico (j - L) j,
      ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
         Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))
  let hasBig (j : ℕ) (α : ℝ) : Prop := ∃ t ∈ Finset.Icc (j - L) (j + D), M₀ < cfDigit α t
  let isBadJ (j : ℕ) (α : ℝ) : Prop :=
    isBadXY L δ_b (fun s => cylMap ((wOf j α).drop s) (1 / 2)) (fun r => (wOf j α).getD (L - r) 1)
      (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1)))
  let P_j (j : ℕ) (α : ℝ) : ℝ :=
    ∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then
      (∑ k₁ ∈ S_f, ∑ k₂ ∈ S_f, cW w k₁ k₂ *
        eChar k₁ ((n : ℝ) * convTheta α j) * eChar k₂ ((n : ℝ) * convTheta α (j - 1))).re
    else 0
  let P0_j (j : ℕ) (α : ℝ) : ℝ :=
    ∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then (cW w 0 0).re else 0
  let Pnz_j (k : ℤ × ℤ) (j : ℕ) (α : ℝ) : ℂ :=
    (if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
    (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
    ((-1 : ℝ) ^ j : ℂ) *
    (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
    eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1))
  let S_small (α : ℝ) : ℝ := (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0)
  let E_init (α : ℝ) : ℝ := (1 / x) * ∑ j ∈ (Finset.range (rLow n)).filter (· < L + J₀),
    (-1 : ℝ) ^ j * ((if cfDigit α j ≤ M then recTerm α n j else 0) -
      (if L ≤ j then P0_j j α else 0))
  let E_res (α : ℝ) : ℝ := (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n),
    (-1 : ℝ) ^ j * (if noRes j α ∧ cfDigit α j ≤ M then recTerm α n j - P_j j α else 0)
  let E_big (α : ℝ) : ℝ := (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n),
    (-1 : ℝ) ^ j * (if ¬noRes j α ∧ hasBig j α ∧ cfDigit α j ≤ M then recTerm α n j - P_j j α else 0)
  let E_app (α : ℝ) : ℝ := (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n),
    (-1 : ℝ) ^ j * (if ¬noRes j α ∧ ¬hasBig j α ∧ cfDigit α j ≤ M then recTerm α n j - P_j j α else 0)
  let E_rat (α : ℝ) : ℝ := (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n),
    (-1 : ℝ) ^ j * (if α ∈ badRatioSet j K_f B_r δ' then P_j j α - P0_j j α else 0)
  let Z_zero (α : ℝ) : ℝ := (1 / x) * ∑ j ∈ Finset.Ico L (rLow n), (-1 : ℝ) ^ j * P0_j j α
  let Z_nz (α : ℝ) : ℝ := (1 / x) * ∑ k ∈ K_nz, (∑ j ∈ Finset.Ico (L + J₀) (rLow n), Pnz_j k j α).re
  have hP_bd : ∀ j α, |P_j j α| ≤ B_p := fun j α => by
    dsimp [P_j]
    by_cases hex : ∃ w ∈ W_ok, gaussMap^[j - L] α ∈ cylSet w
    · obtain ⟨w0, hw0, hα0⟩ := hex
      rw [Finset.sum_eq_single w0 (fun w hw hne => if_neg fun hαw =>
        Set.disjoint_left.mp (hW_disj (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw0).1 hne) hαw hα0)
        (fun h => absurd hw0 h), if_pos hα0]
      exact hcW_pbd w0 ((n : ℝ) * convTheta α j) ((n : ℝ) * convTheta α (j - 1))
    · push Not at hex; rw [Finset.sum_eq_zero fun w hw => if_neg (hex w hw), abs_zero]; exact hBp.le
  have hP0_bd : ∀ j α, |P0_j j α| ≤ B_p := fun j α => by
    dsimp [P0_j]
    by_cases hex : ∃ w ∈ W_ok, gaussMap^[j - L] α ∈ cylSet w
    · obtain ⟨w0, hw0, hα0⟩ := hex
      rw [Finset.sum_eq_single w0 (fun w hw hne => if_neg fun hαw =>
        Set.disjoint_left.mp (hW_disj (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw0).1 hne) hαw hα0)
        (fun h => absurd hw0 h), if_pos hα0]
      exact (Complex.abs_re_le_norm _).trans (hcW_bd w0 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · push Not at hex; rw [Finset.sum_eq_zero fun w hw => if_neg (hex w hw), abs_zero]; exact hBp.le
  have hP_zero_of_gt : ∀ j α, α ∈ Ioo (0 : ℝ) 1 → Irrational α → L ≤ j → M < cfDigit α j →
      P_j j α = 0 ∧ P0_j j α = 0 ∧ ∀ k, Pnz_j k j α = 0 := fun j α hα hαi hjL hgt => by
    have hnone : ∀ w ∈ W_ok, gaussMap^[j - L] α ∉ cylSet w := fun w hw hmem => by
      have ⟨hwlen, hwbd⟩ := hW_pos w (Finset.mem_filter.mp hw).1
      have hwM := (Finset.mem_filter.mp hw).2
      have ⟨hg0, hg1, hgi⟩ := cfAlpha_irrational hα.1 hα.2 hαi (j - L)
      rw [← gaussMap_iter_eq_cfAlpha α (j - L)] at hg0 hg1 hgi
      have hdw := (mem_cylSet_iff_digits (fun d hd => (hwbd d hd).1) hg0 hg1 hgi).mp hmem ⟨L, by omega⟩
      simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add, show j - L + L = j by omega, List.get_eq_getElem] at hdw
      have hle : w[L]'(by omega) ≤ M := by
        have hlt : L < w.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hwM; exact hwM
      dsimp [cfDigit] at hgt; simp only [one_div] at hdw hgt; rw [hdw] at hgt; exact absurd hle (not_le_of_gt hgt)
    exact ⟨Finset.sum_eq_zero fun w hw => if_neg (hnone w hw),
      Finset.sum_eq_zero fun w hw => if_neg (hnone w hw),
      fun k => by dsimp [Pnz_j]; rw [Finset.sum_eq_zero fun w hw => if_neg (hnone w hw)]; simp⟩
  have hS_decomp : ∀ α ∈ Ioo (0 : ℝ) 1, Irrational α → (convQ α (rLow n) : ℝ) ≤ Q →
      S_small α = E_init α + E_res α + E_big α + E_app α + E_rat α + Z_zero α + Z_nz α := fun α hα hαi hqR => by
    have hP_split : ∀ j ∈ Finset.Ico (L + J₀) (rLow n),
        (-1 : ℝ) ^ j * P_j j α = (-1 : ℝ) ^ j * P0_j j α +
          (-1 : ℝ) ^ j * (if α ∈ badRatioSet j K_f B_r δ' then P_j j α - P0_j j α else 0) +
          ∑ k ∈ K_nz, (Pnz_j k j α).re := fun j hj => by
      have ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      have hq_j : (convQ α j : ℝ) ≤ Q :=
        (by exact_mod_cast convQ_mono_le hα.1 hα.2 hαi hj2.le : (convQ α j : ℝ) ≤ _).trans hqR
      by_cases hbr : α ∈ badRatioSet j K_f B_r δ'
      · simp only [hbr, ↓reduceIte]
        have hz : ∑ k ∈ K_nz, (Pnz_j k j α).re = 0 := Finset.sum_eq_zero fun k _ => by dsimp [Pnz_j]; simp [hbr]
        linarith
      · simp only [hbr, ↓reduceIte, mul_zero, add_zero]
        have hsum_eq : P_j j α = ∑ k ∈ S_f ×ˢ S_f,
            ((∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
              eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1))).re := by
          dsimp [P_j]; rw [← Complex.re_sum, Finset.sum_product]
          by_cases hex : ∃ w ∈ W_ok, gaussMap^[j - L] α ∈ cylSet w
          · obtain ⟨w0, hw0, hα0⟩ := hex
            rw [Finset.sum_eq_single w0 (fun w hw hne => if_neg fun hαw =>
              Set.disjoint_left.mp (hW_disj (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw0).1 hne) hαw hα0)
              (fun h => absurd hw0 h), if_pos hα0]
            congr 1; refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
            rw [Finset.sum_eq_single w0 (fun w hw hne => if_neg fun hαw =>
              Set.disjoint_left.mp (hW_disj (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw0).1 hne) hαw hα0)
              (fun h => absurd hw0 h), if_pos hα0]
          · push Not at hex
            rw [Finset.sum_eq_zero fun w hw => if_neg (hex w hw)]
            have : ∑ k₁ ∈ S_f, ∑ k₂ ∈ S_f,
                (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k₁ k₂ else 0) *
                  eChar k₁ ((n : ℝ) * convTheta α j) * eChar k₂ ((n : ℝ) * convTheta α (j - 1)) = 0 :=
              Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ => by
                rw [Finset.sum_eq_zero fun w hw => if_neg (hex w hw)]; simp
            rw [this, Complex.zero_re]
        have h0_sf : (0 : ℤ) ∈ S_f := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [hsum_eq, ← Finset.add_sum_erase (S_f ×ˢ S_f) _ (a := ((0 : ℤ), (0 : ℤ))) (Finset.mem_product.mpr ⟨h0_sf, h0_sf⟩),
          mul_add, Finset.mul_sum]
        congr 1
        · congr 1; dsimp [P0_j]; rw [eChar_zero, eChar_zero, mul_one, mul_one, Complex.re_sum]
          exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
        · exact Finset.sum_congr rfl fun k _ => by
            dsimp [Pnz_j]; rw [if_pos hq_j, if_pos hbr, one_mul, one_mul]
            have hmul_re : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by
              rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [← Complex.ofReal_pow, show (((-1 : ℝ) ^ j : ℝ) : ℂ) *
                (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
                eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1)) =
                (((-1 : ℝ) ^ j : ℝ) : ℂ) * ((∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
                eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1))) by ring, hmul_re]
    have hZ_swap : Z_nz α = (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), ∑ k ∈ K_nz, (Pnz_j k j α).re := by
      dsimp [Z_nz]; congr 1; simp_rw [Complex.re_sum]; exact Finset.sum_comm
    have hZ0_split : Z_zero α = (1 / x) * ∑ j ∈ (Finset.range (rLow n)).filter (· < L + J₀),
        (-1 : ℝ) ^ j * (if L ≤ j then P0_j j α else 0) +
        (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (-1 : ℝ) ^ j * P0_j j α := by
      dsimp [Z_zero]; rw [← mul_add]; congr 1
      have h1 : ∑ j ∈ (Finset.range (rLow n)).filter (· < L + J₀), (-1 : ℝ) ^ j * (if L ≤ j then P0_j j α else 0) =
          ∑ j ∈ Finset.Ico L (min (L + J₀) (rLow n)), (-1 : ℝ) ^ j * P0_j j α := by
        simp_rw [mul_ite, mul_zero]; rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega)
          fun _ _ => rfl
      rw [h1]
      by_cases hle : L + J₀ ≤ rLow n
      · rw [min_eq_left hle]; exact (Finset.sum_Ico_consecutive _ (by omega : L ≤ L + J₀) hle).symm
      · have he2 : Finset.Ico (L + J₀) (rLow n) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        rw [min_eq_right (by omega : rLow n ≤ L + J₀), he2, Finset.sum_empty, add_zero]
    have hS_split : S_small α = (1 / x) * ∑ j ∈ (Finset.range (rLow n)).filter (· < L + J₀),
        (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0) +
        (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0) := by
      dsimp [S_small]; rw [← mul_add]; congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (rLow n)) (· < L + J₀)]
      congr 1; exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega) fun _ _ => rfl
    rw [hS_split, hZ0_split, hZ_swap]
    dsimp only [E_init, E_res, E_big, E_app, E_rat]
    have hnz_eq : ∑ j ∈ Finset.Ico (L + J₀) (rLow n), ∑ k ∈ K_nz, (Pnz_j k j α).re =
        ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (-1 : ℝ) ^ j *
          ∑ k ∈ K_nz, ((if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
            (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
            eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1))).re :=
      Finset.sum_congr rfl fun j _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
          dsimp [Pnz_j]
          rw [show (if (convQ α j : ℝ) ≤ Q then (1 : ℂ) else 0) *
              (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℂ) else 0) * ((-1 : ℝ) ^ j : ℂ) *
              (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
              eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1)) =
              ((-1 : ℝ) ^ j : ℂ) * ((if (convQ α j : ℝ) ≤ Q then (1 : ℂ) else 0) *
              (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℂ) else 0) *
              (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
              eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1))) by ring,
            ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hnz_eq]
    have hinit_rew : (1 / x) * ∑ j ∈ (Finset.range (rLow n)).filter (· < L + J₀),
          (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0) =
        (1 / x) * ∑ j ∈ (Finset.range (rLow n)).filter (· < L + J₀),
          (-1 : ℝ) ^ j * ((if cfDigit α j ≤ M then recTerm α n j else 0) - (if L ≤ j then P0_j j α else 0)) +
        (1 / x) * ∑ j ∈ (Finset.range (rLow n)).filter (· < L + J₀),
          (-1 : ℝ) ^ j * (if L ≤ j then P0_j j α else 0) := by
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    have htail_rew : ∑ j ∈ Finset.Ico (L + J₀) (rLow n),
          (-1 : ℝ) ^ j * (if cfDigit α j ≤ M then recTerm α n j else 0) =
        (∑ j ∈ Finset.Ico (L + J₀) (rLow n), (-1 : ℝ) ^ j * (if noRes j α ∧ cfDigit α j ≤ M then recTerm α n j - P_j j α else 0)) +
        (∑ j ∈ Finset.Ico (L + J₀) (rLow n), (-1 : ℝ) ^ j * (if ¬noRes j α ∧ hasBig j α ∧ cfDigit α j ≤ M then recTerm α n j - P_j j α else 0)) +
        (∑ j ∈ Finset.Ico (L + J₀) (rLow n), (-1 : ℝ) ^ j * (if ¬noRes j α ∧ ¬hasBig j α ∧ cfDigit α j ≤ M then recTerm α n j - P_j j α else 0)) +
        (∑ j ∈ Finset.Ico (L + J₀) (rLow n), (-1 : ℝ) ^ j * (if α ∈ badRatioSet j K_f B_r δ' then P_j j α - P0_j j α else 0)) +
        (∑ j ∈ Finset.Ico (L + J₀) (rLow n), (-1 : ℝ) ^ j * P0_j j α) +
        (∑ j ∈ Finset.Ico (L + J₀) (rLow n), (-1 : ℝ) ^ j *
          ∑ k ∈ K_nz, ((if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
            (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
            eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1))).re) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjL : L ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      have hps := hP_split j hj
      have hps_rew : ∑ k ∈ K_nz, (Pnz_j k j α).re = (-1 : ℝ) ^ j *
          ∑ k ∈ K_nz, ((if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
            (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
            eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1))).re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
          dsimp [Pnz_j]
          rw [show (if (convQ α j : ℝ) ≤ Q then (1 : ℂ) else 0) *
              (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℂ) else 0) * ((-1 : ℝ) ^ j : ℂ) *
              (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
              eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1)) =
              ((-1 : ℝ) ^ j : ℂ) * ((if (convQ α j : ℝ) ≤ Q then (1 : ℂ) else 0) *
              (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℂ) else 0) *
              (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
              eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1))) by ring,
            ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hps_rew] at hps
      by_cases hM_ok : cfDigit α j ≤ M
      · by_cases hnr : noRes j α
        · simp only [hM_ok, hnr, not_true_eq_false, false_and, ↓reduceIte, and_true]; linarith [hps]
        · by_cases hb : hasBig j α
          · simp only [hM_ok, hnr, hb, not_false_eq_true, not_true_eq_false, true_and, false_and, ↓reduceIte]; linarith [hps]
          · simp only [hM_ok, hnr, hb, not_false_eq_true, true_and, false_and, ↓reduceIte]; linarith [hps]
      · have hp0 := hP_zero_of_gt j α hα hαi hjL (lt_of_not_ge hM_ok)
        simp only [hM_ok, and_false, ↓reduceIte, hp0.1, hp0.2.1]
        have hsum0 : ∑ k ∈ K_nz, ((if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
            (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) *
            eChar k.1 ((n : ℝ) * convTheta α j) * eChar k.2 ((n : ℝ) * convTheta α (j - 1))).re = 0 := by
          have h0 : ∑ k ∈ K_nz, (Pnz_j k j α).re = 0 :=
            Finset.sum_eq_zero fun k _ => congrArg Complex.re (hp0.2.2 k)
          rw [hps_rew] at h0
          have hne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
          exact (mul_eq_zero.mp h0).resolve_left hne
        rw [hsum0]; simp
    rw [hinit_rew, htail_rew]; ring
  have hm_Pj : ∀ j, Measurable (P_j j) := fun j => Finset.measurable_sum W_ok fun w hw =>
    Measurable.ite ((measurableSet_cylSet (fun d hd => ((hW_pos w (Finset.mem_filter.mp hw).1).2 d hd).1)).preimage
      (measurable_gaussMap.iterate (j - L)))
      (Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun k₁ _ => Finset.measurable_sum _ fun k₂ _ =>
        (measurable_const.mul ((eChar_continuous k₁).measurable.comp (measurable_const.mul (measurable_convTheta j)))).mul
          ((eChar_continuous k₂).measurable.comp (measurable_const.mul (measurable_convTheta (j - 1))))))
      measurable_const
  have hm_P0j : ∀ j, Measurable (P0_j j) := fun j => Finset.measurable_sum W_ok fun w hw =>
    Measurable.ite ((measurableSet_cylSet (fun d hd => ((hW_pos w (Finset.mem_filter.mp hw).1).2 d hd).1)).preimage
      (measurable_gaussMap.iterate (j - L))) measurable_const measurable_const
  have hm_noRes : ∀ j, MeasurableSet {α : ℝ | noRes j α} := fun j => by
    have heq : {α : ℝ | noRes j α} = ⋂ i ∈ Finset.Ico (j - L) j,
        {α | 4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧ Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10)}ᶜ := by
      ext α; simp [noRes]
    rw [heq]; refine Finset.measurableSet_biInter _ fun i _ => MeasurableSet.compl ?_
    have hfr : Measurable (fun α => Int.fract ((n : ℝ) * convTheta α i)) := measurable_fract.comp (measurable_const.mul (measurable_convTheta i))
    have hcf : Measurable (fun α => 4 * cfAlpha α i) := by
      have : (fun α => 4 * cfAlpha α i) = fun α => 4 * gaussMap^[i] α := funext fun α => by rw [gaussMap_iter_eq_cfAlpha]
      rw [this]; exact measurable_const.mul (measurable_gaussMap.iterate i)
    exact (measurableSet_le hcf hfr).inter (hfr measurableSet_Icc)
  have hm_hasBig : ∀ j, MeasurableSet {α : ℝ | hasBig j α} := fun j => by
    have heq : {α : ℝ | hasBig j α} = ⋃ t ∈ Finset.Icc (j - L) (j + D), {α | M₀ < cfDigit α t} := by
      ext α; simp [hasBig]
    rw [heq]; exact Finset.measurableSet_biUnion _ fun t _ => measurableSet_lt measurable_const (measurable_cfDigit t)
  have hm_digM : ∀ j, MeasurableSet {α : ℝ | cfDigit α j ≤ M} := fun j => measurableSet_le (measurable_cfDigit j) measurable_const
  have hrt_bd : ∀ j α, α ∈ Ioo (0 : ℝ) 1 → Irrational α → cfDigit α j ≤ M → |recTerm α n j| ≤ B_p :=
    fun j α hα hαi hd => (recTerm_abs_le hα.1 hα.2 hαi n j).trans (by dsimp [B_p]; exact_mod_cast (by omega : cfDigit α j + 1 ≤ M + 1))
  have hEinit_bd : ∀ α ∈ Ioo (0 : ℝ) 1, Irrational α → |E_init α| ≤ η₀ / 8 := fun α hα hαi => by
    have h1 : |E_init α| ≤ (1 / x) * (((L : ℝ) + J₀) * (2 * B_p)) := by
      dsimp [E_init]; rw [abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      calc _ ≤ ∑ _ ∈ (Finset.range (rLow n)).filter (· < L + J₀), (2 * B_p) := Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq (by ring))
            by_cases hm : cfDigit α j ≤ M
            · rw [if_pos hm]; exact hrt_bd j α hα hαi hm
            · rw [if_neg hm, abs_zero]; exact hBp.le
            by_cases hLj : L ≤ j
            · rw [if_pos hLj]; exact hP0_bd j α
            · rw [if_neg hLj, abs_zero]; exact hBp.le
        _ = (((Finset.range (rLow n)).filter (· < L + J₀)).card : ℝ) * (2 * B_p) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((L : ℝ) + J₀) * (2 * B_p) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast ((Finset.card_le_card (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)).trans_eq (Finset.card_range _))) (by positivity)
    have hbig : 32 * ((L : ℝ) + J₀) * B_p / η₀ < x := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_big; linarith
    have : 2 * ((L : ℝ) + J₀) * B_p / x < η₀ / 16 := by
      rw [div_lt_iff₀ hx_pos]; have := (div_lt_iff₀ hη₀).mp hbig; linarith
    linarith [show (1 / x) * (((L : ℝ) + J₀) * (2 * B_p)) = 2 * ((L : ℝ) + J₀) * B_p / x by ring]
  have hmarkov : ∀ {f : ℝ → ℝ} {a b : ℝ}, Measurable f → 0 < a → 0 < b →
      IntegrableOn (fun α => |f α|) (Ioo (0 : ℝ) 1) volume →
      ∫ α in Ioo (0 : ℝ) 1, |f α| < a * b →
      (volume.restrict (Ioo (0 : ℝ) 1)).real {α | a < |f α|} < b := fun {f a b} hmf ha _ hfi hlt => by
    have hms : MeasurableSet {α : ℝ | a < |f α|} := measurableSet_lt measurable_const hmf.abs
    have hle : a * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | a < |f α|} ≤ ∫ α in Ioo (0 : ℝ) 1, |f α| := by
      calc a * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | a < |f α|}
          = ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | a < |f α|}).indicator (fun _ => a) α := by
            rw [integral_indicator hms, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ α in Ioo (0 : ℝ) 1, |f α| :=
            setIntegral_mono_on ((integrableOn_const (C := a) (hs := by simp [Real.volume_Ioo])).indicator hms)
              hfi measurableSet_Ioo fun α _ => by
                by_cases h : a < |f α|
                · rw [Set.indicator_of_mem (show α ∈ {z : ℝ | a < |f z|} from h)]; exact h.le
                · rw [Set.indicator_of_notMem (show α ∉ {z : ℝ | a < |f z|} from h)]; exact abs_nonneg _
    exact lt_of_mul_lt_mul_left (hle.trans_lt hlt) ha.le
  have hm_Eres : Measurable E_res := measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (Measurable.ite ((hm_noRes j).inter (hm_digM j)) ((measurable_recTerm n j).sub (hm_Pj j)) measurable_const))
  have hP_res : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |E_res α|} < δ / 8 := by
    refine hmarkov hm_Eres (by positivity) (by positivity)
      (Integrable.of_bound hm_Eres.abs.aestronglyMeasurable ((rLow n : ℝ) * (2 * B_p) / x) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
        rw [Real.norm_eq_abs, abs_abs]; dsimp [E_res]; rw [abs_mul, abs_of_pos (by positivity)]
        calc _ ≤ (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (2 * B_p) := mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                split_ifs with hc
                · exact (abs_sub _ _).trans (by linarith [hrt_bd j α hα hαi hc.2, hP_bd j α])
                · simp only [abs_zero]; positivity)) (by positivity)
          _ ≤ (rLow n : ℝ) * (2 * B_p) / x := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) ≤ (rLow n : ℝ) := by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)
              rw [show (1 / x) * (((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (2 * B_p)) =
                ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (2 * B_p) / x by ring]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hx_pos.le)) ?_
    have hL1 : ∫ α in Ioo (0 : ℝ) 1, |E_res α| ≤
        (2 * B_p / x) * ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ noRes j α} := by
      have hi_ind : ∀ j, IntegrableOn (fun α => ({α : ℝ | noRes j α}).indicator (fun _ => (1 : ℝ)) α) (Ioo (0 : ℝ) 1) volume :=
        fun j => (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).indicator (hm_noRes j)
      calc _ ≤ ∫ α in Ioo (0 : ℝ) 1, (2 * B_p / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), ({α : ℝ | noRes j α}).indicator (fun _ => (1 : ℝ)) α :=
            integral_mono_ae
              (Integrable.of_bound hm_Eres.abs.aestronglyMeasurable ((rLow n : ℝ) * (2 * B_p) / x) (by
                filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
                rw [Real.norm_eq_abs, abs_abs]; dsimp [E_res]; rw [abs_mul, abs_of_pos (by positivity)]
                calc _ ≤ (1 / x) * ∑ _ ∈ Finset.Ico (L + J₀) (rLow n), (2 * B_p) := mul_le_mul_of_nonneg_left
                      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                        split_ifs with hc
                        · exact (abs_sub _ _).trans (by linarith [hrt_bd j α hα hαi hc.2, hP_bd j α])
                        · simp only [abs_zero]; positivity)) (by positivity)
                  _ ≤ (rLow n : ℝ) * (2 * B_p) / x := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                      have hc : ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) ≤ (rLow n : ℝ) := by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)
                      rw [show (1 / x) * (((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (2 * B_p)) =
                        ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (2 * B_p) / x by ring]
                      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hx_pos.le))
              ((integrable_finsetSum _ fun j _ => hi_ind j).const_mul _) (by
                filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
                dsimp [E_res]; rw [abs_mul, abs_of_pos (by positivity)]
                calc _ ≤ (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (2 * B_p) * ({α : ℝ | noRes j α}).indicator (fun _ => (1 : ℝ)) α :=
                      mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                        split_ifs with hc
                        · rw [Set.indicator_of_mem (show α ∈ {z : ℝ | noRes j z} from hc.1), mul_one]
                          exact (abs_sub _ _).trans (by linarith [hrt_bd j α hα hαi hc.2, hP_bd j α])
                        · simp only [abs_zero]; exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))) (by positivity)
                  _ = _ := by rw [← Finset.mul_sum]; ring)
        _ = (2 * B_p / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | noRes j α} := by
            rw [integral_const_mul, integral_finsetSum _ fun j _ => hi_ind j]
            congr 1; exact Finset.sum_congr rfl fun j _ => by rw [integral_indicator (hm_noRes j), setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => (measureReal_congr (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
              exact propext ⟨fun h => ⟨hα, hαi, h⟩, fun h => h.2.2⟩)).le).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega, (Finset.mem_Ico.mp hj).2⟩) fun _ _ _ => measureReal_nonneg)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hrL_le (show 0 ≤ 2 * B_p / x * δ_r by positivity)
    have hr_pos : 0 < (rLow n : ℝ) ∨ rLow n = 0 := (Nat.eq_zero_or_pos _).symm |> fun h => h.imp (fun hp => by exact_mod_cast hp) id
    rcases hr_pos with hrp | hr0
    · have : (2 * B_p / x) * ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ noRes j α} < (2 * B_p / x) * ((rLow n : ℝ) * δ_r) := by
        have h1 : ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ noRes j α} < (rLow n : ℝ) * δ_r := by
          have := mul_lt_mul_of_pos_left hres hrp
          have hrew : (rLow n : ℝ) * ((1 / (rLow n : ℝ)) * ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ noRes j α}) =
              ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ noRes j α} := by
            field_simp [hrp.ne']
          rwa [hrew] at this
        exact mul_lt_mul_of_pos_left h1 (by positivity)
      calc _ < (2 * B_p / x) * ((rLow n : ℝ) * δ_r) := hL1.trans_lt this
        _ ≤ (2 * B_p / x) * (c_hi * x * δ_r) := by gcongr
        _ = c_hi * (2 * B_p) * δ_r := by field_simp [hx_pos.ne']
        _ ≤ (η₀ / 8) * (δ / 8) := hδr_bd.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · rw [hr0, Finset.Ico_eq_empty_of_le (Nat.zero_le L), Finset.sum_empty, mul_zero] at hL1
      exact hL1.trans_lt (by positivity)
  have hm_Ebig : Measurable E_big := measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (Measurable.ite ((hm_noRes j).compl.inter ((hm_hasBig j).inter (hm_digM j))) ((measurable_recTerm n j).sub (hm_Pj j)) measurable_const))
  have hP_big : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |E_big α|} < δ / 8 := by
    have hhi_Ebig : IntegrableOn (fun α => |E_big α|) (Ioo (0 : ℝ) 1) volume :=
      Integrable.of_bound hm_Ebig.abs.aestronglyMeasurable ((rLow n : ℝ) * (2 * B_p) / x) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
        rw [Real.norm_eq_abs, abs_abs]; dsimp [E_big]; rw [abs_mul, abs_of_pos (by positivity)]
        calc _ ≤ (1 / x) * ∑ _ ∈ Finset.Ico (L + J₀) (rLow n), (2 * B_p) := mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                split_ifs with hc
                · exact (abs_sub _ _).trans (by linarith [hrt_bd j α hα hαi hc.2.2, hP_bd j α])
                · simp only [abs_zero]; positivity)) (by positivity)
          _ ≤ (rLow n : ℝ) * (2 * B_p) / x := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) ≤ (rLow n : ℝ) := by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)
              rw [show (1 / x) * (((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (2 * B_p)) =
                ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (2 * B_p) / x by ring]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hx_pos.le)
    refine hmarkov hm_Ebig (by positivity) (by positivity) hhi_Ebig ?_
    have hi_ind : ∀ j, IntegrableOn (fun α => ({α : ℝ | hasBig j α}).indicator (fun _ => (1 : ℝ)) α) (Ioo (0 : ℝ) 1) volume :=
      fun j => (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).indicator (hm_hasBig j)
    have hL1 : ∫ α in Ioo (0 : ℝ) 1, |E_big α| ≤
        (2 * B_p / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | hasBig j α} := by
      calc _ ≤ ∫ α in Ioo (0 : ℝ) 1, (2 * B_p / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), ({α : ℝ | hasBig j α}).indicator (fun _ => (1 : ℝ)) α :=
            integral_mono_ae hhi_Ebig ((integrable_finsetSum _ fun j _ => hi_ind j).const_mul _) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
              dsimp [E_big]; rw [abs_mul, abs_of_pos (by positivity)]
              calc _ ≤ (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (2 * B_p) * ({α : ℝ | hasBig j α}).indicator (fun _ => (1 : ℝ)) α :=
                    mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                      split_ifs with hc
                      · rw [Set.indicator_of_mem (show α ∈ {z : ℝ | hasBig j z} from hc.2.1), mul_one]
                        exact (abs_sub _ _).trans (by linarith [hrt_bd j α hα hαi hc.2.2, hP_bd j α])
                      · simp only [abs_zero]; exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))) (by positivity)
                _ = _ := by rw [← Finset.mul_sum]; ring)
        _ = _ := by
            rw [integral_const_mul, integral_finsetSum _ fun j _ => hi_ind j]
            congr 1; exact Finset.sum_congr rfl fun j _ => by rw [integral_indicator (hm_hasBig j), setIntegral_const, smul_eq_mul, mul_one]
    have hhb : ∀ j ∈ Finset.Ico (L + J₀) (rLow n),
        (volume.restrict (Ioo (0 : ℝ) 1)).real {α | hasBig j α} ≤ ((L : ℝ) + D + 1) * C_d / (M₀ : ℝ) := fun j hj => by
      have hjL : L ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      have heq : {α : ℝ | hasBig j α} = ⋃ t ∈ Finset.Icc (j - L) (j + D), {α | (M₀ : ℝ) < (cfDigit α t : ℝ)} := by
        ext α; simp only [hasBig, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]; exact_mod_cast Iff.rfl
      rw [heq]
      calc _ ≤ ∑ t ∈ Finset.Icc (j - L) (j + D), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | (M₀ : ℝ) < (cfDigit α t : ℝ)} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ Finset.Icc (j - L) (j + D), C_d / (M₀ : ℝ) := Finset.sum_le_sum fun t _ => by
            simpa [C_d, div_div] using volume_digit_gt t (L := (M₀ : ℝ)) (by exact_mod_cast hM₀_1)
        _ = ((Finset.Icc (j - L) (j + D)).card : ℝ) * (C_d / (M₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((L : ℝ) + D + 1) * C_d / (M₀ : ℝ) := by
            have hc : ((Finset.Icc (j - L) (j + D)).card : ℝ) ≤ (L : ℝ) + D + 1 := by
              exact_mod_cast (by simp [Nat.card_Icc]; omega : (Finset.Icc (j - L) (j + D)).card ≤ L + D + 1)
            rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    calc _ ≤ (2 * B_p / x) * ((rLow n : ℝ) * (((L : ℝ) + D + 1) * C_d / (M₀ : ℝ))) :=
          hL1.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hhb).trans (by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)) (by positivity))) (by positivity))
      _ ≤ (2 * B_p / x) * ((c_hi * x) * (((L : ℝ) + D + 1) * C_d / (M₀ : ℝ))) := by gcongr
      _ = c_hi * (2 * B_p) * ((L : ℝ) + D + 1) * C_d / (M₀ : ℝ) := by field_simp [hx_pos.ne']
      _ < (η₀ / 8) * (δ / 8) := hM₀_bd
  have hm_Eapp : Measurable E_app := measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (Measurable.ite ((hm_noRes j).compl.inter ((hm_hasBig j).compl.inter (hm_digM j))) ((measurable_recTerm n j).sub (hm_Pj j)) measurable_const))
  have hP_app : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |E_app α|} < δ / 8 := by
    have hhi_Eapp : IntegrableOn (fun α => |E_app α|) (Ioo (0 : ℝ) 1) volume :=
      Integrable.of_bound hm_Eapp.abs.aestronglyMeasurable ((rLow n : ℝ) * (2 * B_p) / x) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
        rw [Real.norm_eq_abs, abs_abs]; dsimp [E_app]; rw [abs_mul, abs_of_pos (by positivity)]
        calc _ ≤ (1 / x) * ∑ _ ∈ Finset.Ico (L + J₀) (rLow n), (2 * B_p) := mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                split_ifs with hc
                · exact (abs_sub _ _).trans (by linarith [hrt_bd j α hα hαi hc.2.2, hP_bd j α])
                · simp only [abs_zero]; positivity)) (by positivity)
          _ ≤ (rLow n : ℝ) * (2 * B_p) / x := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) ≤ (rLow n : ℝ) := by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)
              rw [show (1 / x) * (((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (2 * B_p)) =
                ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (2 * B_p) / x by ring]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hx_pos.le)
    refine hmarkov hm_Eapp (by positivity) (by positivity) hhi_Eapp ?_
    let B_set (j : ℕ) : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      (∀ t ∈ Finset.Icc (j - L) (j + D), cfDigit α t ≤ M₀) ∧ isBadJ j α}
    have hm_Bj : ∀ j, L ≤ j → MeasurableSet (B_set j) := fun j hjL => by
      have heq : B_set j = (Ioo (0 : ℝ) 1 ∩ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∩
          ⋃ w ∈ W_all, ({α | gaussMap^[j - L] α ∈ cylSet w} ∩
            {α | isBadXY L δ_b (fun s => cylMap (w.drop s) (1 / 2)) (fun r => w.getD (L - r) 1)
              (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1)))}) := by
        ext α; simp only [B_set, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_range, not_exists, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨hα, hαi, hdle, hb⟩
          refine ⟨⟨hα, fun q hq => hαi ⟨q, hq⟩⟩, wOf j α, Finset.mem_image.mpr ⟨fun i => cfDigit α (j - L + i.1),
            Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨cfDigit_pos hα.1 hα.2 hαi _, hdle _ (Finset.mem_Icc.mpr ⟨by omega, by have := i.2; dsimp [D] at this; omega⟩)⟩, rfl⟩, ?_, hb⟩
          have ⟨hg0, hg1, hgi⟩ := cfAlpha_irrational hα.1 hα.2 hαi (j - L)
          rw [← gaussMap_iter_eq_cfAlpha α (j - L)] at hg0 hg1 hgi
          exact (mem_cylSet_iff_digits (fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hαi _) hg0 hg1 hgi).mpr
            fun i => by dsimp [wOf]; simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add, List.getElem_ofFn, one_div]
        · rintro ⟨⟨hα, hαi'⟩, w, hw, hmem, hb⟩
          have hαi : Irrational α := by rintro ⟨q, hq⟩; exact hαi' q hq
          have ⟨hwlen, hwbd⟩ := hW_pos w hw
          have ⟨hg0, hg1, hgi⟩ := cfAlpha_irrational hα.1 hα.2 hαi (j - L)
          rw [← gaussMap_iter_eq_cfAlpha α (j - L)] at hg0 hg1 hgi
          have hdw := (mem_cylSet_iff_digits (fun d hd => (hwbd d hd).1) hg0 hg1 hgi).mp hmem
          have hweq : wOf j α = w := List.ext_getElem (by simp [wOf, hwlen]; dsimp [D]; omega) fun i hi1 hi2 => by
            have := hdw ⟨i, hi2⟩
            simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add, one_div, List.get_eq_getElem] at this
            simpa only [wOf, List.getElem_ofFn, cfDigit, one_div] using this
          refine ⟨hα, hαi, fun t ht => ?_, by dsimp [isBadJ]; rwa [hweq]⟩
          have hidx : t - (j - L) < w.length := by have := Finset.mem_Icc.mp ht; dsimp [D] at hwlen; omega
          have hadd : j - L + (t - (j - L)) = t := by have := (Finset.mem_Icc.mp ht).1; omega
          have := hdw ⟨t - (j - L), hidx⟩
          simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add, hadd, one_div, List.get_eq_getElem] at this
          dsimp [cfDigit]; simp only [one_div]; rw [this]; exact (hwbd _ (List.getElem_mem hidx)).2
      rw [heq]
      refine (measurableSet_Ioo.inter (MeasurableSet.compl (Set.countable_range _).measurableSet)).inter
        (Finset.measurableSet_biUnion W_all fun w hw => ?_)
      have hmv : ∀ r, Measurable (fun α => bwdV (fun k => w.getD (L - k) 1)
          (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r) := fun r =>
        (bwdV_meas _ r).comp ((measurable_fract.comp (measurable_const.mul (measurable_convTheta j))).prodMk
          (measurable_fract.comp (measurable_const.mul (measurable_convTheta (j - 1)))))
      have hmd : ∀ (f : ℝ → ℝ), Measurable f → MeasurableSet {α : ℝ | distInt (f α) ≤ δ_b} := fun f hf =>
        measurableSet_le ((measurable_fract.comp hf).min (measurable_const.sub (measurable_fract.comp hf))) measurable_const
      refine ((measurableSet_cylSet (fun d hd => ((hW_pos w hw).2 d hd).1)).preimage (measurable_gaussMap.iterate _)).inter ?_
      have hm_b1 : MeasurableSet {α : ℝ | ∃ r ∈ Finset.range (L + 1),
          distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r) ≤ δ_b ∨
          distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r - 4 / 10) ≤ δ_b ∨
          distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r - 9 / 10) ≤ δ_b ∨
          distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r - 4 * cylMap (w.drop (L - r)) (1 / 2)) ≤ δ_b} := by
        have hrew : {α : ℝ | ∃ r ∈ Finset.range (L + 1),
            distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r) ≤ δ_b ∨
            distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r - 4 / 10) ≤ δ_b ∨
            distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r - 9 / 10) ≤ δ_b ∨
            distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r - 4 * cylMap (w.drop (L - r)) (1 / 2)) ≤ δ_b} =
            ⋃ r ∈ Finset.range (L + 1),
              ({α | distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r) ≤ δ_b} ∪
               {α | distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r - 4 / 10) ≤ δ_b}) ∪
              ({α | distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r - 9 / 10) ≤ δ_b} ∪
               {α | distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r - 4 * cylMap (w.drop (L - r)) (1 / 2)) ≤ δ_b}) := by
          ext α; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union, exists_prop]
          constructor
          · rintro ⟨r, hr, h⟩; exact ⟨r, hr, by rcases h with h | h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)⟩
          · rintro ⟨r, hr, h⟩; exact ⟨r, hr, by rcases h with (h | h) | (h | h); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))⟩
        rw [hrew]
        exact Finset.measurableSet_biUnion (Finset.range (L + 1)) fun r _ =>
          ((hmd _ (hmv r)).union (hmd _ ((hmv r).sub measurable_const))).union
            ((hmd _ ((hmv r).sub measurable_const)).union (hmd _ ((hmv r).sub measurable_const)))
      have hm_b2 : MeasurableSet {α : ℝ | ∃ r ∈ Finset.range L, ∃ m ∈ Finset.range 4,
          distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r -
            (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) (r + 1) + (m : ℝ)) * cylMap (w.drop (L - r)) (1 / 2)) ≤ δ_b} := by
        have hrew : {α : ℝ | ∃ r ∈ Finset.range L, ∃ m ∈ Finset.range 4,
            distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r -
              (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) (r + 1) + (m : ℝ)) * cylMap (w.drop (L - r)) (1 / 2)) ≤ δ_b} =
            ⋃ r ∈ Finset.range L, ⋃ m ∈ Finset.range 4,
              {α | distInt (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) r -
                (bwdV (fun k => w.getD (L - k) 1) (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1))) (r + 1) + (m : ℝ)) * cylMap (w.drop (L - r)) (1 / 2)) ≤ δ_b} := by
          ext α; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        rw [hrew]
        exact Finset.measurableSet_biUnion (Finset.range L) fun r _ =>
          Finset.measurableSet_biUnion (Finset.range 4) fun m _ =>
            hmd _ ((hmv r).sub (((hmv (r + 1)).add measurable_const).mul measurable_const))
      exact hm_b1.union hm_b2
    have hpt : ∀ j ∈ Finset.Ico (L + J₀) (rLow n), ∀ α ∈ Ioo (0 : ℝ) 1, Irrational α →
        |if ¬noRes j α ∧ ¬hasBig j α ∧ cfDigit α j ≤ M then recTerm α n j - P_j j α else 0| ≤
          ((M : ℝ) + 2) * δ_b + 2 * ε₀ + (2 * B_p) * (B_set j).indicator (fun _ => (1 : ℝ)) α := fun j hj α hα hαi => by
      have hjL : L ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
      split_ifs with hc
      · by_cases hbd : isBadJ j α
        · have hmem : α ∈ B_set j := ⟨hα, hαi, fun t ht => by by_contra hgt; push Not at hgt; exact hc.2.1 ⟨t, ht, hgt⟩, hbd⟩
          rw [Set.indicator_of_mem hmem, mul_one]
          have h1 : |recTerm α n j - P_j j α| ≤ 2 * B_p :=
            (abs_sub _ _).trans (by linarith [hrt_bd j α hα hαi hc.2.2, hP_bd j α])
          linarith [h1, show 0 ≤ ((M : ℝ) + 2) * δ_b + 2 * ε₀ by positivity]
        · have hnot : α ∉ B_set j := fun h => hbd h.2.2.2
          rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
          have hdle : ∀ t ∈ Finset.Icc (j - L) (j + D), cfDigit α t ≤ M₀ := fun t ht => by
            by_contra hgt; push Not at hgt; exact hc.2.1 ⟨t, ht, hgt⟩
          have hw0_mem : wOf j α ∈ W_all := Finset.mem_image.mpr ⟨fun i => cfDigit α (j - L + i.1),
            Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨cfDigit_pos hα.1 hα.2 hαi _, hdle _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩, rfl⟩
          have hw0_M : (wOf j α).getD L 0 ≤ M := by
            have hlt : L < (wOf j α).length := by simp [wOf]; omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, wOf, List.getElem_ofFn]
            rw [show j - L + L = j by omega]; exact hc.2.2
          have hw0_ok : wOf j α ∈ W_ok := Finset.mem_filter.mpr ⟨hw0_mem, hw0_M⟩
          have hα_in : gaussMap^[j - L] α ∈ cylSet (wOf j α) := by
            have ⟨hg0, hg1, hgi⟩ := cfAlpha_irrational hα.1 hα.2 hαi (j - L)
            rw [← gaussMap_iter_eq_cfAlpha α (j - L)] at hg0 hg1 hgi
            exact (mem_cylSet_iff_digits (fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hαi _) hg0 hg1 hgi).mpr
              fun i => by dsimp [wOf]; simp only [gaussMap_iter_eq_cfAlpha, cfDigit, cfAlpha_add, List.getElem_ofFn, one_div]
          have hPj_eq : P_j j α = (∑ k₁ ∈ S_f, ∑ k₂ ∈ S_f, cW (wOf j α) k₁ k₂ *
              eChar k₁ ((n : ℝ) * convTheta α j) * eChar k₂ ((n : ℝ) * convTheta α (j - 1))).re := by
            dsimp [P_j]
            rw [Finset.sum_eq_single (wOf j α) (fun w hw hne => if_neg fun hαw =>
              Set.disjoint_left.mp (hW_disj (Finset.mem_filter.mp hw).1 hw0_mem hne) hαw hα_in)
              (fun h => absurd hw0_ok h), if_pos hα_in]
          have hper_e : (∑ k₁ ∈ S_f, ∑ k₂ ∈ S_f, cW (wOf j α) k₁ k₂ *
              eChar k₁ (Int.fract ((n : ℝ) * convTheta α j)) * eChar k₂ (Int.fract ((n : ℝ) * convTheta α (j - 1)))) =
              (∑ k₁ ∈ S_f, ∑ k₂ ∈ S_f, cW (wOf j α) k₁ k₂ *
              eChar k₁ ((n : ℝ) * convTheta α j) * eChar k₂ ((n : ℝ) * convTheta α (j - 1))) :=
            Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by
              have hf : ∀ (k : ℤ) (z : ℝ), eChar k (Int.fract z) = eChar k z := fun k z => by
                conv_rhs => rw [show z = Int.fract z + (⌊z⌋ : ℝ) by linarith [Int.fract_add_floor z]]
                exact (eChar_add_int k _ _).symm
              rw [hf, hf]
          have hα_cl : ∀ s ≤ L, |cylMap ((wOf j α).drop s) (1 / 2) - cfAlpha α (j - (L - s))| ≤ δ_b / 16 := fun s hs => by
            have hidx : j - (L - s) = j - L + s := by omega
            rw [hidx]
            have hca := cfAlpha_irrational hα.1 hα.2 hαi (j - L + s)
            have hmem_s : cfAlpha α (j - L + s) ∈ cylSet ((wOf j α).drop s) :=
              (mem_cylSet_iff_digits (fun d hd => by
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hd); exact cfDigit_pos hα.1 hα.2 hαi _)
                hca.1 hca.2.1 hca.2.2).mpr fun i => by
                  rw [List.get_eq_getElem, List.getElem_drop]; dsimp only [wOf]; rw [List.getElem_ofFn]
                  rw [show cfDigit (cfAlpha α (j - L + s)) i.1 = cfDigit α (j - L + s + i.1) by simp only [cfDigit, cfAlpha_add]]
                  exact congrArg (cfDigit α) (by dsimp; omega)
            obtain ⟨y, hy, hy_eq⟩ := hmem_s
            rw [← hy_eq]
            exact hD_diam _ (by rw [List.length_drop]; simp [wOf]; omega) (fun d hd => by
              obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hd); exact cfDigit_pos hα.1 hα.2 hαi _)
              (1 / 2) (by norm_num) y hy
          have hαn_cl : |cylMap ((wOf j α).drop (L + 1)) (1 / 2) - cfAlpha α (j + 1)| ≤ δ_b := by
            have hca := cfAlpha_irrational hα.1 hα.2 hαi (j + 1)
            have hmem_n : cfAlpha α (j + 1) ∈ cylSet ((wOf j α).drop (L + 1)) :=
              (mem_cylSet_iff_digits (fun d hd => by
                obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hd); exact cfDigit_pos hα.1 hα.2 hαi _)
                hca.1 hca.2.1 hca.2.2).mpr fun i => by
                  rw [List.get_eq_getElem, List.getElem_drop]; dsimp only [wOf]; rw [List.getElem_ofFn]
                  rw [show cfDigit (cfAlpha α (j + 1)) i.1 = cfDigit α (j + 1 + i.1) by simp only [cfDigit, cfAlpha_add]]
                  exact congrArg (cfDigit α) (by dsimp; omega)
            obtain ⟨y, hy, hy_eq⟩ := hmem_n
            rw [← hy_eq]
            exact (hD_diam _ (by rw [List.length_drop, List.length_ofFn]; omega) (fun d hd => by
              obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hd); exact cfDigit_pos hα.1 hα.2 hαi _)
              (1 / 2) (by norm_num) y hy).trans (by linarith)
          have hα_prod' : ∀ s, cylMap ((wOf j α).drop s) (1 / 2) * cylMap ((wOf j α).drop (s + 1)) (1 / 2) < 1 / 2 := fun s => by
            have hwpos : ∀ d ∈ wOf j α, 1 ≤ d := fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hαi _
            by_cases hlt : s < (wOf j α).length
            · rw [List.drop_eq_getElem_cons hlt, cylMap_cons (hwpos _ (List.getElem_mem hlt)) (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (by norm_num), cylMap_singleton]
              have hd1 : (1 : ℝ) ≤ ((wOf j α)[s]'hlt : ℝ) := by exact_mod_cast hwpos _ (List.getElem_mem hlt)
              have hb2 := cylMap_mem_Ioo (w := (wOf j α).drop (s + 1)) (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (y := (1 / 2 : ℝ)) (by norm_num)
              by_cases hlt2 : s + 1 < (wOf j α).length
              · rw [List.drop_eq_getElem_cons hlt2, cylMap_cons (hwpos _ (List.getElem_mem hlt2)) (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (by norm_num), cylMap_singleton]
                have hd2 : (1 : ℝ) ≤ ((wOf j α)[s + 1]'hlt2 : ℝ) := by exact_mod_cast hwpos _ (List.getElem_mem hlt2)
                have hb3 := cylMap_mem_Ioo (w := (wOf j α).drop (s + 2)) (fun d hd => hwpos d (List.mem_of_mem_drop hd)) (y := (1 / 2 : ℝ)) (by norm_num)
                have h2_pos : 0 < ((wOf j α)[s + 1]'hlt2 : ℝ) + cylMap ((wOf j α).drop (s + 2)) (1 / 2) := by linarith [hb3.1]
                rw [one_div_mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
                set d1 : ℝ := ((wOf j α)[s]'hlt : ℝ)
                set d2 : ℝ := ((wOf j α)[s + 1]'hlt2 : ℝ)
                set a3 : ℝ := cylMap ((wOf j α).drop (s + 2)) (1 / 2)
                have h12 : 1 ≤ d1 * d2 := one_le_mul_of_one_le_of_one_le hd1 hd2
                have h13 : 0 < d1 * a3 := mul_pos (by linarith) hb3.1
                have hmul_eq : (d1 + 1 / (d2 + a3)) * (d2 + a3) = d1 * d2 + d1 * a3 + 1 := by field_simp [h2_pos.ne']
                linarith
              · rw [List.drop_eq_nil_of_le (by omega), cylMap_nil]
                have : (1 : ℝ) / (((wOf j α)[s]'hlt : ℝ) + 1 / 2) * (1 / 2) ≤ (1 / (3 / 2 : ℝ)) * (1 / 2) :=
                  mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) (by linarith)) (by norm_num)
                linarith
            · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega), cylMap_nil]; norm_num
          have hfm := fwdModelPhi_approx_recTerm hα.1 hα.2 hαi hjL hL1 hc.2.2 hδb (by linarith)
            (fun s => cylMap ((wOf j α).drop s) (1 / 2)) (cylMap ((wOf j α).drop (L + 1)) (1 / 2))
            (fun r => (wOf j α).getD (L - r) 1)
            (fun r hr => by
              have hlt : L - r < (wOf j α).length := by simp [wOf]; omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
              simp only [wOf, List.getElem_ofFn, show j - L + (L - r) = j - r by omega])
            (fun s _ => cylMap_mem_Ioo (fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hd); exact cfDigit_pos hα.1 hα.2 hαi _) (by norm_num))
            hα_prod' hα_cl
            (cylMap_mem_Ioo (fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hd); exact cfDigit_pos hα.1 hα.2 hαi _) (by norm_num))
            hαn_cl hbd
          have hst_true : (fwdState (fun s => cylMap ((wOf j α).drop s) (1 / 2))
              (fun s => bwdV (fun r => (wOf j α).getD (L - r) 1) (Int.fract ((n : ℝ) * convTheta α j))
                (Int.fract ((n : ℝ) * convTheta α (j - 1))) (L - s)) L).1 = true := by
            by_contra hf; exact hc.1 (hfm.1 (Bool.eq_false_iff.mpr hf))
          have h1 := hfm.2 hst_true
          have h2 := hcW_err (wOf j α) ⟨hw0_mem, hw0_M⟩ (Int.fract ((n : ℝ) * convTheta α j)) (Int.fract ((n : ℝ) * convTheta α (j - 1)))
          rw [if_neg (by dsimp [isBadJ] at hbd; exact hbd)] at h2
          rw [hper_e, ← hPj_eq] at h2
          rw [abs_sub_comm] at h1
          exact (abs_sub_le _ _ _).trans (by linarith)
      · rw [abs_zero]; exact add_nonneg (by positivity) (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    have hi_B : ∀ j, L ≤ j → IntegrableOn (fun α => (B_set j).indicator (fun _ => (1 : ℝ)) α) (Ioo (0 : ℝ) 1) volume :=
      fun j hjL => (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).indicator (hm_Bj j hjL)
    have hL1 : ∫ α in Ioo (0 : ℝ) 1, |E_app α| ≤
        c_hi * (((M : ℝ) + 2) * δ_b + 2 * ε₀) + c_hi * (2 * B_p) * (112 * ((L : ℝ) + 1) * δ_b + ε_b) := by
      have hi_app_j : ∀ j ∈ Finset.Ico (L + J₀) (rLow n), IntegrableOn (fun α =>
          (((M : ℝ) + 2) * δ_b + 2 * ε₀) + (2 * B_p) * (B_set j).indicator (fun _ => (1 : ℝ)) α) (Ioo (0 : ℝ) 1) volume :=
        fun j hj => (integrableOn_const (hs := by simp [Real.volume_Ioo])).add ((hi_B j (by have := (Finset.mem_Ico.mp hj).1; omega)).const_mul _)
      have h1 : ∫ α in Ioo (0 : ℝ) 1, |E_app α| ≤
          (1 / x) * ((rLow n : ℝ) * (((M : ℝ) + 2) * δ_b + 2 * ε₀) +
            (2 * B_p) * ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (B_set j)) := by
        calc _ ≤ ∫ α in Ioo (0 : ℝ) 1, (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n),
              ((((M : ℝ) + 2) * δ_b + 2 * ε₀) + (2 * B_p) * (B_set j).indicator (fun _ => (1 : ℝ)) α) :=
              integral_mono_ae hhi_Eapp
                ((integrable_finsetSum _ hi_app_j).const_mul _) (by
                  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
                  dsimp [E_app]; rw [abs_mul, abs_of_pos (by positivity)]
                  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => by
                    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hpt j hj α hα hαi)) (by positivity))
          _ = (1 / x) * (((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (((M : ℝ) + 2) * δ_b + 2 * ε₀) +
                (2 * B_p) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (B_set j)) := by
              rw [integral_const_mul, integral_finsetSum _ hi_app_j]
              congr 1
              have hsum_j : ∀ j ∈ Finset.Ico (L + J₀) (rLow n), ∫ α in Ioo (0 : ℝ) 1, ((((M : ℝ) + 2) * δ_b + 2 * ε₀) + (2 * B_p) * (B_set j).indicator (fun _ => (1 : ℝ)) α) =
                  (((M : ℝ) + 2) * δ_b + 2 * ε₀) + (2 * B_p) * (volume.restrict (Ioo (0 : ℝ) 1)).real (B_set j) := fun j hj => by
                have hjL : L ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
                have hia := integral_add (integrableOn_const (C := ((M : ℝ) + 2) * δ_b + 2 * ε₀) (hs := by simp [Real.volume_Ioo])) ((hi_B j hjL).const_mul (2 * B_p))
                rw [hia, setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul, integral_const_mul,
                  integral_indicator (hm_Bj j hjL), setIntegral_const, smul_eq_mul, mul_one]
              rw [Finset.sum_congr rfl hsum_j, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right (by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)) (by positivity))
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hj).1; omega, (Finset.mem_Ico.mp hj).2⟩) fun _ _ _ => measureReal_nonneg) (by positivity))) (by positivity)
      rcases (Nat.eq_zero_or_pos (rLow n)).symm with hrp | hr0
      · have hrpr : (0 : ℝ) < (rLow n : ℝ) := by exact_mod_cast hrp
        have hb_sum : ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (B_set j) ≤
            (rLow n : ℝ) * (112 * ((L : ℝ) + 1) * δ_b + ε_b) := by
          have hmul_lt := mul_le_mul_of_nonneg_left hbad hrpr.le
          have hrew : (rLow n : ℝ) * ((1 / (rLow n : ℝ)) * ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (B_set j)) =
              ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (B_set j) := by
            field_simp [hrpr.ne']
          rwa [hrew] at hmul_lt
        calc _ ≤ (1 / x) * ((rLow n : ℝ) * (((M : ℝ) + 2) * δ_b + 2 * ε₀) +
                (2 * B_p) * ((rLow n : ℝ) * (112 * ((L : ℝ) + 1) * δ_b + ε_b))) := h1.trans (by gcongr)
          _ ≤ (1 / x) * ((c_hi * x) * (((M : ℝ) + 2) * δ_b + 2 * ε₀) +
                (2 * B_p) * ((c_hi * x) * (112 * ((L : ℝ) + 1) * δ_b + ε_b))) := by gcongr
          _ = _ := by field_simp [hx_pos.ne']
      · simp [hr0] at h1; exact h1.trans (by positivity)
    have hε0_e : c_hi * (2 * ε₀) = (η₀ / 8) * (δ / 16) := by dsimp [ε₀]; field_simp [hc_hi.ne']; ring
    have hεb_e : c_hi * (2 * B_p) * ε_b = (η₀ / 8) * (δ / 64) := by dsimp [ε_b]; field_simp [hc_hi.ne', hBp.ne']
    have hdist : c_hi * (((M : ℝ) + 2) * δ_b + 2 * ε₀) + c_hi * (2 * B_p) * (112 * ((L : ℝ) + 1) * δ_b + ε_b) =
        c_hi * ((M : ℝ) + 2) * δ_b + c_hi * (2 * ε₀) + c_hi * (2 * B_p) * (112 * ((L : ℝ) + 1) * δ_b) + c_hi * (2 * B_p) * ε_b := by ring
    have hpos : 0 < η₀ * δ := mul_pos hη₀ hδ
    linarith [hL1, hδb_app, hδb_bad, hε0_e, hεb_e, hdist, hpos]
  have hm_Erat : Measurable E_rat := measurable_const.mul (Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (Measurable.ite (measurableSet_badRatioSet j K_f B_r δ') ((hm_Pj j).sub (hm_P0j j)) measurable_const))
  have hP_rat : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |E_rat α|} < δ / 16 := by
    have hi_Erat : IntegrableOn (fun α => |E_rat α|) (Ioo (0 : ℝ) 1) volume :=
      Integrable.of_bound hm_Erat.abs.aestronglyMeasurable ((rLow n : ℝ) * (2 * B_p) / x) (Eventually.of_forall fun α => by
        rw [Real.norm_eq_abs, abs_abs]; dsimp [E_rat]; rw [abs_mul, abs_of_pos (by positivity)]
        calc _ ≤ (1 / x) * ∑ _ ∈ Finset.Ico (L + J₀) (rLow n), (2 * B_p) := mul_le_mul_of_nonneg_left
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                split_ifs
                · exact (abs_sub _ _).trans (by linarith [hP_bd j α, hP0_bd j α])
                · simp only [abs_zero]; positivity)) (by positivity)
          _ ≤ (rLow n : ℝ) * (2 * B_p) / x := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have hc : ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) ≤ (rLow n : ℝ) := by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)
              rw [show (1 / x) * (((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (2 * B_p)) =
                ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * (2 * B_p) / x by ring]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hx_pos.le)
    refine hmarkov hm_Erat (by positivity) (by positivity) hi_Erat ?_
    have hi_ind : ∀ j, IntegrableOn (fun α => (badRatioSet j K_f B_r δ').indicator (fun _ => (1 : ℝ)) α) (Ioo (0 : ℝ) 1) volume :=
      fun j => (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).indicator (measurableSet_badRatioSet j K_f B_r δ')
    have hL1 : ∫ α in Ioo (0 : ℝ) 1, |E_rat α| ≤
        (2 * B_p / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (badRatioSet j K_f B_r δ') := by
      calc _ ≤ ∫ α in Ioo (0 : ℝ) 1, (2 * B_p / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (badRatioSet j K_f B_r δ').indicator (fun _ => (1 : ℝ)) α :=
            setIntegral_mono_on hi_Erat ((integrable_finsetSum _ fun j _ => hi_ind j).const_mul _) measurableSet_Ioo fun α _ => by
              dsimp [E_rat]; rw [abs_mul, abs_of_pos (by positivity)]
              calc _ ≤ (1 / x) * ∑ j ∈ Finset.Ico (L + J₀) (rLow n), (2 * B_p) * (badRatioSet j K_f B_r δ').indicator (fun _ => (1 : ℝ)) α :=
                    mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                      split_ifs with hb
                      · rw [Set.indicator_of_mem hb, mul_one]; exact (abs_sub _ _).trans (by linarith [hP_bd j α, hP0_bd j α])
                      · simp only [abs_zero]; exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))) (by positivity)
                _ = _ := by rw [← Finset.mul_sum]; ring
        _ = _ := by
            rw [integral_const_mul, integral_finsetSum _ fun j _ => hi_ind j]
            congr 1; exact Finset.sum_congr rfl fun j _ => by rw [integral_indicator (measurableSet_badRatioSet j K_f B_r δ'), setIntegral_const, smul_eq_mul, mul_one]
    have hcard_ge1 : (1 : ℝ) ≤ (S_f.card : ℝ) ^ 2 := by
      have : 1 ≤ S_f.card := Finset.card_pos.mpr ⟨0, by simp [S_f]⟩
      exact one_le_pow₀ (by exact_mod_cast this)
    calc _ ≤ (2 * B_p / x) * ((rLow n : ℝ) * ε_rat) := hL1.trans (mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun j hj => (reverse_ratio_bad_measure (by have := (Finset.mem_Ico.mp hj).1; omega) hKf1 hBr1 hδ'_pos hδ'_le
              (hJ₀_q j (by have := (Finset.mem_Ico.mp hj).1; omega))).trans (by simpa [C_d, div_div] using hrat_bd.le)).trans
              (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)) hεr.le)) (by positivity))
      _ ≤ (2 * B_p / x) * ((c_hi * x) * ε_rat) := by gcongr
      _ = c_hi * (2 * B_p) * ε_rat := by field_simp [hx_pos.ne']
      _ = (η₀ / 8) * (δ / 32) / (S_f.card : ℝ) ^ 2 := by
            have hSfp : (S_f.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)).ne'
            dsimp [ε_rat]; field_simp [hc_hi.ne', hBp.ne', hSfp]
      _ ≤ (η₀ / 8) * (δ / 32) := div_le_self (by positivity) hcard_ge1
      _ < (η₀ / 8) * (δ / 16) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hm_Zz : Measurable Z_zero := measurable_const.mul (Finset.measurable_sum _ fun j _ => measurable_const.mul (hm_P0j j))
  have hP_zero : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |Z_zero α|} < δ / 16 := by
    set μs : ℝ := ∫ α, h0_shift α ∂gaussMeasure
    have hμs_0 : 0 ≤ μs := integral_nonneg fun α => (hh0_bd α).1
    have hμs_hi : μs ≤ 2 * B_p := (integral_mono (Integrable.of_bound hh0_m.aestronglyMeasurable (2 * B_p)
      (Eventually.of_forall fun α => by rw [Real.norm_eq_abs, abs_of_nonneg (hh0_bd α).1]; exact (hh0_bd α).2))
      (integrable_const (2 * B_p)) fun α => (hh0_bd α).2).trans_eq (by simp)
    have hμs_bd : |μs - B_p| ≤ B_p := abs_le.mpr ⟨by linarith, by linarith⟩
    let Z1 (α : ℝ) : ℝ := (1 / x) * ∑ j ∈ Finset.Ico L (rLow n), (-1 : ℝ) ^ j * (h0_shift (gaussMap^[j - L] α) - μs)
    let Z2 : ℝ := (1 / x) * ∑ j ∈ Finset.Ico L (rLow n), (-1 : ℝ) ^ j * (μs - B_p)
    have hZ_eq : ∀ α, Z_zero α = Z1 α + Z2 := fun α => by
      dsimp [Z_zero, Z1, Z2]; rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun j _ => by
        have : P0_j j α = h0_shift (gaussMap^[j - L] α) - B_p := by dsimp [P0_j, h0_shift, W_ok]; ring
        rw [this]; ring
    have hZ2_lt : |Z2| < η₀ / 16 := by
      have halt : |∑ j ∈ Finset.Ico L (rLow n), (-1 : ℝ) ^ j| ≤ 1 := by
        have hrew : ∑ j ∈ Finset.Ico L (rLow n), (-1 : ℝ) ^ j = (-1 : ℝ) ^ L * ∑ t ∈ Finset.range (rLow n - L), (-1 : ℝ) ^ t := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by rw [pow_add]
        rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        clear hrew; induction (rLow n - L) with
        | zero => simp
        | succ k ih =>
            have hpar : ∀ m : ℕ, ∑ t ∈ Finset.range m, (-1 : ℝ) ^ t = if Even m then 0 else 1 := fun m => by
              induction m with
              | zero => simp
              | succ r ihr =>
                  rw [Finset.sum_range_succ, ihr]
                  rcases Nat.even_or_odd r with he | ho
                  · simp [he, show ¬Even (r + 1) by intro h; exact (Nat.not_even_iff_odd.mpr (he.add_one)) h, he.neg_one_pow]
                  · simp [Nat.not_even_iff_odd.mpr ho, ho.add_one, ho.neg_one_pow]
            rw [hpar (k + 1)]; split_ifs <;> norm_num
      have hbig : 32 * B_p / η₀ < x := by
        have := ((le_max_right _ _).trans (le_max_right _ _)).trans hx_big; linarith
      dsimp [Z2]; rw [← Finset.sum_mul, abs_mul, abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ (1 / x) * (1 * B_p) := mul_le_mul_of_nonneg_left (mul_le_mul halt hμs_bd (abs_nonneg _) zero_le_one) (by positivity)
        _ = B_p / x := by ring
        _ < η₀ / 16 := by rw [div_lt_iff₀ hx_pos]; have := (div_lt_iff₀ hη₀).mp hbig; linarith
    have hsub : {α : ℝ | η₀ / 8 < |Z_zero α|} ⊆ {α | η₀ / 16 < |Z1 α|} := fun α hα => by
      change η₀ / 8 < |Z_zero α| at hα
      have hle_tri := abs_add_le (Z1 α) Z2
      rw [← hZ_eq α] at hle_tri
      exact show η₀ / 16 < |Z1 α| by linarith [hα, hZ2_lt, hle_tri]
    have hZ1_sq : ∫ α in Ioo (0 : ℝ) 1, (Z1 α) ^ 2 < (η₀ / 16) ^ 2 * (δ / 16) := by
      have hsq_eq : (fun α => (Z1 α) ^ 2) = fun α =>
          ((1 / x) * ∑ t ∈ Finset.range (rLow n - L), (-1 : ℝ) ^ t * (h0_shift (gaussMap^[t] α) - μs)) ^ 2 := funext fun α => by
        dsimp [Z1]; rw [Finset.sum_Ico_eq_sum_range]
        have : ∑ t ∈ Finset.range (rLow n - L), (-1 : ℝ) ^ (L + t) * (h0_shift (gaussMap^[L + t - L] α) - μs) =
            (-1 : ℝ) ^ L * ∑ t ∈ Finset.range (rLow n - L), (-1 : ℝ) ^ t * (h0_shift (gaussMap^[t] α) - μs) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [pow_add, Nat.add_sub_cancel_left]; ring
        rw [this, mul_pow, mul_pow, show ((-1 : ℝ) ^ L) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
      rw [hsq_eq]
      have hbd := alt_cf_sum_l2_bd (Wlen := L + 1 + D) (by omega) (by positivity : 0 ≤ 2 * B_p)
        h0_shift hh0_m hh0_bd hh0_const (rLow n - L) hx_pos
      calc _ ≤ 2 * Real.log 2 * ((rLow n - L : ℕ) : ℝ) * (2 * B_p) ^ 2 *
              (2 * ((L + 1 + D : ℕ) : ℝ) + 4 * gaussMixC / (1 - gaussMixRho)) / x ^ 2 := hbd
        _ ≤ 2 * Real.log 2 * (c_hi * x) * (2 * B_p) ^ 2 *
              (2 * ((L : ℝ) + 1 + D) + 4 * gaussMixC / (1 - gaussMixRho)) / x ^ 2 := by
            have hle : ((rLow n - L : ℕ) : ℝ) ≤ c_hi * x := (Nat.cast_le.mpr (Nat.sub_le (rLow n) L)).trans hrL_le
            have hnn : 0 ≤ 2 * ((L : ℝ) + 1 + D) + 4 * gaussMixC / (1 - gaussMixRho) := by
              have := gaussMixC_pos; have := gaussMixRho_lt_one; positivity
            push_cast; gcongr
        _ = C_z * x⁻¹ := by dsimp [C_z]; field_simp [hx_pos.ne']
        _ < (η₀ / 16) ^ 2 * (δ / 16) := hz_lt
    have hm_Z1 : Measurable Z1 := measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul ((hh0_m.comp (measurable_gaussMap.iterate _)).sub measurable_const))
    have hch : (η₀ / 16) ^ 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 16 < |Z1 α|} ≤
        ∫ α in Ioo (0 : ℝ) 1, (Z1 α) ^ 2 := by
      have hm_s : MeasurableSet {α : ℝ | η₀ / 16 < |Z1 α|} := measurableSet_lt measurable_const hm_Z1.abs
      have hi_Z1 : IntegrableOn (fun α => (Z1 α) ^ 2) (Ioo (0 : ℝ) 1) volume :=
        Integrable.of_bound (hm_Z1.pow_const 2).aestronglyMeasurable (((rLow n : ℝ) * (2 * B_p) / x) ^ 2) (Eventually.of_forall fun α => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |Z1 α| ≤ (rLow n : ℝ) * (2 * B_p) / x := by
            dsimp [Z1]; rw [abs_mul, abs_of_pos (by positivity)]
            calc _ ≤ (1 / x) * ∑ _ ∈ Finset.Ico L (rLow n), (2 * B_p) := mul_le_mul_of_nonneg_left
                  ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                    exact abs_sub_le_iff.mpr ⟨by linarith [(hh0_bd (gaussMap^[j - L] α)).2, hμs_0],
                      by linarith [(hh0_bd (gaussMap^[j - L] α)).1, hμs_hi]⟩)) (by positivity)
              _ ≤ (rLow n : ℝ) * (2 * B_p) / x := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  have hc : ((Finset.Ico L (rLow n)).card : ℝ) ≤ (rLow n : ℝ) := by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)
                  rw [show (1 / x) * (((Finset.Ico L (rLow n)).card : ℝ) * (2 * B_p)) =
                    ((Finset.Ico L (rLow n)).card : ℝ) * (2 * B_p) / x by ring]
                  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hx_pos.le
          rw [← sq_abs (Z1 α)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
      calc _ = ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | η₀ / 16 < |Z1 α|}).indicator (fun _ => (η₀ / 16) ^ 2) α := by
            rw [integral_indicator hm_s, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := setIntegral_mono_on ((integrableOn_const (C := (η₀ / 16) ^ 2) (hs := by simp [Real.volume_Ioo])).indicator hm_s) hi_Z1
            measurableSet_Ioo fun α _ => by
              by_cases h : η₀ / 16 < |Z1 α|
              · rw [Set.indicator_of_mem (show α ∈ {z : ℝ | η₀ / 16 < |Z1 z|} from h)]; exact (pow_le_pow_left₀ (by positivity) h.le 2).trans_eq (sq_abs _)
              · rw [Set.indicator_of_notMem (show α ∉ {z : ℝ | η₀ / 16 < |Z1 z|} from h)]; exact sq_nonneg _
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt (lt_of_mul_lt_mul_left (hch.trans_lt hZ1_sq) (by positivity))
  have hm_Znz : Measurable Z_nz := measurable_const.mul (Finset.measurable_sum K_nz fun k _ =>
    Complex.continuous_re.measurable.comp (Finset.measurable_sum _ fun j _ =>
      (((((Measurable.ite (measurableSet_le ((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ j)) measurable_const) measurable_const measurable_const).mul
        (Measurable.ite (measurableSet_badRatioSet j K_f B_r δ').compl measurable_const measurable_const)).mul
        measurable_const).mul (Finset.measurable_sum W_ok fun w hw =>
          Measurable.ite ((measurableSet_cylSet (fun d hd => ((hW_pos w (Finset.mem_filter.mp hw).1).2 d hd).1)).preimage
            (measurable_gaussMap.iterate (j - L))) measurable_const measurable_const)).mul
        ((eChar_continuous k.1).measurable.comp (measurable_const.mul (measurable_convTheta j)))).mul
        ((eChar_continuous k.2).measurable.comp (measurable_const.mul (measurable_convTheta (j - 1))))))
  have hP_nz : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |Z_nz α|} < δ / 16 := by
    have hL2_k : ∀ k ∈ K_nz, ∫ α in Ioo (0 : ℝ) 1, ‖∑ j ∈ Finset.Ico (L + J₀) (rLow n), Pnz_j k j α‖ ^ 2 ≤
        (rLow n : ℝ) * (2 * (sep : ℝ) + 1) * B_p ^ 2 +
          (rLow n : ℝ) ^ 2 * (W_all.card : ℝ) * B_p ^ 2 * (128 * Q / (δ' * (n : ℝ))) := fun k hk => by
      have ⟨hk1, hk2⟩ := Finset.mem_product.mp (Finset.mem_of_mem_erase hk)
      have hne : k.2 ≠ 0 ∨ k.1 ≠ 0 := by
        have := Finset.ne_of_mem_erase hk; by_contra h; push Not at h; exact this (Prod.ext h.2 h.1)
      have habs1 : |k.1| ≤ (K_f : ℤ) := by have := Finset.mem_Icc.mp hk1; rw [abs_le]; omega
      have habs2 : |k.2| ≤ (K_f : ℤ) := by have := Finset.mem_Icc.mp hk2; rw [abs_le]; omega
      have hsm := small_nonzero_mode_l2 (L := L) (D := D) (M₀ := M₀) (K_f := K_f) (B_r := B_r) (J₀ := J₀) (n := n)
        hL1 hD1 hBp hδ'_pos hQ1 hn_pos W_all (fun w hw => ⟨(hW_pos w hw).1, fun d hd => ((hW_pos w hw).2 d hd).1⟩)
        (fun w => if w.getD L 0 ≤ M then cW w k.1 k.2 else 0)
        (fun w _ => by
          by_cases hwm : w.getD L 0 ≤ M
          · rw [if_pos hwm]; exact hcW_bd w k.1 hk1 k.2 hk2
          · rw [if_neg hwm, norm_zero]; exact hBp.le)
        habs2 habs1 hne
      have heq_f : ∀ α, (∑ j ∈ Finset.Ico (L + J₀) (rLow n), Pnz_j k j α) =
          ∑ j ∈ Finset.Ico (L + J₀) (rLow n),
            (if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            (if α ∉ badRatioSet j K_f B_r δ' then (1 : ℝ) else 0 : ℂ) *
            ((-1 : ℝ) ^ j : ℂ) *
            (∑ w ∈ W_all, if gaussMap^[j - L] α ∈ cylSet w then (if w.getD L 0 ≤ M then cW w k.1 k.2 else 0) else 0) *
            eChar k.2 ((n : ℝ) * convTheta α (j - 1)) * eChar k.1 ((n : ℝ) * convTheta α j) := fun α =>
        Finset.sum_congr rfl fun j _ => by
          dsimp [Pnz_j]
          rw [show (∑ w ∈ W_ok, if gaussMap^[j - L] α ∈ cylSet w then cW w k.1 k.2 else 0) =
              ∑ w ∈ W_all, if gaussMap^[j - L] α ∈ cylSet w then (if w.getD L 0 ≤ M then cW w k.1 k.2 else 0) else 0 by
            dsimp [W_ok]; rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun w _ => by by_cases h1 : w.getD L 0 ≤ M <;> by_cases h2 : gaussMap^[j - L] α ∈ cylSet w <;> simp [h1, h2]]
          ring
      simpa only [heq_f] using hsm
    have hZ_sq_le : ∀ α, (Z_nz α) ^ 2 ≤ ((K_nz.card : ℝ) / x ^ 2) * ∑ k ∈ K_nz, ‖∑ j ∈ Finset.Ico (L + J₀) (rLow n), Pnz_j k j α‖ ^ 2 := fun α => by
      dsimp [Z_nz]; rw [mul_pow, one_div_pow]
      have hcs : (∑ k ∈ K_nz, (∑ j ∈ Finset.Ico (L + J₀) (rLow n), Pnz_j k j α).re) ^ 2 ≤
          (K_nz.card : ℝ) * ∑ k ∈ K_nz, ‖∑ j ∈ Finset.Ico (L + J₀) (rLow n), Pnz_j k j α‖ ^ 2 := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq K_nz (fun _ => (1 : ℝ)) (fun k => (∑ j ∈ Finset.Ico (L + J₀) (rLow n), Pnz_j k j α).re)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) (Nat.cast_nonneg _))
      calc (1 / x ^ 2) * _ ≤ (1 / x ^ 2) * ((K_nz.card : ℝ) * _) := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = _ := by ring
    have hi_k : ∀ k ∈ K_nz, IntegrableOn (fun α => ‖∑ j ∈ Finset.Ico (L + J₀) (rLow n), Pnz_j k j α‖ ^ 2) (Ioo (0 : ℝ) 1) volume := fun k hk => by
      have ⟨hk1, hk2⟩ := Finset.mem_product.mp (Finset.mem_of_mem_erase hk)
      refine Integrable.of_bound ((Finset.measurable_sum _ fun j _ =>
        (((((Measurable.ite (measurableSet_le ((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ j)) measurable_const) measurable_const measurable_const).mul
          (Measurable.ite (measurableSet_badRatioSet j K_f B_r δ').compl measurable_const measurable_const)).mul
          measurable_const).mul (Finset.measurable_sum W_ok fun w hw =>
            Measurable.ite ((measurableSet_cylSet (fun d hd => ((hW_pos w (Finset.mem_filter.mp hw).1).2 d hd).1)).preimage
              (measurable_gaussMap.iterate (j - L))) measurable_const measurable_const)).mul
          ((eChar_continuous k.1).measurable.comp (measurable_const.mul (measurable_convTheta j)))).mul
          ((eChar_continuous k.2).measurable.comp (measurable_const.mul (measurable_convTheta (j - 1))))).norm.pow_const 2).aestronglyMeasurable
        (((rLow n : ℝ) * B_p) ^ 2) (Eventually.of_forall fun α => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 2
          calc _ ≤ ∑ _ ∈ Finset.Ico (L + J₀) (rLow n), B_p := Finset.sum_le_sum fun j _ => by
                have hb_ind : ∀ p : Prop, ∀ [Decidable p], ‖(if p then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := fun p _ => by by_cases hp : p <;> simp [hp]
                dsimp [Pnz_j]; simp only [norm_mul, eChar_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_one, one_pow]
                refine (mul_le_mul (mul_le_one₀ (hb_ind _) (norm_nonneg _) (hb_ind _)) ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
                by_cases hex : ∃ w ∈ W_ok, gaussMap^[j - L] α ∈ cylSet w
                · obtain ⟨w0, hw0, hα0⟩ := hex
                  rw [Finset.sum_eq_single w0 (fun w hw hne => if_neg fun hαw =>
                    Set.disjoint_left.mp (hW_disj (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw0).1 hne) hαw hα0) (fun h => absurd hw0 h), if_pos hα0]
                  exact hcW_bd w0 k.1 hk1 k.2 hk2
                · push Not at hex; rw [Finset.sum_eq_zero fun w hw => if_neg (hex w hw), norm_zero]; exact hBp.le
            _ = ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * B_p := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (rLow n : ℝ) * B_p := mul_le_mul_of_nonneg_right (by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)) hBp.le)
    have hL2 : ∫ α in Ioo (0 : ℝ) 1, (Z_nz α) ^ 2 < (η₀ / 8) ^ 2 * (δ / 16) := by
      have h1 : ∫ α in Ioo (0 : ℝ) 1, (Z_nz α) ^ 2 ≤
          ((K_nz.card : ℝ) / x ^ 2) * ∑ k ∈ K_nz, ∫ α in Ioo (0 : ℝ) 1, ‖∑ j ∈ Finset.Ico (L + J₀) (rLow n), Pnz_j k j α‖ ^ 2 := by
        rw [← integral_finsetSum K_nz hi_k, ← integral_const_mul]
        exact setIntegral_mono_on (Integrable.of_bound (hm_Znz.pow_const 2).aestronglyMeasurable
          (((K_nz.card : ℝ) / x ^ 2) * ((K_nz.card : ℝ) * ((rLow n : ℝ) * B_p) ^ 2)) (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact (hZ_sq_le α).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k hk =>
              pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (by
                calc _ ≤ ∑ _ ∈ Finset.Ico (L + J₀) (rLow n), B_p := Finset.sum_le_sum fun j _ => by
                      have ⟨hk1, hk2⟩ := Finset.mem_product.mp (Finset.mem_of_mem_erase hk)
                      have hb_ind : ∀ p : Prop, ∀ [Decidable p], ‖(if p then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := fun p _ => by by_cases hp : p <;> simp [hp]
                      dsimp [Pnz_j]; simp only [norm_mul, eChar_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_one, one_pow]
                      refine (mul_le_mul (mul_le_one₀ (hb_ind _) (norm_nonneg _) (hb_ind _)) ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
                      by_cases hex : ∃ w ∈ W_ok, gaussMap^[j - L] α ∈ cylSet w
                      · obtain ⟨w0, hw0, hα0⟩ := hex
                        rw [Finset.sum_eq_single w0 (fun w hw hne => if_neg fun hαw =>
                          Set.disjoint_left.mp (hW_disj (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw0).1 hne) hαw hα0) (fun h => absurd hw0 h), if_pos hα0]
                        exact hcW_bd w0 k.1 hk1 k.2 hk2
                      · push Not at hex; rw [Finset.sum_eq_zero fun w hw => if_neg (hex w hw), norm_zero]; exact hBp.le
                  _ = ((Finset.Ico (L + J₀) (rLow n)).card : ℝ) * B_p := by rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (rLow n : ℝ) * B_p := mul_le_mul_of_nonneg_right (by exact_mod_cast (by simp [Nat.card_Ico] : _ ≤ rLow n)) hBp.le)) 2).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul])) (by positivity))))
          ((integrable_finsetSum K_nz hi_k).const_mul _) measurableSet_Ioo fun α _ => hZ_sq_le α
      have h2 : ((K_nz.card : ℝ) / x ^ 2) * ∑ k ∈ K_nz, ∫ α in Ioo (0 : ℝ) 1, ‖∑ j ∈ Finset.Ico (L + J₀) (rLow n), Pnz_j k j α‖ ^ 2 ≤
          (K_nz.card : ℝ) * (C_nz1 * x⁻¹ + C_nz2 * (x⁻¹) ^ 2) := by
        calc _ ≤ ((K_nz.card : ℝ) / x ^ 2) * ((K_nz.card : ℝ) * ((c_hi * x) * (2 * (sep : ℝ) + 1) * B_p ^ 2 +
                (c_hi * x) ^ 2 * (W_all.card : ℝ) * B_p ^ 2 * (128 / (δ' * x ^ 4)))) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hL2_k).trans (by
                rw [Finset.sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
                · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrL_le (by positivity)) (sq_nonneg _)
                · have hQn : 128 * Q / (δ' * (n : ℝ)) = 128 / (δ' * x ^ 4) := by
                    dsimp only [Q]
                    have hn_r : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
                    have hx_r : x ≠ 0 := hx_pos.ne'
                    have hd_r : δ' ≠ 0 := hδ'_pos.ne'
                    field_simp [hn_r, hx_r, hd_r]
                  rw [hQn]
                  have h128_nn : 0 ≤ 128 / (δ' * x ^ 4) := div_nonneg (by norm_num) (mul_nonneg hδ'_pos.le (pow_nonneg hx_pos.le 4))
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hrL_le 2) (Nat.cast_nonneg _)) (sq_nonneg _)) h128_nn)) (by positivity)
          _ = (K_nz.card : ℝ) * (C_nz1 * x⁻¹ + C_nz2 * (x⁻¹) ^ 4) := by
            have h_alg : ∀ (k w s c b d z : ℝ), z ≠ 0 → d ≠ 0 →
                (k / z ^ 2) * (k * ((c * z) * (2 * s + 1) * b ^ 2 + (c * z) ^ 2 * w * b ^ 2 * (128 / (d * z ^ 4)))) =
                k * ((k * c * (2 * s + 1) * b ^ 2) * z⁻¹ + (k * c ^ 2 * w * b ^ 2 * (128 / d)) * (z⁻¹) ^ 4) :=
              fun k w s c b d z hz hd => by field_simp [hz, hd]
            exact h_alg (K_nz.card : ℝ) (W_all.card : ℝ) (sep : ℝ) c_hi B_p δ' x hx_pos.ne' hδ'_pos.ne'
          _ ≤ (K_nz.card : ℝ) * (C_nz1 * x⁻¹ + C_nz2 * (x⁻¹) ^ 2) := by
            have hinv_le1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            have hpow42 : (x⁻¹) ^ 4 ≤ (x⁻¹) ^ 2 := pow_le_pow_of_le_one (inv_nonneg.mpr hx_pos.le) hinv_le1 (by decide : 2 ≤ 4)
            have hCnz2_nn : 0 ≤ C_nz2 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)) (div_nonneg (by norm_num) hδ'_pos.le)
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow42 hCnz2_nn)) (Nat.cast_nonneg _)
      have h3 : (K_nz.card : ℝ) * (C_nz1 * x⁻¹ + C_nz2 * (x⁻¹) ^ 2) < (η₀ / 8) ^ 2 * (δ / 16) := by
        have h_two : (η₀ / 8) ^ 2 * (δ / 32) / ((K_nz.card : ℝ) + 1) + (η₀ / 8) ^ 2 * (δ / 32) / ((K_nz.card : ℝ) + 1) =
            (η₀ / 8) ^ 2 * (δ / 16) / ((K_nz.card : ℝ) + 1) := by ring
        have hsum : C_nz1 * x⁻¹ + C_nz2 * (x⁻¹) ^ 2 < (η₀ / 8) ^ 2 * (δ / 16) / ((K_nz.card : ℝ) + 1) := by
          dsimp only [Function.comp_apply] at hnz1_lt hnz2_lt
          have h1 : C_nz1 * x⁻¹ < (η₀ / 8) ^ 2 * (δ / 32) / ((K_nz.card : ℝ) + 1) := hnz1_lt
          have h2 : C_nz2 * (x⁻¹) ^ 2 < (η₀ / 8) ^ 2 * (δ / 32) / ((K_nz.card : ℝ) + 1) := hnz2_lt
          linarith [h1, h2, h_two]
        have hKnz1_pos : (0 : ℝ) < (K_nz.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K_nz.card]
        have hrat : (K_nz.card : ℝ) / ((K_nz.card : ℝ) + 1) ≤ 1 := (div_le_one hKnz1_pos).mpr (by linarith)
        calc (K_nz.card : ℝ) * (C_nz1 * x⁻¹ + C_nz2 * (x⁻¹) ^ 2)
            < (K_nz.card : ℝ) * ((η₀ / 8) ^ 2 * (δ / 16) / ((K_nz.card : ℝ) + 1)) := by
              by_cases h0 : K_nz.card = 0
              · exfalso
                have hKf2 : 2 ≤ K_f := by have := Nat.ceil_pos.mpr (by positivity : 0 < B_p / (ε₀ * η ^ 2)); omega
                have h10 : ((1 : ℤ), (0 : ℤ)) ∈ K_nz := Finset.mem_erase.mpr
                  ⟨by decide, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
                have := Finset.card_pos.mpr ⟨(1, 0), h10⟩; omega
              · exact mul_lt_mul_of_pos_left hsum (by exact_mod_cast Nat.pos_of_ne_zero h0)
          _ = ((K_nz.card : ℝ) / ((K_nz.card : ℝ) + 1)) * ((η₀ / 8) ^ 2 * (δ / 16)) := by ring
          _ ≤ (η₀ / 8) ^ 2 * (δ / 16) := mul_le_of_le_one_left (by positivity) hrat
      exact (h1.trans h2).trans_lt h3
    have hm_s : MeasurableSet {α : ℝ | η₀ / 8 < |Z_nz α|} := measurableSet_lt measurable_const hm_Znz.abs
    have hi_Z : IntegrableOn (fun α => (Z_nz α) ^ 2) (Ioo (0 : ℝ) 1) volume :=
      ((integrable_finsetSum K_nz hi_k).const_mul ((K_nz.card : ℝ) / x ^ 2)).mono' (hm_Znz.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun α => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hZ_sq_le α)
    have hmk : (η₀ / 8) ^ 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |Z_nz α|} ≤ ∫ α in Ioo (0 : ℝ) 1, (Z_nz α) ^ 2 := by
      calc _ = ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | η₀ / 8 < |Z_nz α|}).indicator (fun _ => (η₀ / 8) ^ 2) α := by
            rw [integral_indicator hm_s, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := setIntegral_mono_on ((integrableOn_const (C := (η₀ / 8) ^ 2) (hs := by simp [Real.volume_Ioo])).indicator hm_s) hi_Z
            measurableSet_Ioo fun α _ => by
              by_cases h : η₀ / 8 < |Z_nz α|
              · rw [Set.indicator_of_mem (show α ∈ {z : ℝ | η₀ / 8 < |Z_nz z|} from h)]; exact (pow_le_pow_left₀ (by positivity) h.le 2).trans_eq (sq_abs _)
              · rw [Set.indicator_of_notMem (show α ∉ {z : ℝ | η₀ / 8 < |Z_nz z|} from h)]; exact sq_nonneg _
    exact lt_of_mul_lt_mul_left (hmk.trans_lt hL2) (by positivity)
  let E_Q : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)}
  have hsub_all : {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ η₀ < |S_small α|} ⊆
      E_Q ∪ ({α | η₀ / 8 < |E_res α|} ∪ ({α | η₀ / 8 < |E_big α|} ∪
        ({α | η₀ / 4 < |E_app α|} ∪ ({α | η₀ / 8 < |E_rat α|} ∪
          ({α | η₀ / 8 < |Z_zero α|} ∪ {α | η₀ / 8 < |Z_nz α|}))))) := fun α ⟨hα, hαi, hgt⟩ => by
    by_cases hq : Q < (convQ α (rLow n) : ℝ); · exact Or.inl ⟨hα, hαi, hq⟩
    push Not at hq; rw [hS_decomp α hα hαi hq] at hgt
    have hi := hEinit_bd α hα hαi
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have htri := (abs_add_le (E_init α + E_res α + E_big α + E_app α + E_rat α + Z_zero α) (Z_nz α)).trans
      (add_le_add ((abs_add_le (E_init α + E_res α + E_big α + E_app α + E_rat α) (Z_zero α)).trans
        (add_le_add ((abs_add_le (E_init α + E_res α + E_big α + E_app α) (E_rat α)).trans
          (add_le_add ((abs_add_le (E_init α + E_res α + E_big α) (E_app α)).trans
            (add_le_add ((abs_add_le (E_init α + E_res α) (E_big α)).trans
              (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    linarith
  have hm_u : ∀ (s t : Set ℝ), (volume.restrict (Ioo (0 : ℝ) 1)).real (s ∪ t) ≤
      (volume.restrict (Ioo (0 : ℝ) 1)).real s + (volume.restrict (Ioo (0 : ℝ) 1)).real t :=
    fun s t => measureReal_union_le s t
  have hm := (measureReal_mono (μ := volume.restrict (Ioo (0 : ℝ) 1)) hsub_all (measure_ne_top _ _)).trans (hm_u _ _)
  have mu2 := hm_u {α | η₀ / 8 < |E_res α|} ({α | η₀ / 8 < |E_big α|} ∪ ({α | η₀ / 4 < |E_app α|} ∪ ({α | η₀ / 8 < |E_rat α|} ∪ ({α | η₀ / 8 < |Z_zero α|} ∪ {α | η₀ / 8 < |Z_nz α|}))))
  have mu3 := hm_u {α | η₀ / 8 < |E_big α|} ({α | η₀ / 4 < |E_app α|} ∪ ({α | η₀ / 8 < |E_rat α|} ∪ ({α | η₀ / 8 < |Z_zero α|} ∪ {α | η₀ / 8 < |Z_nz α|})))
  have mu4 := hm_u {α | η₀ / 4 < |E_app α|} ({α | η₀ / 8 < |E_rat α|} ∪ ({α | η₀ / 8 < |Z_zero α|} ∪ {α | η₀ / 8 < |Z_nz α|}))
  have mu5 := hm_u {α | η₀ / 8 < |E_rat α|} ({α | η₀ / 8 < |Z_zero α|} ∪ {α | η₀ / 8 < |Z_nz α|})
  have mu6 := hm_u {α | η₀ / 8 < |Z_zero α|} {α | η₀ / 8 < |Z_nz α|}
  have hEQ : (volume.restrict (Ioo (0 : ℝ) 1)).real E_Q < δ / 16 := hkl
  have htot : (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ η₀ < |S_small α|} < δ :=
    calc (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ η₀ < |S_small α|}
        ≤ (volume.restrict (Ioo (0 : ℝ) 1)).real E_Q +
            ((volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |E_res α|} +
            ((volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |E_big α|} +
            ((volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |E_app α|} +
            ((volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |E_rat α|} +
            ((volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |Z_zero α|} +
             (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |Z_nz α|}))))) :=
          hm.trans (add_le_add le_rfl (mu2.trans (add_le_add le_rfl (mu3.trans (add_le_add le_rfl (mu4.trans (add_le_add le_rfl (mu5.trans (add_le_add le_rfl mu6)))))))))
      _ < δ / 16 + (δ / 8 + (δ / 8 + (δ / 8 + (δ / 16 + (δ / 16 + δ / 16))))) :=
          add_lt_add hEQ (add_lt_add hP_res (add_lt_add hP_big (add_lt_add hP_app (add_lt_add hP_rat (add_lt_add hP_zero hP_nz)))))
      _ < δ := by linarith [hδ]
  exact htot

end Erdos1002Proof

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1.H2 := by intro hft; exact fun {M} hM {η₀ δ} hη₀ hδ => Erdos1002Proof.small_digits_l2 hft hM hη₀ hδ
