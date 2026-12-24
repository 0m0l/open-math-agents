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
private lemma recTerm_sub_main_abs_le : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ), |recTerm α n j -
      (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
        Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))| ≤ 4 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle.2.2.2.2.1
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
private lemma cylSet_eq_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w = Ioo (min (cylMap w 0) (cylMap w 1)) (max (cylMap w 0) (cylMap w 1)) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.1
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
private lemma mem_cylSet_iff_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), α ∈ cylSet w ↔ ∀ i : Fin w.length, cfDigit α i.1 = w.get i := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.1
private lemma psi_mixing_cyl_gauss : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ), |∫ x in cylSet w, h (gaussMap^[w.length + m] x) ∂gaussMeasure -
        (gaussMeasure (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure| ≤
      gaussMixC * gaussMixRho ^ m * (gaussMeasure (cylSet w)).toReal * ∫ x, |h x| ∂gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma volume_preimage_gaussMap_le : ∀ {B : Set ℝ} (hB : MeasurableSet B) (j : ℕ), (volume.restrict (Ioo (0 : ℝ) 1)).real (gaussMap^[j] ⁻¹' B) ≤
      Real.exp 2 * gaussMeasure.real B := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma volume_digit_gt : ∀ (j : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
      Real.exp 2 / (Real.log 2 * L) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMeasure_digit_eq_bounds : ∀ (d : ℕ) (hd : 1 ≤ d), (1 / (2 * Real.log 2 * ((d : ℝ) + 1) ^ 2) ≤ gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d}) ∧
      (gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} ≤ 1 / (Real.log 2 * (d : ℝ) ^ 2)) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma truncNegLog_bounds : ∀ {L x : ℝ} (hL : 0 ≤ L) (hx : x ∈ Ioc (0 : ℝ) 1), 1 ≤ truncNegLog L x ∧ truncNegLog L x ≤ 1 + L := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma transferOp_truncNegLog_mem_cone : ∀ {L : ℝ} (hL : 0 ≤ L), InCone2 (fun x => transferOp (truncNegLog L) x / ∫ y, truncNegLog L y ∂gaussMeasure) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma integral_neg_log_gaussMeasure : ∫ x, (-Real.log x) ∂gaussMeasure = Real.pi ^ 2 / (12 * Real.log 2) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma integrable_neg_log_gaussMeasure : Integrable (fun x => -Real.log x) gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma log_convQ_approx : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (r : ℕ), |Real.log (convQ α (r + 1) : ℝ) - ∑ j ∈ range (r + 1), (-Real.log (cfAlpha α j))| ≤
      Real.log 2 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma truncNegLog_iter_bounds : ∀ {L : ℝ} (hL : 0 ≤ L) (i : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1), 1 ≤ truncNegLog L (gaussMap^[i] x) ∧ truncNegLog L (gaussMap^[i] x) ≤ 1 + L := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.1
private lemma eChar_add : ∀ (k : ℤ) (u v : ℝ), eChar k (u + v) = eChar k u * eChar k v := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.1
private lemma eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.2.2.1
private lemma saw_cos_approx : ∀ {K : ℕ} (hK : 1 ≤ K) (u : ℝ), |(Int.fract u * (1 - Int.fract u) - 1 / 6) +
        (1 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 (K - 1),
          (1 - (m : ℝ) / (K : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * u) / (m : ℝ) ^ 2)| ≤
      (3 + Real.log (K : ℝ)) / (Real.pi ^ 2 * (K : ℝ)) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.2.2.2.2.2.2.2.2.2.1
private lemma ae_irrational_Ioo : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational α := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.1
private lemma measurable_cfDigit : ∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.1
private lemma measurable_convQ : ∀ (k : ℕ), Measurable (fun α : ℝ => convQ α k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.2.1
private lemma measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.2.2.1
private lemma measurable_recTerm : ∀ (n j : ℕ), Measurable (fun α : ℝ => recTerm α n j) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.2.2.2.2.1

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

private lemma cylSet_append_Ioo_eq {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    cylSet w ∩ gaussMap^[w.length] ⁻¹' Ioo a b = cylMap w '' Ioo a b := by
  ext α; constructor
  · rintro ⟨⟨y, hy, rfl⟩, hpre⟩
    refine ⟨y, ?_, rfl⟩
    have hiter : gaussMap^[w.length] (cylMap w y) = y := (cylMap_cfAlpha_and_digits hw hy).1
    rwa [Set.mem_preimage, hiter] at hpre
  · rintro ⟨y, hy, rfl⟩
    have hy01 : y ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩
    refine ⟨⟨y, hy01, rfl⟩, ?_⟩
    rw [Set.mem_preimage, (cylMap_cfAlpha_and_digits hw hy01).1]
    exact hy

private lemma cylMap_append_eq {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    cylMap (u ++ v) y = cylMap u (cylMap v y) := by
  have happ := cylTuple_append u v
  have hbu := cylTuple_bounds u hu
  have hbv := cylTuple_bounds v hv
  rcases h1 : cylTuple u with ⟨p₁, q₁, p₁', q₁'⟩
  rcases h2 : cylTuple v with ⟨p₂, q₂, p₂', q₂'⟩
  rw [h1] at happ hbu
  rw [h2] at happ hbv
  simp only [cylMap, happ, h1, h2]
  have hq2 : (0 : ℝ) < (q₂ : ℝ) + (q₂' : ℝ) * y := by
    have : (0 : ℝ) < q₂ := by exact_mod_cast hbv.1
    nlinarith [Nat.cast_nonneg (α := ℝ) q₂']
  have hq1 : (0 : ℝ) < (q₁ : ℝ) + (q₁' : ℝ) * (((p₂ : ℝ) + (p₂' : ℝ) * y) / ((q₂ : ℝ) + (q₂' : ℝ) * y)) := by
    have : (0 : ℝ) < q₁ := by exact_mod_cast hbu.1
    have hnn : 0 ≤ ((p₂ : ℝ) + (p₂' : ℝ) * y) / ((q₂ : ℝ) + (q₂' : ℝ) * y) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) q₁']
  push_cast
  field_simp [hq2.ne', hq1.ne']
  ring

private lemma ae_partition_cylSet (m : ℕ) :
    ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∃ w : List ℕ, w.length = m ∧ (∀ d ∈ w, 1 ≤ d) ∧ α ∈ cylSet w := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
  refine ⟨List.ofFn fun i : Fin m => cfDigit α i.1, by simp,
    fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hαi i.1,
    cyl_mem_of_digits hα.1 hα.2 hαi m⟩

private lemma tsum_volume_cylSet_eq_one (m : ℕ) :
    ∑' w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, (volume (cylSet w.1)).toReal = 1 := by
  have hdisj : Pairwise (fun u v : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d} =>
      Disjoint (cylSet u.1) (cylSet v.1)) :=
    fun u v hne => cylSet_disjoint_of_ne u.2.2 v.2.2 (u.2.1.trans v.2.1.symm)
      (fun heq => hne (Subtype.ext heq))
  have hm : ∀ w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, MeasurableSet (cylSet w.1) :=
    fun w => measurableSet_cylSet w.2.2
  have hae : (⋃ w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, cylSet w.1) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
    have hsub : (⋃ w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, cylSet w.1) ⊆ Ioo (0 : ℝ) 1 :=
      Set.iUnion_subset fun w => cylSet_subset_Ioo w.2.2
    refine ae_eq_of_subset_of_measure_ge hsub ?_ (MeasurableSet.iUnion hm).nullMeasurableSet (by simp [Real.volume_Ioo])
    have hq_null : volume {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} = 0 := by
      have hq : {x : ℝ | ¬Irrational x} = Set.range ((↑) : ℚ → ℝ) := by ext x; simp [Irrational]
      have hsubq : {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} ⊆ {x : ℝ | ¬Irrational x} := fun _ h => h.2
      exact nonpos_iff_eq_zero.mp ((measure_mono hsubq).trans_eq
        (by rw [hq]; exact (Set.countable_range _).measure_zero volume))
    have hcov : Ioo (0 : ℝ) 1 ⊆
        (⋃ w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, cylSet w.1) ∪
          {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} := fun α hα => by
      by_cases hi : Irrational α
      · left
        exact Set.mem_iUnion.mpr ⟨⟨List.ofFn fun i : Fin m => cfDigit α i.1, by simp,
          fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hi i.1⟩,
          cyl_mem_of_digits hα.1 hα.2 hi m⟩
      · right; exact ⟨hα, hi⟩
    calc volume (Ioo (0 : ℝ) 1)
        ≤ volume ((⋃ w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, cylSet w.1) ∪
            {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α}) := measure_mono hcov
      _ ≤ volume (⋃ w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, cylSet w.1) +
            volume {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} := measure_union_le _ _
      _ = volume (⋃ w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, cylSet w.1) := by rw [hq_null, add_zero]
  have htsum : ∑' w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, volume (cylSet w.1) = 1 := by
    rw [← measure_iUnion hdisj hm, measure_congr hae, Real.volume_Ioo]; simp
  have hsum : Summable (fun w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d} => (volume (cylSet w.1)).toReal) :=
    ENNReal.summable_toReal (by rw [htsum]; exact ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun w => volume_cylSet_ne_top w.2.2), htsum, ENNReal.toReal_one]

private lemma cyl_card_q_le_sub {u : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) {k : ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
    (F : Finset (List ℕ)) (hF_len : ∀ v ∈ F, v.length = k) (hF_pos : ∀ v ∈ F, ∀ d ∈ v, 1 ≤ d)
    (hF_q : ∀ v ∈ F, ((cylTuple (u ++ v)).2.1 : ℝ) ≤ Q) :
    (F.card : ℝ) ≤ 2 * Q ^ 2 * (volume (cylSet u)).toReal := by
  by_cases hne : F.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hpos0 : ∀ d ∈ u ++ v₀, 1 ≤ d := fun d hd => by
      rcases List.mem_append.mp hd with h | h; exact hu d h; exact hF_pos v₀ hv₀ d h
    have hq0 : (1 : ℝ) ≤ (cylTuple (u ++ v₀)).2.1 := by exact_mod_cast (cylTuple_bounds (u ++ v₀) hpos0).1
    have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one (hq0.trans (hF_q v₀ hv₀))
    have hdisj : Set.PairwiseDisjoint (F : Set (List ℕ)) (fun v => cylSet (u ++ v)) := fun a ha b hb hne =>
      cylSet_disjoint_of_ne
        (fun d hd => by rcases List.mem_append.mp hd with h | h; exact hu d h; exact hF_pos a ha d h)
        (fun d hd => by rcases List.mem_append.mp hd with h | h; exact hu d h; exact hF_pos b hb d h)
        (by simp [hF_len a ha, hF_len b hb]) (fun heq => hne (List.append_cancel_left heq))
    have hsum : ∑ v ∈ F, (volume (cylSet (u ++ v))).toReal ≤ (volume (cylSet u)).toReal := by
      have hsub : (⋃ v ∈ F, cylSet (u ++ v)) ⊆ cylSet u :=
        Set.iUnion₂_subset fun v hv α ⟨y, hy, heq⟩ =>
          ⟨cylMap v y, cylMap_mem_Ioo (hF_pos v hv) hy, (cylMap_append_eq hu (hF_pos v hv) hy.1.le).symm.trans heq⟩
      have hle : volume (⋃ v ∈ F, cylSet (u ++ v)) ≤ volume (cylSet u) := measure_mono hsub
      rw [measure_biUnion_finset hdisj fun v hv => measurableSet_cylSet fun d hd => by
        rcases List.mem_append.mp hd with h | h; exact hu d h; exact hF_pos v hv d h] at hle
      have hr := ENNReal.toReal_mono (volume_cylSet_ne_top hu) hle
      rwa [ENNReal.toReal_sum fun v hv => volume_cylSet_ne_top fun d hd => by
        rcases List.mem_append.mp hd with h | h; exact hu d h; exact hF_pos v hv d h] at hr
    have hlb : ∀ v ∈ F, 1 / (2 * Q ^ 2) ≤ (volume (cylSet (u ++ v))).toReal := fun v hv => by
      have hpos : ∀ d ∈ u ++ v, 1 ≤ d := fun d hd => by
        rcases List.mem_append.mp hd with h | h; exact hu d h; exact hF_pos v hv d h
      have hb := cylTuple_bounds (u ++ v) hpos
      have hqw := hF_q v hv
      rw [volume_cylSet hpos]
      rcases hct : cylTuple (u ++ v) with ⟨p, q, p', q'⟩
      rw [hct] at hb hqw; dsimp only at hqw ⊢
      have hqp : (0 : ℝ) < q := by exact_mod_cast hb.1
      have hqq' : (q' : ℝ) ≤ q := by exact_mod_cast hb.2.1
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have ht := (Finset.sum_le_sum hlb).trans hsum
    rw [Finset.sum_const, nsmul_eq_mul] at ht
    have hm := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2 * Q ^ 2)
    field_simp [(by positivity : (2 * Q ^ 2 : ℝ) ≠ 0)] at hm
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

private lemma ae_irrational_volume : ∀ᵐ α : ℝ ∂volume, Irrational α := by
  rw [ae_iff]
  have hq : {x : ℝ | ¬Irrational x} = Set.range ((↑) : ℚ → ℝ) := by ext x; simp [Irrational]
  rw [hq]; exact (Set.countable_range _).measure_zero volume

private lemma osc_phase_top_kill {m : ℕ} (_hm : 1 ≤ m) {n : ℕ} (hn : 0 < n) {Q : ℝ} (hQ : 1 ≤ Q)
    (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < m) (k_top : ℤ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (weight_fn : ℝ → ℂ) (hw_meas : Measurable weight_fn)
    (hw_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖weight_fn α‖ ≤ 1)
    (hw_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ α ∈ cylSet w, weight_fn α = c)
    (hΛ_lb : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ((cylTuple w).2.1 : ℝ) / 2 ≤
        |((∑ s ∈ S, (-1 : ℤ) ^ (s.1 + m) * s.2 * ((cylTuple (w.take s.1)).2.1 : ℤ) +
          k_top * ((cylTuple w).2.1 : ℤ) : ℤ) : ℝ)|) :
    ‖∫ α in Ioo (0 : ℝ) 1,
        (if (convQ α m : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        weight_fn α *
        eChar 1 ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) + (k_top : ℝ) * convTheta α m)) *
        ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[m] α) : ℂ)‖ ≤
      128 * Q / (n : ℝ) := by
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
  have hF_int : Integrable F (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Integrable.of_bound hF_m.aestronglyMeasurable 1 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
      dsimp [F]
      rw [norm_mul, norm_mul, norm_mul, eChar_norm, mul_one]
      have h1 : ‖(if (convQ α m : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
      have h2 : ‖(Ioo a b).indicator (fun _ => (1 : ℂ)) (gaussMap^[m] α)‖ ≤ 1 := by
        by_cases h : gaussMap^[m] α ∈ Ioo a b <;> simp [Set.indicator, h]
      calc _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 (hw_bd α hα) (norm_nonneg _) zero_le_one)
              h2 (norm_nonneg _) (by norm_num)
        _ = 1 := by ring)
  have hF_ion : IntegrableOn F (Ioo (0 : ℝ) 1) volume := hF_int
  have hbound_w : ∀ w ∈ Fgood, ‖∫ α in cylSet w.1, F α‖ ≤ 8 / ((n : ℝ) * ((cylTuple w.1).2.1 : ℝ)) := fun w hw => by
    have hqw := (hmem_good w).mp hw
    obtain ⟨c_w, hcw_bd, hcw_eq⟩ := hw_const w.1 w.2.1 w.2.2
    have hb := cylTuple_bounds w.1 w.2.2
    have hdet := cylTuple_det w.1
    rcases hct : cylTuple w.1 with ⟨p, q, p', q'⟩
    rw [hct] at hqw hb hdet; dsimp only at hqw hb
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hb.1
    have hq'0 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have hq'q : (q' : ℝ) ≤ q := by exact_mod_cast hb.2.1
    set Λ : ℤ := ∑ s ∈ S, (-1 : ℤ) ^ (s.1 + m) * s.2 * ((cylTuple (w.1.take s.1)).2.1 : ℤ) +
      k_top * (q : ℤ)
    have hΛ_ge : (q : ℝ) / 2 ≤ |(Λ : ℝ)| := by
      have := hΛ_lb w.1 w.2.1 w.2.2; rw [hct] at this; exact this
    have hΛ_ne : Λ ≠ 0 := fun h0 => by rw [h0, Int.cast_zero, abs_zero] at hΛ_ge; linarith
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
        have hweq := hcw_eq α h1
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
        set A1 := ∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
          (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.1.take s.1)).1 : ℝ) * q)
        set A2 := ∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
          (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.1.take s.1)).1 : ℝ) * q')
        rw [← mul_div_assoc]; field_simp [hden.ne']
      rw [hLHS]
      set A1 := ∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
        (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p - ((cylTuple (w.1.take s.1)).1 : ℝ) * q)
      set A2 := ∑ s ∈ S, (-1 : ℝ) ^ s.1 * (s.2 : ℝ) *
        (((cylTuple (w.1.take s.1)).2.1 : ℝ) * p' - ((cylTuple (w.1.take s.1)).1 : ℝ) * q')
      ring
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
    have hdiv_le : 4 / ((n : ℝ) * |(Λ : ℝ)|) ≤ 8 / ((n : ℝ) * (q : ℝ)) := by
      rw [show (8 : ℝ) / ((n : ℝ) * (q : ℝ)) = 4 / ((n : ℝ) * ((q : ℝ) / 2)) by
        field_simp [(by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), hq_pos.ne']; ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left hΛ_ge (Nat.cast_nonneg n))
    calc ‖c_w‖ * _ ≤ 1 * (4 / ((n : ℝ) * |(Λ : ℝ)|)) :=
          mul_le_mul hcw_bd hibp (norm_nonneg _) zero_le_one
      _ ≤ 8 / ((n : ℝ) * (q : ℝ)) := by linarith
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
          have hmemu : α ∈ ⋃ w ∈ Fgood, cylSet w.1 := Set.mem_iUnion₂.mpr ⟨w0, hg0, hm0⟩
          rw [Set.indicator_of_mem hα01, Set.indicator_of_mem hmemu]
        · have hnot : α ∉ ⋃ w ∈ Fgood, cylSet w.1 := by
            intro hmem; obtain ⟨w, hw, hαw⟩ := Set.mem_iUnion₂.mp hmem
            exact hq (by rw [hq_eq_cyl w hαw hαi]; exact (hmem_good w).mp hw)
          rw [Set.indicator_of_mem hα01, Set.indicator_of_notMem hnot]; simp [F, hq]
      · have hnot : α ∉ ⋃ w ∈ Fgood, cylSet w.1 := fun hmem =>
          hα01 (let ⟨w, _, hαw⟩ := Set.mem_iUnion₂.mp hmem; cylSet_subset_Ioo w.2.2 hαw)
        rw [Set.indicator_of_notMem hα01, Set.indicator_of_notMem hnot]
    rw [heq]; exact norm_sum_le _ _
  calc ‖∫ α in Ioo (0 : ℝ) 1, F α‖
      ≤ ∑ w ∈ Fgood, (8 / ((n : ℝ) * ((cylTuple w.1).2.1 : ℝ))) := hsum_Fgood.trans (Finset.sum_le_sum hbound_w)
    _ = (8 / (n : ℝ)) * ∑ w ∈ Fgood.image Subtype.val, (1 / ((cylTuple w).2.1 : ℝ)) := by
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (8 / (n : ℝ)) * (16 * Q) := mul_le_mul_of_nonneg_left
        (cyl_sum_inv_q_le hQ (Fgood.image Subtype.val)
          (fun w hw => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw; exact u.2.1)
          (fun w hw => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw; exact u.2.2)
          (fun w hw => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw; exact (hmem_good u).mp hu))
        (by positivity)
    _ = 128 * Q / (n : ℝ) := by ring

private lemma cylTuple_q_gap_le {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) (k : ℕ)
    (hk : 2 * k ≤ v.length) :
    2 ^ k * (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1 := by
  induction k generalizing u v with
  | zero =>
      simp only [pow_zero, one_mul]
      exact cylTuple_q_append_ge u v hu hv
  | succ k ih =>
      match v with
      | [] => simp at hk
      | [d₁] => simp at hk; omega
      | d₁ :: d₂ :: rest2 =>
          have hd₁ : 1 ≤ d₁ := hv d₁ (by simp)
          have hd₂ : 1 ≤ d₂ := hv d₂ (by simp)
          have hrest2 : ∀ d ∈ rest2, 1 ≤ d := fun d hd => hv d (by simp [hd])
          have hstep : 2 * (cylTuple u).2.1 ≤ (cylTuple (u ++ [d₁, d₂])).2.1 :=
            cylTuple_q_two_step u d₁ d₂ hu hd₁ hd₂
          have hu' : ∀ d ∈ u ++ [d₁, d₂], 1 ≤ d := fun d hd => by
            rcases List.mem_append.mp hd with h | h
            · exact hu d h
            · simp at h; rcases h with rfl | rfl <;> assumption
          have hih := ih hu' hrest2 (by simp at hk; omega)
          have hcat : (u ++ [d₁, d₂]) ++ rest2 = u ++ d₁ :: d₂ :: rest2 := by simp [List.append_assoc]
          rw [hcat] at hih
          calc 2 ^ (k + 1) * (cylTuple u).2.1
              = 2 ^ k * (2 * (cylTuple u).2.1) := by ring
            _ ≤ 2 ^ k * (cylTuple (u ++ [d₁, d₂])).2.1 := Nat.mul_le_mul_left _ hstep
            _ ≤ (cylTuple (u ++ d₁ :: d₂ :: rest2)).2.1 := hih

private lemma volume_digit_eq_le (j d : ℕ) (hd : 1 ≤ d) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real {α | cfDigit α j = d} ≤
      Real.exp 2 / (Real.log 2 * (d : ℝ) ^ 2) := by
  have hm : MeasurableSet {α : ℝ | cfDigit α 0 = d} :=
    (measurable_cfDigit 0) (measurableSet_singleton d)
  have hpre : {α : ℝ | cfDigit α j = d} = gaussMap^[j] ⁻¹' {α | cfDigit α 0 = d} := by
    ext α; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; dsimp only [cfDigit]; rw [show cfAlpha (gaussMap^[j] α) 0 = gaussMap^[j] α from rfl, gaussMap_iter_eq_cfAlpha]
  have h1 := volume_preimage_gaussMap_le hm j
  rw [← hpre] at h1
  have h2 : gaussMeasure.real {α | cfDigit α 0 = d} =
      gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} := by
    refine measureReal_congr ?_
    filter_upwards [ae_mem_Ioo_gaussMeasure] with α hα
    exact propext ⟨fun h => ⟨hα, h⟩, fun h => h.2⟩
  rw [h2] at h1
  have h3 := (gaussMeasure_digit_eq_bounds d hd).2
  calc (volume.restrict (Ioo (0 : ℝ) 1)).real {α | cfDigit α j = d}
      ≤ Real.exp 2 * gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} := h1
    _ ≤ Real.exp 2 * (1 / (Real.log 2 * (d : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos 2).le
    _ = Real.exp 2 / (Real.log 2 * (d : ℝ) ^ 2) := by ring

private lemma cylTuple_eq_convPair_any (α : ℝ) :
    ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k) := by
  have hsnoc : ∀ (w : List ℕ) (d : ℕ),
      cylTuple (w ++ [d]) =
        let (p, q, p', q') := cylTuple w
        (d * p + p', d * q + q', p, q) := by
    intro w d; induction w with
    | nil => simp [cylTuple_nil_eq, cylTuple_cons_eq]
    | cons a rest ih =>
        simp only [List.cons_append, cylTuple_nil_eq, cylTuple_cons_eq, ih]
        rcases cylTuple rest with ⟨p, q, p', q'⟩
        simp only [Nat.mul_add, Nat.add_assoc]; congr 1; ring_nf
  intro k; induction k with
  | zero => simp [cylTuple_nil_eq, cylTuple_cons_eq, convP_zero, convQ_zero, convQPrev]
  | succ k ih =>
      have hof : List.ofFn (fun i : Fin (k + 1) => cfDigit α i.1) =
          List.ofFn (fun i : Fin k => cfDigit α i.1) ++ [cfDigit α k] := by
        rw [List.ofFn_succ']; simp
      rw [hof, hsnoc, ih]
      cases k with
      | zero => simp [convP_zero, convQ_zero, convP_one, convQ_one, convQPrev]
      | succ j => simp only [convQPrev]; rw [convP_succ (j + 1), convQ_succ (j + 1)]; try rfl

private lemma cylSet_eq_Ioo_bounds {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ cylSet w = Ioo a b := by
  have heq := cylSet_eq_Ioo hw
  have hsub : cylSet w ⊆ Ioo (0 : ℝ) 1 := cylSet_subset_Ioo hw
  have hne : (cylSet w).Nonempty := ⟨cylMap w (1 / 2), 1 / 2, by norm_num, rfl⟩
  rw [heq] at hsub hne
  obtain ⟨x, hx⟩ := hne
  have hle := (Set.Ioo_subset_Ioo_iff (hx.1.trans hx.2)).mp hsub
  exact ⟨min (cylMap w 0) (cylMap w 1), max (cylMap w 0) (cylMap w 1), hle.1, hx.1.trans hx.2, hle.2, heq⟩

private lemma integral_vol_le_gauss {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x)
    (hfb : Integrable f gaussMeasure) :
    ∫ x in Ioo (0 : ℝ) 1, f x ≤ 2 * Real.log 2 * ∫ x, f x ∂gaussMeasure := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_gd : Measurable (fun x : ℝ => ENNReal.ofReal (gaussDensity x)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_const.add measurable_id).inv))
  have hgd_nn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ gaussDensity x := fun x hx => by
    dsimp [gaussDensity]; exact mul_nonneg (inv_nonneg.mpr hlog2.le) (inv_nonneg.mpr (by linarith [hx.1]))
  have h1 : ∫ x, f x ∂gaussMeasure = ∫ x in Ioo (0 : ℝ) 1, gaussDensity x * f x := by
    dsimp only [gaussMeasure]; rw [integral_withDensity_eq_integral_toReal_smul hm_gd
      (by filter_upwards with x; exact ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hgd_nn x hx)]
  have h2 : IntegrableOn (fun x => gaussDensity x * f x) (Ioo (0 : ℝ) 1) volume := by
    have hraw := (integrable_withDensity_iff hm_gd
      (by filter_upwards with x; exact ENNReal.ofReal_lt_top)).mp hfb
    refine hraw.congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [ENNReal.toReal_ofReal (hgd_nn x hx), mul_comm])
  have hi_f : IntegrableOn f (Ioo (0 : ℝ) 1) volume :=
    (h2.const_mul (2 * Real.log 2)).mono' hf.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x hx)]
      have hgd : (2 * Real.log 2)⁻¹ ≤ gaussDensity x := by
        dsimp [gaussDensity]
        have : (2 : ℝ)⁻¹ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith [hx.1]) (by linarith [hx.2])
        calc (2 * Real.log 2)⁻¹ = (Real.log 2)⁻¹ * (2 : ℝ)⁻¹ := by ring
          _ ≤ (Real.log 2)⁻¹ * (1 + x)⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
      calc f x = 2 * Real.log 2 * ((2 * Real.log 2)⁻¹ * f x) := by field_simp [hlog2.ne']
        _ ≤ 2 * Real.log 2 * (gaussDensity x * f x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgd (hf0 x hx)) (by positivity))
  rw [h1, ← integral_const_mul]
  refine setIntegral_mono_on hi_f (h2.const_mul _) measurableSet_Ioo fun x hx => ?_
  have hgd : (2 * Real.log 2)⁻¹ ≤ gaussDensity x := by
    dsimp [gaussDensity]
    have : (2 : ℝ)⁻¹ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith [hx.1]) (by linarith [hx.2])
    calc (2 * Real.log 2)⁻¹ = (Real.log 2)⁻¹ * (2 : ℝ)⁻¹ := by ring
      _ ≤ (Real.log 2)⁻¹ * (1 + x)⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
  calc f x = 2 * Real.log 2 * ((2 * Real.log 2)⁻¹ * f x) := by field_simp [hlog2.ne']
    _ ≤ 2 * Real.log 2 * (gaussDensity x * f x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgd (hf0 x hx)) (by positivity)

private lemma cov_digit_fn (M : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (g3 : ℝ → ℝ)
    (hg3_def : ∀ α : ℝ, g3 α = (1 / 12 : ℝ) *
      (if M < cfDigit α 0 ∧ (cfDigit α 0 : ℝ) ≤ B then (1 : ℝ) else 0) * (cfDigit α 0 : ℝ))
    (hm_g3 : Measurable g3) (hg3_bd : ∀ α, 0 ≤ g3 α ∧ g3 α ≤ B / 12)
    (μ3 : ℝ) (hμ3_def : μ3 = ∫ x, g3 x ∂gaussMeasure) (hμ3_nn : 0 ≤ μ3)
    (d : ℕ) (hd : 1 ≤ d) :
    |∫ α, (g3 α - μ3) * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure| ≤
      2 * gaussMixC * gaussMixRho ^ (d - 1) * μ3 ^ 2 := by
  have hi_g3 : Integrable g3 gaussMeasure :=
    Integrable.of_bound hm_g3.aestronglyMeasurable (B / 12) (Eventually.of_forall fun α => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg3_bd α).1]; exact (hg3_bd α).2)
  have hm_gd : Measurable (fun α => g3 (gaussMap^[d] α)) := hm_g3.comp (measurable_gaussMap.iterate d)
  have hi_gd : Integrable (fun α => g3 (gaussMap^[d] α)) gaussMeasure :=
    Integrable.of_bound hm_gd.aestronglyMeasurable (B / 12) (Eventually.of_forall fun α => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg3_bd (gaussMap^[d] α)).1]; exact (hg3_bd (gaussMap^[d] α)).2)
  have hgd_int : ∫ α, g3 (gaussMap^[d] α) ∂gaussMeasure = μ3 := by
    have hmap := integral_map (μ := gaussMeasure) (φ := gaussMap^[d]) (f := g3)
      (measurable_gaussMap.iterate d).aemeasurable hm_g3.aestronglyMeasurable
    rw [(gaussMap_measurePreserving.iterate d).map_eq] at hmap
    exact hmap.symm.trans hμ3_def.symm
  have hi_f : Integrable (fun α => g3 α * (g3 (gaussMap^[d] α) - μ3)) gaussMeasure :=
    Integrable.of_bound (hm_g3.mul (hm_gd.sub measurable_const)).aestronglyMeasurable ((B / 12) * (B / 12 + μ3))
      (Eventually.of_forall fun α => by
        have hgd := hg3_bd (gaussMap^[d] α)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg3_bd α).1]
        exact mul_le_mul (hg3_bd α).2
          ((abs_sub _ _).trans (by rw [abs_of_nonneg hgd.1, abs_of_nonneg hμ3_nn]; linarith [hgd.2]))
          (abs_nonneg _) (by positivity))
  have hcent : ∫ α, (g3 α - μ3) * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure =
      ∫ α, g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure := by
    have h1 : (fun α => (g3 α - μ3) * (g3 (gaussMap^[d] α) - μ3)) =
        fun α => g3 α * (g3 (gaussMap^[d] α) - μ3) - μ3 * (g3 (gaussMap^[d] α) - μ3) :=
      funext fun _ => by ring
    have hi_q : Integrable (fun α => μ3 * (g3 (gaussMap^[d] α) - μ3)) gaussMeasure :=
      (hi_gd.sub (integrable_const μ3)).const_mul μ3
    rw [h1, integral_sub hi_f hi_q,
      integral_const_mul, integral_sub hi_gd (integrable_const μ3), hgd_int, integral_const]
    simp
  rw [hcent]
  have hpos_k : ∀ k : ℕ, ∀ a ∈ ([k + 1] : List ℕ), 1 ≤ a := fun k a ha => by
    simp at ha; omega
  have hdisj1 : Pairwise fun u v : ℕ => Disjoint (cylSet [u + 1]) (cylSet [v + 1]) :=
    fun u v hne => cylSet_disjoint_of_ne (hpos_k u) (hpos_k v) rfl fun h => hne (by simp at h; omega)
  have hae1 : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[gaussMeasure] ⋃ k : ℕ, cylSet [k + 1] := by
    have hvol : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] ⋃ k : ℕ, cylSet [k + 1] := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
      refine propext ⟨fun _ => Set.mem_iUnion.mpr
        ⟨cfDigit α 0 - 1, by
          have hp := cfDigit_pos hα.1 hα.2 hαi 0
          rw [show cfDigit α 0 - 1 + 1 = cfDigit α 0 by omega]
          simpa using cyl_mem_of_digits hα.1 hα.2 hαi 1⟩,
        fun h => by rcases Set.mem_iUnion.mp h with ⟨k, hk⟩; exact cylSet_subset_Ioo (hpos_k k) hk⟩
    exact (withDensity_absolutelyContinuous _ _).ae_eq hvol
  let cw : ℕ → ℝ := fun k =>
    if M < k + 1 ∧ ((k + 1 : ℕ) : ℝ) ≤ B then (1 / 12 : ℝ) * ((k + 1 : ℕ) : ℝ) else 0
  have hcw0 : ∀ k : ℕ, 0 ≤ cw k := fun k => by dsimp [cw]; split_ifs <;> positivity
  have hcw_eq : ∀ k : ℕ, ∀ α ∈ cylSet [k + 1], g3 α = cw k := fun k α hα => by
    rcases hα with ⟨y, hy, rfl⟩
    have hd0 : cfDigit (cylMap [k + 1] y) 0 = k + 1 := by
      have := (cylMap_cfAlpha_and_digits (hpos_k k) hy).2 ⟨0, by simp⟩
      simpa using this
    rw [hg3_def, hd0]; dsimp [cw]
    by_cases hc : M < k + 1 ∧ ((k + 1 : ℕ) : ℝ) ≤ B <;> simp [hc]
  have hsumm_g : Summable (fun k : ℕ => (gaussMeasure (cylSet [k + 1])).toReal) :=
    ENNReal.summable_toReal (by
      rw [← measure_iUnion hdisj1 fun k => measurableSet_cylSet (hpos_k k), ← measure_congr hae1]
      have : gaussMeasure (Ioo (0 : ℝ) 1) = gaussMeasure univ := by
        refine measure_congr ?_; filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
        exact propext ⟨fun _ => trivial, fun _ => hx⟩
      rw [this, measure_univ]; exact ENNReal.one_ne_top)
  have hrew_i : ∫ α, g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure =
      ∑' k : ℕ, ∫ α in cylSet [k + 1], g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure := by
    have h1 : ∫ α, g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure =
        ∫ α in Ioo (0 : ℝ) 1, g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure := by
      rw [← setIntegral_univ]; refine setIntegral_congr_set ?_
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact propext ⟨fun _ => hx, fun _ => trivial⟩
    rw [h1, setIntegral_congr_set hae1,
      integral_iUnion (fun k => measurableSet_cylSet (hpos_k k)) hdisj1 hi_f.integrableOn]
  have hper_w : ∀ k : ℕ, |∫ α in cylSet [k + 1], g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure| ≤
      gaussMixC * gaussMixRho ^ (d - 1) * μ3 * ∫ α in cylSet [k + 1], g3 α ∂gaussMeasure := fun k => by
    have h1 : ∫ α in cylSet [k + 1], g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure =
        cw k * ((∫ α in cylSet [k + 1], g3 (gaussMap^[d] α) ∂gaussMeasure) -
          (gaussMeasure (cylSet [k + 1])).toReal * μ3) := by
      calc ∫ α in cylSet [k + 1], g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure
          = ∫ α in cylSet [k + 1], cw k * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure :=
            setIntegral_congr_fun (measurableSet_cylSet (hpos_k k)) fun α hα => by rw [hcw_eq k α hα]
        _ = cw k * ∫ α in cylSet [k + 1], (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure := integral_const_mul _ _
        _ = cw k * ((∫ α in cylSet [k + 1], g3 (gaussMap^[d] α) ∂gaussMeasure) -
              (gaussMeasure (cylSet [k + 1])).toReal * μ3) := by
            rw [integral_sub hi_gd.integrableOn (integrable_const μ3), setIntegral_const, smul_eq_mul]; rfl
    have h2 : ∫ α in cylSet [k + 1], g3 α ∂gaussMeasure = cw k * (gaussMeasure (cylSet [k + 1])).toReal := by
      rw [mul_comm, ← smul_eq_mul]
      calc ∫ α in cylSet [k + 1], g3 α ∂gaussMeasure = ∫ _ in cylSet [k + 1], cw k ∂gaussMeasure :=
            setIntegral_congr_fun (measurableSet_cylSet (hpos_k k)) fun α hα => hcw_eq k α hα
        _ = gaussMeasure.real (cylSet [k + 1]) • cw k := setIntegral_const (cw k)
        _ = (gaussMeasure (cylSet [k + 1])).toReal • cw k := rfl
    have hψ := psi_mixing_cyl_gauss (hpos_k k) hm_g3 (by positivity : 0 ≤ B / 12)
      (fun x _ => by rw [abs_of_nonneg (hg3_bd x).1]; exact (hg3_bd x).2) (d - 1)
    have hgap : ([k + 1] : List ℕ).length + (d - 1) = d := by simp; omega
    rw [hgap] at hψ
    have habs : ∫ x, |g3 x| ∂gaussMeasure = μ3 :=
      (integral_congr_ae (Eventually.of_forall fun x => abs_of_nonneg (hg3_bd x).1)).trans hμ3_def.symm
    rw [habs, ← hμ3_def] at hψ
    rw [h1, h2, abs_mul, abs_of_nonneg (hcw0 k)]
    calc cw k * |(∫ α in cylSet [k + 1], g3 (gaussMap^[d] α) ∂gaussMeasure) -
            (gaussMeasure (cylSet [k + 1])).toReal * μ3|
        ≤ cw k * (gaussMixC * gaussMixRho ^ (d - 1) * (gaussMeasure (cylSet [k + 1])).toReal * μ3) :=
          mul_le_mul_of_nonneg_left hψ (hcw0 k)
      _ = gaussMixC * gaussMixRho ^ (d - 1) * μ3 * (cw k * (gaussMeasure (cylSet [k + 1])).toReal) := by ring
  have hsumm_g3 : Summable (fun k : ℕ => ∫ α in cylSet [k + 1], g3 α ∂gaussMeasure) :=
    Summable.of_nonneg_of_le (fun k => setIntegral_nonneg (measurableSet_cylSet (hpos_k k)) fun α _ => (hg3_bd α).1)
      (fun k => (setIntegral_mono_on hi_g3.integrableOn (integrableOn_const (C := B / 12) (hs := (measure_lt_top _ _).ne))
        (measurableSet_cylSet (hpos_k k)) fun α _ => (hg3_bd α).2).trans_eq (by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl))
      (hsumm_g.mul_left (B / 12))
  have hsumm_abs : Summable (fun k : ℕ => |∫ α in cylSet [k + 1], g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hper_w (hsumm_g3.mul_left _)
  rw [hrew_i]
  have hts_g3 : ∑' k : ℕ, ∫ α in cylSet [k + 1], g3 α ∂gaussMeasure = μ3 := by
    rw [← integral_iUnion (fun k => measurableSet_cylSet (hpos_k k)) hdisj1 hi_g3.integrableOn,
      ← setIntegral_congr_set hae1]
    exact ((setIntegral_congr_set (μ := gaussMeasure) (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact propext ⟨fun _ => trivial, fun _ => hx⟩)).trans
      setIntegral_univ).trans hμ3_def.symm
  have hs1 : |∑' k : ℕ, ∫ α in cylSet [k + 1], g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure| ≤
      ∑' k : ℕ, |∫ α in cylSet [k + 1], g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure| := by
    have hsn : Summable (fun k : ℕ => ‖∫ α in cylSet [k + 1], g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure‖) := by
      simpa only [Real.norm_eq_abs] using hsumm_abs
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsn
  have hs2 : ∑' k : ℕ, |∫ α in cylSet [k + 1], g3 α * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure| ≤
      ∑' k : ℕ, gaussMixC * gaussMixRho ^ (d - 1) * μ3 * ∫ α in cylSet [k + 1], g3 α ∂gaussMeasure :=
    hsumm_abs.tsum_le_tsum hper_w (hsumm_g3.mul_left _)
  have hs3 : ∑' k : ℕ, gaussMixC * gaussMixRho ^ (d - 1) * μ3 * ∫ α in cylSet [k + 1], g3 α ∂gaussMeasure =
      gaussMixC * gaussMixRho ^ (d - 1) * μ3 ^ 2 := by
    rw [tsum_mul_left, hts_g3]; ring
  have hs4 : gaussMixC * gaussMixRho ^ (d - 1) * μ3 ^ 2 ≤ 2 * gaussMixC * gaussMixRho ^ (d - 1) * μ3 ^ 2 := by
    have hnn : 0 ≤ gaussMixC * gaussMixRho ^ (d - 1) * μ3 ^ 2 :=
      mul_nonneg (mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le (d - 1))) (sq_nonneg μ3)
    linarith
  exact ((hs1.trans hs2).trans_eq hs3).trans hs4

private lemma med_Sm_L2 (M r n m : ℕ) (B Q x C_d : ℝ)
    (hm1 : 1 ≤ m) (hn_pos_n : 0 < n) (hq5 : 1 ≤ Q) (hB_nn : 0 ≤ B) (hx_pos : 0 < x)
    (hCd_def : C_d = Real.exp 2 / Real.log 2)
    (hQn : Q / (n : ℝ) = 1 / x ^ 5)
    (indM : ℕ → ℝ → ℝ) (hind_def : ∀ j α, indM j α = if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B then 1 else 0)
    (hm_indM : ∀ j, Measurable (indM j)) :
    ∫ α in Ioo (0 : ℝ) 1,
        ‖∑ j ∈ Finset.range r,
          (if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
          ((-1 : ℝ) ^ j * (indM j α : ℂ) * ((cfDigit α j : ℝ) : ℂ)) *
          eChar m ((n : ℝ) * convTheta α j)‖ ^ 2 ≤
      (r : ℝ) * (3 * C_d * B) + (r : ℝ) ^ 2 * (128 * B ^ 4 / x ^ 5) := by
  have hCd_nn : 0 ≤ C_d := by rw [hCd_def]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Y : ℕ → ℝ → ℂ := fun j α =>
    (if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
    (((-1 : ℝ) ^ j * (indM j α * (cfDigit α j : ℝ)) : ℝ) : ℂ) *
    eChar m ((n : ℝ) * convTheta α j)
  have hSm_eq : ∀ α, (∑ j ∈ Finset.range r,
        (if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        ((-1 : ℝ) ^ j * (indM j α : ℂ) * ((cfDigit α j : ℝ) : ℂ)) *
        eChar m ((n : ℝ) * convTheta α j)) = ∑ j ∈ Finset.range r, Y j α := fun α =>
    Finset.sum_congr rfl fun j _ => by dsimp [Y]; push_cast; ring
  simp_rw [hSm_eq]
  have hY_meas : ∀ j, Measurable (Y j) := fun j => by
    have hm_q : Measurable (fun α : ℝ => if (convQ α j : ℝ) ≤ Q then (1 : ℂ) else 0) :=
      Measurable.ite (measurableSet_le ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ j)) measurable_const)
        measurable_const measurable_const
    have hm_r : Measurable (fun α : ℝ => (((-1 : ℝ) ^ j * (indM j α * (cfDigit α j : ℝ)) : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp (((hm_indM j).mul
        ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_cfDigit j))).const_mul ((-1 : ℝ) ^ j))
    have hm_e : Measurable (fun α : ℝ => eChar m ((n : ℝ) * convTheta α j)) :=
      (eChar_continuous m).measurable.comp ((measurable_convTheta j).const_mul (n : ℝ))
    exact (hm_q.mul hm_r).mul hm_e
  have hY_bd : ∀ j α, ‖Y j α‖ ≤ B := fun j α => by
    dsimp [Y]; rw [norm_mul, norm_mul, eChar_norm, mul_one]
    have h1 : ‖(if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
    have h2 : ‖(((-1 : ℝ) ^ j * (indM j α * (cfDigit α j : ℝ)) : ℝ) : ℂ)‖ ≤ B := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hind_def]
      by_cases hc : M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B
      · rw [if_pos hc, abs_one, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact hc.2
      · rw [if_neg hc, abs_zero, zero_mul]; exact hB_nn
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hY_sq : ∀ j, ∫ α in Ioo (0 : ℝ) 1, ‖Y j α‖ ^ 2 ≤ C_d * B := fun j => by
    have hle : ∀ α, ‖Y j α‖ ^ 2 ≤ indM j α * (cfDigit α j : ℝ) ^ 2 := fun α => by
      dsimp [Y]; rw [norm_mul, norm_mul, eChar_norm, mul_one, mul_pow]
      have h1 : ‖(if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ^ 2 ≤ 1 := by split_ifs <;> norm_num
      have h2 : ‖(((-1 : ℝ) ^ j * (indM j α * (cfDigit α j : ℝ)) : ℝ) : ℂ)‖ ^ 2 = indM j α * (cfDigit α j : ℝ) ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow]
        have : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
        have hind2 : (indM j α) ^ 2 = indM j α := by rw [hind_def]; split_ifs <;> norm_num
        rw [this, one_mul, hind2]
      rw [h2]; exact (mul_le_mul_of_nonneg_right h1 (mul_nonneg (by rw [hind_def]; split_ifs <;> norm_num) (sq_nonneg _))).trans_eq (one_mul _)
    have hrew : ∫ α in Ioo (0 : ℝ) 1, indM j α * (cfDigit α j : ℝ) ^ 2 =
        ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (d : ℝ) ^ 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | cfDigit α j = d} := by
      have hf : ∀ α, indM j α * (cfDigit α j : ℝ) ^ 2 =
          ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), ({α : ℝ | cfDigit α j = d}).indicator (fun _ => (d : ℝ) ^ 2) α := fun α => by
        rw [hind_def]; by_cases hc : M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B
        · have hmem : cfDigit α j ∈ Finset.Icc (M + 1) (Nat.floor B) := Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hc.2⟩
          rw [if_pos hc, one_mul, Finset.sum_eq_single (cfDigit α j)
            (fun d _ hne => Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
            (fun h => absurd hmem h), Set.indicator_of_mem (by simp)]
        · rw [if_neg hc, zero_mul]
          exact (Finset.sum_eq_zero fun d hd => Set.indicator_of_notMem (fun he => hc (by
            have ⟨h1, h2⟩ := Finset.mem_Icc.mp hd; rw [show cfDigit α j = d from he]
            exact ⟨by omega, (by exact_mod_cast h2 : (d : ℝ) ≤ Nat.floor B).trans (Nat.floor_le hB_nn)⟩)) _).symm
      simp_rw [hf]
      have hi_d : ∀ d ∈ Finset.Icc (M + 1) (Nat.floor B),
          IntegrableOn (({α : ℝ | cfDigit α j = d}).indicator fun _ => (d : ℝ) ^ 2) (Ioo (0 : ℝ) 1) volume := fun d _ =>
        (integrableOn_const (C := (d : ℝ) ^ 2) (hs := by simp)).indicator ((measurable_cfDigit j) (measurableSet_singleton d))
      rw [integral_finsetSum (Finset.Icc (M + 1) (Nat.floor B)) hi_d]
      exact Finset.sum_congr rfl fun d _ => by
        have hm_d : MeasurableSet {α : ℝ | cfDigit α j = d} := (measurable_cfDigit j) (measurableSet_singleton d)
        rw [integral_indicator hm_d, setIntegral_const, smul_eq_mul, mul_comm]
    calc _ ≤ ∫ α in Ioo (0 : ℝ) 1, indM j α * (cfDigit α j : ℝ) ^ 2 :=
          setIntegral_mono_on
            (Integrable.of_bound ((hY_meas j).norm.pow_const 2).aestronglyMeasurable (B ^ 2)
              (Eventually.of_forall fun α => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hY_bd j α) 2))
            (Integrable.of_bound ((hm_indM j).mul (((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_cfDigit j)).pow_const 2)).aestronglyMeasurable (B ^ 2)
              (Eventually.of_forall fun α => by
                rw [Real.norm_eq_abs, hind_def]; by_cases hc : M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B
                · rw [if_pos hc, one_mul, abs_of_nonneg (sq_nonneg _)]
                  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc.2 2
                · rw [if_neg hc, zero_mul, abs_zero]; exact sq_nonneg B))
            measurableSet_Ioo fun α _ => hle α
      _ = ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (d : ℝ) ^ 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | cfDigit α j = d} := hrew
      _ ≤ ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (d : ℝ) ^ 2 * (C_d / (d : ℝ) ^ 2) :=
          Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
            (by simpa [hCd_def, div_div] using volume_digit_eq_le j d (by have := (Finset.mem_Icc.mp hd).1; omega)) (sq_nonneg _)
      _ = ((Finset.Icc (M + 1) (Nat.floor B)).card : ℝ) * C_d := by
          rw [show ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (d : ℝ) ^ 2 * (C_d / (d : ℝ) ^ 2) =
              ∑ _ ∈ Finset.Icc (M + 1) (Nat.floor B), C_d from Finset.sum_congr rfl fun d hd => by
            have hd_p : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hd).1; omega : 0 < d)
            field_simp [hd_p.ne'], Finset.sum_const, nsmul_eq_mul]
      _ ≤ C_d * B := by
          have hcard_le : (Finset.Icc (M + 1) (Nat.floor B)).card ≤ Nat.floor B := by simp [Nat.card_Icc]
          have hcard_r : ((Finset.Icc (M + 1) (Nat.floor B)).card : ℝ) ≤ B :=
            (Nat.cast_le.mpr hcard_le).trans (Nat.floor_le hB_nn)
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcard_r hCd_nn
  have hpair_sep : ∀ j₁ j₂ : ℕ, j₁ + 2 ≤ j₂ →
      ‖∫ α in Ioo (0 : ℝ) 1, Y j₁ α * starRingEnd ℂ (Y j₂ α)‖ ≤ 128 * B ^ 4 / x ^ 5 := fun j₁ j₂ hsep => by
    let Dset := Finset.Icc (M + 1) (Nat.floor B)
    have hdecomp : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        Y j₁ α * starRingEnd ℂ (Y j₂ α) =
        ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset,
          (((-1 : ℝ) ^ (j₁ + j₂) * (d₁ : ℝ) * (d₂ : ℝ) : ℝ) : ℂ) *
            ((if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
              ((if (convQ α j₁ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * (if cfDigit α j₁ = d₁ then (1 : ℝ) else 0 : ℂ)) *
              eChar 1 ((n : ℝ) * (((m : ℤ) : ℝ) * convTheta α j₁ + (-(m : ℤ) : ℝ) * convTheta α j₂)) *
              ((Ioo (1 / ((d₂ : ℝ) + 1)) (1 / (d₂ : ℝ))).indicator (fun _ => (1 : ℝ)) (gaussMap^[j₂] α) : ℂ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
      have he_conj : starRingEnd ℂ (eChar m ((n : ℝ) * convTheta α j₂)) = eChar (-m) ((n : ℝ) * convTheta α j₂) := by
        simp only [eChar, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat, Int.cast_neg]
        congr 1; ring
      have hdig_iff : ∀ d : ℕ, 1 ≤ d →
          (gaussMap^[j₂] α ∈ Ioo (1 / ((d : ℝ) + 1)) (1 / (d : ℝ)) ↔ cfDigit α j₂ = d) := fun d hd => by
        have ⟨ha0, _, hai⟩ := cfAlpha_irrational hα.1 hα.2 hαi j₂
        rw [gaussMap_iter_eq_cfAlpha α j₂]
        constructor
        · rintro ⟨hlo, hhi⟩
          have hinv_lo : (d : ℝ) < 1 / cfAlpha α j₂ := by
            rw [lt_div_iff₀ ha0]; have := (lt_div_iff₀ (by positivity : (0 : ℝ) < d)).mp hhi; linarith
          have hinv_hi : 1 / cfAlpha α j₂ < (d : ℝ) + 1 := by
            rw [div_lt_iff₀ ha0]; have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)).mp hlo; linarith
          exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hinv_lo.le, hinv_hi⟩
        · intro hfl
          have h1 : (d : ℝ) ≤ 1 / cfAlpha α j₂ := by rw [← hfl]; exact Nat.floor_le (by positivity)
          have h2 : 1 / cfAlpha α j₂ < (d : ℝ) + 1 := by rw [← hfl]; exact Nat.lt_floor_add_one _
          have hne : 1 / cfAlpha α j₂ ≠ (d : ℝ) := fun he => hai ⟨1 / (d : ℚ), by
            have hd_p : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
            push_cast; field_simp [ha0.ne', hd_p.ne'] at he ⊢; linarith⟩
          have h1' : (d : ℝ) < 1 / cfAlpha α j₂ := lt_of_le_of_ne h1 hne.symm
          exact ⟨(div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ ha0).mp h2; linarith),
            (lt_div_iff₀ (by positivity)).mpr (by have := (lt_div_iff₀ ha0).mp h1'; linarith)⟩
      have h1_ind : ∀ j, indM j α * (cfDigit α j : ℝ) =
          ∑ d ∈ Dset, (d : ℝ) * (if cfDigit α j = d then (1 : ℝ) else 0) := fun j => by
        rw [hind_def]; by_cases hc : M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B
        · have hmem : cfDigit α j ∈ Dset := Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hc.2⟩
          rw [if_pos hc, one_mul, Finset.sum_eq_single (cfDigit α j) (fun _ _ hne => by simp [Ne.symm hne]) (fun h => absurd hmem h)]
          simp
        · rw [if_neg hc, zero_mul]
          exact (Finset.sum_eq_zero fun d hd => by
            by_cases he : cfDigit α j = d
            · exfalso; apply hc; have ⟨ha, hb⟩ := Finset.mem_Icc.mp hd; rw [he]
              exact ⟨by omega, (by exact_mod_cast hb : (d : ℝ) ≤ Nat.floor B).trans (Nat.floor_le hB_nn)⟩
            · simp [he]).symm
      have hph : eChar m ((n : ℝ) * convTheta α j₁) * eChar (-m) ((n : ℝ) * convTheta α j₂) =
          eChar 1 ((n : ℝ) * (((m : ℤ) : ℝ) * convTheta α j₁ + (-(m : ℤ) : ℝ) * convTheta α j₂)) := by
        rw [show eChar m ((n : ℝ) * convTheta α j₁) = eChar 1 ((n : ℝ) * ((m : ℤ) : ℝ) * convTheta α j₁) by simp [eChar]; ring_nf,
          show eChar (-m) ((n : ℝ) * convTheta α j₂) = eChar 1 ((n : ℝ) * (-(m : ℤ) : ℝ) * convTheta α j₂) by simp [eChar]; ring_nf,
          ← eChar_add]; congr 1; ring
      dsimp [Y]; rw [map_mul, map_mul, he_conj, h1_ind j₁, h1_ind j₂]
      have hc1 : starRingEnd ℂ (if (convQ α j₂ : ℝ) ≤ Q then (1 : ℂ) else 0) = (if (convQ α j₂ : ℝ) ≤ Q then (1 : ℂ) else 0) := by
        split_ifs <;> simp
      have hc2 : starRingEnd ℂ (((-1 : ℝ) ^ j₂ * (∑ d ∈ Dset, (d : ℝ) * if cfDigit α j₂ = d then 1 else 0) : ℝ) : ℂ) =
          (((-1 : ℝ) ^ j₂ * (∑ d ∈ Dset, (d : ℝ) * if cfDigit α j₂ = d then 1 else 0) : ℝ) : ℂ) := Complex.conj_ofReal _
      rw [hc1, hc2]; push_cast
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
      have hd21 : 1 ≤ d₂ := by have := (Finset.mem_Icc.mp hd₂).1; omega
      have h_i2 : (Ioo (1 / ((d₂ : ℝ) + 1)) (1 / (d₂ : ℝ))).indicator (fun _ => (1 : ℂ)) (gaussMap^[j₂] α) =
          if cfDigit α j₂ = d₂ then (1 : ℂ) else 0 := by
        by_cases hfl : cfDigit α j₂ = d₂
        · rw [if_pos hfl, Set.indicator_of_mem ((hdig_iff d₂ hd21).mpr hfl)]
        · rw [if_neg hfl, Set.indicator_of_notMem (fun hm => hfl ((hdig_iff d₂ hd21).mp hm))]
      have h_i1 : ((if cfDigit α j₁ = d₁ then (1 : ℝ) else 0 : ℝ) : ℂ) = if cfDigit α j₁ = d₁ then (1 : ℂ) else 0 := by
        split_ifs <;> simp
      have h_i2' : ((if cfDigit α j₂ = d₂ then (1 : ℝ) else 0 : ℝ) : ℂ) = if cfDigit α j₂ = d₂ then (1 : ℂ) else 0 := by
        split_ifs <;> simp
      push_cast at hph
      rw [h_i2, h_i1, h_i2', pow_add, ← hph]; ring
    rw [integral_congr_ae hdecomp]
    have hi_term : ∀ d₁ ∈ Dset, ∀ d₂ ∈ Dset, IntegrableOn (fun α =>
        (((-1 : ℝ) ^ (j₁ + j₂) * (d₁ : ℝ) * (d₂ : ℝ) : ℝ) : ℂ) *
          ((if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            ((if (convQ α j₁ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * (if cfDigit α j₁ = d₁ then (1 : ℝ) else 0 : ℂ)) *
            eChar 1 ((n : ℝ) * (((m : ℤ) : ℝ) * convTheta α j₁ + (-(m : ℤ) : ℝ) * convTheta α j₂)) *
            ((Ioo (1 / ((d₂ : ℝ) + 1)) (1 / (d₂ : ℝ))).indicator (fun _ => (1 : ℝ)) (gaussMap^[j₂] α) : ℂ))) (Ioo (0 : ℝ) 1) volume := fun d₁ _ d₂ _ => by
      have hm_q2 : Measurable (fun α : ℝ => (if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)) :=
        Measurable.ite (measurableSet_le ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ j₂)) measurable_const)
          measurable_const measurable_const
      have hm_q1 : Measurable (fun α : ℝ => (if (convQ α j₁ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)) :=
        Measurable.ite (measurableSet_le ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ j₁)) measurable_const)
          measurable_const measurable_const
      have hm_d1 : Measurable (fun α : ℝ => (if cfDigit α j₁ = d₁ then (1 : ℝ) else 0 : ℂ)) :=
        Measurable.ite ((measurable_cfDigit j₁) (measurableSet_singleton d₁)) measurable_const measurable_const
      have hm_e : Measurable (fun α : ℝ => eChar 1 ((n : ℝ) * (((m : ℤ) : ℝ) * convTheta α j₁ + (-(m : ℤ) : ℝ) * convTheta α j₂))) :=
        (eChar_continuous 1).measurable.comp ((((measurable_convTheta j₁).const_mul ((m : ℤ) : ℝ)).add ((measurable_convTheta j₂).const_mul (-(m : ℤ) : ℝ))).const_mul (n : ℝ))
      have hm_i2 : Measurable (fun α : ℝ => ((Ioo (1 / ((d₂ : ℝ) + 1)) (1 / (d₂ : ℝ))).indicator (fun _ => (1 : ℝ)) (gaussMap^[j₂] α) : ℂ)) :=
        ((measurable_const (a := ((1 : ℝ) : ℂ))).indicator measurableSet_Ioo).comp (measurable_gaussMap.iterate j₂)
      refine Integrable.of_bound ((((hm_q2.mul (hm_q1.mul hm_d1)).mul hm_e).mul hm_i2).const_mul _).aestronglyMeasurable
        ((d₁ : ℝ) * (d₂ : ℝ)) (Eventually.of_forall fun α => by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 : ‖(if (convQ α j₂ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
          have h2 : ‖(if (convQ α j₁ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * (if cfDigit α j₁ = d₁ then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by
            rw [norm_mul]; exact mul_le_one₀ (by split_ifs <;> norm_num) (norm_nonneg _) (by split_ifs <;> norm_num)
          have h3 : ‖((Ioo (1 / ((d₂ : ℝ) + 1)) (1 / (d₂ : ℝ))).indicator (fun _ => (1 : ℝ)) (gaussMap^[j₂] α) : ℂ)‖ ≤ 1 := by
            by_cases hx : gaussMap^[j₂] α ∈ Ioo (1 / ((d₂ : ℝ) + 1)) (1 / (d₂ : ℝ))
            · rw [Set.indicator_of_mem hx]; norm_num
            · rw [Set.indicator_of_notMem hx]; norm_num
          exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (mul_le_one₀ h1 (norm_nonneg _) h2) (norm_nonneg _) h3))
    rw [integral_finsetSum _ fun d₁ hd₁ => integrable_finsetSum _ fun d₂ hd₂ => hi_term d₁ hd₁ d₂ hd₂]
    calc ‖∑ d₁ ∈ Dset, ∫ α in Ioo (0 : ℝ) 1, ∑ d₂ ∈ Dset, _‖
        ≤ ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, ‖∫ α in Ioo (0 : ℝ) 1, _‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun d₁ hd₁ => by
            rw [integral_finsetSum _ fun d₂ hd₂ => hi_term d₁ hd₁ d₂ hd₂]; exact norm_sum_le _ _)
      _ ≤ ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, (d₁ : ℝ) * (d₂ : ℝ) * (128 * Q / (n : ℝ)) := by
          refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          have hd21 : 1 ≤ d₂ := by have := (Finset.mem_Icc.mp hd₂).1; omega
          rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hosc := osc_phase_top_kill (by omega : 1 ≤ j₂) hn_pos_n hq5
            {(j₁, (m : ℤ))} (fun p hp => by simp at hp; subst hp; omega) (-(m : ℤ))
            (a := 1 / ((d₂ : ℝ) + 1)) (b := 1 / (d₂ : ℝ))
            (by positivity) (one_div_le_one_div_of_le (by exact_mod_cast hd21) (by linarith))
            ((div_le_one (by exact_mod_cast hd21)).mpr (by exact_mod_cast hd21))
            (fun α => (if (convQ α j₁ : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * (if cfDigit α j₁ = d₁ then (1 : ℝ) else 0 : ℂ))
            ((Measurable.ite (measurableSet_le ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ j₁)) measurable_const) measurable_const measurable_const).mul
              (Measurable.ite ((measurable_cfDigit j₁) (measurableSet_singleton d₁)) measurable_const measurable_const))
            (fun α _ => by rw [norm_mul]; exact mul_le_one₀ (by split_ifs <;> norm_num) (norm_nonneg _) (by split_ifs <;> norm_num))
            (fun w hwlen hw => by
              refine ⟨(if ((cylTuple (w.take j₁)).2.1 : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                (if w[j₁]'(by omega) = d₁ then (1 : ℝ) else 0 : ℂ),
                by rw [norm_mul]; exact mul_le_one₀ (by split_ifs <;> norm_num) (norm_nonneg _) (by split_ifs <;> norm_num),
                fun α hα => ?_⟩
              rcases hα with ⟨y, hy, rfl⟩
              have hd_eq : cfDigit (cylMap w y) j₁ = w[j₁]'(by omega) := by
                simpa [List.get_eq_getElem] using (cylMap_cfAlpha_and_digits hw hy).2 ⟨j₁, by omega⟩
              have hq_eq : convQ (cylMap w y) j₁ = (cylTuple (w.take j₁)).2.1 := by
                have htake : List.ofFn (fun i : Fin j₁ => cfDigit (cylMap w y) i.1) = w.take j₁ :=
                  List.ext_getElem (by simp [Nat.min_eq_left (by omega : j₁ ≤ w.length)]) fun i hi1 hi2 => by
                    rw [List.length_ofFn] at hi1
                    simp only [List.getElem_ofFn, List.getElem_take]
                    simpa [List.get_eq_getElem] using (cylMap_cfAlpha_and_digits hw hy).2 ⟨i, by omega⟩
                have hpair := cylTuple_eq_convPair_any (cylMap w y) j₁
                rw [htake] at hpair
                exact (congrArg (fun t => t.2.1) hpair).symm
              rw [hd_eq, hq_eq])
            (fun w hwlen hw => by
              simp only [Finset.sum_singleton]
              have htake : w = w.take j₁ ++ (w.drop j₁) := (List.take_append_drop j₁ w).symm
              have hq2 : 2 * (cylTuple (w.take j₁)).2.1 ≤ (cylTuple w).2.1 := by
                have hv_len : 2 * 1 ≤ (w.drop j₁).length := by rw [List.length_drop, hwlen]; omega
                have h := cylTuple_q_gap_le (u := w.take j₁) (v := w.drop j₁)
                  (fun d hd => hw d (List.mem_of_mem_take hd))
                  (fun d hd => hw d (List.mem_of_mem_drop hd)) 1 hv_len
                rw [pow_one, ← htake] at h; exact h
              have hq2_r : 2 * ((cylTuple (w.take j₁)).2.1 : ℝ) ≤ ((cylTuple w).2.1 : ℝ) := by exact_mod_cast hq2
              have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
              push_cast
              have hA : |(m : ℝ) * ((cylTuple w).2.1 : ℝ)| = (m : ℝ) * ((cylTuple w).2.1 : ℝ) := abs_of_nonneg (by positivity)
              have hB : |(-1 : ℝ) ^ (j₁ + j₂) * (m : ℝ) * ((cylTuple (w.take j₁)).2.1 : ℝ)| =
                  (m : ℝ) * ((cylTuple (w.take j₁)).2.1 : ℝ) := by
                simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
              have hrev := abs_sub_abs_le_abs_sub (-(m : ℝ) * ((cylTuple w).2.1 : ℝ)) (-((-1 : ℝ) ^ (j₁ + j₂) * (m : ℝ) * ((cylTuple (w.take j₁)).2.1 : ℝ)))
              rw [show -(m : ℝ) * ((cylTuple w).2.1 : ℝ) = -((m : ℝ) * ((cylTuple w).2.1 : ℝ)) by ring,
                abs_neg, abs_neg, sub_neg_eq_add, add_comm, hA, add_comm j₂ j₁, hB] at hrev
              have hpos_m : 0 ≤ (m : ℝ) * ((cylTuple w).2.1 : ℝ) / 2 := by positivity
              have hgap_m : (m : ℝ) * ((cylTuple w).2.1 : ℝ) - (m : ℝ) * ((cylTuple (w.take j₁)).2.1 : ℝ) ≥
                  (m : ℝ) * ((cylTuple w).2.1 : ℝ) / 2 := by nlinarith
              rw [show (-1 : ℝ) ^ (j₁ + j₂) * (m : ℝ) * ((cylTuple (w.take j₁)).2.1 : ℝ) + -(m : ℝ) * ((cylTuple w).2.1 : ℝ) =
                -((m : ℝ) * ((cylTuple w).2.1 : ℝ)) + (-1 : ℝ) ^ (j₁ + j₂) * (m : ℝ) * ((cylTuple (w.take j₁)).2.1 : ℝ) by ring]
              nlinarith)
          simp only [Finset.sum_singleton] at hosc
          exact (le_of_eq (congrArg norm (integral_congr_ae (Eventually.of_forall fun α => by
            simp only [Int.cast_neg, Int.cast_natCast])))).trans hosc
      _ ≤ (∑ d₁ ∈ Dset, (d₁ : ℝ)) * (∑ d₂ ∈ Dset, (d₂ : ℝ)) * (128 * Q / (n : ℝ)) := by
          rw [Finset.sum_mul, Finset.sum_mul]; refine le_of_eq (Finset.sum_congr rfl fun d₁ _ => by
            rw [Finset.mul_sum, Finset.sum_mul])
      _ ≤ (B ^ 2) * (B ^ 2) * (128 / x ^ 5) := by
          have hsd : ∑ d ∈ Dset, (d : ℝ) ≤ B ^ 2 := by
            have hcd_le : (Dset.card : ℝ) ≤ B :=
              (Nat.cast_le.mpr (show Dset.card ≤ Nat.floor B by simp [Dset, Nat.card_Icc])).trans (Nat.floor_le hB_nn)
            calc ∑ d ∈ Dset, (d : ℝ) ≤ ∑ _ ∈ Dset, B := Finset.sum_le_sum fun d hd =>
                  (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ Nat.floor B).trans (Nat.floor_le hB_nn)
              _ = (Dset.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ B * B := mul_le_mul_of_nonneg_right hcd_le hB_nn
              _ = B ^ 2 := (sq B).symm
          rw [show 128 * Q / (n : ℝ) = 128 / x ^ 5 by rw [mul_div_assoc, hQn]; ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul hsd hsd (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (sq_nonneg _)) (by positivity)
      _ = 128 * B ^ 4 / x ^ 5 := by ring
  have hexp : ∫ α in Ioo (0 : ℝ) 1, ‖∑ j ∈ Finset.range r, Y j α‖ ^ 2 =
      ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
        (∫ α in Ioo (0 : ℝ) 1, Y j₁ α * starRingEnd ℂ (Y j₂ α)).re := by
    have hp_int : ∀ j₁ j₂, IntegrableOn (fun α => Y j₁ α * starRingEnd ℂ (Y j₂ α)) (Ioo (0 : ℝ) 1) volume :=
      fun j₁ j₂ => Integrable.of_bound ((hY_meas j₁).mul (Complex.continuous_conj.measurable.comp (hY_meas j₂))).aestronglyMeasurable
        (B ^ 2) (Eventually.of_forall fun α => by
          rw [norm_mul, Complex.norm_conj, sq]; exact mul_le_mul (hY_bd j₁ α) (hY_bd j₂ α) (norm_nonneg _) hB_nn)
    have hsq_c : ∀ α, (‖∑ j ∈ Finset.range r, Y j α‖ ^ 2 : ℝ) =
        (∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r, Y j₁ α * starRingEnd ℂ (Y j₂ α)).re := fun α => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
        map_sum, Finset.sum_mul_sum]
    have hp_re_int : ∀ j₁ j₂, IntegrableOn (fun α => (Y j₁ α * starRingEnd ℂ (Y j₂ α)).re) (Ioo (0 : ℝ) 1) volume :=
      fun j₁ j₂ => Complex.reCLM.integrable_comp (hp_int j₁ j₂)
    simp_rw [hsq_c, Complex.re_sum]
    rw [integral_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => hp_re_int j₁ j₂]
    exact Finset.sum_congr rfl fun j₁ _ => by
      rw [integral_finsetSum _ fun j₂ _ => hp_re_int j₁ j₂]
      exact Finset.sum_congr rfl fun j₂ _ => integral_re (hp_int j₁ j₂)
  rw [hexp]
  have hterm_bd : ∀ j₁ ∈ Finset.range r, ∀ j₂ ∈ Finset.range r,
      (∫ α in Ioo (0 : ℝ) 1, Y j₁ α * starRingEnd ℂ (Y j₂ α)).re ≤
        if j₂ ≤ j₁ + 1 ∧ j₁ ≤ j₂ + 1 then C_d * B else 128 * B ^ 4 / x ^ 5 := fun j₁ _ j₂ _ => by
    by_cases hclose : j₂ ≤ j₁ + 1 ∧ j₁ ≤ j₂ + 1
    · rw [if_pos hclose]
      have hi_y2 : ∀ j, IntegrableOn (fun α => ‖Y j α‖ ^ 2) (Ioo (0 : ℝ) 1) volume := fun j =>
        Integrable.of_bound ((hY_meas j).norm.pow_const 2).aestronglyMeasurable (B ^ 2)
          (Eventually.of_forall fun α => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hY_bd j α) 2)
      have hi_p_n : IntegrableOn (fun α => ‖Y j₁ α * starRingEnd ℂ (Y j₂ α)‖) (Ioo (0 : ℝ) 1) volume :=
        Integrable.of_bound ((hY_meas j₁).mul (Complex.continuous_conj.measurable.comp (hY_meas j₂))).norm.aestronglyMeasurable
          (B ^ 2) (Eventually.of_forall fun α => by rw [Real.norm_eq_abs, abs_norm, norm_mul, Complex.norm_conj, sq]; exact mul_le_mul (hY_bd j₁ α) (hY_bd j₂ α) (norm_nonneg _) hB_nn)
      have hi_avg : IntegrableOn (fun α => (‖Y j₁ α‖ ^ 2 + ‖Y j₂ α‖ ^ 2) / 2) (Ioo (0 : ℝ) 1) volume :=
        Integrable.of_bound ((((hY_meas j₁).norm.pow_const 2).add ((hY_meas j₂).norm.pow_const 2)).div_const 2).aestronglyMeasurable
          (B ^ 2) (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hY_bd j₁ α) 2
            have h2 := pow_le_pow_left₀ (norm_nonneg _) (hY_bd j₂ α) 2
            linarith)
      calc _ ≤ ∫ α in Ioo (0 : ℝ) 1, ‖Y j₁ α * starRingEnd ℂ (Y j₂ α)‖ :=
            (Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)
        _ ≤ ∫ α in Ioo (0 : ℝ) 1, (‖Y j₁ α‖ ^ 2 + ‖Y j₂ α‖ ^ 2) / 2 :=
            setIntegral_mono_on hi_p_n hi_avg
              measurableSet_Ioo fun α _ => by rw [norm_mul, Complex.norm_conj]; nlinarith [sq_nonneg (‖Y j₁ α‖ - ‖Y j₂ α‖)]
        _ = ((∫ α in Ioo (0 : ℝ) 1, ‖Y j₁ α‖ ^ 2) + ∫ α in Ioo (0 : ℝ) 1, ‖Y j₂ α‖ ^ 2) / 2 := by
            rw [integral_div, integral_add (hi_y2 j₁) (hi_y2 j₂)]
        _ ≤ C_d * B := by linarith [hY_sq j₁, hY_sq j₂]
    · rw [if_neg hclose]
      rcases lt_or_gt_of_ne (show j₁ ≠ j₂ by omega) with hlt | hgt
      · exact (Complex.re_le_norm _).trans (hpair_sep j₁ j₂ (by omega))
      · have hsym : (∫ α in Ioo (0 : ℝ) 1, Y j₁ α * starRingEnd ℂ (Y j₂ α)).re =
            (∫ α in Ioo (0 : ℝ) 1, Y j₂ α * starRingEnd ℂ (Y j₁ α)).re := by
          rw [show (fun α => Y j₁ α * starRingEnd ℂ (Y j₂ α)) = fun α => starRingEnd ℂ (Y j₂ α * starRingEnd ℂ (Y j₁ α)) by
            funext α; conv_rhs => rw [map_mul, Complex.conj_conj, mul_comm]]
          rw [integral_conj, Complex.conj_re]
        rw [hsym]; exact (Complex.re_le_norm _).trans (hpair_sep j₂ j₁ (by omega))
  calc _ ≤ ∑ j₁ ∈ Finset.range r, ∑ j₂ ∈ Finset.range r,
          (if j₂ ≤ j₁ + 1 ∧ j₁ ≤ j₂ + 1 then C_d * B else 0) +
          ∑ _ ∈ Finset.range r, ∑ _ ∈ Finset.range r, (128 * B ^ 4 / x ^ 5) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j₁ hj₁ => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j₂ hj₂ => (hterm_bd j₁ hj₁ j₂ hj₂).trans ?_
          split_ifs <;> linarith [mul_nonneg hCd_nn hB_nn, show (0 : ℝ) ≤ 128 * B ^ 4 / x ^ 5 by positivity]
    _ ≤ (r : ℝ) * (3 * C_d * B) + (r : ℝ) ^ 2 * (128 * B ^ 4 / x ^ 5) := by
        refine add_le_add ?_ (by simp [sq, mul_assoc])
        refine (Finset.sum_le_sum fun j₁ _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hsub3 : (Finset.range r).filter (fun j₂ => j₂ ≤ j₁ + 1 ∧ j₁ ≤ j₂ + 1) ⊆ {j₁ - 1, j₁, j₁ + 1} := by
          intro j₂ hj₂; have ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj₂; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hcard3 : (((Finset.range r).filter (fun j₂ => j₂ ≤ j₁ + 1 ∧ j₁ ≤ j₂ + 1)).card : ℝ) ≤ 3 := by
          exact_mod_cast (Finset.card_le_card hsub3).trans (by
            calc ({j₁ - 1, j₁, j₁ + 1} : Finset ℕ).card ≤ ({j₁, j₁ + 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({j₁ + 1} : Finset ℕ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp)
        calc (((Finset.range r).filter (fun j₂ => j₂ ≤ j₁ + 1 ∧ j₁ ≤ j₂ + 1)).card : ℝ) * (C_d * B)
            ≤ 3 * (C_d * B) := mul_le_mul_of_nonneg_right hcard3 (mul_nonneg hCd_nn hB_nn)
          _ = 3 * C_d * B := by ring

set_option maxHeartbeats 1600000 in
private lemma medium_digits_prob {η₀ δ ε_max : ℝ} (hη₀ : 0 < η₀) (hδ : 0 < δ) (hε_max : 0 < ε_max) :
    ∃ (M : ℕ) (ε : ℝ), 1 ≤ M ∧ 0 < ε ∧ ε < 1 / 2 ∧ ε < ε_max ∧
      ∀ᶠ n : ℕ in atTop,
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
            η₀ < |(1 / Real.log (n : ℝ)) *
              ∑ j ∈ Finset.range (rLow n),
                (-1 : ℝ) ^ j *
                  (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ ε * Real.log (n : ℝ)
                    then recTerm α n j else 0)|} < δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_hi : ℝ := 12 * Real.log 2 / Real.pi ^ 2
  have hc_hi : 0 < c_hi := by positivity
  set C_d : ℝ := Real.exp 2 / Real.log 2
  have hCd : 0 < C_d := by positivity
  set M : ℕ := Nat.ceil (16 * 4 * c_hi * C_d / (η₀ * δ)) + 1
  have hM1 : 1 ≤ M := by omega
  have hM_err : 4 * c_hi * C_d / (M : ℝ) < (η₀ / 4) * (δ / 4) := by
    have h1 : 16 * 4 * c_hi * C_d / (η₀ * δ) < (M : ℝ) := by
      dsimp only [M]; push_cast
      exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    rw [div_lt_iff₀ hMpos]
    have := (div_lt_iff₀ (by positivity : 0 < η₀ * δ)).mp h1
    linarith
  set C_v : ℝ := 2 * Real.log 2 * c_hi * (1 / 144 + 24) * (c_hi + 2) * (1 / Real.log 2 + C_d)
  set ε : ℝ := min (min (1 / 4) (ε_max / 2)) ((η₀ / 4) ^ 2 * (δ / 16) / (100 * (c_hi * C_d + c_hi ^ 2 * C_d + 1)))
  have hε_pos : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hε_le_q : ε ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_r : ε ≤ (η₀ / 4) ^ 2 * (δ / 16) / (100 * (c_hi * C_d + c_hi ^ 2 * C_d + 1)) := min_le_right _ _
  have hε_lt : ε < 1 / 2 := hε_le_q.trans_lt (by norm_num)
  have hε_lt_max : ε < ε_max := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  refine ⟨M, ε, hM1, hε_pos, hε_lt, hε_lt_max, ?_⟩
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hkl5 : Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          (n : ℝ) / (Real.log (n : ℝ)) ^ 5 < (convQ α (rLow n) : ℝ)}) atTop (𝓝 0) :=
    Tendsto.squeeze' tendsto_const_nhds (khinchin_levy_sharp_pow 5 (by norm_num))
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun n => measureReal_mono (fun α h => ⟨h.1, h.2.1, Or.inl h.2.2⟩) (measure_ne_top _ _))
  have hloglog2_x : Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by simpa using h1.pow 2
    have h3 : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := h2.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx.le]; norm_num)
    exact h3.comp hlog_inf
  have hinv_x : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_inf
  have hQ5_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 5 := by
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ 5 / x) atTop (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 5 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).tendsto_div_nhds_zero
      refine (by simpa using ht.pow 5 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 5 : ℝ)) ^ 5) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul hx.le]; norm_num
    have h2 := h1.comp tendsto_natCast_atTop_atTop
    have hinf : Tendsto (fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 5) atTop atTop :=
      Tendsto.congr' (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n _; dsimp [Function.comp]; rw [inv_div])
        (Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2
          (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
              have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
              have hlogp : 0 < Real.log (n : ℝ) := Real.log_pos h1n
              have hn_p : (0 : ℝ) < (n : ℝ) := by linarith
              exact Set.mem_Ioi.mpr (div_pos (pow_pos hlogp 5) hn_p))))
    exact hinf.eventually_ge_atTop 1
  set C_mix : ℝ := 4 * gaussMixC / (1 - gaussMixRho)
  have hCm_pos : 0 < C_mix := div_pos (by linarith [gaussMixC_pos]) (by linarith [gaussMixRho_lt_one])
  have hsmall_n : ∀ᶠ n : ℕ in atTop,
      let x := Real.log (n : ℝ)
      let B := ε * x
      2 ≤ x ∧ (M + 1 : ℝ) ≤ B ∧ 1 ≤ (n : ℝ) / x ^ 5 ∧
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / x ^ 5 < (convQ α (rLow n) : ℝ)} < δ / 8 ∧
      (c_hi * (1 + Real.log x) * (3 + Real.log (x + 1)) / (Real.pi ^ 2 * x)) * C_d < (η₀ / 4) * (δ / 8) ∧
      (C_d * (1 + Real.log x) / (12 * x)) < η₀ / 8 ∧
      (2 * Real.log 2 * c_hi * (1 / 144) * C_mix * (1 + Real.log x) ^ 2 / ((Real.log 2) ^ 2 * x) +
        (2 * Real.log 2 * c_hi / 144) * (1 / Real.log 2) * ε) < (η₀ / 8) ^ 2 * (δ / 16) ∧
      (16 * c_hi * (1 / Real.log 2) * C_d * ε + 16 * c_hi ^ 2 * 128 * ε ^ 4 / x) < (η₀ / 4) ^ 2 * (δ / 16) := by
    have ht_err : Tendsto (fun n : ℕ =>
        c_hi * (1 + Real.log (Real.log (n : ℝ))) * (3 + Real.log (Real.log (n : ℝ) + 1)) /
          (Real.pi ^ 2 * Real.log (n : ℝ)) * C_d) atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ =>
          (c_hi * C_d / Real.pi ^ 2) * (16 * ((Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)))) atTop (𝓝 0) := by
        simpa using (hloglog2_x.const_mul 16).const_mul (c_hi * C_d / Real.pi ^ 2)
      refine Tendsto.squeeze' tendsto_const_nhds hdom ?_ ?_
      · filter_upwards [hlog_inf.eventually_ge_atTop (Real.exp 3)] with n hn
        have hx : 3 ≤ Real.log (Real.log (n : ℝ)) := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 3])).mpr hn
        have : 0 ≤ Real.log (n : ℝ) := by linarith [Real.exp_pos 3]
        have : 0 ≤ Real.log (Real.log (n : ℝ) + 1) := Real.log_nonneg (by linarith [Real.exp_pos 3, (show (1 : ℝ) ≤ Real.exp 3 by linarith [Real.add_one_le_exp (3 : ℝ)])])
        positivity
      · filter_upwards [hlog_inf.eventually_ge_atTop (Real.exp 3)] with n hn
        set x := Real.log (n : ℝ)
        have h1 : 3 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 3])).mpr hn
        have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (3 : ℝ)]
        have h2 : Real.log (x + 1) ≤ Real.log x + 1 := by
          calc Real.log (x + 1) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
            _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (by linarith)
            _ ≤ Real.log x + 1 := by linarith [Real.log_two_lt_d9]
        have h3 : (1 + Real.log x) * (3 + Real.log (x + 1)) ≤ 16 * (Real.log x) ^ 2 := by nlinarith
        calc c_hi * (1 + Real.log x) * (3 + Real.log (x + 1)) / (Real.pi ^ 2 * x) * C_d
            = (c_hi * C_d / Real.pi ^ 2) * ((1 + Real.log x) * (3 + Real.log (x + 1)) / x) := by ring
          _ ≤ (c_hi * C_d / Real.pi ^ 2) * (16 * ((Real.log x) ^ 2 / x)) := by
              rw [show 16 * ((Real.log x) ^ 2 / x) = 16 * (Real.log x) ^ 2 / x by ring]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by linarith)) (by positivity)
    have ht_m : Tendsto (fun n : ℕ => C_d * (1 + Real.log (Real.log (n : ℝ))) / (12 * Real.log (n : ℝ))) atTop (𝓝 0) := by
      have hll0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        have h := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
        exact h.congr fun x => by simp [Real.rpow_one]
      have hll : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
        hll0.comp hlog_inf
      have heq : (fun n : ℕ => C_d * (1 + Real.log (Real.log (n : ℝ))) / (12 * Real.log (n : ℝ))) =
          fun n : ℕ => (C_d / 12) * (Real.log (n : ℝ))⁻¹ + (C_d / 12) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) :=
        funext fun n => by ring
      rw [heq]; simpa using (hinv_x.const_mul _).add (hll.const_mul _)
    have hε_v1 : (2 * Real.log 2 * c_hi / 144) * (1 / Real.log 2) * ε < (η₀ / 8) ^ 2 * (δ / 16) := by
      have hε_r := hε_le_r
      have h1 : (2 * Real.log 2 * c_hi / 144) * (1 / Real.log 2) = c_hi / 72 := by field_simp [hlog2.ne']; ring
      have h2 : c_hi ≤ c_hi * C_d + c_hi ^ 2 * C_d + 1 := by
        have hCd1 : 1 ≤ C_d := by
          dsimp [C_d]; rw [le_div_iff₀ hlog2]
          have he : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          linarith [Real.log_two_lt_d9]
        nlinarith
      rw [h1]
      have h3 : ε ≤ (η₀ / 4) ^ 2 * (δ / 16) / (100 * (c_hi * C_d + c_hi ^ 2 * C_d + 1)) := hε_r
      have h4 : (η₀ / 4) ^ 2 = 4 * (η₀ / 8) ^ 2 := by ring
      rw [h4] at h3
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ c_hi / 72)
      have h6 : (c_hi / 72) * (4 * (η₀ / 8) ^ 2 * (δ / 16) / (100 * (c_hi * C_d + c_hi ^ 2 * C_d + 1))) <
          (η₀ / 8) ^ 2 * (δ / 16) := by
        have hden_ne : (c_hi * C_d + c_hi ^ 2 * C_d + 1) ≠ 0 := by positivity
        rw [show (c_hi / 72) * (4 * (η₀ / 8) ^ 2 * (δ / 16) / (100 * (c_hi * C_d + c_hi ^ 2 * C_d + 1))) =
          (c_hi / (1800 * (c_hi * C_d + c_hi ^ 2 * C_d + 1))) * ((η₀ / 8) ^ 2 * (δ / 16)) by
            field_simp [hden_ne]; ring]
        exact (mul_lt_mul_of_pos_right (by rw [div_lt_one (by positivity)]; nlinarith) (by positivity)).trans_eq (one_mul _)
      exact h5.trans_lt h6
    have hε_v2 : 16 * c_hi * (1 / Real.log 2) * C_d * ε < (η₀ / 4) ^ 2 * (δ / 16) := by
      have hε_r := hε_le_r
      have hlog2_lb : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : 16 * c_hi * (1 / Real.log 2) * C_d ≤ 32 * c_hi * C_d := by
        have hinv2 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2]; linarith
        calc 16 * c_hi * (1 / Real.log 2) * C_d = (16 * c_hi * C_d) * (1 / Real.log 2) := by ring
          _ ≤ (16 * c_hi * C_d) * 2 := mul_le_mul_of_nonneg_left hinv2 (by positivity)
          _ = 32 * c_hi * C_d := by ring
      have h2 := mul_le_mul h1 hε_r hε_pos.le (by positivity)
      have h3 : 32 * c_hi * C_d * ((η₀ / 4) ^ 2 * (δ / 16) / (100 * (c_hi * C_d + c_hi ^ 2 * C_d + 1))) <
          (η₀ / 4) ^ 2 * (δ / 16) := by
        rw [show 32 * c_hi * C_d * ((η₀ / 4) ^ 2 * (δ / 16) / (100 * (c_hi * C_d + c_hi ^ 2 * C_d + 1))) =
          (32 * c_hi * C_d / (100 * (c_hi * C_d + c_hi ^ 2 * C_d + 1))) * ((η₀ / 4) ^ 2 * (δ / 16)) by ring]
        exact (mul_lt_mul_of_pos_right (by rw [div_lt_one (by positivity)]; nlinarith) (by positivity)).trans_eq (one_mul _)
      exact h2.trans_lt h3
    have ht_v1 : Tendsto (fun n : ℕ =>
        2 * Real.log 2 * c_hi * (1 / 144) * C_mix * (1 + Real.log (Real.log (n : ℝ))) ^ 2 /
          ((Real.log 2) ^ 2 * Real.log (n : ℝ))) atTop (𝓝 0) := by
      have hdom : Tendsto (fun n : ℕ =>
          (2 * Real.log 2 * c_hi * (1 / 144) * C_mix / (Real.log 2) ^ 2) *
            (4 * ((Real.log (Real.log (n : ℝ))) ^ 2 / Real.log (n : ℝ)))) atTop (𝓝 0) := by
        simpa using (hloglog2_x.const_mul 4).const_mul (2 * Real.log 2 * c_hi * (1 / 144) * C_mix / (Real.log 2) ^ 2)
      refine Tendsto.squeeze' tendsto_const_nhds hdom ?_ ?_
      · filter_upwards [hlog_inf.eventually_ge_atTop (Real.exp 1)] with n hn
        have hx : 1 ≤ Real.log (Real.log (n : ℝ)) := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).mpr hn
        have : 0 ≤ Real.log (n : ℝ) := by linarith [Real.exp_pos 1]
        positivity
      · filter_upwards [hlog_inf.eventually_ge_atTop (Real.exp 1)] with n hn
        set x := Real.log (n : ℝ)
        have hx : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).mpr hn
        have : (1 + Real.log x) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by nlinarith
        calc _ = (2 * Real.log 2 * c_hi * (1 / 144) * C_mix / (Real.log 2) ^ 2) * ((1 + Real.log x) ^ 2 / x) := by ring
          _ ≤ (2 * Real.log 2 * c_hi * (1 / 144) * C_mix / (Real.log 2) ^ 2) * (4 * ((Real.log x) ^ 2 / x)) := by
              rw [show 4 * ((Real.log x) ^ 2 / x) = 4 * (Real.log x) ^ 2 / x by ring]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by linarith [Real.exp_pos 1])) (by positivity)
    have ht_v2 : Tendsto (fun n : ℕ => 16 * c_hi ^ 2 * 128 * ε ^ 4 * (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hinv_x.const_mul (16 * c_hi ^ 2 * 128 * ε ^ 4)
    filter_upwards [hlog_inf.eventually_ge_atTop (max 2 ((M + 1 : ℝ) / ε)),
      hQ5_ev,
      hkl5.eventually (gt_mem_nhds (by positivity : 0 < δ / 8)),
      ht_err.eventually (gt_mem_nhds (by positivity : 0 < (η₀ / 4) * (δ / 8))),
      ht_m.eventually (gt_mem_nhds (by positivity : 0 < η₀ / 8)),
      ht_v1.eventually (gt_mem_nhds (sub_pos.mpr hε_v1 : 0 < (η₀ / 8) ^ 2 * (δ / 16) - (2 * Real.log 2 * c_hi / 144) * (1 / Real.log 2) * ε)),
      ht_v2.eventually (gt_mem_nhds (sub_pos.mpr hε_v2 : 0 < (η₀ / 4) ^ 2 * (δ / 16) - 16 * c_hi * (1 / Real.log 2) * C_d * ε))]
      with n hlo hq5 hkl he hm hv1 hv2
    refine ⟨(le_max_left _ _).trans hlo, ?_, hq5, hkl, he, hm, by linarith, by
      have : 16 * c_hi ^ 2 * 128 * ε ^ 4 / Real.log (n : ℝ) =
          16 * c_hi ^ 2 * 128 * ε ^ 4 * (Real.log (n : ℝ))⁻¹ := div_eq_mul_inv _ _
      linarith⟩
    have := (le_max_right _ _).trans hlo
    have := (div_le_iff₀ hε_pos).mp this
    linarith
  filter_upwards [hsmall_n] with n ⟨hx2, hMB, hq5, hkl, he_saw, hmean_bd, hv1_bd, hv2_bd⟩
  set x : ℝ := Real.log (n : ℝ)
  have hx_pos : 0 < x := by linarith
  have hrL_le : (rLow n : ℝ) ≤ c_hi * x := by
    have h34 : 0 ≤ x ^ (3 / 4 : ℝ) := Real.rpow_nonneg hx_pos.le _
    by_cases hnn : 0 ≤ c_hi * (x - x ^ (3 / 4 : ℝ))
    · exact (Nat.floor_le hnn).trans (mul_le_mul_of_nonneg_left (by linarith) hc_hi.le)
    · have h0 : rLow n = 0 := Nat.floor_eq_zero.mpr (by linarith [lt_of_not_ge hnn])
      rw [h0, Nat.cast_zero]; positivity
  set B : ℝ := ε * x
  set K : ℕ := Nat.ceil x
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
    have hle : x ≤ (K : ℝ) := Nat.le_ceil x; rw [h0, Nat.cast_zero] at hle; linarith)
  have hK_ge : x ≤ (K : ℝ) := Nat.le_ceil x
  have hK_le : (K : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
  set Q : ℝ := (n : ℝ) / x ^ 5
  let indM : ℕ → ℝ → ℝ := fun j α => if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B then 1 else 0
  have hm_indM : ∀ j : ℕ, Measurable (indM j) := fun j =>
    Measurable.ite
      ((measurableSet_lt measurable_const (measurable_cfDigit j)).inter
        (measurableSet_le ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j)) measurable_const))
      measurable_const measurable_const
  let T1 : ℝ → ℝ := fun α => (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * indM j α *
    (recTerm α n j - (1 / 2 : ℝ) * (cfDigit α j : ℝ) * Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j)))
  let T2 : ℝ → ℝ := fun α => (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * indM j α *
    ((1 / 2 : ℝ) * (cfDigit α j : ℝ) *
      ((Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j)) - 1 / 6) +
        (1 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 (K - 1),
          (1 - (m : ℝ) / (K : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j)) / (m : ℝ) ^ 2)))
  let T3 : ℝ → ℝ := fun α => (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * indM j α * ((1 / 12 : ℝ) * (cfDigit α j : ℝ))
  let T4 : ℝ → ℝ := fun α => -(1 / (2 * Real.pi ^ 2 * x)) *
    ∑ m ∈ Finset.Icc 1 (K - 1), ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ) ^ 2) *
      ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * indM j α * (cfDigit α j : ℝ) *
        Real.cos (2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j))
  have hT_eq : ∀ α : ℝ,
      (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j *
        (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B then recTerm α n j else 0) =
      T1 α + T2 α + T3 α + T4 α := fun α => by
    dsimp [T1, T2, T3, T4]
    have h4 : -(1 / (2 * Real.pi ^ 2 * x)) *
        ∑ m ∈ Finset.Icc 1 (K - 1), ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ) ^ 2) *
          ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * indM j α * (cfDigit α j : ℝ) *
            Real.cos (2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j)) =
      (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * indM j α *
        (-(1 / (2 * Real.pi ^ 2)) * (cfDigit α j : ℝ) *
          ∑ m ∈ Finset.Icc 1 (K - 1), (1 - (m : ℝ) / (K : ℝ)) *
            (Real.cos (2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j)) / (m : ℝ) ^ 2)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [h4, ← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [indM]
    by_cases hc : M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B
    · rw [if_pos hc, if_pos hc]; ring
    · rw [if_neg hc, if_neg hc]; ring
  have hm_T1 : Measurable T1 :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      ((measurable_const.mul (hm_indM j)).mul
        ((measurable_recTerm n j).sub
          (((measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j))).mul
            (measurable_fract.comp (measurable_const.mul (measurable_convTheta j)))).mul
            (measurable_const.sub (measurable_fract.comp (measurable_const.mul (measurable_convTheta j))))))))
  have hP1 : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |T1 α|} < δ / 4 := by
    have hL1 : ∫ α in Ioo (0 : ℝ) 1, |T1 α| ≤ 4 * c_hi * C_d / (M : ℝ) := by
      have hi_ind : ∀ j, IntegrableOn (fun α => indM j α) (Ioo (0 : ℝ) 1) volume := fun j =>
        Integrable.of_bound (hm_indM j).aestronglyMeasurable 1 (Eventually.of_forall fun α => by
          dsimp [indM]; split_ifs <;> norm_num)
      have hT1_le : ∀ α ∈ Ioo (0 : ℝ) 1, Irrational α →
          |T1 α| ≤ (4 / x) * ∑ j ∈ Finset.range (rLow n), indM j α := fun α hα hαi => by
        dsimp [T1]; rw [abs_mul, abs_of_pos (by positivity)]
        calc (1 / x) * |∑ j ∈ Finset.range (rLow n), _|
            ≤ (1 / x) * ∑ j ∈ Finset.range (rLow n), |(-1 : ℝ) ^ j * indM j α * _| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (1 / x) * ∑ j ∈ Finset.range (rLow n), indM j α * 4 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (by dsimp [indM]; split_ifs <;> norm_num)]
                exact mul_le_mul_of_nonneg_left (recTerm_sub_main_abs_le hα.1 hα.2 hαi n j)
                  (by dsimp [indM]; split_ifs <;> norm_num)) (by positivity)
          _ = (4 / x) * ∑ j ∈ Finset.range (rLow n), indM j α := by rw [← Finset.sum_mul]; ring
      have hi_T1 : IntegrableOn (fun α => |T1 α|) (Ioo (0 : ℝ) 1) volume :=
        ((integrable_finsetSum _ fun j _ => hi_ind j).const_mul (4 / x)).mono' hm_T1.abs.aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
          rw [Real.norm_eq_abs, abs_abs]; exact hT1_le α hα hαi)
      calc ∫ α in Ioo (0 : ℝ) 1, |T1 α|
          ≤ ∫ α in Ioo (0 : ℝ) 1, (4 / x) * ∑ j ∈ Finset.range (rLow n), indM j α :=
            integral_mono_ae hi_T1 ((integrable_finsetSum _ fun j _ => hi_ind j).const_mul (4 / x)) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
              exact hT1_le α hα hαi)
        _ = (4 / x) * ∑ j ∈ Finset.range (rLow n), ∫ α in Ioo (0 : ℝ) 1, indM j α := by
            rw [integral_const_mul, integral_finsetSum _ fun j _ => hi_ind j]
        _ ≤ (4 / x) * ∑ _ ∈ Finset.range (rLow n), C_d / (M : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
            have hm_gt : MeasurableSet {α : ℝ | (M : ℝ) < (cfDigit α j : ℝ)} :=
              measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j))
            calc ∫ α in Ioo (0 : ℝ) 1, indM j α
                ≤ ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | (M : ℝ) < (cfDigit α j : ℝ)}).indicator (fun _ => (1 : ℝ)) α :=
                  setIntegral_mono_on (hi_ind j) ((integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).indicator hm_gt) measurableSet_Ioo
                    fun α _ => by
                      dsimp [indM]; by_cases hc : M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B
                      · have : (M : ℝ) < (cfDigit α j : ℝ) := by exact_mod_cast hc.1
                        rw [if_pos hc, Set.indicator_of_mem (show α ∈ {a : ℝ | (M : ℝ) < (cfDigit a j : ℝ)} from this)]
                      · rw [if_neg hc]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
              _ = (volume.restrict (Ioo (0 : ℝ) 1)).real {α | (M : ℝ) < (cfDigit α j : ℝ)} := by
                  rw [integral_indicator hm_gt, setIntegral_const, smul_eq_mul, mul_one]
              _ ≤ C_d / (M : ℝ) := by
                  simpa [C_d, div_div] using volume_digit_gt j (L := (M : ℝ)) (by exact_mod_cast hM1)
        _ = (4 / x) * ((rLow n : ℝ) * (C_d / (M : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (4 / x) * ((c_hi * x) * (C_d / (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrL_le (by positivity)) (by positivity)
        _ = 4 * c_hi * C_d / (M : ℝ) := by field_simp [hx_pos.ne']
    have hmk : (η₀ / 4) * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |T1 α|} ≤ ∫ α in Ioo (0 : ℝ) 1, |T1 α| := by
      have hm_s : MeasurableSet {α : ℝ | η₀ / 4 < |T1 α|} := measurableSet_lt measurable_const hm_T1.abs
      have hi_T1 : IntegrableOn (fun α => |T1 α|) (Ioo (0 : ℝ) 1) volume := by
        have hi_ind : ∀ j, IntegrableOn (fun α => indM j α) (Ioo (0 : ℝ) 1) volume := fun j =>
          Integrable.of_bound (hm_indM j).aestronglyMeasurable 1 (Eventually.of_forall fun α => by
            dsimp [indM]; split_ifs <;> norm_num)
        exact ((integrable_finsetSum _ fun j _ => hi_ind j).const_mul (4 / x)).mono' hm_T1.abs.aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
          rw [Real.norm_eq_abs, abs_abs]
          dsimp [T1]; rw [abs_mul, abs_of_pos (by positivity)]
          calc (1 / x) * |∑ j ∈ Finset.range (rLow n), _|
              ≤ (1 / x) * ∑ j ∈ Finset.range (rLow n), |(-1 : ℝ) ^ j * indM j α * _| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (1 / x) * ∑ j ∈ Finset.range (rLow n), indM j α * 4 :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
                  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                    abs_of_nonneg (by dsimp [indM]; split_ifs <;> norm_num)]
                  exact mul_le_mul_of_nonneg_left (recTerm_sub_main_abs_le hα.1 hα.2 hαi n j)
                    (by dsimp [indM]; split_ifs <;> norm_num)) (by positivity)
            _ = (4 / x) * ∑ j ∈ Finset.range (rLow n), indM j α := by rw [← Finset.sum_mul]; ring)
      calc (η₀ / 4) * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |T1 α|}
          = ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | η₀ / 4 < |T1 α|}).indicator (fun _ => η₀ / 4) α := by
            rw [integral_indicator hm_s, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ α in Ioo (0 : ℝ) 1, |T1 α| :=
            setIntegral_mono_on ((integrableOn_const (C := η₀ / 4) (hs := by simp [Real.volume_Ioo])).indicator hm_s) hi_T1 measurableSet_Ioo
              fun α _ => by
                by_cases hs : η₀ / 4 < |T1 α|
                · rw [Set.indicator_of_mem (show α ∈ {a : ℝ | η₀ / 4 < |T1 a|} from hs)]; exact hs.le
                · rw [Set.indicator_of_notMem (show α ∉ {a : ℝ | η₀ / 4 < |T1 a|} from hs)]; exact abs_nonneg _
    have hfin := hmk.trans_lt (hL1.trans_lt hM_err)
    exact lt_of_mul_lt_mul_left hfin (by positivity)
  have hsum_inv : ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (1 : ℝ) / (d : ℝ) ≤ 1 + Real.log x := by
    have hsub : ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (1 : ℝ) / (d : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 (Nat.floor x), (1 : ℝ) / (d : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
      simp only [Finset.mem_Icc] at hd ⊢
      exact ⟨by omega, hd.2.trans (Nat.floor_mono (by nlinarith [hε_le_q]))⟩
    calc _ ≤ ∑ d ∈ Finset.Icc 1 (Nat.floor x), (1 : ℝ) / (d : ℝ) := hsub
      _ ≤ 1 + Real.log (Nat.floor x : ℝ) := by
          have hfx1 : 1 ≤ Nat.floor x := Nat.one_le_iff_ne_zero.mpr (by
            intro h0; have := Nat.lt_floor_add_one x; rw [h0, Nat.cast_zero] at this; linarith)
          generalize hfx : Nat.floor x = N at hfx1 ⊢
          clear hfx
          induction N with
          | zero => omega
          | succ k ih =>
              cases k with
              | zero => simp
              | succ m =>
                  have ih' := ih (by omega)
                  have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
                    ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [show m + 1 + 1 = m + 2 by omega, hsplit, Finset.sum_insert (by simp)]
                  have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
                    have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
                    have hpos2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
                    have hlog_ge := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
                    rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog_ge
                    have hinv : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
                      field_simp [hpos2.ne']; push_cast; ring
                    linarith
                  linarith
      _ ≤ 1 + Real.log x := by
          have hfx_pos : (0 : ℝ) < (Nat.floor x : ℝ) := by
            exact_mod_cast (Nat.one_le_iff_ne_zero.mpr fun h0 => by
              have := Nat.lt_floor_add_one x; rw [h0, Nat.cast_zero] at this; linarith)
          linarith [Real.log_le_log hfx_pos (Nat.floor_le hx_pos.le)]
  have hind_a : ∀ j : ℕ, ∫ α in Ioo (0 : ℝ) 1, indM j α * (cfDigit α j : ℝ) ≤ C_d * (1 + Real.log x) := fun j => by
    have hrew : ∫ α in Ioo (0 : ℝ) 1, indM j α * (cfDigit α j : ℝ) =
        ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (d : ℝ) * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | cfDigit α j = d} := by
      have hf : ∀ α : ℝ, indM j α * (cfDigit α j : ℝ) =
          ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), ({α : ℝ | cfDigit α j = d}).indicator (fun _ => (d : ℝ)) α := fun α => by
        dsimp [indM]
        by_cases hc : M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B
        · have hmem : cfDigit α j ∈ Finset.Icc (M + 1) (Nat.floor B) :=
            Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hc.2⟩
          rw [if_pos hc, one_mul, Finset.sum_eq_single (cfDigit α j)
            (fun d _ hne => Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
            (fun h => absurd hmem h), Set.indicator_of_mem (by simp)]
        · rw [if_neg hc, zero_mul]
          refine (Finset.sum_eq_zero fun d hd => Set.indicator_of_notMem (fun he => hc ?_) _).symm
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
          rw [show cfDigit α j = d from he]
          exact ⟨by omega, (by exact_mod_cast h2 : (d : ℝ) ≤ Nat.floor B).trans (Nat.floor_le (by positivity))⟩
      simp_rw [hf]
      have hm_d : ∀ d : ℕ, MeasurableSet {α : ℝ | cfDigit α j = d} := fun d =>
        (measurable_cfDigit j) (measurableSet_singleton d)
      rw [integral_finsetSum (Finset.Icc (M + 1) (Nat.floor B)) fun d _ =>
        (integrableOn_const (C := (d : ℝ)) (hs := by simp [Real.volume_Ioo])).indicator (hm_d d)]
      refine Finset.sum_congr rfl fun d _ => by
        rw [integral_indicator (hm_d d), setIntegral_const, smul_eq_mul, mul_comm]
    rw [hrew]
    calc _ ≤ ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (d : ℝ) * (C_d / (d : ℝ) ^ 2) :=
          Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
            (by simpa [C_d, div_div] using volume_digit_eq_le j d (by have := (Finset.mem_Icc.mp hd).1; omega))
            (Nat.cast_nonneg d)
      _ = C_d * ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => by
            have hd_p : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hd).1; omega : 0 < d)
            field_simp [hd_p.ne']
      _ ≤ C_d * (1 + Real.log x) := mul_le_mul_of_nonneg_left hsum_inv hCd.le
  have hm_T2 : Measurable T2 := by
    have hm_d : ∀ j : ℕ, Measurable (fun α : ℝ => (cfDigit α j : ℝ)) := fun j =>
      (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j)
    have hm_v : ∀ j : ℕ, Measurable (fun α : ℝ => Int.fract ((n : ℝ) * convTheta α j)) := fun j =>
      measurable_fract.comp (measurable_const.mul (measurable_convTheta j))
    have hm_cos : ∀ j m : ℕ, Measurable (fun α : ℝ =>
        (1 - (m : ℝ) / (K : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j)) / (m : ℝ) ^ 2)) :=
      fun j m => ((Real.continuous_cos.measurable.comp
        (((measurable_convTheta j).const_mul (n : ℝ)).const_mul (2 * Real.pi * (m : ℝ)))).div_const ((m : ℝ) ^ 2)).const_mul
        (1 - (m : ℝ) / (K : ℝ))
    have hm_j : ∀ j : ℕ, Measurable (fun α : ℝ =>
        (-1 : ℝ) ^ j * indM j α *
          ((1 / 2 : ℝ) * (cfDigit α j : ℝ) *
            ((Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j)) - 1 / 6) +
              (1 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 (K - 1),
                (1 - (m : ℝ) / (K : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j)) / (m : ℝ) ^ 2)))) :=
      fun j => (measurable_const.mul (hm_indM j)).mul
        ((measurable_const.mul (hm_d j)).mul
          ((((hm_v j).mul (measurable_const.sub (hm_v j))).sub measurable_const).add
            (measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 (K - 1)) fun m _ => hm_cos j m))))
    exact measurable_const.mul (Finset.measurable_sum (Finset.range (rLow n)) fun j _ => hm_j j)
  have hP2 : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |T2 α|} < δ / 8 := by
    have hpt : ∀ α : ℝ, |T2 α| ≤
        ((3 + Real.log (K : ℝ)) / (2 * Real.pi ^ 2 * (K : ℝ) * x)) *
          ∑ j ∈ Finset.range (rLow n), indM j α * (cfDigit α j : ℝ) := fun α => by
      let rem : ℕ → ℝ := fun j =>
        (Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j)) - 1 / 6) +
          (1 / Real.pi ^ 2) * ∑ m ∈ Finset.Icc 1 (K - 1),
            (1 - (m : ℝ) / (K : ℝ)) * (Real.cos (2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j)) / (m : ℝ) ^ 2)
      have hT2_rew : T2 α = (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * indM j α * ((1 / 2 : ℝ) * (cfDigit α j : ℝ) * rem j) := rfl
      have hterm : ∀ j : ℕ, |(-1 : ℝ) ^ j * indM j α * ((1 / 2 : ℝ) * (cfDigit α j : ℝ) * rem j)| ≤
          indM j α * (cfDigit α j : ℝ) * ((3 + Real.log (K : ℝ)) / (2 * Real.pi ^ 2 * (K : ℝ))) := fun j => by
        have hind0 : 0 ≤ indM j α := by dsimp [indM]; split_ifs <;> norm_num
        have hdj0 : (0 : ℝ) ≤ (cfDigit α j : ℝ) := Nat.cast_nonneg _
        have hcoef0 : 0 ≤ indM j α * ((1 / 2 : ℝ) * (cfDigit α j : ℝ)) := by positivity
        have hsaw : |rem j| ≤ (3 + Real.log (K : ℝ)) / (Real.pi ^ 2 * (K : ℝ)) :=
          saw_cos_approx hK1 ((n : ℝ) * convTheta α j)
        have hmul := mul_le_mul_of_nonneg_left hsaw hcoef0
        have habs_eq : |(-1 : ℝ) ^ j * indM j α * ((1 / 2 : ℝ) * (cfDigit α j : ℝ) * rem j)| =
            indM j α * ((1 / 2 : ℝ) * (cfDigit α j : ℝ)) * |rem j| := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg hind0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (cfDigit α j : ℝ))]
          ring
        have hrhs : indM j α * ((1 / 2 : ℝ) * (cfDigit α j : ℝ)) * ((3 + Real.log (K : ℝ)) / (Real.pi ^ 2 * (K : ℝ))) =
            indM j α * (cfDigit α j : ℝ) * ((3 + Real.log (K : ℝ)) / (2 * Real.pi ^ 2 * (K : ℝ))) := by ring
        rw [habs_eq]; exact hmul.trans_eq hrhs
      rw [hT2_rew, abs_mul, abs_of_pos (one_div_pos.mpr hx_pos)]
      have hsum_le : |∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * indM j α * ((1 / 2 : ℝ) * (cfDigit α j : ℝ) * rem j)| ≤
          ∑ j ∈ Finset.range (rLow n), indM j α * (cfDigit α j : ℝ) * ((3 + Real.log (K : ℝ)) / (2 * Real.pi ^ 2 * (K : ℝ))) :=
        (Finset.abs_sum_le_sum_abs _ (Finset.range (rLow n))).trans (Finset.sum_le_sum fun j _ => hterm j)
      have h1 := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hx_pos.le)
      rw [← Finset.sum_mul] at h1
      exact h1.trans_eq (by ring)
    have hi_a : ∀ j, IntegrableOn (fun α => indM j α * (cfDigit α j : ℝ)) (Ioo (0 : ℝ) 1) volume := fun j =>
      Integrable.of_bound ((hm_indM j).mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j))).aestronglyMeasurable B
        (Eventually.of_forall fun α => by
          dsimp [indM]; by_cases hc : M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B
          · rw [if_pos hc, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact hc.2
          · rw [if_neg hc, zero_mul, abs_zero]; positivity)
    have hi_T2 : IntegrableOn (fun α => |T2 α|) (Ioo (0 : ℝ) 1) volume :=
      ((integrable_finsetSum _ fun j _ => hi_a j).const_mul _).mono' hm_T2.abs.aestronglyMeasurable
        (Eventually.of_forall fun α => by rw [Real.norm_eq_abs, abs_abs]; exact hpt α)
    have hL1 : ∫ α in Ioo (0 : ℝ) 1, |T2 α| ≤
        c_hi * (1 + Real.log x) * (3 + Real.log (x + 1)) / (Real.pi ^ 2 * x) * C_d := by
      have hlogK_le : Real.log (K : ℝ) ≤ Real.log (x + 1) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) hK_le
      have hc_le : (3 + Real.log (K : ℝ)) / (2 * Real.pi ^ 2 * (K : ℝ) * x) ≤
          (3 + Real.log (x + 1)) / (Real.pi ^ 2 * x ^ 2) := by
        calc _ ≤ (3 + Real.log (x + 1)) / (2 * Real.pi ^ 2 * (K : ℝ) * x) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (3 + Real.log (x + 1)) / (Real.pi ^ 2 * x ^ 2) :=
              div_le_div_of_nonneg_left (by linarith [Real.log_nonneg (by linarith : 1 ≤ x + 1)])
                (by positivity) (by
                  have h1 : x ^ 2 ≤ 2 * (K : ℝ) * x := by nlinarith [hK_ge, hx_pos]
                  calc Real.pi ^ 2 * x ^ 2 ≤ Real.pi ^ 2 * (2 * (K : ℝ) * x) :=
                        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
                    _ = 2 * Real.pi ^ 2 * (K : ℝ) * x := by ring)
      calc ∫ α in Ioo (0 : ℝ) 1, |T2 α|
          ≤ ((3 + Real.log (K : ℝ)) / (2 * Real.pi ^ 2 * (K : ℝ) * x)) *
              ∑ j ∈ Finset.range (rLow n), ∫ α in Ioo (0 : ℝ) 1, indM j α * (cfDigit α j : ℝ) := by
            rw [← integral_finsetSum _ fun j _ => hi_a j, ← integral_const_mul]
            exact setIntegral_mono_on hi_T2 ((integrable_finsetSum _ fun j _ => hi_a j).const_mul _)
              measurableSet_Ioo fun α _ => hpt α
        _ ≤ ((3 + Real.log (x + 1)) / (Real.pi ^ 2 * x ^ 2)) *
              ((c_hi * x) * (C_d * (1 + Real.log x))) := by
            refine mul_le_mul hc_le ?_ (Finset.sum_nonneg fun j _ => setIntegral_nonneg measurableSet_Ioo fun α _ =>
              mul_nonneg (by dsimp [indM]; split_ifs <;> norm_num) (Nat.cast_nonneg _))
              (by have := Real.log_nonneg (by linarith : 1 ≤ x + 1); positivity)
            calc _ ≤ ∑ _ ∈ Finset.range (rLow n), C_d * (1 + Real.log x) := Finset.sum_le_sum fun j _ => hind_a j
              _ = (rLow n : ℝ) * (C_d * (1 + Real.log x)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ (c_hi * x) * (C_d * (1 + Real.log x)) := mul_le_mul_of_nonneg_right hrL_le (by
                  have := Real.log_nonneg (by linarith : 1 ≤ x); positivity)
        _ = c_hi * (1 + Real.log x) * (3 + Real.log (x + 1)) / (Real.pi ^ 2 * x) * C_d := by
            field_simp [hx_pos.ne']
    have hmk : (η₀ / 4) * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |T2 α|} ≤ ∫ α in Ioo (0 : ℝ) 1, |T2 α| := by
      have hm_s : MeasurableSet {α : ℝ | η₀ / 4 < |T2 α|} := measurableSet_lt measurable_const hm_T2.abs
      calc _ = ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | η₀ / 4 < |T2 α|}).indicator (fun _ => η₀ / 4) α := by
            rw [integral_indicator hm_s, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ α in Ioo (0 : ℝ) 1, |T2 α| :=
            setIntegral_mono_on ((integrableOn_const (C := η₀ / 4) (hs := by simp [Real.volume_Ioo])).indicator hm_s) hi_T2 measurableSet_Ioo
              fun α _ => by by_cases hs : η₀ / 4 < |T2 α|
                            · rw [Set.indicator_of_mem (show α ∈ {a : ℝ | η₀ / 4 < |T2 a|} from hs)]; exact hs.le
                            · rw [Set.indicator_of_notMem (show α ∉ {a : ℝ | η₀ / 4 < |T2 a|} from hs)]; exact abs_nonneg _
    exact lt_of_mul_lt_mul_left (hmk.trans_lt (hL1.trans_lt he_saw)) (by positivity)
  let g3 : ℝ → ℝ := fun α => (1 / 12 : ℝ) * indM 0 α * (cfDigit α 0 : ℝ)
  have hg3_iter : ∀ j α, (1 / 12 : ℝ) * indM j α * (cfDigit α j : ℝ) = g3 (gaussMap^[j] α) := fun j α => by
    have hd : cfDigit (gaussMap^[j] α) 0 = cfDigit α j := by
      simp [cfDigit, cfAlpha, gaussMap_iter_eq_cfAlpha]
    dsimp [g3, indM]; rw [hd]
  have hm_g3 : Measurable g3 :=
    (measurable_const.mul (hm_indM 0)).mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit 0))
  have hg3_bd : ∀ α, 0 ≤ g3 α ∧ g3 α ≤ B / 12 := fun α => by
    dsimp [g3, indM]; by_cases hc : M < cfDigit α 0 ∧ (cfDigit α 0 : ℝ) ≤ B
    · rw [if_pos hc, mul_one]; exact ⟨by positivity, by linarith [hc.2]⟩
    · rw [if_neg hc, mul_zero, zero_mul]; exact ⟨le_rfl, by positivity⟩
  set μ3 : ℝ := ∫ x, g3 x ∂gaussMeasure
  have hμ3_nn : 0 ≤ μ3 := integral_nonneg fun x => (hg3_bd x).1
  have hμ3_le : μ3 ≤ (1 / (12 * Real.log 2)) * (1 + Real.log x) := by
    have hrew : μ3 = (1 / 12 : ℝ) * ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B),
        (d : ℝ) * gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} := by
      dsimp [μ3]
      have hm_d : ∀ d : ℕ, MeasurableSet {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} := fun d =>
        measurableSet_Ioo.inter ((measurable_cfDigit 0) (measurableSet_singleton d))
      have hi_g3 : Integrable g3 gaussMeasure :=
        Integrable.of_bound hm_g3.aestronglyMeasurable (B / 12) (Eventually.of_forall fun α => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg3_bd α).1]; exact (hg3_bd α).2)
      have hae_eq : ∀ᵐ α ∂gaussMeasure, g3 α = (1 / 12 : ℝ) *
          ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B),
            ({α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d}).indicator (fun _ => (d : ℝ)) α := by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with α hα
        dsimp [g3, indM]
        by_cases hc : M < cfDigit α 0 ∧ (cfDigit α 0 : ℝ) ≤ B
        · have hmem : cfDigit α 0 ∈ Finset.Icc (M + 1) (Nat.floor B) :=
            Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hc.2⟩
          rw [if_pos hc, mul_one, Finset.sum_eq_single (cfDigit α 0)
            (fun d _ hne => Set.indicator_of_notMem (fun h => hne h.2.symm) _)
            (fun h => absurd hmem h), Set.indicator_of_mem (show α ∈ {β ∈ Ioo (0 : ℝ) 1 | cfDigit β 0 = cfDigit α 0} from ⟨hα, rfl⟩)]
        · rw [if_neg hc, mul_zero, zero_mul]
          symm; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d hd =>
            Set.indicator_of_notMem (fun h => hc ?_) _)
          have ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
          rw [show cfDigit α 0 = d from h.2]
          exact ⟨by omega, (by exact_mod_cast h2 : (d : ℝ) ≤ Nat.floor B).trans (Nat.floor_le (by positivity))⟩
      rw [integral_congr_ae hae_eq, integral_const_mul,
        integral_finsetSum (Finset.Icc (M + 1) (Nat.floor B)) fun d _ => (integrable_const (d : ℝ)).indicator (hm_d d)]
      congr 1; refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_indicator (hm_d d), setIntegral_const, smul_eq_mul, mul_comm]
    rw [hrew]
    calc (1 / 12 : ℝ) * ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B),
            (d : ℝ) * gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d}
        ≤ (1 / 12 : ℝ) * ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (d : ℝ) * (1 / (Real.log 2 * (d : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
            (gaussMeasure_digit_eq_bounds d (by have := (Finset.mem_Icc.mp hd).1; omega)).2 (Nat.cast_nonneg d)) (by norm_num)
      _ = (1 / (12 * Real.log 2)) * ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => by
            have hd_p : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hd).1; omega : 0 < d)
            field_simp [hd_p.ne', hlog2.ne']
      _ ≤ (1 / (12 * Real.log 2)) * (1 + Real.log x) := mul_le_mul_of_nonneg_left hsum_inv (by positivity)
  have hg3_sq : ∫ α, (g3 α) ^ 2 ∂gaussMeasure ≤ B / (144 * Real.log 2) := by
    have hm_d : ∀ d : ℕ, MeasurableSet {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} := fun d =>
      measurableSet_Ioo.inter ((measurable_cfDigit 0) (measurableSet_singleton d))
    have hae_eq : ∀ᵐ α ∂gaussMeasure, (g3 α) ^ 2 = (1 / 144 : ℝ) *
        ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B),
          ({α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d}).indicator (fun _ => (d : ℝ) ^ 2) α := by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with α hα
      dsimp [g3, indM]
      by_cases hc : M < cfDigit α 0 ∧ (cfDigit α 0 : ℝ) ≤ B
      · have hmem : cfDigit α 0 ∈ Finset.Icc (M + 1) (Nat.floor B) :=
          Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hc.2⟩
        rw [if_pos hc, mul_one, Finset.sum_eq_single (cfDigit α 0)
          (fun d _ hne => Set.indicator_of_notMem (fun h => hne h.2.symm) _)
          (fun h => absurd hmem h), Set.indicator_of_mem (show α ∈ {β ∈ Ioo (0 : ℝ) 1 | cfDigit β 0 = cfDigit α 0} from ⟨hα, rfl⟩)]; ring
      · rw [if_neg hc, mul_zero, zero_mul, zero_pow (by norm_num)]
        symm; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d hd =>
          Set.indicator_of_notMem (fun h => hc ?_) _)
        have ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
        rw [show cfDigit α 0 = d from h.2]
        exact ⟨by omega, (by exact_mod_cast h2 : (d : ℝ) ≤ Nat.floor B).trans (Nat.floor_le (by positivity))⟩
    rw [integral_congr_ae hae_eq, integral_const_mul,
      integral_finsetSum (Finset.Icc (M + 1) (Nat.floor B)) fun d _ => (integrable_const ((d : ℝ) ^ 2)).indicator (hm_d d)]
    have hsum_eq : ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B),
        ∫ α, ({α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d}).indicator (fun _ => (d : ℝ) ^ 2) α ∂gaussMeasure =
        ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B),
          (d : ℝ) ^ 2 * gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} :=
      Finset.sum_congr rfl fun d _ => by
        rw [integral_indicator (hm_d d), setIntegral_const, smul_eq_mul, mul_comm]
    rw [hsum_eq]
    calc (1 / 144 : ℝ) * ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B),
            (d : ℝ) ^ 2 * gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d}
        ≤ (1 / 144 : ℝ) * ∑ d ∈ Finset.Icc (M + 1) (Nat.floor B), (d : ℝ) ^ 2 * (1 / (Real.log 2 * (d : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
            (gaussMeasure_digit_eq_bounds d (by have := (Finset.mem_Icc.mp hd).1; omega)).2 (sq_nonneg _)) (by norm_num)
      _ = (1 / 144 : ℝ) * ∑ _ ∈ Finset.Icc (M + 1) (Nat.floor B), (1 / Real.log 2) := by
          congr 1; refine Finset.sum_congr rfl fun d hd => by
            have hd_p : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hd).1; omega : 0 < d)
            field_simp [hd_p.ne', hlog2.ne']
      _ = ((Finset.Icc (M + 1) (Nat.floor B)).card : ℝ) / (144 * Real.log 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ B / (144 * Real.log 2) := div_le_div_of_nonneg_right
          ((by exact_mod_cast (show (Finset.Icc (M + 1) (Nat.floor B)).card ≤ Nat.floor B by simp [Nat.card_Icc]) :
            ((Finset.Icc (M + 1) (Nat.floor B)).card : ℝ) ≤ (Nat.floor B : ℝ)).trans (Nat.floor_le (by positivity))) (by positivity)
  have hm_T3 : Measurable T3 :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      (measurable_const.mul (hm_indM j)).mul (measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j))))
  have hP3 : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |T3 α|} < δ / 8 := by
    let Z3 : ℝ → ℝ := fun α => (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * (g3 (gaussMap^[j] α) - μ3)
    have hmean_alt : |(1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * μ3| < η₀ / 8 := by
      have halt : |∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j| ≤ 1 := by
        have heq : ∀ m : ℕ, ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j = if Even m then 0 else 1 := fun m => by
          induction m with
          | zero => simp
          | succ m ihm =>
              rw [Finset.sum_range_succ, ihm]
              rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
              · rw [if_pos ⟨r, hr⟩, if_neg (by rintro ⟨q, hq⟩; omega), hr, show r + r = 2 * r by omega, pow_mul]; norm_num
              · rw [if_neg (by rintro ⟨q, hq⟩; omega), if_pos ⟨r + 1, by omega⟩, hr, pow_succ, pow_mul]; norm_num
        rw [heq]; split_ifs <;> norm_num
      rw [← Finset.sum_mul, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_nonneg hμ3_nn]
      have hCd_ge : 1 / Real.log 2 ≤ C_d :=
        div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) hlog2.le
      calc (1 / x) * (|∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j| * μ3)
          ≤ (1 / x) * (1 * ((1 / (12 * Real.log 2)) * (1 + Real.log x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul halt hμ3_le hμ3_nn zero_le_one) (by positivity)
        _ ≤ C_d * (1 + Real.log x) / (12 * x) := by
            have heq : (1 / x) * (1 * ((1 / (12 * Real.log 2)) * (1 + Real.log x))) =
                (1 / Real.log 2) * (1 + Real.log x) / (12 * x) := by ring
            rw [heq]; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCd_ge (by linarith [Real.log_nonneg (by linarith : 1 ≤ x)])) (by positivity)
        _ < η₀ / 8 := hmean_bd
    have hT3_eq : ∀ α : ℝ, T3 α = Z3 α + (1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * μ3 := fun α => by
      dsimp [T3, Z3]; rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hg3_iter j α]; ring
    have hcov : ∀ d : ℕ, 1 ≤ d →
        |∫ α, (g3 α - μ3) * (g3 (gaussMap^[d] α) - μ3) ∂gaussMeasure| ≤
          2 * gaussMixC * gaussMixRho ^ (d - 1) * μ3 ^ 2 := fun d hd =>
      cov_digit_fn M B (by positivity) g3 (fun _ => rfl) hm_g3 hg3_bd μ3 rfl hμ3_nn d hd
    have hL2 : ∫ α in Ioo (0 : ℝ) 1, (Z3 α) ^ 2 ≤
        2 * Real.log 2 * c_hi * (1 / 144) * C_mix * (1 + Real.log x) ^ 2 / ((Real.log 2) ^ 2 * x) +
          (2 * Real.log 2 * c_hi / 144) * (1 / Real.log 2) * ε := by
      have hm_Z3 : Measurable Z3 :=
        measurable_const.mul (Finset.measurable_sum _ fun j _ =>
          measurable_const.mul ((hm_g3.comp (measurable_gaussMap.iterate j)).sub measurable_const))
      have hi_Z3_g : Integrable (fun α => (Z3 α) ^ 2) gaussMeasure :=
        Integrable.of_bound (hm_Z3.pow_const 2).aestronglyMeasurable (((rLow n : ℝ) * (B / 12 + μ3) / x) ^ 2)
          (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h1 : |Z3 α| ≤ (rLow n : ℝ) * (B / 12 + μ3) / x := by
              dsimp [Z3]; rw [abs_mul, abs_of_pos (by positivity)]
              calc (1 / x) * |∑ j ∈ Finset.range (rLow n), _|
                  ≤ (1 / x) * ∑ j ∈ Finset.range (rLow n), |(-1 : ℝ) ^ j * (g3 (gaussMap^[j] α) - μ3)| :=
                    mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
                _ ≤ (1 / x) * ∑ _ ∈ Finset.range (rLow n), (B / 12 + μ3) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
                      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                      have hb := hg3_bd (gaussMap^[j] α)
                      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hb.1, abs_of_nonneg hμ3_nn]; linarith [hb.2])) (by positivity)
                _ = (rLow n : ℝ) * (B / 12 + μ3) / x := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            rw [← sq_abs (Z3 α)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
      have hvol_g := integral_vol_le_gauss (hm_Z3.pow_const 2) (fun _ _ => sq_nonneg _) hi_Z3_g
      have hexp : ∫ α, (Z3 α) ^ 2 ∂gaussMeasure =
          (1 / x ^ 2) * ∑ j₁ ∈ Finset.range (rLow n), ∑ j₂ ∈ Finset.range (rLow n),
            (-1 : ℝ) ^ (j₁ + j₂) * ∫ α, (g3 (gaussMap^[j₁] α) - μ3) * (g3 (gaussMap^[j₂] α) - μ3) ∂gaussMeasure := by
        have hp : ∀ j₁ j₂ : ℕ, Integrable (fun α => (g3 (gaussMap^[j₁] α) - μ3) * (g3 (gaussMap^[j₂] α) - μ3)) gaussMeasure :=
          fun j₁ j₂ => Integrable.of_bound
            (((hm_g3.comp (measurable_gaussMap.iterate j₁)).sub measurable_const).mul
              ((hm_g3.comp (measurable_gaussMap.iterate j₂)).sub measurable_const)).aestronglyMeasurable
            ((B / 12 + μ3) ^ 2) (Eventually.of_forall fun α => by
              have h1' := hg3_bd (gaussMap^[j₁] α)
              have h2' := hg3_bd (gaussMap^[j₂] α)
              have hb1 : |g3 (gaussMap^[j₁] α) - μ3| ≤ B / 12 + μ3 :=
                (abs_sub _ _).trans (by rw [abs_of_nonneg h1'.1, abs_of_nonneg hμ3_nn]; linarith [h1'.2])
              have hb2 : |g3 (gaussMap^[j₂] α) - μ3| ≤ B / 12 + μ3 :=
                (abs_sub _ _).trans (by rw [abs_of_nonneg h2'.1, abs_of_nonneg hμ3_nn]; linarith [h2'.2])
              rw [Real.norm_eq_abs, abs_mul, sq]
              exact mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity))
        have heq : (fun α => (Z3 α) ^ 2) = fun α => (1 / x ^ 2) *
            ∑ j₁ ∈ Finset.range (rLow n), ∑ j₂ ∈ Finset.range (rLow n),
              (-1 : ℝ) ^ (j₁ + j₂) * ((g3 (gaussMap^[j₁] α) - μ3) * (g3 (gaussMap^[j₂] α) - μ3)) :=
          funext fun α => by
            dsimp [Z3]; rw [mul_pow, one_div_pow, sq (∑ j ∈ Finset.range (rLow n), _), Finset.sum_mul_sum]
            congr 1; refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by
              rw [pow_add]; ring
        rw [heq, integral_const_mul, integral_finsetSum _ fun j₁ _ => integrable_finsetSum _ fun j₂ _ => (hp j₁ j₂).const_mul _]
        congr 1; refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [integral_finsetSum _ fun j₂ _ => (hp j₁ j₂).const_mul _]
        exact Finset.sum_congr rfl fun j₂ _ => integral_const_mul _ _
      have hdiag : ∀ j : ℕ, ∫ α, (g3 (gaussMap^[j] α) - μ3) * (g3 (gaussMap^[j] α) - μ3) ∂gaussMeasure ≤
          B / (144 * Real.log 2) := fun j => by
        have hcomp : ∫ α, (g3 (gaussMap^[j] α) - μ3) ^ 2 ∂gaussMeasure = ∫ α, (g3 α - μ3) ^ 2 ∂gaussMeasure := by
          have hmap := integral_map (μ := gaussMeasure) (φ := gaussMap^[j]) (f := fun α => (g3 α - μ3) ^ 2)
            (measurable_gaussMap.iterate j).aemeasurable ((hm_g3.sub measurable_const).pow_const 2).aestronglyMeasurable
          rw [(gaussMap_measurePreserving.iterate j).map_eq] at hmap
          exact hmap.symm
        have hi_g3 : Integrable g3 gaussMeasure :=
          Integrable.of_bound hm_g3.aestronglyMeasurable (B / 12) (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg3_bd α).1]; exact (hg3_bd α).2)
        have hi_sq : Integrable (fun α => (g3 α) ^ 2) gaussMeasure :=
          Integrable.of_bound (hm_g3.pow_const 2).aestronglyMeasurable ((B / 12) ^ 2) (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (hg3_bd α).1 (hg3_bd α).2 2)
        have hexp1 : ∫ α, (g3 α - μ3) ^ 2 ∂gaussMeasure = (∫ α, (g3 α) ^ 2 ∂gaussMeasure) - μ3 ^ 2 := by
          have hsub_i : Integrable (fun α => (g3 α) ^ 2 - 2 * μ3 * g3 α) gaussMeasure :=
            hi_sq.sub (hi_g3.const_mul (2 * μ3))
          have hrew : (fun α => (g3 α - μ3) ^ 2) = fun α => ((g3 α) ^ 2 - 2 * μ3 * g3 α) + μ3 ^ 2 :=
            funext fun _ => by ring
          rw [hrew, integral_add hsub_i (integrable_const (μ3 ^ 2)),
            integral_sub hi_sq (hi_g3.const_mul (2 * μ3)), integral_const_mul, integral_const]
          simp [μ3]; ring
        have : (fun α => (g3 (gaussMap^[j] α) - μ3) * (g3 (gaussMap^[j] α) - μ3)) =
            fun α => (g3 (gaussMap^[j] α) - μ3) ^ 2 := funext fun _ => (sq _).symm
        rw [this, hcomp, hexp1]; linarith [sq_nonneg μ3, hg3_sq]
      have hoff : ∀ j₁ j₂ : ℕ, j₁ < j₂ →
          |∫ α, (g3 (gaussMap^[j₁] α) - μ3) * (g3 (gaussMap^[j₂] α) - μ3) ∂gaussMeasure| ≤
            2 * gaussMixC * gaussMixRho ^ (j₂ - j₁ - 1) * μ3 ^ 2 := fun j₁ j₂ hlt => by
        have hcomp : ∫ α, (g3 (gaussMap^[j₁] α) - μ3) * (g3 (gaussMap^[j₂] α) - μ3) ∂gaussMeasure =
            ∫ α, (g3 α - μ3) * (g3 (gaussMap^[j₂ - j₁] α) - μ3) ∂gaussMeasure := by
          have hmap := integral_map (μ := gaussMeasure) (φ := gaussMap^[j₁])
            (f := fun α => (g3 α - μ3) * (g3 (gaussMap^[j₂ - j₁] α) - μ3))
            (measurable_gaussMap.iterate j₁).aemeasurable
            (((hm_g3.sub measurable_const).mul ((hm_g3.comp (measurable_gaussMap.iterate (j₂ - j₁))).sub measurable_const)).aestronglyMeasurable)
          rw [(gaussMap_measurePreserving.iterate j₁).map_eq] at hmap
          refine (integral_congr_ae (Eventually.of_forall fun α => ?_)).trans hmap.symm
          rw [← Function.iterate_add_apply, show (j₂ - j₁) + j₁ = j₂ by omega]
        rw [hcomp]; exact hcov (j₂ - j₁) (by omega)
      have hgeom : ∀ j₁ : ℕ, ∑ j₂ ∈ (Finset.range (rLow n)).filter (fun j₂ => j₁ < j₂),
          gaussMixRho ^ (j₂ - j₁ - 1) ≤ 1 / (1 - gaussMixRho) := fun j₁ => by
        have himg : ((Finset.range (rLow n)).filter (fun j₂ => j₁ < j₂)).image (fun j₂ => j₂ - j₁ - 1) ⊆
            Finset.range (rLow n) := fun k hk => by
          obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1; omega)
        have hsum_eq : ∑ j₂ ∈ (Finset.range (rLow n)).filter (fun j₂ => j₁ < j₂), gaussMixRho ^ (j₂ - j₁ - 1) =
            ∑ k ∈ ((Finset.range (rLow n)).filter (fun j₂ => j₁ < j₂)).image (fun j₂ => j₂ - j₁ - 1), gaussMixRho ^ k := by
          symm; refine Finset.sum_image fun a ha b hb heq => by
            have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
        rw [hsum_eq]
        calc _ ≤ ∑ k ∈ Finset.range (rLow n), gaussMixRho ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => pow_nonneg gaussMixRho_pos.le _
          _ = (gaussMixRho ^ rLow n - 1) / (gaussMixRho - 1) := geom_sum_eq gaussMixRho_lt_one.ne (rLow n)
          _ = (1 - gaussMixRho ^ rLow n) / (1 - gaussMixRho) := by
              rw [show gaussMixRho ^ rLow n - 1 = -(1 - gaussMixRho ^ rLow n) by ring,
                show gaussMixRho - 1 = -(1 - gaussMixRho) by ring, neg_div_neg_eq]
          _ ≤ 1 / (1 - gaussMixRho) := div_le_div_of_nonneg_right
              (by linarith [pow_nonneg gaussMixRho_pos.le (rLow n)]) (by linarith [gaussMixRho_lt_one])
      have htot_g : ∫ α, (Z3 α) ^ 2 ∂gaussMeasure ≤
          (1 / x ^ 2) * ((rLow n : ℝ) * (B / (144 * Real.log 2)) + (rLow n : ℝ) * C_mix * μ3 ^ 2) := by
        rw [hexp]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        let f : ℕ → ℕ → ℝ := fun a b => (-1 : ℝ) ^ (a + b) * ∫ α, (g3 (gaussMap^[a] α) - μ3) * (g3 (gaussMap^[b] α) - μ3) ∂gaussMeasure
        have hfsym : ∀ a b, f a b = f b a := fun a b => by
          dsimp [f]; rw [add_comm a b]; congr 1; exact integral_congr_ae (Eventually.of_forall fun α => mul_comm _ _)
        have hsplit : ∀ j₁ ∈ Finset.range (rLow n), ∑ j₂ ∈ Finset.range (rLow n), f j₁ j₂ =
            f j₁ j₁ + (∑ j₂ ∈ (Finset.range (rLow n)).filter (j₁ < ·), f j₁ j₂) +
              (∑ j₂ ∈ (Finset.range (rLow n)).filter (· < j₁), f j₁ j₂) := fun j₁ hj₁ => by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (rLow n)) (fun j₂ => j₂ = j₁)]
          have h1 : ∑ j₂ ∈ (Finset.range (rLow n)).filter (fun j₂ => j₂ = j₁), f j₁ j₂ = f j₁ j₁ :=
            Finset.sum_eq_single j₁ (fun _ hb hne => absurd (Finset.mem_filter.mp hb).2 hne)
              (fun h => by simp [Finset.mem_range.mp hj₁] at h)
          have h2 : (Finset.range (rLow n)).filter (fun j₂ => ¬j₂ = j₁) =
              (Finset.range (rLow n)).filter (j₁ < ·) ∪ (Finset.range (rLow n)).filter (· < j₁) := by
            ext j₂; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hm, hne⟩; rcases lt_or_gt_of_ne hne with h | h
              · exact Or.inr ⟨hm, h⟩
              · exact Or.inl ⟨hm, h⟩
            · rintro (⟨hm, h⟩ | ⟨hm, h⟩) <;> exact ⟨hm, by omega⟩
          have hdisj : Disjoint ((Finset.range (rLow n)).filter (j₁ < ·)) ((Finset.range (rLow n)).filter (· < j₁)) :=
            Finset.disjoint_left.mpr fun j₂ h1 h2 => by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          rw [h1, h2, Finset.sum_union hdisj, add_assoc]
        have hswap : ∑ j₁ ∈ Finset.range (rLow n), ∑ j₂ ∈ (Finset.range (rLow n)).filter (· < j₁), f j₁ j₂ =
            ∑ j₁ ∈ Finset.range (rLow n), ∑ j₂ ∈ (Finset.range (rLow n)).filter (j₁ < ·), f j₁ j₂ := by
          simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hfsym b a]
        have hsym : ∑ j₁ ∈ Finset.range (rLow n), ∑ j₂ ∈ Finset.range (rLow n), f j₁ j₂ =
            ∑ j₁ ∈ Finset.range (rLow n),
              (f j₁ j₁ + 2 * ∑ j₂ ∈ (Finset.range (rLow n)).filter (j₁ < ·), f j₁ j₂) := by
          rw [Finset.sum_congr rfl hsplit]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hswap]; ring
        change ∑ j₁ ∈ Finset.range (rLow n), ∑ j₂ ∈ Finset.range (rLow n), f j₁ j₂ ≤ _
        rw [hsym]
        calc _ ≤ ∑ j₁ ∈ Finset.range (rLow n),
                (B / (144 * Real.log 2) + 2 * (2 * gaussMixC * μ3 ^ 2 * (1 / (1 - gaussMixRho)))) :=
              Finset.sum_le_sum fun j₁ _ => add_le_add
                (by dsimp [f]; rw [← two_mul, pow_mul]; norm_num; exact hdiag j₁)
                (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j₂ hj₂ => by
                  calc f j₁ j₂ ≤ |f j₁ j₂| := le_abs_self _
                    _ = |∫ α, (g3 (gaussMap^[j₁] α) - μ3) * (g3 (gaussMap^[j₂] α) - μ3) ∂gaussMeasure| := by
                        dsimp [f]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                    _ ≤ 2 * gaussMixC * gaussMixRho ^ (j₂ - j₁ - 1) * μ3 ^ 2 :=
                        hoff j₁ j₂ (Finset.mem_filter.mp hj₂).2).trans (by
                  rw [show ∑ j₂ ∈ (Finset.range (rLow n)).filter (j₁ < ·),
                      2 * gaussMixC * gaussMixRho ^ (j₂ - j₁ - 1) * μ3 ^ 2 =
                      2 * gaussMixC * μ3 ^ 2 * ∑ j₂ ∈ (Finset.range (rLow n)).filter (j₁ < ·),
                        gaussMixRho ^ (j₂ - j₁ - 1) by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring]
                  exact mul_le_mul_of_nonneg_left (hgeom j₁) (by have := gaussMixC_pos; positivity))) (by norm_num))
          _ = (rLow n : ℝ) * (B / (144 * Real.log 2)) + (rLow n : ℝ) * C_mix * μ3 ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp [C_mix]; ring
      have hμ3_sq : μ3 ^ 2 ≤ (1 / 144 : ℝ) * (1 + Real.log x) ^ 2 / (Real.log 2) ^ 2 := by
        calc μ3 ^ 2 ≤ ((1 / (12 * Real.log 2)) * (1 + Real.log x)) ^ 2 := pow_le_pow_left₀ hμ3_nn hμ3_le 2
          _ = (1 / 144 : ℝ) * (1 + Real.log x) ^ 2 / (Real.log 2) ^ 2 := by ring
      calc ∫ α in Ioo (0 : ℝ) 1, (Z3 α) ^ 2
          ≤ 2 * Real.log 2 * ((1 / x ^ 2) * ((rLow n : ℝ) * (B / (144 * Real.log 2)) + (rLow n : ℝ) * C_mix * μ3 ^ 2)) :=
            hvol_g.trans (mul_le_mul_of_nonneg_left htot_g (by positivity))
        _ ≤ 2 * Real.log 2 * ((1 / x ^ 2) * ((c_hi * x) * (ε * x / (144 * Real.log 2)) +
              (c_hi * x) * C_mix * ((1 / 144 : ℝ) * (1 + Real.log x) ^ 2 / (Real.log 2) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right hrL_le (by positivity))
              (mul_le_mul (mul_le_mul_of_nonneg_right hrL_le hCm_pos.le) hμ3_sq (sq_nonneg _) (by positivity))) (by positivity)) (by positivity)
        _ = _ := by field_simp [hx_pos.ne', hlog2.ne']; ring
    have hm_Z3 : Measurable Z3 :=
      measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((hm_g3.comp (measurable_gaussMap.iterate j)).sub measurable_const))
    have hsub : {α : ℝ | η₀ / 4 < |T3 α|} ⊆ {α : ℝ | η₀ / 8 < |Z3 α|} := fun α hα => by
      have hgt : η₀ / 4 < |T3 α| := hα
      have : |T3 α| ≤ |Z3 α| + |(1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * μ3| := by
        rw [hT3_eq α]; exact abs_add_le _ _
      exact show η₀ / 8 < |Z3 α| by linarith [hmean_alt]
    have hch : (η₀ / 8) ^ 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 8 < |Z3 α|} ≤
        ∫ α in Ioo (0 : ℝ) 1, (Z3 α) ^ 2 := by
      have hm_s : MeasurableSet {α : ℝ | η₀ / 8 < |Z3 α|} := measurableSet_lt measurable_const hm_Z3.abs
      have hi_Z3 : IntegrableOn (fun α => (Z3 α) ^ 2) (Ioo (0 : ℝ) 1) volume :=
        Integrable.of_bound (hm_Z3.pow_const 2).aestronglyMeasurable (((rLow n : ℝ) * (B / 12 + μ3) / x) ^ 2)
          (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h1 : |Z3 α| ≤ (rLow n : ℝ) * (B / 12 + μ3) / x := by
              dsimp [Z3]; rw [abs_mul, abs_of_pos (by positivity)]
              calc (1 / x) * |∑ j ∈ Finset.range (rLow n), _|
                  ≤ (1 / x) * ∑ j ∈ Finset.range (rLow n), |(-1 : ℝ) ^ j * (g3 (gaussMap^[j] α) - μ3)| :=
                    mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
                _ ≤ (1 / x) * ∑ _ ∈ Finset.range (rLow n), (B / 12 + μ3) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
                      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
                      have hb := hg3_bd (gaussMap^[j] α)
                      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hb.1, abs_of_nonneg hμ3_nn]; linarith [hb.2])) (by positivity)
                _ = (rLow n : ℝ) * (B / 12 + μ3) / x := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            rw [← sq_abs (Z3 α)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
      calc _ = ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | η₀ / 8 < |Z3 α|}).indicator (fun _ => (η₀ / 8) ^ 2) α := by
            rw [integral_indicator hm_s, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ α in Ioo (0 : ℝ) 1, (Z3 α) ^ 2 :=
            setIntegral_mono_on ((integrableOn_const (C := (η₀ / 8) ^ 2) (hs := by simp [Real.volume_Ioo])).indicator hm_s)
              hi_Z3 measurableSet_Ioo fun α _ => by
                by_cases hs : η₀ / 8 < |Z3 α|
                · rw [Set.indicator_of_mem (show α ∈ {a : ℝ | η₀ / 8 < |Z3 a|} from hs)]; exact (pow_le_pow_left₀ (by positivity) hs.le 2).trans_eq (sq_abs _)
                · rw [Set.indicator_of_notMem (show α ∉ {a : ℝ | η₀ / 8 < |Z3 a|} from hs)]; exact sq_nonneg _
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
      (lt_of_mul_lt_mul_left (hch.trans_lt (hL2.trans_lt (hv1_bd.trans_le (by
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg (η₀ / 8)))))) (sq_nonneg (η₀ / 8)))
  have hP4 : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |T4 α|} < δ / 4 := by
    let E_Q_bad : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)}
    let wm : ℕ → ℝ := fun m => (1 - (m : ℝ) / (K : ℝ)) / (m : ℝ) ^ 2
    have hwm_nn : ∀ m ∈ Finset.Icc 1 (K - 1), 0 ≤ wm m := fun m hm => by
      have hm_le : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).2; omega : m ≤ K)
      exact div_nonneg (by linarith [(div_le_one (by positivity : (0 : ℝ) < K)).mpr hm_le]) (sq_nonneg _)
    have hwm_sum : ∑ m ∈ Finset.Icc 1 (K - 1), wm m ≤ 2 := by
      have hstep : ∀ N : ℕ, 1 ≤ N → ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
        intro N hN; induction N with
        | zero => omega
        | succ k ihk =>
            cases k with
            | zero => simp; norm_num
            | succ s =>
                have ih' := ihk (by omega)
                have hsp : Finset.Icc 1 (s + 2) = insert (s + 2) (Finset.Icc 1 (s + 1)) := by
                  ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsp, Finset.sum_insert (by simp)]
                have hfrac : (1 : ℝ) / ((s + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / ((s + 1 : ℕ) : ℝ) - 1 / ((s + 2 : ℕ) : ℝ) := by
                  have hp1 : (0 : ℝ) < (s + 1 : ℕ) := by positivity
                  have hp2 : (0 : ℝ) < (s + 2 : ℕ) := by positivity
                  rw [div_sub_div _ _ hp1.ne' hp2.ne', div_le_div_iff₀ (sq_pos_of_pos hp2) (mul_pos hp1 hp2)]
                  push_cast; nlinarith
                linarith
      calc ∑ m ∈ Finset.Icc 1 (K - 1), wm m
          ≤ ∑ m ∈ Finset.Icc 1 (K - 1), (1 : ℝ) / (m : ℝ) ^ 2 := Finset.sum_le_sum fun m _ =>
            div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (m : ℝ) / (K : ℝ) by positivity]) (sq_nonneg _)
        _ ≤ 2 := by
            cases hK' : K - 1 with
            | zero => simp
            | succ r => exact (hstep (r + 1) (by omega)).trans (by linarith [show (0 : ℝ) < 1 / ((r + 1 : ℕ) : ℝ) by positivity])
    let Sm : ℕ → ℝ → ℂ := fun m α =>
      ∑ j ∈ Finset.range (rLow n),
        (if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        ((-1 : ℝ) ^ j * indM j α * (cfDigit α j : ℝ) : ℂ) *
        eChar m ((n : ℝ) * convTheta α j)
    let T4q : ℝ → ℝ := fun α =>
      (1 / (2 * Real.pi ^ 2 * x)) ^ 2 * 2 * ∑ m ∈ Finset.Icc 1 (K - 1), wm m * ‖Sm m α‖ ^ 2
    have hT4_le : ∀ α ∈ Ioo (0 : ℝ) 1, Irrational α → α ∉ E_Q_bad → (T4 α) ^ 2 ≤ T4q α := fun α hα hαi hnot => by
      have hqall : ∀ j < rLow n, (convQ α j : ℝ) ≤ Q := fun j hj => by
        have hqR : (convQ α (rLow n) : ℝ) ≤ Q := by
          by_contra hgt; push Not at hgt; exact hnot ⟨hα, hαi, hgt⟩
        exact (by exact_mod_cast convQ_mono_le hα.1 hα.2 hαi hj.le : (convQ α j : ℝ) ≤ convQ α (rLow n)).trans hqR
      have hcos_eq : ∀ m : ℕ,
          ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j * indM j α * (cfDigit α j : ℝ) *
            Real.cos (2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j)) = (Sm m α).re := fun m => by
        dsimp [Sm]; rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos (hqall j (Finset.mem_range.mp hj)), one_mul]
        have he : (eChar m ((n : ℝ) * convTheta α j)).re = Real.cos (2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j)) := by
          unfold eChar
          rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℤ) : ℂ) * (((n : ℝ) * convTheta α j : ℝ) : ℂ) =
            ((2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I_re]
        rw [show ((-1 : ℝ) ^ j * (indM j α : ℂ) * (cfDigit α j : ℂ)) =
          (((-1 : ℝ) ^ j * indM j α * (cfDigit α j : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he]
      have hcs : (∑ m ∈ Finset.Icc 1 (K - 1), wm m * |(Sm m α).re|) ^ 2 ≤
          (∑ m ∈ Finset.Icc 1 (K - 1), wm m) * ∑ m ∈ Finset.Icc 1 (K - 1), wm m * ‖Sm m α‖ ^ 2 := by
        have h1 : (∑ m ∈ Finset.Icc 1 (K - 1), Real.sqrt (wm m) * (Real.sqrt (wm m) * |(Sm m α).re|)) ^ 2 ≤
            (∑ m ∈ Finset.Icc 1 (K - 1), (Real.sqrt (wm m)) ^ 2) *
              (∑ m ∈ Finset.Icc 1 (K - 1), (Real.sqrt (wm m) * |(Sm m α).re|) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        have hrew_cs : (∑ m ∈ Finset.Icc 1 (K - 1), wm m * |(Sm m α).re|) ^ 2 =
            (∑ m ∈ Finset.Icc 1 (K - 1), Real.sqrt (wm m) * (Real.sqrt (wm m) * |(Sm m α).re|)) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun m hm => by rw [← mul_assoc, Real.mul_self_sqrt (hwm_nn m hm)]
        exact hrew_cs.trans_le (h1.trans (by
          refine mul_le_mul (Finset.sum_le_sum fun m hm => by rw [Real.sq_sqrt (hwm_nn m hm)])
            (Finset.sum_le_sum fun m hm => by
              rw [mul_pow, Real.sq_sqrt (hwm_nn m hm)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) (hwm_nn m hm))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun m hm => hwm_nn m hm)))
      have hT4_abs : |T4 α| ≤ (1 / (2 * Real.pi ^ 2 * x)) * ∑ m ∈ Finset.Icc 1 (K - 1), wm m * |(Sm m α).re| := by
        dsimp [T4]; rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)) (by positivity)
        rw [hcos_eq m, abs_mul, abs_of_nonneg (hwm_nn m hm)]
      calc (T4 α) ^ 2 = |T4 α| ^ 2 := (sq_abs _).symm
        _ ≤ ((1 / (2 * Real.pi ^ 2 * x)) * ∑ m ∈ Finset.Icc 1 (K - 1), wm m * |(Sm m α).re|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hT4_abs 2
        _ = (1 / (2 * Real.pi ^ 2 * x)) ^ 2 * (∑ m ∈ Finset.Icc 1 (K - 1), wm m * |(Sm m α).re|) ^ 2 := mul_pow _ _ _
        _ ≤ (1 / (2 * Real.pi ^ 2 * x)) ^ 2 * (2 * ∑ m ∈ Finset.Icc 1 (K - 1), wm m * ‖Sm m α‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hwm_sum
              (Finset.sum_nonneg fun m hm => mul_nonneg (hwm_nn m hm) (sq_nonneg _)))) (sq_nonneg _)
        _ = T4q α := by dsimp [T4q]; ring
    have hSm_L2 : ∀ m ∈ Finset.Icc 1 (K - 1),
        ∫ α in Ioo (0 : ℝ) 1, ‖Sm m α‖ ^ 2 ≤ 3 * c_hi * C_d * ε * x ^ 2 + 256 * c_hi ^ 2 * ε ^ 4 * x := fun m hm => by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hn_pos_n : 0 < n := by
        by_contra h0; push Not at h0
        have hn0 : n = 0 := by omega
        subst hn0; dsimp [Q] at hq5; norm_num at hq5
      have hQn : Q / (n : ℝ) = 1 / x ^ 5 := by
        dsimp [Q]; field_simp [hx_pos.ne', (by exact_mod_cast hn_pos_n.ne' : (n : ℝ) ≠ 0)]
      have hraw := med_Sm_L2 M (rLow n) n m B Q x C_d hm1 hn_pos_n hq5 (by positivity) hx_pos rfl hQn indM (fun _ _ => rfl) hm_indM
      refine hraw.trans ?_
      have h1 : (rLow n : ℝ) * (3 * C_d * B) ≤ (c_hi * x) * (3 * C_d * (ε * x)) :=
        mul_le_mul_of_nonneg_right hrL_le (by positivity)
      have h2 : (rLow n : ℝ) ^ 2 * (128 * B ^ 4 / x ^ 5) ≤ (c_hi * x) ^ 2 * (128 * (ε * x) ^ 4 / x ^ 5) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hrL_le 2) (by positivity)
      have he1 : (c_hi * x) * (3 * C_d * (ε * x)) = 3 * c_hi * C_d * ε * x ^ 2 := by ring
      have he2 : (c_hi * x) ^ 2 * (128 * (ε * x) ^ 4 / x ^ 5) = 128 * c_hi ^ 2 * ε ^ 4 * x := by
        field_simp [hx_pos.ne']
      have hnn : 0 ≤ 128 * c_hi ^ 2 * ε ^ 4 * x := by positivity
      linarith
    have hm_T4 : Measurable T4 := by
      have hm_d : ∀ j : ℕ, Measurable (fun α : ℝ => (cfDigit α j : ℝ)) := fun j =>
        (measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_cfDigit j)
      have hm_term : ∀ m j : ℕ, Measurable (fun α : ℝ =>
          (-1 : ℝ) ^ j * indM j α * (cfDigit α j : ℝ) *
            Real.cos (2 * Real.pi * (m : ℝ) * ((n : ℝ) * convTheta α j))) := fun m j =>
        (((hm_indM j).const_mul ((-1 : ℝ) ^ j)).mul (hm_d j)).mul
          (Real.continuous_cos.measurable.comp
            (((measurable_convTheta j).const_mul (n : ℝ)).const_mul (2 * Real.pi * (m : ℝ))))
      exact (Finset.measurable_sum (Finset.Icc 1 (K - 1)) fun m _ =>
        (Finset.measurable_sum (Finset.range (rLow n)) fun j _ => hm_term m j).const_mul
          ((1 - (m : ℝ) / (K : ℝ)) / (m : ℝ) ^ 2)).const_mul (-(1 / (2 * Real.pi ^ 2 * x)))
    have hm_Sm : ∀ m : ℕ, Measurable (Sm m) := fun m => by
      have hm_d : ∀ j : ℕ, Measurable (fun α : ℝ => (cfDigit α j : ℝ)) := fun j =>
        (measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_cfDigit j)
      have hm_q : ∀ j : ℕ, Measurable (fun α : ℝ => if (convQ α j : ℝ) ≤ Q then ((1 : ℝ) : ℂ) else 0) := fun j =>
        Measurable.ite (measurableSet_le ((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ j)) measurable_const)
          measurable_const measurable_const
      refine Finset.measurable_sum (Finset.range (rLow n)) fun j _ => ?_
      have hm_r : Measurable (fun α : ℝ => ((-1 : ℝ) : ℂ) ^ j * (indM j α : ℂ) * (((cfDigit α j : ℕ) : ℝ) : ℂ)) :=
        (measurable_const.mul (Complex.measurable_ofReal.comp (hm_indM j))).mul
          (Complex.measurable_ofReal.comp (hm_d j))
      have hm_e : Measurable (fun α : ℝ => eChar m ((n : ℝ) * convTheta α j)) :=
        (eChar_continuous m).measurable.comp ((measurable_convTheta j).const_mul (n : ℝ))
      exact ((hm_q j).mul hm_r).mul hm_e
    have hSm_bd : ∀ m α, ‖Sm m α‖ ≤ (rLow n : ℝ) * B := fun m α => by
      calc ‖Sm m α‖ ≤ ∑ j ∈ Finset.range (rLow n),
              ‖(if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                ((-1 : ℝ) ^ j * indM j α * (cfDigit α j : ℝ) : ℂ) *
                eChar m ((n : ℝ) * convTheta α j)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.range (rLow n), B := Finset.sum_le_sum fun j _ => by
            rw [norm_mul, norm_mul, eChar_norm, mul_one]
            have hq1 : ‖(if (convQ α j : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
            have h2 : ‖((-1 : ℝ) ^ j * indM j α * (cfDigit α j : ℝ) : ℂ)‖ ≤ B := by
              simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                Complex.norm_real, Real.norm_eq_abs]
              dsimp [indM]; by_cases hc : M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B
              · rw [if_pos hc, abs_one, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact hc.2
              · rw [if_neg hc, abs_zero, zero_mul]; positivity
            exact (mul_le_mul hq1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
        _ = (rLow n : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm_T4q : Measurable T4q :=
      (Finset.measurable_sum (Finset.Icc 1 (K - 1)) fun m _ =>
        ((hm_Sm m).norm.pow_const 2).const_mul (wm m)).const_mul ((1 / (2 * Real.pi ^ 2 * x)) ^ 2 * 2)
    have hi_T4q : IntegrableOn T4q (Ioo (0 : ℝ) 1) volume :=
      Integrable.of_bound hm_T4q.aestronglyMeasurable
        ((1 / (2 * Real.pi ^ 2 * x)) ^ 2 * 2 * (2 * ((rLow n : ℝ) * B) ^ 2)) (Eventually.of_forall fun α => by
          dsimp [T4q]; rw [abs_of_nonneg (mul_nonneg (by positivity)
            (Finset.sum_nonneg fun m hm => mul_nonneg (hwm_nn m hm) (sq_nonneg _)))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc _ ≤ ∑ m ∈ Finset.Icc 1 (K - 1), wm m * ((rLow n : ℝ) * B) ^ 2 := Finset.sum_le_sum fun m hm =>
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hSm_bd m α) 2) (hwm_nn m hm)
            _ = (∑ m ∈ Finset.Icc 1 (K - 1), wm m) * ((rLow n : ℝ) * B) ^ 2 := (Finset.sum_mul _ _ _).symm
            _ ≤ 2 * ((rLow n : ℝ) * B) ^ 2 := mul_le_mul_of_nonneg_right hwm_sum (sq_nonneg _))
    have hL2_4 : ∫ α in Ioo (0 : ℝ) 1, T4q α < (η₀ / 4) ^ 2 * (δ / 16) := by
      have hi_m : ∀ m ∈ Finset.Icc 1 (K - 1), IntegrableOn (fun α => wm m * ‖Sm m α‖ ^ 2) (Ioo (0 : ℝ) 1) volume := fun m hm =>
        Integrable.of_bound (((hm_Sm m).norm.pow_const 2).const_mul (wm m)).aestronglyMeasurable
          (wm m * ((rLow n : ℝ) * B) ^ 2) (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwm_nn m hm) (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hSm_bd m α) 2) (hwm_nn m hm))
      have hval : ∫ α in Ioo (0 : ℝ) 1, T4q α ≤ 16 * c_hi * (1 / Real.log 2) * C_d * ε + 16 * c_hi ^ 2 * 128 * ε ^ 4 / x := by
        dsimp [T4q]; rw [integral_const_mul, integral_finsetSum _ hi_m]
        have hsum_le : ∑ m ∈ Finset.Icc 1 (K - 1), ∫ α in Ioo (0 : ℝ) 1, wm m * ‖Sm m α‖ ^ 2 ≤
            2 * (3 * c_hi * C_d * ε * x ^ 2 + 256 * c_hi ^ 2 * ε ^ 4 * x) := by
          calc _ = ∑ m ∈ Finset.Icc 1 (K - 1), wm m * ∫ α in Ioo (0 : ℝ) 1, ‖Sm m α‖ ^ 2 :=
                Finset.sum_congr rfl fun m _ => integral_const_mul _ _
            _ ≤ ∑ m ∈ Finset.Icc 1 (K - 1), wm m * (3 * c_hi * C_d * ε * x ^ 2 + 256 * c_hi ^ 2 * ε ^ 4 * x) :=
                Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hSm_L2 m hm) (hwm_nn m hm)
            _ = (∑ m ∈ Finset.Icc 1 (K - 1), wm m) * _ := (Finset.sum_mul _ _ _).symm
            _ ≤ 2 * _ := mul_le_mul_of_nonneg_right hwm_sum (by positivity)
        have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have hpref : (1 / (2 * Real.pi ^ 2 * x)) ^ 2 * 2 * 2 ≤ 1 / x ^ 2 := by
          have h4 : 4 * x ^ 2 ≤ (2 * Real.pi ^ 2) ^ 2 * x ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg x)
          rw [show (1 / (2 * Real.pi ^ 2 * x)) ^ 2 * 2 * 2 = 4 / ((2 * Real.pi ^ 2) ^ 2 * x ^ 2) by ring]
          exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0 < 4 * x ^ 2) h4).trans_eq
            (by field_simp [hx_pos.ne'])
        have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have h1_log2 : (1 : ℝ) ≤ 1 / Real.log 2 := (le_div_iff₀ hlog2).mpr (by linarith)
        calc _ ≤ (1 / x ^ 2) * (3 * c_hi * C_d * ε * x ^ 2 + 256 * c_hi ^ 2 * ε ^ 4 * x) := by
              have := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (1 / (2 * Real.pi ^ 2 * x)) ^ 2 * 2)
              calc _ ≤ (1 / (2 * Real.pi ^ 2 * x)) ^ 2 * 2 * 2 * (3 * c_hi * C_d * ε * x ^ 2 + 256 * c_hi ^ 2 * ε ^ 4 * x) := by linarith
                _ ≤ _ := mul_le_mul_of_nonneg_right hpref (by positivity)
          _ = 3 * c_hi * C_d * ε + 256 * c_hi ^ 2 * ε ^ 4 / x := by field_simp [hx_pos.ne']
          _ ≤ 16 * c_hi * (1 / Real.log 2) * C_d * ε + 16 * c_hi ^ 2 * 128 * ε ^ 4 / x := by
              have h1 : 3 * c_hi * C_d * ε ≤ 16 * c_hi * (1 / Real.log 2) * C_d * ε := by
                have ha : 3 ≤ 16 * (1 / Real.log 2) := by linarith
                calc 3 * c_hi * C_d * ε = 3 * (c_hi * C_d * ε) := by ring
                  _ ≤ (16 * (1 / Real.log 2)) * (c_hi * C_d * ε) :=
                      mul_le_mul_of_nonneg_right ha (by positivity)
                  _ = 16 * c_hi * (1 / Real.log 2) * C_d * ε := by ring
              have h2 : 256 * c_hi ^ 2 * ε ^ 4 / x ≤ 16 * c_hi ^ 2 * 128 * ε ^ 4 / x := by
                have hnum : 256 * c_hi ^ 2 * ε ^ 4 ≤ 16 * c_hi ^ 2 * 128 * ε ^ 4 := by
                  have hnn : 0 ≤ c_hi ^ 2 * ε ^ 4 := by positivity
                  linarith
                exact div_le_div_of_nonneg_right hnum hx_pos.le
              exact add_le_add h1 h2
      exact hval.trans_lt hv2_bd
    have hgood_ch : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |T4 α| ∧ α ∉ E_Q_bad} < δ / 16 := by
      have hsub_s : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |T4 α| ∧ α ∉ E_Q_bad} ≤
          (volume.restrict (Ioo (0 : ℝ) 1)).real {α | (η₀ / 4) ^ 2 < T4q α} := by
        have h1 : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | η₀ / 4 < |T4 α| ∧ α ∉ E_Q_bad} =
            (volume.restrict (Ioo (0 : ℝ) 1)).real {α | α ∈ Ioo (0 : ℝ) 1 ∧ Irrational α ∧ η₀ / 4 < |T4 α| ∧ α ∉ E_Q_bad} := by
          refine measureReal_congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
          exact propext ⟨fun h => ⟨hα, hαi, h⟩, fun h => h.2.2⟩
        rw [h1]; refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro α ⟨hα, hαi, hgt, hnot⟩
        exact (pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)).trans_le
          ((sq_abs _).le.trans (hT4_le α hα hαi hnot))
      have hm_s : MeasurableSet {α : ℝ | (η₀ / 4) ^ 2 < T4q α} := measurableSet_lt measurable_const hm_T4q
      have hmk : (η₀ / 4) ^ 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | (η₀ / 4) ^ 2 < T4q α} ≤
          ∫ α in Ioo (0 : ℝ) 1, T4q α := by
        calc _ = ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | (η₀ / 4) ^ 2 < T4q α}).indicator (fun _ => (η₀ / 4) ^ 2) α := by
              rw [integral_indicator hm_s, setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ α in Ioo (0 : ℝ) 1, T4q α :=
              setIntegral_mono_on ((integrableOn_const (C := (η₀ / 4) ^ 2) (hs := by simp [Real.volume_Ioo])).indicator hm_s)
                hi_T4q measurableSet_Ioo fun α _ => by
                  by_cases hs : (η₀ / 4) ^ 2 < T4q α
                  · rw [Set.indicator_of_mem (show α ∈ {a : ℝ | (η₀ / 4) ^ 2 < T4q a} from hs)]; exact hs.le
                  · rw [Set.indicator_of_notMem (show α ∉ {a : ℝ | (η₀ / 4) ^ 2 < T4q a} from hs)]
                    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m hm => mul_nonneg (hwm_nn m hm) (sq_nonneg _))
      exact hsub_s.trans_lt (lt_of_mul_lt_mul_left (hmk.trans_lt hL2_4) (by positivity))
    have hsub_u : {α : ℝ | η₀ / 4 < |T4 α|} ⊆ E_Q_bad ∪ {α | η₀ / 4 < |T4 α| ∧ α ∉ E_Q_bad} := fun α hα => by
      by_cases hb : α ∈ E_Q_bad
      · exact Or.inl hb
      · exact Or.inr ⟨hα, hb⟩
    have hm_u := (measureReal_mono (μ := volume.restrict (Ioo (0 : ℝ) 1)) hsub_u (measure_ne_top _ _)).trans
      (measureReal_union_le _ _)
    linarith
  have hsub_all : {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      η₀ < |(1 / x) * ∑ j ∈ Finset.range (rLow n), (-1 : ℝ) ^ j *
        (if M < cfDigit α j ∧ (cfDigit α j : ℝ) ≤ B then recTerm α n j else 0)|} ⊆
      ({α | η₀ / 4 < |T1 α|} ∪ {α | η₀ / 4 < |T2 α|}) ∪
      ({α | η₀ / 4 < |T3 α|} ∪ {α | η₀ / 4 < |T4 α|}) := fun α ⟨_, _, hgt⟩ => by
    rw [hT_eq α] at hgt
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have h1 := (abs_add_le (T1 α + T2 α + T3 α) (T4 α)).trans
      (add_le_add ((abs_add_le (T1 α + T2 α) (T3 α)).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    linarith
  have hm1 := (measureReal_mono (μ := volume.restrict (Ioo (0 : ℝ) 1)) hsub_all (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have hm2 := measureReal_union_le (μ := volume.restrict (Ioo (0 : ℝ) 1)) {α | η₀ / 4 < |T1 α|} {α | η₀ / 4 < |T2 α|}
  have hm3 := measureReal_union_le (μ := volume.restrict (Ioo (0 : ℝ) 1)) {α | η₀ / 4 < |T3 α|} {α | η₀ / 4 < |T4 α|}
  linarith

end Erdos1002Proof

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1_H1_R2.H1 := by intro η₀ δ ε_max hη₀ hδ hε_max; exact Erdos1002Proof.medium_digits_prob hη₀ hδ hε_max
