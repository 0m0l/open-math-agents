import OMAReductions.R_Erdos1002_erdos_1002_R1_H1_R2
import Mathlib

open Filter Finset MeasureTheory ProbabilityTheory Set BigOperators
open scoped Topology ENNReal NNReal Real

namespace OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1

def H1 : Prop := let ec : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)); let di : ℝ → ℝ := fun t => min (Int.fract t) (1 - Int.fract t); ∀ {δ_b αw : ℝ}, 0 < δ_b → δ_b < 1 / 8 → 0 ≤ αw → αw ≤ 1 → ∀ (useU : Bool) (c_shift : ℝ), let η_b : ℝ := δ_b / 16; let K_b : ℕ := Nat.ceil (8 / η_b ^ 2) + 1; let S := Finset.Icc (-((K_b - 1 : ℕ) : ℤ)) ((K_b - 1 : ℕ) : ℤ); ∃ c : ℤ → ℤ → ℂ, (c 0 0).re ≤ 8 * δ_b ∧ 0 ≤ (c 0 0).re ∧ (∀ k₁ ∈ S, ∀ k₂ ∈ S, ‖c k₁ k₂‖ ≤ 2) ∧ (∀ u v : ℝ, 0 ≤ (∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * ec k₁ u * ec k₂ v).re) ∧ (∀ u v : ℝ, (if useU then η_b < di u ∧ di (v - (Int.fract u + c_shift) * αw) ≤ δ_b else di (v - c_shift) ≤ δ_b) → 1 ≤ 2 * (∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * ec k₁ u * ec k₂ v).re)

def H2 : Prop := (let ec : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)); let di : ℝ → ℝ := fun t => min (Int.fract t) (1 - Int.fract t); ∀ {δ_b αw : ℝ}, 0 < δ_b → δ_b < 1 / 8 → 0 ≤ αw → αw ≤ 1 → ∀ (useU : Bool) (c_shift : ℝ), let η_b : ℝ := δ_b / 16; let K_b : ℕ := Nat.ceil (8 / η_b ^ 2) + 1; let S := Finset.Icc (-((K_b - 1 : ℕ) : ℤ)) ((K_b - 1 : ℕ) : ℤ); ∃ c : ℤ → ℤ → ℂ, (c 0 0).re ≤ 8 * δ_b ∧ 0 ≤ (c 0 0).re ∧ (∀ k₁ ∈ S, ∀ k₂ ∈ S, ‖c k₁ k₂‖ ≤ 2) ∧ (∀ u v : ℝ, 0 ≤ (∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * ec k₁ u * ec k₂ v).re) ∧ (∀ u v : ℝ, (if useU then η_b < di u ∧ di (v - (Int.fract u + c_shift) * αw) ≤ δ_b else di (v - c_shift) ≤ δ_b) → 1 ≤ 2 * (∑ k₁ ∈ S, ∑ k₂ ∈ S, c k₁ k₂ * ec k₁ u * ec k₂ v).re)) → (let ca : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x)); let cd : ℝ → ℕ → ℕ := fun α j => ⌊1 / ca α j⌋₊; let rn : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * ca α j⌋₊); let ru : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (rn α n j) * ca α j); let rt : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (ru α n j / ca α j) * (1 - ru α n j) - ru α n j / 2; let rL : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ))); ∀ {M : ℕ}, 1 ≤ M → ∀ {η₀ δ : ℝ}, 0 < η₀ → 0 < δ → ∀ᶠ n : ℕ in atTop, (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ η₀ < |(1 / Real.log (n : ℝ)) * ∑ j ∈ Finset.range (rL n), (-1 : ℝ) ^ j * (if cd α j ≤ M then rt α n j else 0)|} < δ)

set_option maxHeartbeats 4000000 in
lemma poisson_core_bundle :
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  let sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
  let recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
  let recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
  let recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
  let recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
  let gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
  let gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
  let gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
  let cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
    let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
  let cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
  let cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
  let transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
  let gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
  let renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
  let gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
  let gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
  let InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
  let gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
  let cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
  let truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
  let eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  let fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
  let fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
  let periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
  let badRatioSet : ℕ → ℕ → ℕ → ℝ → Set ℝ := fun j K B₀ δ' =>
    {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ ((B₀ : ℝ) < (cfDigit α (j - 1) : ℝ) ∨
      ∃ k₁ k₂ : ℤ, (k₁ ≠ 0 ∨ k₂ ≠ 0) ∧ |k₁| ≤ K ∧ |k₂| ≤ K ∧
        |(k₂ : ℝ) * (convQ α j : ℝ) - (k₁ : ℝ) * Nat.cast (convQPrev α j)| < δ' * (convQ α j : ℝ))}
  let rLow : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  let rHigh : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  (∀ (u v : List ℕ),
    let (p₁, q₁, p₁', q₁') := cylTuple u
    let (p₂, q₂, p₂', q₂') := cylTuple v
    cylTuple (u ++ v) =
      (p₁ * q₂ + p₁' * p₂, q₁ * q₂ + q₁' * p₂, p₁ * q₂' + p₁' * p₂', q₁ * q₂' + q₁' * p₂')) ∧
  (∀ w : List ℕ,
    let (p, q, p', q') := cylTuple w
    cylTuple w.reverse = (q', q, p', p)) ∧
  (∀ (u v : List ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d), (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1) ∧
  (∀ (u : List ℕ) (d₁ d₂ : ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂), 2 * (cylTuple u).2.1 ≤ (cylTuple (u ++ [d₁, d₂])).2.1) ∧
  (∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    2 ^ ((w.length - 1) / 2) ≤ (cylTuple w).2.1) ∧
  (∀ {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α) (m : ℕ),
    let w := List.ofFn (fun i : Fin m => cfDigit α i.1)
    cylTuple w = (convP α m, convQ α m,
      (match m with | 0 => 1 | k + 1 => convP α k),
      (match m with | 0 => 0 | k + 1 => convQ α k))) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), 2 * convQ α m ≤ convQ α (m + 2)) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), 2 ^ ((m - 1) / 2) ≤ convQ α m) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) {a b : ℕ} (hab : a ≤ b), convQ α a ≤ convQ α b) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), volume (cylSet w) ≠ ⊤) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), α ∈ cylSet (List.ofFn (fun i : Fin m => cfDigit α i.1))) ∧
  (∀ {m : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (F : Finset (List ℕ))
    (hF_len : ∀ w ∈ F, w.length = m) (hF_pos : ∀ w ∈ F, ∀ d ∈ w, 1 ≤ d)
    (hF_q : ∀ w ∈ F, ((cylTuple w).2.1 : ℝ) ≤ Q), ∑ w ∈ F, (1 : ℝ) / ((cylTuple w).2.1 : ℝ) ≤ 16 * Q) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (_hb1 : b ≤ 1) {F : ℝ → ℂ}, ‖∫ α in cylMap w '' Ioo a b, F α‖ =
      ‖∫ y in a..b,
        ((1 / (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y) ^ 2 : ℝ) : ℂ) *
          F (cylMap w y)‖) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (_hne : w ≠ [])
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, p.1 < w.length)
    (Λ : ℤ)
    (hΛ : Λ = ∑ p ∈ S, (-1 : ℤ) ^ (p.1 + w.length) * p.2 * ((cylTuple (w.take p.1)).2.1 : ℤ))
    (hn : 0 < n) (hΛ_ne : Λ ≠ 0), ‖∫ α in cylMap w '' Ioo a b,
        Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1))‖ ≤
      4 / ((n : ℝ) * |(Λ : ℝ)|)) ∧
  (∀ {j K B₀ : ℕ} (hj : 1 ≤ j) (hK : 1 ≤ K) (hB₀ : 1 ≤ B₀)
    {δ' : ℝ} (hδ' : 0 < δ') (hδ'_le : δ' ≤ 1 / ((B₀ : ℝ) + 1))
    (hjq : 1 / δ' ≤ (2 : ℝ) ^ ((j - 1) / 2)), (volume.restrict (Ioo (0 : ℝ) 1)).real (badRatioSet j K B₀ δ') ≤
      Real.exp 2 / (Real.log 2 * (B₀ : ℝ)) + 16 * (K : ℝ) ^ 2 * δ') ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (R : ℕ), (((Finset.range R).filter fun m => A < (convQ α m : ℝ) ^ 2 ∧ (convQ α m : ℝ) ^ 2 < B).card : ℝ) ≤
      2 * (Real.log (B / A) / Real.log 4) + 2) ∧
  (∀ {L : ℝ} (hL : 1 ≤ L), ∫ x, ((-Real.log x) - min (-Real.log x) L) ∂gaussMeasure ≤ 2 / Real.log 2 * Real.exp (-L / 2)) ∧
  (∀ {L r : ℕ} {ε : ℝ} (hL1 : 1 ≤ L) (hr2 : 2 ≤ r) (hε : 0 < ε)
    (htail_small : 2 / Real.log 2 * Real.exp (-(L : ℝ) / 2) < ε / 8)
    (hlog2_small : Real.log 2 / (r : ℝ) ≤ ε / 8),
    let cKL := Real.pi ^ 2 / (12 * Real.log 2)
    let Cvar := (1 + (L : ℝ)) ^ 2 * (1 + 2 * gaussMixC / (1 - gaussMixRho))
    (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α | ε < |(1 / (r : ℝ)) * Real.log (convQ α r : ℝ) - cKL|} ≤
      2 * Real.log 2 * (Cvar / ((r : ℝ) * (ε / 2) ^ 2) +
        (8 / (Real.log 2 * ε)) * Real.exp (-(L : ℝ) / 2))) ∧
  (∀ (p : ℕ) (hp : 1 ≤ p), Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          ((n : ℝ) / (Real.log (n : ℝ)) ^ p < (convQ α (rLow n) : ℝ) ∨
           (convQ α (rHigh n) : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ p)})
      atTop (𝓝 0)) ∧
  (Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 3 < (convQ α (rLow n) : ℝ) ∨
           (convQ α (rHigh n) : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ 3)})
      atTop (𝓝 0)) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog eChar fcoeff fejerKernel periodicBump badRatioSet rLow rHigh
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_0, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_5, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_6, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_7, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_8, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_10, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_13, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_14, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle
  have cfAlpha_irrational : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < cfAlpha α j ∧ cfAlpha α j < 1 ∧ Irrational (cfAlpha α j) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_0
  have cfDigit_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1
  have convQ_zero : ∀ {α : ℝ}, convQ α 0 = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_3
  have convP_zero : ∀ {α : ℝ}, convP α 0 = 0 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_4
  have convQ_one : ∀ {α : ℝ}, convQ α 1 = cfDigit α 0 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_5
  have convP_one : ∀ {α : ℝ}, convP α 1 = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_6
  have convQ_succ : ∀ {α : ℝ} (j : ℕ), convQ α (j + 1) = cfDigit α j * convQ α j + convQPrev α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_7
  have convP_succ : ∀ {α : ℝ} (j : ℕ), convP α (j + 1) = cfDigit α j * convP α j + (match j with | 0 => 1 | k + 1 => convP α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_8
  have convQ_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < convQ α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_9
  have convQ_mono : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), convQ α j ≤ convQ α (j + 1) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_10
  have conv_error : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, (convQ α j : ℝ) * α - (convP α j : ℝ) = (-1 : ℝ) ^ j * convTheta α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_13
  have conv_det : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, (convP α (j + 1) : ℤ) * convQ α j - (convP α j : ℤ) * convQ α (j + 1) = (-1 : ℤ) ^ j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_14
  obtain ⟨_, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_4, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_8, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_10, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_11, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_14, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_15, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_31, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_32, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_35, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_38, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0
  have gaussMap_iter_eq_cfAlpha : ∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2
  have gaussDensity_pos : ∀ {x : ℝ} (hx : 0 ≤ x), 0 < gaussDensity x := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_3
  have gaussDensity_le : ∀ {x : ℝ} (hx : 0 ≤ x), gaussDensity x ≤ (Real.log 2)⁻¹ := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_4
  have ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7
  have ae_irrational_gaussMeasure : ∀ᵐ x ∂gaussMeasure, Irrational x := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_8
  have cylTuple_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    let (p, q, p', q') := cylTuple w
    0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q') := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9
  have cylTuple_det : ∀ w : List ℕ,
    let (p, q, p', q') := cylTuple w
    (p : ℤ) * q' - (p' : ℤ) * q = (-1 : ℤ) ^ (w.length + 1) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_10
  have cylMap_nil : ∀ (y : ℝ), cylMap [] y = y := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_11
  have cylMap_mem_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1), cylMap w y ∈ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_14
  have cylMap_sub_abs : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y), |cylMap w x - cylMap w y| ≤ |x - y| / ((cylTuple w).2.1 : ℝ) ^ 2 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_15
  have measurable_gaussMap : Measurable gaussMap := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26
  have gaussMap_measurePreserving : MeasurePreserving gaussMap gaussMeasure gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_31
  have transferOp_duality_real : ∀ {g h : ℝ → ℝ} (hg : Measurable g) (hh : Measurable h)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hgb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ M) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N), ∫ x, transferOp g x * h x ∂gaussMeasure = ∫ x, g x * h (gaussMap x) ∂gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_32
  have gaussMixRho_pos : 0 < gaussMixRho := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34
  have gaussMixRho_lt_one : gaussMixRho < 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_35
  have gaussMixC_pos : 0 < gaussMixC := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36
  have osc_cyl_ibp : ∀ {a b q₁ q₀ C D : ℝ} (hab : a ≤ b) (hb1 : b ≤ 1)
    (ha0 : 0 ≤ a) (hq₁ : 0 < q₁) (hq₀ : 0 ≤ q₀) (hqle : q₀ ≤ q₁)
    (hΔ : D * q₁ - C * q₀ ≠ 0), ‖∫ y in a..b, ((1 / (q₁ + q₀ * y) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / (q₁ + q₀ * y)))‖ ≤
      4 / |D * q₁ - C * q₀| := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_38
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_0, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_1, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_2, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_6, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_7, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_18, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_19, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_20, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_21, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_22, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_23⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle
  have volume_restrict_Ioo_real_le_gauss : ∀ {s : Set ℝ} (hs : MeasurableSet s), (volume.restrict (Ioo (0 : ℝ) 1)).real s ≤ (2 * Real.log 2) * gaussMeasure.real s := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_0
  have psi_mixing_cone_func : ∀ {g h : ℝ → ℝ} (hg : InCone2 g) (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ), |∫ x, g x * h (gaussMap^[m] x) ∂gaussMeasure - ∫ x, h x ∂gaussMeasure| ≤
      gaussMixC * gaussMixRho ^ m * ∫ x, |h x| ∂gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_1
  have cylMap_injOn : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), Set.InjOn (cylMap w) (Ici (0 : ℝ)) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_2
  have measurableSet_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), MeasurableSet (cylSet w) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4
  have cylSet_subset_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5
  have volume_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), (volume (cylSet w)).toReal =
      1 / (((cylTuple w).2.1 : ℝ) * (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ))) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_6
  have cylMap_irrational : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational y), Irrational (cylMap w y) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_7
  have cylMap_cfAlpha_and_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1), gaussMap^[w.length] (cylMap w y) = y ∧
      ∀ i : Fin w.length, cfDigit (cylMap w y) i.1 = w.get i := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8
  have cylTuple_eq_convPair : ∀ {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9
  have cylSet_disjoint_of_ne : ∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂), Disjoint (cylSet w₁) (cylSet w₂) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10
  have volume_digit_gt : ∀ (j : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
      Real.exp 2 / (Real.log 2 * L) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16
  have truncNegLog_bounds : ∀ {L x : ℝ} (hL : 0 ≤ L) (hx : x ∈ Ioc (0 : ℝ) 1), 1 ≤ truncNegLog L x ∧ truncNegLog L x ≤ 1 + L := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_18
  have transferOp_truncNegLog_mem_cone : ∀ {L : ℝ} (hL : 0 ≤ L), InCone2 (fun x => transferOp (truncNegLog L) x / ∫ y, truncNegLog L y ∂gaussMeasure) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_19
  have integral_neg_log_gaussMeasure : ∫ x, (-Real.log x) ∂gaussMeasure = Real.pi ^ 2 / (12 * Real.log 2) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_20
  have integrable_neg_log_gaussMeasure : Integrable (fun x => -Real.log x) gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_21
  have log_convQ_approx : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (r : ℕ), |Real.log (convQ α (r + 1) : ℝ) - ∑ j ∈ range (r + 1), (-Real.log (cfAlpha α j))| ≤
      Real.log 2 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_22
  have truncNegLog_iter_bounds : ∀ {L : ℝ} (hL : 0 ≤ L) (i : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1), 1 ≤ truncNegLog L (gaussMap^[i] x) ∧ truncNegLog L (gaussMap^[i] x) ≤ 1 + L := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_23
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  have integrableOn_neg_log_Ioc : IntegrableOn (fun x : ℝ => -Real.log x) (Ioc 0 1) volume := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.integrableOn_neg_log_Ioc
  have cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
  have cylTuple_cons_eq : ∀ (d : ℕ) (r : List ℕ), cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := fun _ _ => rfl
  let rec cylTuple_append : ∀ (u v : List ℕ),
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
  let rec cylTuple_reverse : ∀ w : List ℕ,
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
  have cylTuple_q_append_ge (u v : List ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) :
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
  have cylTuple_q_two_step (u : List ℕ) (d₁ d₂ : ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
      2 * (cylTuple u).2.1 ≤ (cylTuple (u ++ [d₁, d₂])).2.1 := by
    have hb1 := cylTuple_bounds u hu
    have happ := cylTuple_append u [d₁, d₂]
    rcases h1 : cylTuple u with ⟨p₁, q₁, p₁', q₁'⟩
    rw [h1] at happ hb1
    simp only [cylTuple_nil_eq, cylTuple_cons_eq] at happ
    rw [happ]; dsimp only at hb1 ⊢
    have : 2 ≤ d₁ * (d₂ * 1 + 0) + 1 := by nlinarith
    nlinarith
  let rec cylTuple_q_exp_ge : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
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
  have cylTuple_q_of_take_eq {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α) (m : ℕ) :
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
  have convQ_two_step {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ) :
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
  have convQ_exp_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ) :
      2 ^ ((m - 1) / 2) ≤ convQ α m := by
    have hpos : ∀ d ∈ List.ofFn (fun i : Fin m => cfDigit α i.1), 1 ≤ d := fun d hd => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα0 hα1 hirr i.1
    have hg := cylTuple_q_exp_ge (List.ofFn (fun i : Fin m => cfDigit α i.1)) hpos
    simp only [List.length_ofFn] at hg
    rw [cylTuple_q_of_take_eq hα0 hα1 hirr m] at hg; exact hg
  have convQ_mono_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) {a b : ℕ} (hab : a ≤ b) :
      convQ α a ≤ convQ α b := by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (convQ_mono hα0 hα1 hirr _)
  have volume_cylSet_ne_top {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) : volume (cylSet w) ≠ ⊤ :=
    ((measure_mono (cylSet_subset_Ioo hw)).trans_lt (by rw [Real.volume_Ioo]; simp)).ne
  have cyl_mem_of_digits {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ) :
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
  have cyl_sum_inv_q_le {m : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (F : Finset (List ℕ))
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
  have cyl_integral_change_var_sub {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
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
  have cf_gold_osc_bound_sub {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (_hne : w ≠ [])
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
  have reverse_ratio_bad_measure {j K B₀ : ℕ} (hj : 1 ≤ j) (hK : 1 ≤ K) (hB₀ : 1 ≤ B₀)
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
  have mid_count_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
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
  have tail_neg_log_gauss_le {L : ℝ} (hL : 1 ≤ L) :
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
  have khinchin_levy_quant {L r : ℕ} {ε : ℝ} (hL1 : 1 ≤ L) (hr2 : 2 ≤ r) (hε : 0 < ε)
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
  have khinchin_levy_sharp_pow (p : ℕ) (hp : 1 ≤ p) :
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
  have khinchin_levy_sharp :
      Tendsto (fun n : ℕ =>
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
            ((n : ℝ) / (Real.log (n : ℝ)) ^ 3 < (convQ α (rLow n) : ℝ) ∨
             (convQ α (rHigh n) : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ 3)})
        atTop (𝓝 0) :=
    khinchin_levy_sharp_pow 3 (by norm_num)
  refine ⟨cylTuple_append, cylTuple_reverse, cylTuple_q_append_ge, cylTuple_q_two_step, cylTuple_q_exp_ge, cylTuple_q_of_take_eq, convQ_two_step, convQ_exp_ge, convQ_mono_le, volume_cylSet_ne_top, cyl_mem_of_digits, cyl_sum_inv_q_le, cyl_integral_change_var_sub, cf_gold_osc_bound_sub, reverse_ratio_bad_measure, mid_count_bound, tail_neg_log_gauss_le, khinchin_levy_quant, khinchin_levy_sharp_pow, khinchin_levy_sharp⟩

set_option maxHeartbeats 8000000 in
lemma poisson_tail_bundle :
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  let sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
  let recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
  let recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
  let recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
  let recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
  let gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
  let gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
  let gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
  let cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
    let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
  let cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
  let cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
  let transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
  let gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
  let renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
  let gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
  let gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
  let InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
  let gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
  let cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
  let truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
  let eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  let fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
  let fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
  let periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
  let badRatioSet : ℕ → ℕ → ℕ → ℝ → Set ℝ := fun j K B₀ δ' =>
    {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ ((B₀ : ℝ) < (cfDigit α (j - 1) : ℝ) ∨
      ∃ k₁ k₂ : ℤ, (k₁ ≠ 0 ∨ k₂ ≠ 0) ∧ |k₁| ≤ K ∧ |k₂| ≤ K ∧
        |(k₂ : ℝ) * (convQ α j : ℝ) - (k₁ : ℝ) * Nat.cast (convQPrev α j)| < δ' * (convQ α j : ℝ))}
  let rLow : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  let rHigh : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (n : ℕ)
    (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < w.length)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hyi : Irrational y),
    let φ₀ : ℝ := (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * (-1 : ℝ) ^ s.1 *
      (((cylTuple (w.take s.1)).2.1 : ℝ) * cylMap w 0 - ((cylTuple (w.take s.1)).1 : ℝ))
    |(n : ℝ) * (∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w y) s.1) - φ₀| ≤
      (n : ℝ) * (∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.take s.1)).2.1 : ℝ)) /
        ((cylTuple w).2.1 : ℝ) ^ 2) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < w.length)
    (h : ℝ → ℝ) (hh : Measurable h) (hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh1 : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ 1)
    (G₁ : ℕ) {η : ℝ} (hη : 0 < η)
    (hG₁ : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
    (hhigh : (n : ℝ) * (∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.take s.1)).2.1 : ℝ)) /
      ((cylTuple w).2.1 : ℝ) ^ 2 ≤ η), ‖(∫ α in cylSet w, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
        ((h (gaussMap^[w.length + G₁] α) : ℂ) - ((∫ x, h x ∂gaussMeasure : ℝ) : ℂ)))‖ ≤
      (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) *
        (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1), cylSet w ∩ gaussMap^[w.length] ⁻¹' Ioo a b = cylMap w '' Ioo a b) ∧
  (∀ {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) {y : ℝ} (hy : 0 ≤ y), cylMap (u ++ v) y = cylMap u (cylMap v y)) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (hne : w ≠ [])
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < w.length)
    (Λ : ℤ)
    (hΛ : Λ = ∑ s ∈ S, (-1 : ℤ) ^ (s.1 + w.length) * s.2 * ((cylTuple (w.take s.1)).2.1 : ℤ))
    (hn : 0 < n) (hΛ_ne : Λ ≠ 0)
    (G₁ B_v : ℕ) (_hBv : 1 ≤ B_v)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1), ‖∫ α in cylSet w, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
        ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[w.length + G₁] α) : ℂ)‖ ≤
      4 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * |(Λ : ℝ)|) +
        ∑ t ∈ Finset.range G₁, (volume.restrict (cylSet w)).real {α | (B_v : ℝ) < (cfDigit α (w.length + t) : ℝ)}) ∧
  (∀ {δ : ℝ} (hδ : 0 < δ), ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        (⋃ j ∈ Finset.range (rLow n + 1), {α | M * Real.log (n : ℝ) < (cfDigit α j : ℝ)}) < δ) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog eChar fcoeff fejerKernel periodicBump badRatioSet rLow rHigh
  obtain ⟨_, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1, _, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_13, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle
  have cfDigit_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1
  have conv_error : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, (convQ α j : ℝ) * α - (convP α j : ℝ) = (-1 : ℝ) ^ j * convTheta α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_13
  obtain ⟨_, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_14, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_15, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0
  have ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7
  have cylTuple_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    let (p, q, p', q') := cylTuple w
    0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q') := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9
  have cylMap_mem_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1), cylMap w y ∈ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_14
  have cylMap_sub_abs : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y), |cylMap w x - cylMap w y| ≤ |x - y| / ((cylTuple w).2.1 : ℝ) ^ 2 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_15
  have measurable_gaussMap : Measurable gaussMap := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26
  obtain ⟨_, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_7, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_13, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle
  have measurableSet_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), MeasurableSet (cylSet w) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4
  have cylSet_subset_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5
  have cylMap_irrational : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational y), Irrational (cylMap w y) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_7
  have cylMap_cfAlpha_and_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1), gaussMap^[w.length] (cylMap w y) = y ∧
      ∀ i : Fin w.length, cfDigit (cylMap w y) i.1 = w.get i := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8
  have cylTuple_eq_convPair : ∀ {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9
  have cylSet_disjoint_of_ne : ∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂), Disjoint (cylSet w₁) (cylSet w₂) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10
  have mem_cylSet_iff_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), α ∈ cylSet w ↔ ∀ i : Fin w.length, cfDigit α i.1 = w.get i := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11
  have psi_mixing_cyl_vol : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ), |(∫ x in cylSet w, h (gaussMap^[w.length + m] x)) -
        (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure| ≤
      gaussMixC * gaussMixRho ^ m * (volume (cylSet w)).toReal * ∫ x, |h x| ∂gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_13
  have volume_digit_gt : ∀ (j : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
      Real.exp 2 / (Real.log 2 * L) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle
  have eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0
  have eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4
  obtain ⟨_, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_1, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle
  have eChar_sub_norm_le : ∀ (x y : ℝ), ‖eChar 1 x - eChar 1 y‖ ≤ 2 * Real.pi * |x - y| := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_1
  have measurable_cfDigit : ∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2
  have measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  obtain ⟨_t_poisson_core_bundle_0, _, _, _, _, _, _, _, _, _t_poisson_core_bundle_9, _, _, _, _t_poisson_core_bundle_13, _, _, _, _, _, _⟩ := poisson_core_bundle
  have cylTuple_append : ∀ (u v : List ℕ),
    let (p₁, q₁, p₁', q₁') := cylTuple u
    let (p₂, q₂, p₂', q₂') := cylTuple v
    cylTuple (u ++ v) =
      (p₁ * q₂ + p₁' * p₂, q₁ * q₂ + q₁' * p₂, p₁ * q₂' + p₁' * p₂', q₁ * q₂' + q₁' * p₂') := _t_poisson_core_bundle_0
  have volume_cylSet_ne_top : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), volume (cylSet w) ≠ ⊤ := _t_poisson_core_bundle_9
  have cf_gold_osc_bound_sub : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (_hne : w ≠ [])
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, p.1 < w.length)
    (Λ : ℤ)
    (hΛ : Λ = ∑ p ∈ S, (-1 : ℤ) ^ (p.1 + w.length) * p.2 * ((cylTuple (w.take p.1)).2.1 : ℤ))
    (hn : 0 < n) (hΛ_ne : Λ ≠ 0), ‖∫ α in cylMap w '' Ioo a b,
        Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1))‖ ≤
      4 / ((n : ℝ) * |(Λ : ℝ)|) := _t_poisson_core_bundle_13
  have cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
  have cylTuple_cons_eq : ∀ (d : ℕ) (r : List ℕ), cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := fun _ _ => rfl
  have phase_cylMap_variation_le {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (n : ℕ)
      (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < w.length)
      {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hyi : Irrational y) :
      let φ₀ : ℝ := (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * (-1 : ℝ) ^ s.1 *
        (((cylTuple (w.take s.1)).2.1 : ℝ) * cylMap w 0 - ((cylTuple (w.take s.1)).1 : ℝ))
      |(n : ℝ) * (∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w y) s.1) - φ₀| ≤
        (n : ℝ) * (∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.take s.1)).2.1 : ℝ)) /
          ((cylTuple w).2.1 : ℝ) ^ 2 := by
    intro φ₀
    have hαi := cylMap_irrational hw hy hyi
    have hαm := cylMap_mem_Ioo hw hy
    have hdig := (cylMap_cfAlpha_and_digits hw hy).2
    have hterm : ∀ s ∈ S, convTheta (cylMap w y) s.1 =
        (-1 : ℝ) ^ s.1 * (((cylTuple (w.take s.1)).2.1 : ℝ) * cylMap w y -
          ((cylTuple (w.take s.1)).1 : ℝ)) := by
      intro s hs
      have hslt := hS s hs
      have htake : List.ofFn (fun k : Fin s.1 => cfDigit (cylMap w y) k.1) = w.take s.1 := by
        refine List.ext_get (by simp [hslt.le]) fun k h1 _ => ?_
        have hk : k < w.length := by rw [List.length_ofFn] at h1; omega
        simpa [List.getElem_take] using hdig ⟨k, hk⟩
      have hpair := cylTuple_eq_convPair hαm.1 hαm.2 hαi s.1
      rw [htake] at hpair
      have hp_eq : (cylTuple (w.take s.1)).1 = convP (cylMap w y) s.1 := by rw [hpair]
      have hq_eq : (cylTuple (w.take s.1)).2.1 = convQ (cylMap w y) s.1 := by rw [hpair]
      have herr := conv_error hαm.1 hαm.2 hαi s.1
      have hsq : (-1 : ℝ) ^ s.1 * (-1 : ℝ) ^ s.1 = 1 := by rw [← mul_pow]; norm_num
      rw [← hp_eq, ← hq_eq] at herr
      calc convTheta (cylMap w y) s.1 = (-1 : ℝ) ^ s.1 * ((-1 : ℝ) ^ s.1 * convTheta (cylMap w y) s.1) := by
            rw [← mul_assoc, hsq, one_mul]
        _ = _ := by rw [herr]
    have hsub : (n : ℝ) * (∑ s ∈ S, (s.2 : ℝ) * convTheta (cylMap w y) s.1) - φ₀ =
        (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * (-1 : ℝ) ^ s.1 *
          ((cylTuple (w.take s.1)).2.1 : ℝ) * (cylMap w y - cylMap w 0) := by
      dsimp only [φ₀]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun s hs => by rw [hterm s hs]; ring
    have hdist : |cylMap w y - cylMap w 0| ≤ 1 / ((cylTuple w).2.1 : ℝ) ^ 2 := by
      have h := cylMap_sub_abs hw hy.1.le le_rfl
      exact h.trans (by
        rw [sub_zero, abs_of_pos hy.1]
        exact div_le_div_of_nonneg_right hy.2.le (sq_nonneg _))
    rw [hsub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) * |∑ s ∈ S, (s.2 : ℝ) * (-1 : ℝ) ^ s.1 * ((cylTuple (w.take s.1)).2.1 : ℝ) * (cylMap w y - cylMap w 0)|
        ≤ (n : ℝ) * ∑ s ∈ S, |(s.2 : ℝ) * (-1 : ℝ) ^ s.1 * ((cylTuple (w.take s.1)).2.1 : ℝ) * (cylMap w y - cylMap w 0)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)
      _ = (n : ℝ) * (∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.take s.1)).2.1 : ℝ)) * |cylMap w y - cylMap w 0| := by
          rw [mul_assoc, Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          have hqn : (0 : ℝ) ≤ ((cylTuple (w.take s.1)).2.1 : ℝ) := Nat.cast_nonneg _
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg hqn]
      _ ≤ (n : ℝ) * (∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.take s.1)).2.1 : ℝ)) * (1 / ((cylTuple w).2.1 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hdist (mul_nonneg (Nat.cast_nonneg n)
            (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)))
      _ = _ := by ring
  have peel_osc_cyl_high {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
      (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < w.length)
      (h : ℝ → ℝ) (hh : Measurable h) (hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
      (hh1 : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ 1)
      (G₁ : ℕ) {η : ℝ} (hη : 0 < η)
      (hG₁ : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
      (hhigh : (n : ℝ) * (∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.take s.1)).2.1 : ℝ)) /
        ((cylTuple w).2.1 : ℝ) ^ 2 ≤ η) :
      ‖(∫ α in cylSet w, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
          ((h (gaussMap^[w.length + G₁] α) : ℂ) - ((∫ x, h x ∂gaussMeasure : ℝ) : ℂ)))‖ ≤
        (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) *
          (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure := by
    set φ₀ : ℝ := (n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * (-1 : ℝ) ^ s.1 *
      (((cylTuple (w.take s.1)).2.1 : ℝ) * cylMap w 0 - ((cylTuple (w.take s.1)).1 : ℝ))
    set μh : ℝ := ∫ x, h x ∂gaussMeasure
    have hμh_nn : 0 ≤ μh := integral_nonneg_of_ae (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact hh0 x (Ioo_subset_Icc_self hx))
    have hμh_le : μh ≤ 1 := by
      calc μh ≤ ∫ _, (1 : ℝ) ∂gaussMeasure := integral_mono_ae
            (Integrable.of_bound hh.aestronglyMeasurable 1 (by
              filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
              rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x (Ioo_subset_Icc_self hx))]; exact hh1 x (Ioo_subset_Icc_self hx)))
            (integrable_const 1)
            (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact hh1 x (Ioo_subset_Icc_self hx))
        _ = 1 := by simp
    have hae_var : ∀ᵐ α ∂(volume.restrict (cylSet w)),
        ‖eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) - eChar 1 φ₀‖ ≤ 2 * Real.pi * η := by
      have hq_null : ∀ᵐ α ∂(volume.restrict (cylSet w)), Irrational α := by
        rw [ae_iff]
        have hq : {x : ℝ | ¬Irrational x} = Set.range ((↑) : ℚ → ℝ) := by ext x; simp [Irrational]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
          (by rw [hq]; exact (Set.countable_range _).measure_zero volume))
      filter_upwards [ae_restrict_mem (measurableSet_cylSet hw), hq_null] with α hα hαi
      rcases hα with ⟨y, hy, rfl⟩
      have hyi : Irrational y := by
        by_contra hyr
        rcases Set.mem_range.mp (show y ∈ Set.range ((↑) : ℚ → ℝ) by simpa [Irrational] using hyr) with ⟨q, rfl⟩
        rcases hct : cylTuple w with ⟨p, Q, p', Q'⟩
        have hmem : cylMap w (q : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) :=
          ⟨((p : ℚ) + (p' : ℚ) * q) / ((Q : ℚ) + (Q' : ℚ) * q), by simp [cylMap, hct]⟩
        exact hαi (by simpa [Irrational] using hmem)
      exact (eChar_sub_norm_le _ _).trans (mul_le_mul_of_nonneg_left
        ((phase_cylMap_variation_le hw n S hS hy hyi).trans hhigh) (by positivity))
    have hm_ph : Measurable (fun α : ℝ => eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)) :=
      (eChar_continuous 1).measurable.comp (measurable_const.mul
        (Finset.measurable_sum S fun s _ => measurable_const.mul (measurable_convTheta s.1)))
    have hm_hm : Measurable (fun α : ℝ => h (gaussMap^[w.length + G₁] α) - μh) :=
      (hh.comp (measurable_gaussMap.iterate (w.length + G₁))).sub measurable_const
    have hfin : IsFiniteMeasure (volume.restrict (cylSet w)) := ⟨by
      simp only [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr (volume_cylSet_ne_top hw)⟩
    have hgm_mem : ∀ α ∈ Ioo (0 : ℝ) 1, gaussMap^[w.length + G₁] α ∈ Icc (0 : ℝ) 1 := fun α hα01 => by
      cases hlen : w.length + G₁ with
      | zero => exact Ioo_subset_Icc_self hα01
      | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hint1 : Integrable (fun α => eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
        ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))) (volume.restrict (cylSet w)) :=
      Integrable.of_bound
        (show Measurable (fun α => eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
          ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))) from
          hm_ph.mul ((Complex.measurable_ofReal.comp (hh.comp (measurable_gaussMap.iterate (w.length + G₁)))).sub
            measurable_const)).aestronglyMeasurable 2 (by
        filter_upwards [ae_restrict_mem (measurableSet_cylSet hw)] with α hα
        have hgα := hgm_mem α (cylSet_subset_Ioo hw hα)
        rw [norm_mul, eChar_norm, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hh0 _ hgα), abs_of_nonneg hμh_nn]; linarith [hh1 _ hgα]))
    have hint2 : Integrable (fun α => eChar 1 φ₀ *
        ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))) (volume.restrict (cylSet w)) :=
      Integrable.of_bound
        (show Measurable (fun α => eChar 1 φ₀ * ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))) from
          measurable_const.mul ((Complex.measurable_ofReal.comp (hh.comp (measurable_gaussMap.iterate (w.length + G₁)))).sub
            measurable_const)).aestronglyMeasurable 2 (by
        filter_upwards [ae_restrict_mem (measurableSet_cylSet hw)] with α hα
        have hgα := hgm_mem α (cylSet_subset_Ioo hw hα)
        rw [norm_mul, eChar_norm, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hh0 _ hgα), abs_of_nonneg hμh_nn]; linarith [hh1 _ hgα]))
    have hsplit : ∫ α in cylSet w, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
          ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ)) =
        (∫ α in cylSet w, (eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) - eChar 1 φ₀) *
          ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))) +
        eChar 1 φ₀ * ∫ α in cylSet w, ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ)) := by
      have hsub1 : Integrable (fun α => (eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) - eChar 1 φ₀) *
          ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))) (volume.restrict (cylSet w)) :=
        (hint1.sub hint2).congr (Eventually.of_forall fun α => by dsimp only [Pi.sub_apply]; ring)
      rw [← integral_const_mul, ← integral_add hsub1 hint2]
      exact integral_congr_ae (Eventually.of_forall fun α => by ring)
    rw [hsplit]
    have hbd1 : ‖∫ α in cylSet w, (eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) - eChar 1 φ₀) *
          ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))‖ ≤
        6 * Real.pi * η * (volume (cylSet w)).toReal * μh := by
      have habs_int : Integrable (fun α => |h (gaussMap^[w.length + G₁] α) - μh|) (volume.restrict (cylSet w)) :=
        Integrable.of_bound hm_hm.abs.aestronglyMeasurable 2 (by
          filter_upwards [ae_restrict_mem (measurableSet_cylSet hw)] with α hα
          have hgα := hgm_mem α (cylSet_subset_Ioo hw hα)
          rw [Real.norm_eq_abs, abs_abs]
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hh0 _ hgα), abs_of_nonneg hμh_nn]; linarith [hh1 _ hgα]))
      have hsub1 : Integrable (fun α => (eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) - eChar 1 φ₀) *
          ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))) (volume.restrict (cylSet w)) :=
        (hint1.sub hint2).congr (Eventually.of_forall fun α => by dsimp only [Pi.sub_apply]; ring)
      have hlhs : ‖∫ α in cylSet w, (eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) - eChar 1 φ₀) *
          ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))‖ ≤
          (2 * Real.pi * η) * ∫ α in cylSet w, |h (gaussMap^[w.length + G₁] α) - μh| := by
        calc _ ≤ ∫ α in cylSet w, ‖(eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) - eChar 1 φ₀) *
              ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ α in cylSet w, (2 * Real.pi * η) * |h (gaussMap^[w.length + G₁] α) - μh| := by
              refine integral_mono_ae hsub1.norm (habs_int.const_mul _) ?_
              filter_upwards [hae_var] with α hv
              rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
          _ = _ := integral_const_mul _ _
      have htri : ∫ α in cylSet w, |h (gaussMap^[w.length + G₁] α) - μh| ≤
          (∫ α in cylSet w, h (gaussMap^[w.length + G₁] α)) + (volume (cylSet w)).toReal * μh := by
        have hi_h : Integrable (fun α => h (gaussMap^[w.length + G₁] α)) (volume.restrict (cylSet w)) :=
          Integrable.of_bound (hh.comp (measurable_gaussMap.iterate (w.length + G₁))).aestronglyMeasurable 1 (by
            filter_upwards [ae_restrict_mem (measurableSet_cylSet hw)] with α hα
            have hgα := hgm_mem α (cylSet_subset_Ioo hw hα)
            rw [Real.norm_eq_abs, abs_of_nonneg (hh0 _ hgα)]; exact hh1 _ hgα)
        calc _ ≤ ∫ α in cylSet w, (h (gaussMap^[w.length + G₁] α) + μh) :=
              integral_mono_ae habs_int (hi_h.add (integrable_const μh)) (by
                filter_upwards [ae_restrict_mem (measurableSet_cylSet hw)] with α hα
                have hgα := hgm_mem α (cylSet_subset_Ioo hw hα)
                exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hh0 _ hgα), abs_of_nonneg hμh_nn]))
          _ = (∫ α in cylSet w, h (gaussMap^[w.length + G₁] α)) + (volume (cylSet w)).toReal * μh := by
              rw [integral_add hi_h (integrable_const μh), setIntegral_const, smul_eq_mul]; rfl
      have hpsi := (psi_mixing_cyl_vol hw hh zero_le_one
        (fun x hx => by rw [abs_of_nonneg (hh0 x hx)]; exact hh1 x hx) G₁)
      have habs_μ : ∫ x, |h x| ∂gaussMeasure = μh := integral_congr_ae (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact abs_of_nonneg (hh0 x (Ioo_subset_Icc_self hx)))
      rw [habs_μ] at hpsi
      have hhi_h : ∫ α in cylSet w, h (gaussMap^[w.length + G₁] α) ≤
          (1 + gaussMixC * gaussMixRho ^ G₁) * (volume (cylSet w)).toReal * μh := by
        linarith [(abs_le.mp hpsi).2]
      have hZμ_nn : 0 ≤ (volume (cylSet w)).toReal * μh := mul_nonneg ENNReal.toReal_nonneg hμh_nn
      have h2pi_nn : 0 ≤ 2 * Real.pi * η := by positivity
      calc ‖∫ α in cylSet w, _‖ ≤ (2 * Real.pi * η) * ∫ α in cylSet w, |h (gaussMap^[w.length + G₁] α) - μh| := hlhs
        _ ≤ (2 * Real.pi * η) * ((1 + gaussMixC * gaussMixRho ^ G₁) * (volume (cylSet w)).toReal * μh +
              (volume (cylSet w)).toReal * μh) := mul_le_mul_of_nonneg_left (htri.trans (add_le_add_left hhi_h _)) h2pi_nn
        _ ≤ (2 * Real.pi * η) * (3 * ((volume (cylSet w)).toReal * μh)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) h2pi_nn
        _ = 6 * Real.pi * η * (volume (cylSet w)).toReal * μh := by ring
    have hbd2 : ‖eChar 1 φ₀ * ∫ α in cylSet w, ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))‖ ≤
        gaussMixC * gaussMixRho ^ G₁ * (volume (cylSet w)).toReal * μh := by
      rw [norm_mul, eChar_norm, one_mul]
      have heq_r : (∫ α in cylSet w, ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))) =
          (((∫ α in cylSet w, h (gaussMap^[w.length + G₁] α)) - (volume (cylSet w)).toReal * μh : ℝ) : ℂ) := by
        have hi_h : Integrable (fun α => h (gaussMap^[w.length + G₁] α)) (volume.restrict (cylSet w)) :=
          Integrable.of_bound (hh.comp (measurable_gaussMap.iterate (w.length + G₁))).aestronglyMeasurable 1 (by
            filter_upwards [ae_restrict_mem (measurableSet_cylSet hw)] with α hα
            have hgα := hgm_mem α (cylSet_subset_Ioo hw hα)
            rw [Real.norm_eq_abs, abs_of_nonneg (hh0 _ hgα)]; exact hh1 _ hgα)
        have hcast : (fun α => ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ))) =
            fun α => ((h (gaussMap^[w.length + G₁] α) - μh : ℝ) : ℂ) := funext fun _ => by push_cast; rfl
        rw [hcast]
        have hof : ∫ α in cylSet w, ((h (gaussMap^[w.length + G₁] α) - μh : ℝ) : ℂ) =
            ((∫ α in cylSet w, (h (gaussMap^[w.length + G₁] α) - μh) : ℝ) : ℂ) :=
          integral_ofReal (μ := volume.restrict (cylSet w))
        rw [hof, integral_sub hi_h (integrable_const μh), setIntegral_const, smul_eq_mul]; rfl
      rw [heq_r, Complex.norm_real, Real.norm_eq_abs]
      have hpsi := psi_mixing_cyl_vol hw hh zero_le_one
        (fun x hx => by rw [abs_of_nonneg (hh0 x hx)]; exact hh1 x hx) G₁
      have habs_μ : ∫ x, |h x| ∂gaussMeasure = μh := integral_congr_ae (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact abs_of_nonneg (hh0 x (Ioo_subset_Icc_self hx)))
      rwa [habs_μ] at hpsi
    have hadd := (norm_add_le
      (∫ α in cylSet w, (eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) - eChar 1 φ₀) *
        ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ)))
      (eChar 1 φ₀ * ∫ α in cylSet w, ((h (gaussMap^[w.length + G₁] α) : ℂ) - (μh : ℂ)))).trans
      (add_le_add hbd1 hbd2)
    linarith
  have cylSet_append_Ioo_eq {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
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
  have cylMap_append_eq {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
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
  have peel_osc_cyl_low {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (hne : w ≠ [])
      (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < w.length)
      (Λ : ℤ)
      (hΛ : Λ = ∑ s ∈ S, (-1 : ℤ) ^ (s.1 + w.length) * s.2 * ((cylTuple (w.take s.1)).2.1 : ℤ))
      (hn : 0 < n) (hΛ_ne : Λ ≠ 0)
      (G₁ B_v : ℕ) (_hBv : 1 ≤ B_v)
      {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
      ‖∫ α in cylSet w, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
          ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[w.length + G₁] α) : ℂ)‖ ≤
        4 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * |(Λ : ℝ)|) +
          ∑ t ∈ Finset.range G₁, (volume.restrict (cylSet w)).real {α | (B_v : ℝ) < (cfDigit α (w.length + t) : ℝ)} := by
    let V : Finset (List ℕ) :=
      (Fintype.piFinset fun _ : Fin G₁ => Finset.Icc 1 B_v).image List.ofFn
    have hV_card : V.card ≤ B_v ^ G₁ := by
      calc V.card ≤ (Fintype.piFinset fun _ : Fin G₁ => Finset.Icc 1 B_v).card := Finset.card_image_le
        _ = ∏ _ : Fin G₁, (Finset.Icc 1 B_v).card := Fintype.card_piFinset _
        _ = B_v ^ G₁ := by simp [Nat.card_Icc]
    have hV_len : ∀ v ∈ V, v.length = G₁ := fun v hv => by
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hv; simp
    have hV_pos : ∀ v ∈ V, ∀ d ∈ v, 1 ≤ d := fun v hv d hd => by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)).1
    have hV_le : ∀ v ∈ V, ∀ d ∈ v, d ≤ B_v := fun v hv d hd => by
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)).2
    let bad : Set ℝ := ⋃ t ∈ Finset.range G₁, {α | (B_v : ℝ) < (cfDigit α (w.length + t) : ℝ)}
    have hbad_m : MeasurableSet bad :=
      Finset.measurableSet_biUnion _ fun t _ =>
        measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
          (measurable_cfDigit (w.length + t)))
    have hgood_eq : ∀ᵐ α ∂(volume.restrict (cylSet w)),
        α ∈ badᶜ ↔ α ∈ ⋃ v ∈ V, cylSet (w ++ v) := by
      have hq_null : ∀ᵐ α ∂(volume.restrict (cylSet w)), Irrational α := by
        rw [ae_iff]
        have hq : {x : ℝ | ¬Irrational x} = Set.range ((↑) : ℚ → ℝ) := by ext x; simp [Irrational]
        exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
          (by rw [hq]; exact (Set.countable_range _).measure_zero volume))
      filter_upwards [ae_restrict_mem (measurableSet_cylSet hw), hq_null] with α hα hαi
      have hα01 := cylSet_subset_Ioo hw hα
      have hdw := (mem_cylSet_iff_digits hw hα01.1 hα01.2 hαi).mp hα
      constructor
      · intro hnb
        refine Set.mem_biUnion (x := List.ofFn fun i : Fin G₁ => cfDigit α (w.length + i.1)) ?_ ?_
        · refine Finset.mem_image.mpr ⟨fun i : Fin G₁ => cfDigit α (w.length + i.1),
            Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨cfDigit_pos hα01.1 hα01.2 hαi _, ?_⟩, rfl⟩
          have h1 : ¬((B_v : ℝ) < (cfDigit α (w.length + i.1) : ℝ)) := fun hgt =>
            hnb (Set.mem_biUnion (Finset.mem_range.mpr i.2) hgt)
          exact_mod_cast le_of_not_gt h1
        · have hpos_wv : ∀ d ∈ w ++ List.ofFn fun i : Fin G₁ => cfDigit α (w.length + i.1), 1 ≤ d := fun d hd => by
            rcases List.mem_append.mp hd with h | h
            · exact hw d h
            · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h; exact cfDigit_pos hα01.1 hα01.2 hαi _
          refine (mem_cylSet_iff_digits hpos_wv hα01.1 hα01.2 hαi).mpr fun i => ?_
          by_cases hlt : i.1 < w.length
          · rw [List.get_eq_getElem, List.getElem_append_left hlt]; exact hdw ⟨i.1, hlt⟩
          · have hi' : i.1 - w.length < G₁ := by have := i.2; simp at this; omega
            rw [List.get_eq_getElem, List.getElem_append_right (le_of_not_gt hlt), List.getElem_ofFn]
            dsimp only; congr 1; omega
      · rintro hmem hbad
        obtain ⟨v, hv, hαv⟩ := Set.mem_iUnion₂.mp hmem
        obtain ⟨t, ht, hgt⟩ := Set.mem_iUnion₂.mp hbad
        have hpos_wv : ∀ d ∈ w ++ v, 1 ≤ d := fun d hd => by
          rcases List.mem_append.mp hd with h | h; exact hw d h; exact hV_pos v hv d h
        have hdv := (mem_cylSet_iff_digits hpos_wv hα01.1 hα01.2 hαi).mp hαv
        have hlt_t : w.length + t < (w ++ v).length := by simp [hV_len v hv, Finset.mem_range.mp ht]
        have hdig_eq := hdv ⟨w.length + t, hlt_t⟩
        rw [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)] at hdig_eq
        have hle_d : cfDigit α (w.length + t) ≤ B_v := by
          rw [hdig_eq]; exact hV_le v hv _ (List.getElem_mem _)
        have hle_r : (cfDigit α (w.length + t) : ℝ) ≤ (B_v : ℝ) := by exact_mod_cast hle_d
        have hgt_r : (B_v : ℝ) < (cfDigit α (w.length + t) : ℝ) := hgt
        linarith
    have hdisj : Set.PairwiseDisjoint (V : Set (List ℕ)) (fun v => cylSet (w ++ v)) := fun u hu v hv hne =>
      cylSet_disjoint_of_ne
        (fun d hd => by rcases List.mem_append.mp hd with h | h; exact hw d h; exact hV_pos u hu d h)
        (fun d hd => by rcases List.mem_append.mp hd with h | h; exact hw d h; exact hV_pos v hv d h)
        (by simp [hV_len u hu, hV_len v hv]) (fun heq => hne (List.append_cancel_left heq))
    let F : ℝ → ℂ := fun α => eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
      ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[w.length + G₁] α) : ℂ)
    have hF_m : Measurable F :=
      ((eChar_continuous 1).measurable.comp (measurable_const.mul
        (Finset.measurable_sum S fun s _ => measurable_const.mul (measurable_convTheta s.1)))).mul
        (show Measurable (fun α => (Ioo a b).indicator (fun _ => (1 : ℂ)) (gaussMap^[w.length + G₁] α)) from
          (measurable_const.indicator measurableSet_Ioo).comp (measurable_gaussMap.iterate (w.length + G₁)))
    have hF_bd : ∀ α, ‖F α‖ ≤ 1 := fun α => by
      dsimp [F]; rw [norm_mul, eChar_norm, one_mul]
      by_cases h : gaussMap^[w.length + G₁] α ∈ Ioo a b <;> simp [Set.indicator, h]
    have hfin : IsFiniteMeasure (volume.restrict (cylSet w)) := ⟨by
      simp only [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (volume_cylSet_ne_top hw)⟩
    have hF_int : Integrable F (volume.restrict (cylSet w)) :=
      Integrable.of_bound hF_m.aestronglyMeasurable 1 (Eventually.of_forall hF_bd)
    have hF_ion : IntegrableOn F (cylSet w) volume := hF_int
    have hgood_split : ∫ α in cylSet w, F α =
        (∑ v ∈ V, ∫ α in cylSet (w ++ v), F α) + ∫ α in cylSet w ∩ bad, F α := by
      have hsub : ∀ v ∈ V, cylSet (w ++ v) ⊆ cylSet w := fun v hv α ⟨y, hy, heq⟩ => by
        have hv_pos := hV_pos v hv
        exact ⟨cylMap v y, cylMap_mem_Ioo hv_pos hy, (cylMap_append_eq hw hv_pos hy.1.le).symm.trans heq⟩
      have heq1 : ∫ α in cylSet w, F α =
          (∫ α in cylSet w ∩ badᶜ, F α) + ∫ α in cylSet w ∩ bad, F α := by
        have hd : Disjoint (cylSet w ∩ badᶜ) (cylSet w ∩ bad) :=
          Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
        have hcov : (cylSet w ∩ badᶜ) ∪ (cylSet w ∩ bad) = cylSet w := by
          rw [← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ]
        rw [← setIntegral_union hd ((measurableSet_cylSet hw).inter hbad_m)
          (hF_ion.mono_set Set.inter_subset_left) (hF_ion.mono_set Set.inter_subset_left), hcov]
      rw [heq1]; congr 1
      have heq2 : (cylSet w ∩ badᶜ : Set ℝ) =ᵐ[volume] ⋃ v ∈ V, cylSet (w ++ v) := by
        have hae' : ∀ᵐ α : ℝ ∂volume, α ∈ cylSet w → (α ∈ badᶜ ↔ α ∈ ⋃ v ∈ V, cylSet (w ++ v)) :=
          (ae_restrict_iff' (measurableSet_cylSet hw)).mp hgood_eq
        filter_upwards [hae'] with α hα
        exact propext ⟨fun ⟨hm, hb⟩ => (hα hm).mp hb,
          fun hu => by
            obtain ⟨v, hv, hαv⟩ := Set.mem_iUnion₂.mp hu
            exact ⟨hsub v hv hαv, (hα (hsub v hv hαv)).mpr hu⟩⟩
      rw [setIntegral_congr_set heq2,
        integral_biUnion_finset V (fun v hv => measurableSet_cylSet fun d hd => by
          rcases List.mem_append.mp hd with h | h; exact hw d h; exact hV_pos v hv d h) hdisj
          fun v hv => hF_ion.mono_set (hsub v hv)]
    rw [hgood_split]
    have hosc_sum : ‖∑ v ∈ V, ∫ α in cylSet (w ++ v), F α‖ ≤ 4 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * |(Λ : ℝ)|) := by
      have heach : ∀ v ∈ V, ‖∫ α in cylSet (w ++ v), F α‖ ≤ 4 / ((n : ℝ) * |(Λ : ℝ)|) := fun v hv => by
        have hwv_pos : ∀ d ∈ w ++ v, 1 ≤ d := fun d hd => by
          rcases List.mem_append.mp hd with h | h; exact hw d h; exact hV_pos v hv d h
        have hwv_len : (w ++ v).length = w.length + G₁ := by simp [hV_len v hv]
        have hset_eq : ∫ α in cylSet (w ++ v), F α =
            ∫ α in cylMap (w ++ v) '' Ioo a b,
              Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)) := by
          have hm_pre : MeasurableSet (gaussMap^[(w ++ v).length] ⁻¹' Ioo a b) :=
            measurableSet_Ioo.preimage (measurable_gaussMap.iterate (w ++ v).length)
          rw [← cylSet_append_Ioo_eq hwv_pos ha0 hb1,
            ← integral_indicator ((measurableSet_cylSet hwv_pos).inter hm_pre),
            ← integral_indicator (measurableSet_cylSet hwv_pos)]
          refine integral_congr_ae (Eventually.of_forall fun α => ?_)
          by_cases h1 : α ∈ cylSet (w ++ v)
          · by_cases h2 : gaussMap^[(w ++ v).length] α ∈ Ioo a b
            · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show α ∈ cylSet (w ++ v) ∩ _ from ⟨h1, h2⟩)]
              dsimp only [F, eChar]; rw [← hwv_len, Set.indicator_of_mem h2]; push_cast; ring_nf
            · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (show α ∉ cylSet (w ++ v) ∩ _ from fun h => h2 h.2)]
              dsimp only [F]; rw [← hwv_len, Set.indicator_of_notMem h2]; simp
          · simp [Set.indicator_of_notMem h1,
              Set.indicator_of_notMem (show α ∉ cylSet (w ++ v) ∩ _ from fun h => h1 h.1)]
        rw [hset_eq]
        let Λ' : ℤ := (-1 : ℤ) ^ G₁ * Λ
        have hΛ'_eq : Λ' = ∑ s ∈ S, (-1 : ℤ) ^ (s.1 + (w ++ v).length) * s.2 *
            ((cylTuple ((w ++ v).take s.1)).2.1 : ℤ) := by
          dsimp only [Λ']; rw [hΛ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [hwv_len, List.take_append_of_le_length (hS s hs).le,
            show s.1 + (w.length + G₁) = G₁ + (s.1 + w.length) by ring, pow_add]; ring
        have hΛ'_ne : Λ' ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hΛ_ne
        have hΛ'_abs : |(Λ' : ℝ)| = |(Λ : ℝ)| := by
          dsimp only [Λ']; push_cast; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hb := cf_gold_osc_bound_sub hwv_pos (by simp [hne]) ha0 hab hb1 n S
          (fun s hs => by rw [hwv_len]; have := hS s hs; omega) Λ' hΛ'_eq hn hΛ'_ne
        rwa [hΛ'_abs] at hb
      calc ‖∑ v ∈ V, ∫ α in cylSet (w ++ v), F α‖
          ≤ ∑ v ∈ V, ‖∫ α in cylSet (w ++ v), F α‖ := norm_sum_le _ _
        _ ≤ ∑ _v ∈ V, (4 / ((n : ℝ) * |(Λ : ℝ)|)) := Finset.sum_le_sum heach
        _ = (V.card : ℝ) * (4 / ((n : ℝ) * |(Λ : ℝ)|)) := by simp
        _ ≤ (B_v : ℝ) ^ G₁ * (4 / ((n : ℝ) * |(Λ : ℝ)|)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hV_card) (by positivity)
        _ = 4 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * |(Λ : ℝ)|) := by ring
    have hbad_bd : ‖∫ α in cylSet w ∩ bad, F α‖ ≤
        ∑ t ∈ Finset.range G₁, (volume.restrict (cylSet w)).real {α | (B_v : ℝ) < (cfDigit α (w.length + t) : ℝ)} := by
      have hfin_b : IsFiniteMeasure (volume.restrict (cylSet w ∩ bad)) := ⟨by
        simp only [Measure.restrict_apply_univ]
        exact (measure_mono Set.inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr (volume_cylSet_ne_top hw))⟩
      calc ‖∫ α in cylSet w ∩ bad, F α‖
          ≤ ∫ α in cylSet w ∩ bad, ‖F α‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in cylSet w ∩ bad, (1 : ℝ) := integral_mono_ae
            (hF_ion.mono_set Set.inter_subset_left).norm (integrable_const 1)
            (Eventually.of_forall hF_bd)
        _ = (volume.restrict (cylSet w)).real bad := by
            rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, measureReal_def,
              Measure.restrict_apply hbad_m, Set.inter_comm]
        _ ≤ _ := measureReal_biUnion_finset_le _ _
    exact (norm_add_le _ _).trans (add_le_add hosc_sum hbad_bd)
  have huge_digits_prob {δ : ℝ} (hδ : 0 < δ) :
      ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          (⋃ j ∈ Finset.range (rLow n + 1), {α | M * Real.log (n : ℝ) < (cfDigit α j : ℝ)}) < δ := by
    set cKL := Real.pi ^ 2 / (12 * Real.log 2)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hcKL : 0 < cKL := by positivity
    refine ⟨max 1 (4 * cKL⁻¹ * Real.exp 2 / (Real.log 2 * δ) + 1), le_max_left _ _, ?_⟩
    set M := max 1 (4 * cKL⁻¹ * Real.exp 2 / (Real.log 2 * δ) + 1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_gt : 4 * cKL⁻¹ * Real.exp 2 / (Real.log 2 * δ) < M := by
      have := le_max_right 1 (4 * cKL⁻¹ * Real.exp 2 / (Real.log 2 * δ) + 1); linarith
    have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog_top.eventually_ge_atTop (max 1 cKL)] with n hn
    set x := Real.log (n : ℝ)
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hn
    have hxc : cKL ≤ x := (le_max_right _ _).trans hn
    have hrl_le : ((rLow n + 1 : ℕ) : ℝ) ≤ 2 * cKL⁻¹ * x := by
      have hfl : (rLow n : ℝ) ≤ cKL⁻¹ * x := by
        unfold rLow; rw [show cKL⁻¹ = 12 * Real.log 2 / Real.pi ^ 2 by dsimp [cKL]; field_simp [hlog2.ne']]
        exact (Nat.floor_le (by
          have hpos : 0 ≤ x - x ^ (3 / 4 : ℝ) := by
            have : x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            rw [Real.rpow_one] at this; linarith
          positivity)).trans (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg (by linarith : 0 ≤ x) (3/4:ℝ)]) (by positivity))
      have h1_le : 1 ≤ cKL⁻¹ * x := by
        calc (1 : ℝ) = cKL⁻¹ * cKL := (inv_mul_cancel₀ hcKL.ne').symm
          _ ≤ cKL⁻¹ * x := mul_le_mul_of_nonneg_left hxc (inv_pos.mpr hcKL).le
      push_cast; linarith
    calc (volume.restrict (Ioo (0 : ℝ) 1)).real
            (⋃ j ∈ Finset.range (rLow n + 1), {α | M * x < (cfDigit α j : ℝ)})
        ≤ ∑ j ∈ Finset.range (rLow n + 1), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | M * x < (cfDigit α j : ℝ)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range (rLow n + 1), (Real.exp 2 / (Real.log 2 * (M * x))) :=
          Finset.sum_le_sum fun j _ => volume_digit_gt j (by nlinarith)
      _ = ((rLow n + 1 : ℕ) : ℝ) * (Real.exp 2 / (Real.log 2 * (M * x))) := by simp
      _ ≤ (2 * cKL⁻¹ * x) * (Real.exp 2 / (Real.log 2 * (M * x))) :=
          mul_le_mul_of_nonneg_right hrl_le (by positivity)
      _ = 2 * cKL⁻¹ * Real.exp 2 / (Real.log 2 * M) := by field_simp [hlog2.ne', (by linarith : x ≠ 0), (by linarith : M ≠ 0)]
      _ < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ (by positivity : 0 < Real.log 2 * δ)).mp hM_gt
          nlinarith [Real.exp_pos 2, inv_pos.mpr hcKL]
  refine ⟨phase_cylMap_variation_le, peel_osc_cyl_high, cylSet_append_Ioo_eq, cylMap_append_eq, peel_osc_cyl_low, huge_digits_prob⟩

set_option maxHeartbeats 8000000 in
lemma poisson_peel_bundle :
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  let sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
  let recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
  let recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
  let recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
  let recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
  let gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
  let gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
  let gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
  let cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
    let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
  let cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
  let cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
  let transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
  let gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
  let renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
  let gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
  let gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
  let InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
  let gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
  let cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
  let truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
  let eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  let fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
  let fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
  let periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
  let badRatioSet : ℕ → ℕ → ℕ → ℝ → Set ℝ := fun j K B₀ δ' =>
    {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ ((B₀ : ℝ) < (cfDigit α (j - 1) : ℝ) ∨
      ∃ k₁ k₂ : ℤ, (k₁ ≠ 0 ∨ k₂ ≠ 0) ∧ |k₁| ≤ K ∧ |k₂| ≤ K ∧
        |(k₂ : ℝ) * (convQ α j : ℝ) - (k₁ : ℝ) * Nat.cast (convQPrev α j)| < δ' * (convQ α j : ℝ))}
  let rLow : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  let rHigh : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  (∀ (m : ℕ), ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∃ w : List ℕ, w.length = m ∧ (∀ d ∈ w, 1 ≤ d) ∧ α ∈ cylSet w) ∧
  (∀ (m : ℕ), ∑' w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, (volume (cylSet w.1)).toReal = 1) ∧
  (∀ {u : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) {k : ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
    (F : Finset (List ℕ)) (hF_len : ∀ v ∈ F, v.length = k) (hF_pos : ∀ v ∈ F, ∀ d ∈ v, 1 ≤ d)
    (hF_q : ∀ v ∈ F, ((cylTuple (u ++ v)).2.1 : ℝ) ≤ Q), (F.card : ℝ) ≤ 2 * Q ^ 2 * (volume (cylSet u)).toReal) ∧
  (∀ᵐ α : ℝ ∂volume, Irrational α) ∧
  (∀ {m : ℕ} (_hm : 1 ≤ m) {n : ℕ} (hn : 0 < n) {Q : ℝ} (hQ : 1 ≤ Q)
    (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < m) (k_top : ℤ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (weight_fn : ℝ → ℂ) (hw_meas : Measurable weight_fn)
    (hw_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖weight_fn α‖ ≤ 1)
    (hw_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ α ∈ cylSet w, weight_fn α = c)
    (hΛ_lb : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ((cylTuple w).2.1 : ℝ) / 2 ≤
        |((∑ s ∈ S, (-1 : ℤ) ^ (s.1 + m) * s.2 * ((cylTuple (w.take s.1)).2.1 : ℤ) +
          k_top * ((cylTuple w).2.1 : ℤ) : ℤ) : ℝ)|), ‖∫ α in Ioo (0 : ℝ) 1,
        (if (convQ α m : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        weight_fn α *
        eChar 1 ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) + (k_top : ℝ) * convTheta α m)) *
        ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[m] α) : ℂ)‖ ≤
      128 * Q / (n : ℝ)) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog eChar fcoeff fejerKernel periodicBump badRatioSet rLow rHigh
  obtain ⟨_, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1, _, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_13, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle
  have cfDigit_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1
  have conv_error : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, (convQ α j : ℝ) * α - (convP α j : ℝ) = (-1 : ℝ) ^ j * convTheta α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_13
  obtain ⟨_, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_10, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_14, _, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26, _, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_38, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0
  have cylTuple_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    let (p, q, p', q') := cylTuple w
    0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q') := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9
  have cylTuple_det : ∀ w : List ℕ,
    let (p, q, p', q') := cylTuple w
    (p : ℤ) * q' - (p' : ℤ) * q = (-1 : ℤ) ^ (w.length + 1) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_10
  have cylMap_mem_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1), cylMap w y ∈ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_14
  have measurable_gaussMap : Measurable gaussMap := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26
  have osc_cyl_ibp : ∀ {a b q₁ q₀ C D : ℝ} (hab : a ≤ b) (hb1 : b ≤ 1)
    (ha0 : 0 ≤ a) (hq₁ : 0 < q₁) (hq₀ : 0 ≤ q₀) (hqle : q₀ ≤ q₁)
    (hΔ : D * q₁ - C * q₀ ≠ 0), ‖∫ y in a..b, ((1 / (q₁ + q₀ * y) ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((C + D * y) / (q₁ + q₀ * y)))‖ ≤
      4 / |D * q₁ - C * q₀| := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_38
  obtain ⟨_, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_6, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_7, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11, _, _, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle
  have measurableSet_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), MeasurableSet (cylSet w) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4
  have cylSet_subset_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5
  have volume_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), (volume (cylSet w)).toReal =
      1 / (((cylTuple w).2.1 : ℝ) * (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ))) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_6
  have cylMap_irrational : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational y), Irrational (cylMap w y) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_7
  have cylMap_cfAlpha_and_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1), gaussMap^[w.length] (cylMap w y) = y ∧
      ∀ i : Fin w.length, cfDigit (cylMap w y) i.1 = w.get i := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8
  have cylTuple_eq_convPair : ∀ {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9
  have cylSet_disjoint_of_ne : ∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂), Disjoint (cylSet w₁) (cylSet w₂) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10
  have mem_cylSet_iff_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), α ∈ cylSet w ↔ ∀ i : Fin w.length, cfDigit α i.1 = w.get i := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle
  have eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0
  have eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_0, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle
  have ae_irrational_Ioo : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational α := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_0
  have measurable_convQ : ∀ (k : ℕ), Measurable (fun α : ℝ => convQ α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3
  have measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  obtain ⟨_, _, _, _, _, _, _, _, _, _t_poisson_core_bundle_9, _t_poisson_core_bundle_10, _t_poisson_core_bundle_11, _t_poisson_core_bundle_12, _, _, _, _, _, _, _⟩ := poisson_core_bundle
  have volume_cylSet_ne_top : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), volume (cylSet w) ≠ ⊤ := _t_poisson_core_bundle_9
  have cyl_mem_of_digits : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), α ∈ cylSet (List.ofFn (fun i : Fin m => cfDigit α i.1)) := _t_poisson_core_bundle_10
  have cyl_sum_inv_q_le : ∀ {m : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (F : Finset (List ℕ))
    (hF_len : ∀ w ∈ F, w.length = m) (hF_pos : ∀ w ∈ F, ∀ d ∈ w, 1 ≤ d)
    (hF_q : ∀ w ∈ F, ((cylTuple w).2.1 : ℝ) ≤ Q), ∑ w ∈ F, (1 : ℝ) / ((cylTuple w).2.1 : ℝ) ≤ 16 * Q := _t_poisson_core_bundle_11
  have cyl_integral_change_var_sub : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (_hb1 : b ≤ 1) {F : ℝ → ℂ}, ‖∫ α in cylMap w '' Ioo a b, F α‖ =
      ‖∫ y in a..b,
        ((1 / (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y) ^ 2 : ℝ) : ℂ) *
          F (cylMap w y)‖ := _t_poisson_core_bundle_12
  have cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
  have cylTuple_cons_eq : ∀ (d : ℕ) (r : List ℕ), cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := fun _ _ => rfl
  obtain ⟨_, _, _t_poisson_tail_bundle_2, _t_poisson_tail_bundle_3, _, _⟩ := poisson_tail_bundle
  have cylSet_append_Ioo_eq : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1), cylSet w ∩ gaussMap^[w.length] ⁻¹' Ioo a b = cylMap w '' Ioo a b := _t_poisson_tail_bundle_2
  have cylMap_append_eq : ∀ {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) {y : ℝ} (hy : 0 ≤ y), cylMap (u ++ v) y = cylMap u (cylMap v y) := _t_poisson_tail_bundle_3
  have ae_partition_cylSet (m : ℕ) :
      ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ∃ w : List ℕ, w.length = m ∧ (∀ d ∈ w, 1 ≤ d) ∧ α ∈ cylSet w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
    refine ⟨List.ofFn fun i : Fin m => cfDigit α i.1, by simp,
      fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hαi i.1,
      cyl_mem_of_digits hα.1 hα.2 hαi m⟩
  have tsum_volume_cylSet_eq_one (m : ℕ) :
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
  have cyl_card_q_le_sub {u : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) {k : ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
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
  have ae_irrational_volume : ∀ᵐ α : ℝ ∂volume, Irrational α := by
    rw [ae_iff]
    have hq : {x : ℝ | ¬Irrational x} = Set.range ((↑) : ℚ → ℝ) := by ext x; simp [Irrational]
    rw [hq]; exact (Set.countable_range _).measure_zero volume
  have osc_phase_top_kill {m : ℕ} (_hm : 1 ≤ m) {n : ℕ} (hn : 0 < n) {Q : ℝ} (hQ : 1 ≤ Q)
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
  refine ⟨ae_partition_cylSet, tsum_volume_cylSet_eq_one, cyl_card_q_le_sub, ae_irrational_volume, osc_phase_top_kill⟩

set_option maxHeartbeats 8000000 in
lemma poisson_reset_bundle :
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  let sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
  let recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
  let recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
  let recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
  let recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
  let gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
  let gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
  let gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
  let cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
    let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
  let cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
  let cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
  let transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
  let gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
  let renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
  let gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
  let gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
  let InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
  let gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
  let cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
  let truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
  let eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  let fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
  let fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
  let periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
  let badRatioSet : ℕ → ℕ → ℕ → ℝ → Set ℝ := fun j K B₀ δ' =>
    {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ ((B₀ : ℝ) < (cfDigit α (j - 1) : ℝ) ∨
      ∃ k₁ k₂ : ℤ, (k₁ ≠ 0 ∨ k₂ ≠ 0) ∧ |k₁| ≤ K ∧ |k₂| ≤ K ∧
        |(k₂ : ℝ) * (convQ α j : ℝ) - (k₁ : ℝ) * Nat.cast (convQPrev α j)| < δ' * (convQ α j : ℝ))}
  let rLow : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  let rHigh : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  (∀ {m i_max G₁ B_v n K_bd : ℕ}
    (him : i_max < m) (hG₁_pos : 1 ≤ G₁) (hBv : 1 ≤ B_v) (hn : 1 ≤ n) (hKbd : 1 ≤ K_bd)
    (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < m)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {η A_scale : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 < A_scale)
    (hG₁ : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
    (weight_fn : ℝ → ℂ) (hw_meas : Measurable weight_fn)
    (hw_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖weight_fn α‖ ≤ 1)
    (hw_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ α ∈ cylSet w, weight_fn α = c)
    (hΛ_lb : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ((cylTuple (w.take i_max)).2.1 : ℝ) / 2 ≤
        |((∑ s ∈ S, (-1 : ℤ) ^ (s.1 + m) * s.2 * ((cylTuple (w.take s.1)).2.1 : ℤ) : ℤ) : ℝ)|)
    (hvar_ub : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.take s.1)).2.1 : ℝ) ≤
        2 * (K_bd : ℝ) * ((cylTuple (w.take i_max)).2.1 : ℝ)),
    let h : ℝ → ℝ := (Ioo a b).indicator (fun _ => (1 : ℝ))
    let μh : ℝ := ∫ x, h x ∂gaussMeasure
    ‖∫ α in Ioo (0 : ℝ) 1,
        weight_fn α * eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
          ((h (gaussMap^[m + G₁] α) : ℂ) - (μh : ℂ))‖ ≤
      16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
        (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
        (1 + Real.exp 2) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
            A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧
            (convQ α m : ℝ) ^ 2 < 2 * (K_bd : ℝ) * (n : ℝ) * (convQ α i_max : ℝ) / η} +
        (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh) ∧
  (∀ {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) (k : ℕ)
    (hk : 2 * k ≤ v.length), 2 ^ k * (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    {B : ℝ} (hB : 1 ≤ B) {i m : ℕ} (him : i ≤ m)
    (hd : ∀ t : ℕ, t < m → (cfDigit α t : ℝ) ≤ B), (convQ α m : ℝ) ≤ (2 * B) ^ (m - i) * (convQ α i : ℝ)) ∧
  ((1 / 8 : ℝ) ≤ ∫ x, (Ioo (0 : ℝ) (1 / 10)).indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure) ∧
  (∀ {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1), ∃ L : ℕ, 1 ≤ L ∧
      ∀ᶠ n : ℕ in atTop,
        (1 / (rLow n : ℝ)) * ∑ j ∈ Finset.Ico L (rLow n),
          (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
              ∀ i ∈ Finset.Ico (j - L) j,
                ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
                   Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))} < δ) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog eChar fcoeff fejerKernel periodicBump badRatioSet rLow rHigh
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_0, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_3, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_5, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_7, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_10, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle
  have cfAlpha_irrational : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < cfAlpha α j ∧ cfAlpha α j < 1 ∧ Irrational (cfAlpha α j) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_0
  have cfDigit_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1
  have convQ_zero : ∀ {α : ℝ}, convQ α 0 = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_3
  have convQ_one : ∀ {α : ℝ}, convQ α 1 = cfDigit α 0 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_5
  have convQ_succ : ∀ {α : ℝ} (j : ℕ), convQ α (j + 1) = cfDigit α j * convQ α j + convQPrev α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_7
  have convQ_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < convQ α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_9
  have convQ_mono : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), convQ α j ≤ convQ α (j + 1) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_10
  obtain ⟨_, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_35, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0
  have gaussMap_iter_eq_cfAlpha : ∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2
  have ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7
  have cylTuple_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    let (p, q, p', q') := cylTuple w
    0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q') := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9
  have measurable_gaussMap : Measurable gaussMap := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26
  have gaussMixRho_pos : 0 < gaussMixRho := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34
  have gaussMixRho_lt_one : gaussMixRho < 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_35
  have gaussMixC_pos : 0 < gaussMixC := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36
  obtain ⟨_, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_13, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_14, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle
  have measurableSet_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), MeasurableSet (cylSet w) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4
  have cylSet_subset_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5
  have cylMap_cfAlpha_and_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1), gaussMap^[w.length] (cylMap w y) = y ∧
      ∀ i : Fin w.length, cfDigit (cylMap w y) i.1 = w.get i := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8
  have cylTuple_eq_convPair : ∀ {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9
  have cylSet_disjoint_of_ne : ∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂), Disjoint (cylSet w₁) (cylSet w₂) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10
  have mem_cylSet_iff_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), α ∈ cylSet w ↔ ∀ i : Fin w.length, cfDigit α i.1 = w.get i := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11
  have psi_mixing_cyl_vol : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ N) (m : ℕ), |(∫ x in cylSet w, h (gaussMap^[w.length + m] x)) -
        (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure| ≤
      gaussMixC * gaussMixRho ^ m * (volume (cylSet w)).toReal * ∫ x, |h x| ∂gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_13
  have vol_cyl_nonneg_bounds : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ N)
    (m : ℕ), Real.exp (-2) * (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure ≤
        ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ∧
      ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ≤
        Real.exp 2 * (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_14
  have volume_digit_gt : ∀ (j : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
      Real.exp 2 / (Real.log 2 * L) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_1, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_13, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle
  have eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0
  have eChar_add : ∀ (k : ℤ) (u v : ℝ), eChar k (u + v) = eChar k u * eChar k v := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_1
  have eChar_zero : ∀ (u : ℝ), eChar 0 u = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_3
  have eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4
  have reset_trig_lower : ∃ (K : ℕ) (c : ℤ → ℂ),
      K = 2000 ∧ c 0 = ((3 / 10 : ℝ) : ℂ) ∧
      (∀ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), ‖c k‖ ≤ 1) ∧
      (∀ t : ℝ, (1 : ℝ) - (if Int.fract t ∈ Icc (4 / 10 : ℝ) (9 / 10) then 1 else 0) ≤
        (21 / 20 : ℝ) - (∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ), c k * eChar k t).re) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_13
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_0, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle
  have ae_irrational_Ioo : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational α := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_0
  have measurable_cfDigit : ∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2
  have measurable_convQ : ∀ (k : ℕ), Measurable (fun α : ℝ => convQ α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3
  have measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  obtain ⟨_, _, _t_poisson_core_bundle_2, _t_poisson_core_bundle_3, _, _, _, _, _t_poisson_core_bundle_8, _t_poisson_core_bundle_9, _t_poisson_core_bundle_10, _, _, _t_poisson_core_bundle_13, _, _t_poisson_core_bundle_15, _, _, _, _t_poisson_core_bundle_19⟩ := poisson_core_bundle
  have cylTuple_q_append_ge : ∀ (u v : List ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d), (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1 := _t_poisson_core_bundle_2
  have cylTuple_q_two_step : ∀ (u : List ℕ) (d₁ d₂ : ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂), 2 * (cylTuple u).2.1 ≤ (cylTuple (u ++ [d₁, d₂])).2.1 := _t_poisson_core_bundle_3
  have convQ_mono_le : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) {a b : ℕ} (hab : a ≤ b), convQ α a ≤ convQ α b := _t_poisson_core_bundle_8
  have volume_cylSet_ne_top : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), volume (cylSet w) ≠ ⊤ := _t_poisson_core_bundle_9
  have cyl_mem_of_digits : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), α ∈ cylSet (List.ofFn (fun i : Fin m => cfDigit α i.1)) := _t_poisson_core_bundle_10
  have cf_gold_osc_bound_sub : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (_hne : w ≠ [])
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, p.1 < w.length)
    (Λ : ℤ)
    (hΛ : Λ = ∑ p ∈ S, (-1 : ℤ) ^ (p.1 + w.length) * p.2 * ((cylTuple (w.take p.1)).2.1 : ℤ))
    (hn : 0 < n) (hΛ_ne : Λ ≠ 0), ‖∫ α in cylMap w '' Ioo a b,
        Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1))‖ ≤
      4 / ((n : ℝ) * |(Λ : ℝ)|) := _t_poisson_core_bundle_13
  have mid_count_bound : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (R : ℕ), (((Finset.range R).filter fun m => A < (convQ α m : ℝ) ^ 2 ∧ (convQ α m : ℝ) ^ 2 < B).card : ℝ) ≤
      2 * (Real.log (B / A) / Real.log 4) + 2 := _t_poisson_core_bundle_15
  have khinchin_levy_sharp : Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          ((n : ℝ) / (Real.log (n : ℝ)) ^ 3 < (convQ α (rLow n) : ℝ) ∨
           (convQ α (rHigh n) : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ 3)})
      atTop (𝓝 0) := _t_poisson_core_bundle_19
  have cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
  have cylTuple_cons_eq : ∀ (d : ℕ) (r : List ℕ), cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := fun _ _ => rfl
  obtain ⟨_, _t_poisson_tail_bundle_1, _, _, _t_poisson_tail_bundle_4, _⟩ := poisson_tail_bundle
  have peel_osc_cyl_high : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < w.length)
    (h : ℝ → ℝ) (hh : Measurable h) (hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x)
    (hh1 : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ 1)
    (G₁ : ℕ) {η : ℝ} (hη : 0 < η)
    (hG₁ : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
    (hhigh : (n : ℝ) * (∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.take s.1)).2.1 : ℝ)) /
      ((cylTuple w).2.1 : ℝ) ^ 2 ≤ η), ‖(∫ α in cylSet w, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
        ((h (gaussMap^[w.length + G₁] α) : ℂ) - ((∫ x, h x ∂gaussMeasure : ℝ) : ℂ)))‖ ≤
      (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) *
        (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure := _t_poisson_tail_bundle_1
  have peel_osc_cyl_low : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (hne : w ≠ [])
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < w.length)
    (Λ : ℤ)
    (hΛ : Λ = ∑ s ∈ S, (-1 : ℤ) ^ (s.1 + w.length) * s.2 * ((cylTuple (w.take s.1)).2.1 : ℤ))
    (hn : 0 < n) (hΛ_ne : Λ ≠ 0)
    (G₁ B_v : ℕ) (_hBv : 1 ≤ B_v)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1), ‖∫ α in cylSet w, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
        ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[w.length + G₁] α) : ℂ)‖ ≤
      4 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * |(Λ : ℝ)|) +
        ∑ t ∈ Finset.range G₁, (volume.restrict (cylSet w)).real {α | (B_v : ℝ) < (cfDigit α (w.length + t) : ℝ)} := _t_poisson_tail_bundle_4
  obtain ⟨_, _t_poisson_peel_bundle_1, _t_poisson_peel_bundle_2, _t_poisson_peel_bundle_3, _t_poisson_peel_bundle_4⟩ := poisson_peel_bundle
  have tsum_volume_cylSet_eq_one : ∀ (m : ℕ), ∑' w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, (volume (cylSet w.1)).toReal = 1 := _t_poisson_peel_bundle_1
  have cyl_card_q_le_sub : ∀ {u : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) {k : ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
    (F : Finset (List ℕ)) (hF_len : ∀ v ∈ F, v.length = k) (hF_pos : ∀ v ∈ F, ∀ d ∈ v, 1 ≤ d)
    (hF_q : ∀ v ∈ F, ((cylTuple (u ++ v)).2.1 : ℝ) ≤ Q), (F.card : ℝ) ≤ 2 * Q ^ 2 * (volume (cylSet u)).toReal := _t_poisson_peel_bundle_2
  have ae_irrational_volume : ∀ᵐ α : ℝ ∂volume, Irrational α := _t_poisson_peel_bundle_3
  have osc_phase_top_kill : ∀ {m : ℕ} (_hm : 1 ≤ m) {n : ℕ} (hn : 0 < n) {Q : ℝ} (hQ : 1 ≤ Q)
    (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < m) (k_top : ℤ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (weight_fn : ℝ → ℂ) (hw_meas : Measurable weight_fn)
    (hw_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖weight_fn α‖ ≤ 1)
    (hw_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ α ∈ cylSet w, weight_fn α = c)
    (hΛ_lb : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ((cylTuple w).2.1 : ℝ) / 2 ≤
        |((∑ s ∈ S, (-1 : ℤ) ^ (s.1 + m) * s.2 * ((cylTuple (w.take s.1)).2.1 : ℤ) +
          k_top * ((cylTuple w).2.1 : ℤ) : ℤ) : ℝ)|), ‖∫ α in Ioo (0 : ℝ) 1,
        (if (convQ α m : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        weight_fn α *
        eChar 1 ((n : ℝ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) + (k_top : ℝ) * convTheta α m)) *
        ((Ioo a b).indicator (fun _ => (1 : ℝ)) (gaussMap^[m] α) : ℂ)‖ ≤
      128 * Q / (n : ℝ) := _t_poisson_peel_bundle_4
  have peel_osc_factor {m i_max G₁ B_v n K_bd : ℕ}
      (him : i_max < m) (hG₁_pos : 1 ≤ G₁) (hBv : 1 ≤ B_v) (hn : 1 ≤ n) (hKbd : 1 ≤ K_bd)
      (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < m)
      {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
      {η A_scale : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 < A_scale)
      (hG₁ : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
      (weight_fn : ℝ → ℂ) (hw_meas : Measurable weight_fn)
      (hw_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖weight_fn α‖ ≤ 1)
      (hw_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
        ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ α ∈ cylSet w, weight_fn α = c)
      (hΛ_lb : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
        ((cylTuple (w.take i_max)).2.1 : ℝ) / 2 ≤
          |((∑ s ∈ S, (-1 : ℤ) ^ (s.1 + m) * s.2 * ((cylTuple (w.take s.1)).2.1 : ℤ) : ℤ) : ℝ)|)
      (hvar_ub : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
        ∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.take s.1)).2.1 : ℝ) ≤
          2 * (K_bd : ℝ) * ((cylTuple (w.take i_max)).2.1 : ℝ)) :
      let h : ℝ → ℝ := (Ioo a b).indicator (fun _ => (1 : ℝ))
      let μh : ℝ := ∫ x, h x ∂gaussMeasure
      ‖∫ α in Ioo (0 : ℝ) 1,
          weight_fn α * eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
            ((h (gaussMap^[m + G₁] α) : ℂ) - (μh : ℂ))‖ ≤
        16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
          (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
          (1 + Real.exp 2) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
              A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧
              (convQ α m : ℝ) ^ 2 < 2 * (K_bd : ℝ) * (n : ℝ) * (convQ α i_max : ℝ) / η} +
          (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh := by
    intro h μh
    have hm_h : Measurable h := measurable_const.indicator measurableSet_Ioo
    have hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x := fun x _ => by
      dsimp [h]; by_cases hx : x ∈ Ioo a b <;> simp [Set.indicator, hx]
    have hh1 : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ 1 := fun x _ => by
      dsimp [h]; by_cases hx : x ∈ Ioo a b <;> simp [Set.indicator, hx]
    have hμh_nn : 0 ≤ μh := integral_nonneg_of_ae (by
      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact hh0 x (Ioo_subset_Icc_self hx))
    have hμh_le : μh ≤ 1 := by
      calc μh ≤ ∫ _, (1 : ℝ) ∂gaussMeasure := integral_mono_ae
            (Integrable.of_bound hm_h.aestronglyMeasurable 1 (by
              filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
              rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x (Ioo_subset_Icc_self hx))]; exact hh1 x (Ioo_subset_Icc_self hx)))
            (integrable_const 1)
            (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact hh1 x (Ioo_subset_Icc_self hx))
        _ = 1 := by simp
    let W := {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}
    let U := {u : List ℕ // u.length = i_max ∧ ∀ d ∈ u, 1 ≤ d}
    let G : ℝ → ℂ := fun α =>
      weight_fn α * eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
        ((h (gaussMap^[m + G₁] α) : ℂ) - (μh : ℂ))
    have hm_G : Measurable G :=
      ((hw_meas.mul ((eChar_continuous 1).measurable.comp (measurable_const.mul
        (Finset.measurable_sum S fun s _ => measurable_const.mul (measurable_convTheta s.1))))).mul
        ((Complex.measurable_ofReal.comp (hm_h.comp (measurable_gaussMap.iterate (m + G₁)))).sub
          measurable_const))
    have hG_int : IntegrableOn G (Ioo (0 : ℝ) 1) volume :=
      Integrable.of_bound hm_G.aestronglyMeasurable 2 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
        dsimp [G]; rw [norm_mul, norm_mul, eChar_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hgm : gaussMap^[m + G₁] α ∈ Icc (0 : ℝ) 1 := by
          cases hlen : m + G₁ with
          | zero => exact Ioo_subset_Icc_self hα
          | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        have hd : |h (gaussMap^[m + G₁] α) - μh| ≤ 2 :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg (hh0 _ hgm), abs_of_nonneg hμh_nn]; linarith [hh1 _ hgm])
        exact (mul_le_mul (hw_bd α hα) hd (abs_nonneg _) zero_le_one).trans_eq (one_mul 2))
    let B_scale : ℝ := 2 * (K_bd : ℝ) * (n : ℝ) / η
    let Mlow : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (convQ α m : ℝ) ^ 2 ≤ A_scale * (convQ α i_max : ℝ)}
    let Mmid : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧ (convQ α m : ℝ) ^ 2 < B_scale * (convQ α i_max : ℝ)}
    let Mhigh : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ B_scale * (convQ α i_max : ℝ) ≤ (convQ α m : ℝ) ^ 2}
    have hMlow_eq : Mlow = (Ioo (0 : ℝ) 1 ∩ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∩
        {α | (convQ α m : ℝ) ^ 2 ≤ A_scale * (convQ α i_max : ℝ)} := by
      ext α; simp only [Mlow, Irrational, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo,
        Set.mem_compl_iff, Set.mem_range, not_exists, and_assoc]
    have hMmid_eq : Mmid = ((Ioo (0 : ℝ) 1 ∩ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∩
        {α | A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2}) ∩
        {α | (convQ α m : ℝ) ^ 2 < B_scale * (convQ α i_max : ℝ)} := by
      ext α; simp only [Mmid, Irrational, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo,
        Set.mem_compl_iff, Set.mem_range, not_exists, and_assoc]
    have hMhigh_eq : Mhigh = (Ioo (0 : ℝ) 1 ∩ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∩
        {α | B_scale * (convQ α i_max : ℝ) ≤ (convQ α m : ℝ) ^ 2} := by
      ext α; simp only [Mhigh, Irrational, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo,
        Set.mem_compl_iff, Set.mem_range, not_exists, and_assoc]
    have hm_Mlow : MeasurableSet Mlow := by
      rw [hMlow_eq]
      exact (measurableSet_Ioo.inter (MeasurableSet.compl (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet)).inter
        (measurableSet_le (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ m)).pow_const 2)
          (measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ i_max))))
    have hm_Mmid : MeasurableSet Mmid := by
      rw [hMmid_eq]
      exact ((measurableSet_Ioo.inter (MeasurableSet.compl (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet)).inter
        (measurableSet_lt (measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ i_max)))
          (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ m)).pow_const 2))).inter
        (measurableSet_lt (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ m)).pow_const 2)
          (measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ i_max))))
    have hm_Mhigh : MeasurableSet Mhigh := by
      rw [hMhigh_eq]
      exact (measurableSet_Ioo.inter (MeasurableSet.compl (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet)).inter
        (measurableSet_le (measurable_const.mul ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ i_max)))
          (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_convQ m)).pow_const 2))
    by_cases hAB : A_scale < B_scale
    ·
      have hm1 : MeasurableSet Mlow := hm_Mlow
      have hm2 : MeasurableSet Mmid := hm_Mmid
      have hm3 : MeasurableSet Mhigh := hm_Mhigh
      have hd1 : Disjoint Mlow Mmid := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2.2 h2.2.2.1
      have hd2 : Disjoint (Mlow ∪ Mmid) Mhigh := Set.disjoint_left.mpr fun x h1 h2 => by
        rcases h1 with h | h
        · have hq0 : (0 : ℝ) ≤ (convQ x i_max : ℝ) := Nat.cast_nonneg _
          have hlt : A_scale * (convQ x i_max : ℝ) ≤ B_scale * (convQ x i_max : ℝ) :=
            mul_le_mul_of_nonneg_right hAB.le hq0
          have : B_scale * (convQ x i_max : ℝ) = A_scale * (convQ x i_max : ℝ) := le_antisymm (h2.2.2.trans h.2.2) hlt
          have hqp : (0 : ℝ) < (convQ x i_max : ℝ) := by
            exact_mod_cast convQ_pos h.1.1 h.1.2 h.2.1 i_max
          linarith [mul_lt_mul_of_pos_right hAB hqp]
        · exact not_le_of_gt h.2.2.2 h2.2.2
      have hsplit : ∫ α in Ioo (0 : ℝ) 1, G α =
          (∫ α in Mlow, G α) + (∫ α in Mmid, G α) + (∫ α in Mhigh, G α) := by
        have hae_u : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] ((Mlow ∪ Mmid) ∪ Mhigh : Set ℝ) := by
          filter_upwards [ae_irrational_volume] with α hαi
          refine propext ⟨fun hα => ?_, fun h => by
            rcases h with (h | h) | h <;> exact h.1⟩
          by_cases h1 : (convQ α m : ℝ) ^ 2 ≤ A_scale * (convQ α i_max : ℝ)
          · exact Or.inl (Or.inl ⟨hα, hαi, h1⟩)
          · by_cases h2 : (convQ α m : ℝ) ^ 2 < B_scale * (convQ α i_max : ℝ)
            · exact Or.inl (Or.inr ⟨hα, hαi, lt_of_not_ge h1, h2⟩)
            · exact Or.inr ⟨hα, hαi, le_of_not_gt h2⟩
        rw [setIntegral_congr_set hae_u,
          setIntegral_union hd2 hm3 (hG_int.mono_set (by rintro _ (h | h) <;> exact h.1))
            (hG_int.mono_set fun _ h => h.1),
          setIntegral_union hd1 hm2 (hG_int.mono_set fun _ h => h.1) (hG_int.mono_set fun _ h => h.1)]
      have hq_cyl : ∀ (w : W) {α : ℝ}, α ∈ cylSet w.1 → Irrational α →
          convQ α m = (cylTuple w.1).2.1 ∧ convQ α i_max = (cylTuple (w.1.take i_max)).2.1 := by
        intro w α hα hαi
        have hα01 := cylSet_subset_Ioo w.2.2 hα
        have hdw := (mem_cylSet_iff_digits w.2.2 hα01.1 hα01.2 hαi).mp hα
        have hm_of : List.ofFn (fun i : Fin m => cfDigit α i.1) = w.1 :=
          List.ext_get (by simp [w.2.1]) fun i _ h2 => by simpa using hdw ⟨i, h2⟩
        have hi_of : List.ofFn (fun i : Fin i_max => cfDigit α i.1) = w.1.take i_max :=
          List.ext_get (by simp [w.2.1, him.le]) fun i h1 _ => by
            have hi' : i < w.1.length := by rw [List.length_ofFn] at h1; omega
            simpa [List.getElem_take] using hdw ⟨i, hi'⟩
        have p1 := cylTuple_eq_convPair hα01.1 hα01.2 hαi m
        have p2 := cylTuple_eq_convPair hα01.1 hα01.2 hαi i_max
        rw [hm_of] at p1; rw [hi_of] at p2
        exact ⟨(congrArg (fun t => t.2.1) p1).symm, (congrArg (fun t => t.2.1) p2).symm⟩
      have hdisjW : Pairwise (fun w₁ w₂ : W => Disjoint (cylSet w₁.1) (cylSet w₂.1)) :=
        fun u v hne => cylSet_disjoint_of_ne u.2.2 v.2.2 (u.2.1.trans v.2.1.symm)
          (fun heq => hne (Subtype.ext heq))
      have htsum_vol_W : ∑' w : W, (volume (cylSet w.1)).toReal = 1 := tsum_volume_cylSet_eq_one m
      have hsumm_vol_W : Summable (fun w : W => (volume (cylSet w.1)).toReal) := by
        refine ENNReal.summable_toReal ?_
        have hts : ∑' w : W, volume (cylSet w.1) = 1 := by
          have h1 : ∀ w : W, volume (cylSet w.1) = ENNReal.ofReal (volume (cylSet w.1)).toReal :=
            fun w => (ENNReal.ofReal_toReal (volume_cylSet_ne_top w.2.2)).symm
          calc ∑' w : W, volume (cylSet w.1)
              = ∑' w : W, ENNReal.ofReal (volume (cylSet w.1)).toReal := tsum_congr h1
            _ = ENNReal.ofReal (∑' w : W, (volume (cylSet w.1)).toReal) := by
                rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg)]
                refine ENNReal.summable_toReal ?_
                have hae_W : (⋃ w : W, cylSet w.1) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
                  have hsub : (⋃ w : W, cylSet w.1) ⊆ Ioo (0 : ℝ) 1 :=
                    Set.iUnion_subset fun w => cylSet_subset_Ioo w.2.2
                  refine ae_eq_of_subset_of_measure_ge hsub ?_
                    (MeasurableSet.iUnion fun w => measurableSet_cylSet w.2.2).nullMeasurableSet
                    (by simp [Real.volume_Ioo])
                  have hq0 : volume {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} = 0 := by
                    have hsubq : {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} ⊆ Set.range ((↑) : ℚ → ℝ) := fun α h => by
                      simpa [Irrational] using h.2
                    exact nonpos_iff_eq_zero.mp ((measure_mono hsubq).trans_eq
                      ((Set.countable_range _).measure_zero volume))
                  calc volume (Ioo (0 : ℝ) 1)
                      ≤ volume ((⋃ w : W, cylSet w.1) ∪ {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α}) :=
                        measure_mono fun α hα => by
                          by_cases hi : Irrational α
                          · left; exact Set.mem_iUnion.mpr
                              ⟨⟨List.ofFn fun i : Fin m => cfDigit α i.1, by simp,
                                fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hi i.1⟩,
                                cyl_mem_of_digits hα.1 hα.2 hi m⟩
                          · right; exact ⟨hα, hi⟩
                    _ ≤ volume (⋃ w : W, cylSet w.1) + volume {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} :=
                        measure_union_le _ _
                    _ = volume (⋃ w : W, cylSet w.1) := by rw [hq0, add_zero]
                rw [← measure_iUnion hdisjW (fun w => measurableSet_cylSet w.2.2), measure_congr hae_W,
                  Real.volume_Ioo]
                simp
            _ = 1 := by rw [htsum_vol_W, ENNReal.ofReal_one]
        rw [hts]; exact ENNReal.one_ne_top
      have hsub_ae : ∀ (P : W → Prop) (M : Set ℝ),
          (∀ w : W, ∀ α ∈ cylSet w.1, Irrational α → (α ∈ M ↔ P w)) →
          (∀ α ∈ M, α ∈ Ioo (0 : ℝ) 1 ∧ Irrational α) →
          M =ᵐ[volume] ⋃ w : {w : W // P w}, cylSet w.1.1 := by
        intro P M hMP hM0
        filter_upwards [ae_irrational_volume] with α hαi
        refine propext ⟨fun hα => ?_, fun hα => ?_⟩
        · have ⟨h01, _⟩ := hM0 α hα
          let w : W := ⟨List.ofFn fun i : Fin m => cfDigit α i.1, by simp,
            fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos h01.1 h01.2 hαi i.1⟩
          have hmem : α ∈ cylSet w.1 := cyl_mem_of_digits h01.1 h01.2 hαi m
          exact Set.mem_iUnion.mpr ⟨⟨w, (hMP w α hmem hαi).mp hα⟩, hmem⟩
        · rcases Set.mem_iUnion.mp hα with ⟨⟨w, hwP⟩, hmem⟩
          exact (hMP w α hmem hαi).mpr hwP
      have hnorm_iUnion : ∀ (P : W → Prop) (M : Set ℝ),
          M =ᵐ[volume] ⋃ w : {w : W // P w}, cylSet w.1.1 →
          Summable (fun w : {w : W // P w} => ‖∫ α in cylSet w.1.1, G α‖) →
          ‖∫ α in M, G α‖ ≤ ∑' w : {w : W // P w}, ‖∫ α in cylSet w.1.1, G α‖ := by
        intro P M hae hsumm
        rw [setIntegral_congr_set hae,
          integral_iUnion (fun w => measurableSet_cylSet w.1.2.2)
            (fun u v hne => hdisjW (fun h => hne (Subtype.ext h)))
            (hG_int.mono_set (Set.iUnion_subset fun w => cylSet_subset_Ioo w.1.2.2))]
        exact norm_tsum_le_tsum_norm hsumm
      have hbd_G_cyl : ∀ w : W, ‖∫ α in cylSet w.1, G α‖ ≤
          (1 + Real.exp 2) * μh * (volume (cylSet w.1)).toReal := fun w => by
        have hfin_w : IsFiniteMeasure (volume.restrict (cylSet w.1)) := ⟨by
          simp only [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (volume_cylSet_ne_top w.2.2)⟩
        have hi_h : Integrable (fun α => h (gaussMap^[m + G₁] α)) (volume.restrict (cylSet w.1)) :=
          Integrable.of_bound (hm_h.comp (measurable_gaussMap.iterate (m + G₁))).aestronglyMeasurable 1
            (by filter_upwards [ae_restrict_mem (measurableSet_cylSet w.2.2)] with α hα
                have hgm : gaussMap^[m + G₁] α ∈ Icc (0 : ℝ) 1 := by
                  cases hlen : m + G₁ with
                  | zero => exact Ioo_subset_Icc_self (cylSet_subset_Ioo w.2.2 hα)
                  | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                rw [Real.norm_eq_abs, abs_of_nonneg (hh0 _ hgm)]; exact hh1 _ hgm)
        calc ‖∫ α in cylSet w.1, G α‖
            ≤ ∫ α in cylSet w.1, ‖G α‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ α in cylSet w.1, (h (gaussMap^[m + G₁] α) + μh) :=
              integral_mono_ae (hG_int.mono_set (cylSet_subset_Ioo w.2.2)).norm (hi_h.add (integrable_const μh)) (by
                filter_upwards [ae_restrict_mem (measurableSet_cylSet w.2.2)] with α hα
                have hα01 := cylSet_subset_Ioo w.2.2 hα
                dsimp [G]; rw [norm_mul, norm_mul, eChar_norm, mul_one, ← Complex.ofReal_sub,
                  Complex.norm_real, Real.norm_eq_abs]
                have hgm : gaussMap^[m + G₁] α ∈ Icc (0 : ℝ) 1 := by
                  cases hlen : m + G₁ with
                  | zero => exact Ioo_subset_Icc_self hα01
                  | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                have hd : |h (gaussMap^[m + G₁] α) - μh| ≤ h (gaussMap^[m + G₁] α) + μh :=
                  (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hh0 _ hgm), abs_of_nonneg hμh_nn])
                exact (mul_le_mul (hw_bd α hα01) hd (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
          _ = (∫ α in cylSet w.1, h (gaussMap^[m + G₁] α)) + μh * (volume (cylSet w.1)).toReal := by
              rw [integral_add hi_h (integrable_const μh), setIntegral_const, smul_eq_mul, mul_comm]; rfl
          _ ≤ Real.exp 2 * (volume (cylSet w.1)).toReal * μh + μh * (volume (cylSet w.1)).toReal := by
              have hb := (vol_cyl_nonneg_bounds w.2.2 hm_h zero_le_one hh0 hh1 G₁).2
              rw [w.2.1] at hb; linarith
          _ = (1 + Real.exp 2) * μh * (volume (cylSet w.1)).toReal := by ring
      have hbd_low : ‖∫ α in Mlow, G α‖ ≤
          16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
            (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) := by
        let Plow : W → Prop := fun w => ((cylTuple w.1).2.1 : ℝ) ^ 2 ≤ A_scale * ((cylTuple (w.1.take i_max)).2.1 : ℝ)
        let Wlow := {w : W // Plow w}
        have hae_low : Mlow =ᵐ[volume] ⋃ w : Wlow, cylSet w.1.1 :=
          hsub_ae Plow Mlow
            (fun w α hα hαi => by
              have ⟨hq1, hq2⟩ := hq_cyl w hα hαi
              have h01 := cylSet_subset_Ioo w.2.2 hα
              simp [Mlow, Plow, h01.1, h01.2, hαi, hq1, hq2])
            (fun _ h => ⟨h.1, h.2.1⟩)
        have hsumm_low : Summable (fun w : Wlow => ‖∫ α in cylSet w.1.1, G α‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hbd_G_cyl w.1)
            ((hsumm_vol_W.comp_injective Subtype.val_injective).mul_left ((1 + Real.exp 2) * μh))
        have hper_w : ∀ w : Wlow, ‖∫ α in cylSet w.1.1, G α‖ ≤
            8 * ((B_v : ℝ) ^ G₁ + 1) / ((n : ℝ) * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)) +
              ∑ t ∈ Finset.range G₁, (volume.restrict (cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} := fun w => by
          obtain ⟨c_w, hcw_bd, hcw_eq⟩ := hw_const w.1.1 w.1.2.1 w.1.2.2
          have hΛ_ge := hΛ_lb w.1.1 w.1.2.1 w.1.2.2
          set q_max : ℝ := ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)
          have hqm_pos : 0 < q_max := by
            dsimp [q_max]
            exact_mod_cast (cylTuple_bounds (w.1.1.take i_max) (fun d hd => w.1.2.2 d (List.mem_of_mem_take hd))).1
          set Λ : ℤ := ∑ s ∈ S, (-1 : ℤ) ^ (s.1 + m) * s.2 * ((cylTuple (w.1.1.take s.1)).2.1 : ℤ)
          have hΛ_ne : Λ ≠ 0 := fun h0 => by
            have : q_max / 2 ≤ |(Λ : ℝ)| := hΛ_ge
            rw [h0, Int.cast_zero, abs_zero] at this; linarith
          have hrew : ∫ α in cylSet w.1.1, G α =
              c_w * ((∫ α in cylSet w.1.1, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
                  (h (gaussMap^[w.1.1.length + G₁] α) : ℂ)) -
                (μh : ℂ) * ∫ α in cylSet w.1.1, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)) := by
            have hm_e : Measurable (fun α : ℝ => eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)) :=
              (eChar_continuous 1).measurable.comp (measurable_const.mul
                (Finset.measurable_sum S fun s _ => measurable_const.mul (measurable_convTheta s.1)))
            have hfin_w : IsFiniteMeasure (volume.restrict (cylSet w.1.1)) := ⟨by
              simp only [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (volume_cylSet_ne_top w.1.2.2)⟩
            have hi1 : Integrable (fun α => eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
                (h (gaussMap^[w.1.1.length + G₁] α) : ℂ)) (volume.restrict (cylSet w.1.1)) :=
              Integrable.of_bound (hm_e.mul (Complex.measurable_ofReal.comp
                (hm_h.comp (measurable_gaussMap.iterate (w.1.1.length + G₁))))).aestronglyMeasurable 1
                (by filter_upwards [ae_restrict_mem (measurableSet_cylSet w.1.2.2)] with α hα
                    rw [norm_mul, eChar_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
                    have : h (gaussMap^[w.1.1.length + G₁] α) ∈ Icc (0 : ℝ) 1 := by
                      dsimp [h]; by_cases hx : gaussMap^[w.1.1.length + G₁] α ∈ Ioo a b <;> simp [Set.indicator, hx]
                    rw [abs_of_nonneg this.1]; exact this.2)
            have hi2 : Integrable (fun α => (μh : ℂ) *
                eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)) (volume.restrict (cylSet w.1.1)) :=
              Integrable.of_bound (measurable_const.mul hm_e).aestronglyMeasurable 1
                (Eventually.of_forall fun α => by
                  rw [norm_mul, eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμh_nn]
                  exact hμh_le)
            rw [← integral_const_mul, ← integral_sub hi1 hi2, ← integral_const_mul]
            refine setIntegral_congr_fun (measurableSet_cylSet w.1.2.2) fun α hα => ?_
            dsimp only [G]; rw [hcw_eq α hα, w.1.2.1]; ring
          rw [hrew, norm_mul]
          have hlow1 := peel_osc_cyl_low w.1.2.2 (by intro he; have := w.1.2.1; rw [he] at this; simp at this; omega)
            n S (fun s hs => by rw [w.1.2.1]; exact hS s hs) Λ (by rw [w.1.2.1]) hn hΛ_ne G₁ B_v hBv ha0 hab hb1
          rw [w.1.2.1] at hlow1
          have hh_cast : ∀ x : ℝ, (h x : ℂ) = (Ioo a b).indicator (fun _ => ((1 : ℝ) : ℂ)) x := fun x => by
            dsimp [h]; by_cases hx : x ∈ Ioo a b <;> simp [Set.indicator, hx]
          simp_rw [← hh_cast] at hlow1
          have hlow2 : ‖∫ α in cylSet w.1.1, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)‖ ≤
              4 / ((n : ℝ) * |(Λ : ℝ)|) := by
            have hset_eq : cylSet w.1.1 = cylMap w.1.1 '' Ioo (0 : ℝ) 1 := rfl
            rw [hset_eq]
            have hce : (fun α : ℝ => eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)) =
                fun α => Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((n : ℂ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1 : ℝ) : ℂ))) :=
              funext fun α => by simp [eChar]
            rw [hce]
            exact cf_gold_osc_bound_sub w.1.2.2 (by intro he; have := w.1.2.1; rw [he] at this; simp at this; omega)
              le_rfl zero_le_one le_rfl n S (fun s hs => by rw [w.1.2.1]; exact hS s hs) Λ (by rw [w.1.2.1])
              hn hΛ_ne
          have hinv_le : 4 / ((n : ℝ) * |(Λ : ℝ)|) ≤ 8 / ((n : ℝ) * q_max) := by
            rw [show (8 : ℝ) / ((n : ℝ) * q_max) = 4 / ((n : ℝ) * (q_max / 2)) by
              field_simp [(by positivity : (n : ℝ) ≠ 0), hqm_pos.ne']; ring]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hΛ_ge (Nat.cast_nonneg n))
          have h1_le : 4 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * |(Λ : ℝ)|) ≤
              8 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * q_max) := by
            have := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ (B_v : ℝ) ^ G₁)
            linarith [show (B_v : ℝ) ^ G₁ * (4 / ((n : ℝ) * |(Λ : ℝ)|)) = 4 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * |(Λ : ℝ)|) by ring,
              show (B_v : ℝ) ^ G₁ * (8 / ((n : ℝ) * q_max)) = 8 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * q_max) by ring]
          have h2_le : ‖(μh : ℂ) * ∫ α in cylSet w.1.1, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)‖ ≤
              8 / ((n : ℝ) * q_max) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμh_nn]
            exact (mul_le_mul hμh_le (hlow2.trans hinv_le) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          have htot : ‖(∫ α in cylSet w.1.1, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
                  (h (gaussMap^[m + G₁] α) : ℂ)) -
                (μh : ℂ) * ∫ α in cylSet w.1.1, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)‖ ≤
              8 * ((B_v : ℝ) ^ G₁ + 1) / ((n : ℝ) * q_max) +
                ∑ t ∈ Finset.range G₁, (volume.restrict (cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} := by
            have ht := (norm_sub_le _ _).trans (add_le_add hlow1 h2_le)
            linarith [h1_le, show 8 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * q_max) + 8 / ((n : ℝ) * q_max) =
              8 * ((B_v : ℝ) ^ G₁ + 1) / ((n : ℝ) * q_max) by ring]
          rw [w.1.2.1]
          exact (mul_le_mul hcw_bd htot (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hfin_bd : ∀ F : Finset Wlow,
            ∑ w ∈ F, ‖∫ α in cylSet w.1.1, G α‖ ≤
              16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
                (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) := fun F => by
          have h1 := Finset.sum_le_sum fun w (_ : w ∈ F) => hper_w w
          rw [Finset.sum_add_distrib] at h1
          have hsum1 : ∑ w ∈ F, 8 * ((B_v : ℝ) ^ G₁ + 1) / ((n : ℝ) * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)) ≤
              16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) := by
            set C0 : ℝ := 8 * ((B_v : ℝ) ^ G₁ + 1) / (n : ℝ)
            have hC0 : 0 ≤ C0 := by positivity
            have hrw : ∑ w ∈ F, 8 * ((B_v : ℝ) ^ G₁ + 1) / ((n : ℝ) * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)) =
                C0 * ∑ w ∈ F, 1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_; dsimp [C0]; ring
            rw [hrw]
            let U_F : Finset (List ℕ) := F.image (fun w => w.1.1.take i_max)
            have hfib : ∑ w ∈ F, 1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) =
                ∑ u ∈ U_F, ∑ w ∈ F.filter (fun w => w.1.1.take i_max = u),
                  1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) := by
              symm; exact Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem _ hw) _
            have hper_u : ∀ u ∈ U_F,
                ∑ w ∈ F.filter (fun w => w.1.1.take i_max = u),
                  1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) ≤ 2 * A_scale * (volume (cylSet u)).toReal := fun u hu => by
              obtain ⟨w0, _, rfl⟩ := Finset.mem_image.mp hu
              set u0 := w0.1.1.take i_max
              have hu0_pos : ∀ d ∈ u0, 1 ≤ d := fun d hd => w0.1.2.2 d (List.mem_of_mem_take hd)
              have hq0_pos : (0 : ℝ) < ((cylTuple u0).2.1 : ℝ) := by exact_mod_cast (cylTuple_bounds u0 hu0_pos).1
              let Vu : Finset (List ℕ) := (F.filter (fun w => w.1.1.take i_max = u0)).image (fun w => w.1.1.drop i_max)
              have hcard_eq : (F.filter (fun w => w.1.1.take i_max = u0)).card = Vu.card := by
                symm; refine Finset.card_image_of_injOn fun w1 hw1 w2 hw2 heq => ?_
                have h1t : w1.1.1.take i_max = u0 := (Finset.mem_filter.mp hw1).2
                have h2t : w2.1.1.take i_max = u0 := (Finset.mem_filter.mp hw2).2
                apply Subtype.ext; apply Subtype.ext
                rw [← List.take_append_drop i_max w1.1.1, ← List.take_append_drop i_max w2.1.1, h1t, h2t, heq]
              have hVu_bd := cyl_card_q_le_sub hu0_pos (Real.sqrt_nonneg (A_scale * ((cylTuple u0).2.1 : ℝ)))
                Vu (k := m - i_max)
                (fun v hv => by
                  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
                  simp [w.1.2.1])
                (fun v hv d hd => by
                  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
                  exact w.1.2.2 d (List.mem_of_mem_drop hd))
                (fun v hv => by
                  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
                  have ht : w.1.1.take i_max = u0 := (Finset.mem_filter.mp hw).2
                  have hcat : u0 ++ w.1.1.drop i_max = w.1.1 := by rw [← ht]; exact List.take_append_drop i_max w.1.1
                  rw [hcat]
                  have hpw : ((cylTuple w.1.1).2.1 : ℝ) ^ 2 ≤ A_scale * ((cylTuple u0).2.1 : ℝ) := by
                    have := w.2; dsimp [Plow] at this; rwa [ht] at this
                  exact (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hpw)
              rw [Real.sq_sqrt (by positivity)] at hVu_bd
              calc ∑ w ∈ F.filter (fun w => w.1.1.take i_max = u0),
                      1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)
                  = ∑ _ ∈ F.filter (fun w => w.1.1.take i_max = u0), 1 / ((cylTuple u0).2.1 : ℝ) :=
                    Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
                _ = (Vu.card : ℝ) / ((cylTuple u0).2.1 : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]; ring
                _ ≤ (2 * (A_scale * ((cylTuple u0).2.1 : ℝ)) * (volume (cylSet u0)).toReal) /
                      ((cylTuple u0).2.1 : ℝ) := div_le_div_of_nonneg_right hVu_bd hq0_pos.le
                _ = 2 * A_scale * (volume (cylSet u0)).toReal := by
                    field_simp [hq0_pos.ne']
            have hdisjU : Set.PairwiseDisjoint (U_F : Set (List ℕ)) cylSet := fun u1 hu1 u2 hu2 hne => by
              obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp hu1
              obtain ⟨w2, _, rfl⟩ := Finset.mem_image.mp hu2
              exact cylSet_disjoint_of_ne
                (fun d hd => w1.1.2.2 d (List.mem_of_mem_take hd))
                (fun d hd => w2.1.2.2 d (List.mem_of_mem_take hd))
                (by simp [w1.1.2.1, w2.1.2.1, him.le]) hne
            have hsumU : ∑ u ∈ U_F, (volume (cylSet u)).toReal ≤ 1 := by
              have hle : volume (⋃ u ∈ U_F, cylSet u) ≤ volume (Ioo (0 : ℝ) 1) :=
                measure_mono (Set.iUnion₂_subset fun u hu => by
                  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
                  exact cylSet_subset_Ioo fun d hd => w.1.2.2 d (List.mem_of_mem_take hd))
              rw [measure_biUnion_finset hdisjU (fun u hu => by
                obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
                exact measurableSet_cylSet fun d hd => w.1.2.2 d (List.mem_of_mem_take hd)),
                Real.volume_Ioo] at hle
              have hr := ENNReal.toReal_mono (by simp) hle
              rw [ENNReal.toReal_sum fun u hu => by
                obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
                exact volume_cylSet_ne_top fun d hd => w.1.2.2 d (List.mem_of_mem_take hd)] at hr
              simpa using hr
            have htot : ∑ u ∈ U_F, ∑ w ∈ F.filter (fun w => w.1.1.take i_max = u),
                  1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) ≤ 2 * A_scale :=
              (Finset.sum_le_sum hper_u).trans (by
                rw [← Finset.mul_sum]
                exact (mul_le_mul_of_nonneg_left hsumU (by positivity)).trans_eq (mul_one _))
            calc C0 * ∑ w ∈ F, 1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)
                ≤ C0 * (2 * A_scale) := by
                  rw [hfib]; exact mul_le_mul_of_nonneg_left htot hC0
              _ = 16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) := by dsimp [C0]; ring
          have hsum2 : ∑ w ∈ F, ∑ t ∈ Finset.range G₁,
                (volume.restrict (cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} ≤
              (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) := by
            rw [Finset.sum_comm]
            calc ∑ t ∈ Finset.range G₁, ∑ w ∈ F,
                    (volume.restrict (cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)}
                ≤ ∑ _ ∈ Finset.range G₁, Real.exp 2 / (Real.log 2 * (B_v : ℝ)) := by
                  refine Finset.sum_le_sum fun t _ => ?_
                  have hm_t : MeasurableSet {α : ℝ | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} :=
                    measurableSet_lt measurable_const
                      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit (m + t)))
                  have hdisjF : Set.PairwiseDisjoint (F : Set Wlow) (fun w => cylSet w.1.1) :=
                    fun u _ v _ hne => hdisjW (fun h => hne (Subtype.ext h))
                  have hvol_eq : ∑ w ∈ F, (volume.restrict (cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} =
                      (volume.restrict (⋃ w ∈ F, cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} := by
                    simp only [Measure.real, Measure.restrict_apply hm_t, Set.inter_iUnion]
                    rw [measure_biUnion_finset (fun u hu v hv hne => (hdisjF hu hv hne).mono Set.inter_subset_right Set.inter_subset_right)
                      (fun w _ => hm_t.inter (measurableSet_cylSet w.1.2.2)),
                      ENNReal.toReal_sum fun w _ => ne_top_of_le_ne_top (volume_cylSet_ne_top w.1.2.2)
                        (measure_mono Set.inter_subset_right)]
                  rw [hvol_eq]
                  have hsub_vol : (volume.restrict (⋃ w ∈ F, cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} ≤
                      (volume.restrict (Ioo (0 : ℝ) 1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} := by
                    refine ENNReal.toReal_mono (by
                      rw [Measure.restrict_apply hm_t]
                      exact ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono Set.inter_subset_right)) ?_
                    rw [Measure.restrict_apply hm_t, Measure.restrict_apply hm_t]
                    exact measure_mono (Set.inter_subset_inter_right _ (Set.iUnion₂_subset fun w _ => cylSet_subset_Ioo w.1.2.2))
                  exact hsub_vol.trans (volume_digit_gt (m + t) (by exact_mod_cast hBv))
              _ = (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          linarith
        exact (hnorm_iUnion Plow Mlow hae_low hsumm_low).trans (hsumm_low.tsum_le_of_sum_le hfin_bd)
      have hbd_mid : ‖∫ α in Mmid, G α‖ ≤
          (1 + Real.exp 2) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real Mmid := by
        let Pmid : W → Prop := fun w =>
          A_scale * ((cylTuple (w.1.take i_max)).2.1 : ℝ) < ((cylTuple w.1).2.1 : ℝ) ^ 2 ∧
          ((cylTuple w.1).2.1 : ℝ) ^ 2 < B_scale * ((cylTuple (w.1.take i_max)).2.1 : ℝ)
        let Wmid := {w : W // Pmid w}
        have hae_mid : Mmid =ᵐ[volume] ⋃ w : Wmid, cylSet w.1.1 :=
          hsub_ae Pmid Mmid
            (fun w α hα hαi => by
              have ⟨hq1, hq2⟩ := hq_cyl w hα hαi
              have h01 := cylSet_subset_Ioo w.2.2 hα
              simp [Mmid, Pmid, h01.1, h01.2, hαi, hq1, hq2])
            (fun _ h => ⟨h.1, h.2.1⟩)
        have hsumm_mid : Summable (fun w : Wmid => ‖∫ α in cylSet w.1.1, G α‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hbd_G_cyl w.1)
            ((hsumm_vol_W.comp_injective Subtype.val_injective).mul_left ((1 + Real.exp 2) * μh))
        have hvol_mid : ∑' w : Wmid, (volume (cylSet w.1.1)).toReal = (volume.restrict (Ioo (0 : ℝ) 1)).real Mmid := by
          have hts : ∑' w : Wmid, volume (cylSet w.1.1) = volume Mmid := by
            rw [← measure_iUnion (fun u v hne => hdisjW (fun h => hne (Subtype.ext h)))
              (fun w => measurableSet_cylSet w.1.2.2), ← measure_congr hae_mid]
          rw [← ENNReal.tsum_toReal_eq (fun w => volume_cylSet_ne_top w.1.2.2), hts]
          simp only [Measure.real, Measure.restrict_apply hm2]
          rw [Set.inter_eq_left.mpr (fun _ h => h.1)]
        calc ‖∫ α in Mmid, G α‖
            ≤ ∑' w : Wmid, ‖∫ α in cylSet w.1.1, G α‖ := hnorm_iUnion Pmid Mmid hae_mid hsumm_mid
          _ ≤ ∑' w : Wmid, (1 + Real.exp 2) * μh * (volume (cylSet w.1.1)).toReal :=
              hsumm_mid.tsum_le_tsum (fun w => hbd_G_cyl w.1)
                ((hsumm_vol_W.comp_injective Subtype.val_injective).mul_left ((1 + Real.exp 2) * μh))
          _ = (1 + Real.exp 2) * μh * ∑' w : Wmid, (volume (cylSet w.1.1)).toReal := tsum_mul_left
          _ = (1 + Real.exp 2) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real Mmid := by rw [hvol_mid]
      have hbd_high : ‖∫ α in Mhigh, G α‖ ≤ (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh := by
        let Phigh : W → Prop := fun w => B_scale * ((cylTuple (w.1.take i_max)).2.1 : ℝ) ≤ ((cylTuple w.1).2.1 : ℝ) ^ 2
        let Whigh := {w : W // Phigh w}
        have hae_high : Mhigh =ᵐ[volume] ⋃ w : Whigh, cylSet w.1.1 :=
          hsub_ae Phigh Mhigh
            (fun w α hα hαi => by
              have ⟨hq1, hq2⟩ := hq_cyl w hα hαi
              have h01 := cylSet_subset_Ioo w.2.2 hα
              simp [Mhigh, Phigh, h01.1, h01.2, hαi, hq1, hq2])
            (fun _ h => ⟨h.1, h.2.1⟩)
        have hsumm_high : Summable (fun w : Whigh => ‖∫ α in cylSet w.1.1, G α‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hbd_G_cyl w.1)
            ((hsumm_vol_W.comp_injective Subtype.val_injective).mul_left ((1 + Real.exp 2) * μh))
        have hper_h : ∀ w : Whigh, ‖∫ α in cylSet w.1.1, G α‖ ≤
            (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * (volume (cylSet w.1.1)).toReal := fun w => by
          obtain ⟨c_w, hcw_bd, hcw_eq⟩ := hw_const w.1.1 w.1.2.1 w.1.2.2
          have hrew : ∫ α in cylSet w.1.1, G α =
              c_w * ∫ α in cylSet w.1.1, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
                ((h (gaussMap^[w.1.1.length + G₁] α) : ℂ) - ((∫ x, h x ∂gaussMeasure : ℝ) : ℂ)) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun (measurableSet_cylSet w.1.2.2) fun α hα => ?_
            dsimp only [G, μh]; rw [hcw_eq α hα, w.1.2.1]; ring
          have hhigh : (n : ℝ) * (∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.1.1.take s.1)).2.1 : ℝ)) /
              ((cylTuple w.1.1).2.1 : ℝ) ^ 2 ≤ η := by
            have hv := hvar_ub w.1.1 w.1.2.1 w.1.2.2
            have hq0_pos : (0 : ℝ) < ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) := by
              exact_mod_cast (cylTuple_bounds (w.1.1.take i_max) (fun d hd => w.1.2.2 d (List.mem_of_mem_take hd))).1
            have hqw_pos : (0 : ℝ) < ((cylTuple w.1.1).2.1 : ℝ) := by
              exact_mod_cast (cylTuple_bounds w.1.1 w.1.2.2).1
            have hpw : B_scale * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) ≤ ((cylTuple w.1.1).2.1 : ℝ) ^ 2 := w.2
            rw [div_le_iff₀ (sq_pos_of_pos hqw_pos)]
            calc (n : ℝ) * ∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.1.1.take s.1)).2.1 : ℝ)
                ≤ (n : ℝ) * (2 * (K_bd : ℝ) * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)
              _ = η * (B_scale * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)) := by
                  dsimp [B_scale]; field_simp [hη.ne']
              _ ≤ η * ((cylTuple w.1.1).2.1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hpw hη.le
          rw [hrew, norm_mul]
          have hp := peel_osc_cyl_high w.1.2.2 n S (fun s hs => by rw [w.1.2.1]; exact hS s hs)
            h hm_h hh0 hh1 G₁ hη hG₁ hhigh
          exact (mul_le_mul hcw_bd hp (norm_nonneg _) zero_le_one).trans_eq (by ring)
        have hvol_le : ∑' w : Whigh, (volume (cylSet w.1.1)).toReal ≤ 1 :=
          (hsumm_vol_W.comp_injective Subtype.val_injective).tsum_le_of_sum_le fun F => by
            calc ∑ w ∈ F, (volume (cylSet w.1.1)).toReal
                = ∑ w ∈ F.image (fun x : Whigh => x.1), (volume (cylSet w.1)).toReal := by
                  symm; exact Finset.sum_image (f := fun w : W => (volume (cylSet w.1)).toReal)
                    fun _ _ _ _ h => Subtype.ext h
              _ ≤ ∑' w : W, (volume (cylSet w.1)).toReal :=
                  hsumm_vol_W.sum_le_tsum _ fun _ _ => ENNReal.toReal_nonneg
              _ = 1 := htsum_vol_W
        have hc_nn : 0 ≤ (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh := by
          have := gaussMixC_pos; have := gaussMixRho_pos; positivity
        calc ‖∫ α in Mhigh, G α‖
            ≤ ∑' w : Whigh, ‖∫ α in cylSet w.1.1, G α‖ := hnorm_iUnion Phigh Mhigh hae_high hsumm_high
          _ ≤ ∑' w : Whigh, (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * (volume (cylSet w.1.1)).toReal :=
              hsumm_high.tsum_le_tsum hper_h
                ((hsumm_vol_W.comp_injective Subtype.val_injective).mul_left _)
          _ = (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * ∑' w : Whigh, (volume (cylSet w.1.1)).toReal :=
              tsum_mul_left
          _ ≤ (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * 1 :=
              mul_le_mul_of_nonneg_left hvol_le hc_nn
          _ = _ := mul_one _
      have hMmid_rw : Mmid = {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧
          (convQ α m : ℝ) ^ 2 < 2 * (K_bd : ℝ) * (n : ℝ) * (convQ α i_max : ℝ) / η} := by
        ext α; simp only [Mmid, B_scale, div_mul_eq_mul_div]
      rw [hsplit]
      have htri := (norm_add_le ((∫ α in Mlow, G α) + ∫ α in Mmid, G α) (∫ α in Mhigh, G α)).trans
        (add_le_add (norm_add_le (∫ α in Mlow, G α) (∫ α in Mmid, G α)) le_rfl)
      rw [hMmid_rw] at htri hbd_mid ⊢
      linarith [hbd_low, hbd_mid, hbd_high]
    ·
      push Not at hAB
      have htriv : ‖∫ α in Ioo (0 : ℝ) 1, G α‖ ≤ 2 := by
        calc _ ≤ ∫ α in Ioo (0 : ℝ) 1, ‖G α‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Ioo (0 : ℝ) 1, (2 : ℝ) := integral_mono_ae hG_int.norm (integrable_const 2) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
              dsimp [G]; rw [norm_mul, norm_mul, eChar_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              have hgm : gaussMap^[m + G₁] α ∈ Icc (0 : ℝ) 1 := by
                cases hlen : m + G₁ with
                | zero => exact Ioo_subset_Icc_self hα
                | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
              have hd : |h (gaussMap^[m + G₁] α) - μh| ≤ 2 :=
                (abs_sub _ _).trans (by rw [abs_of_nonneg (hh0 _ hgm), abs_of_nonneg hμh_nn]; linarith [hh1 _ hgm])
              exact (mul_le_mul (hw_bd α hα) hd (abs_nonneg _) zero_le_one).trans_eq (one_mul 2))
          _ = 2 := by rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]; norm_num
      have hbig : 2 ≤ 16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) := by
        have hK1 : (1 : ℝ) ≤ K_bd := by exact_mod_cast hKbd
        have hBge : (2 : ℝ) * (n : ℝ) ≤ B_scale := by
          dsimp [B_scale]; rw [le_div_iff₀ hη]; nlinarith
        have hAge : (2 : ℝ) * (n : ℝ) ≤ A_scale := hBge.trans hAB
        have hBvp : (1 : ℝ) ≤ (B_v : ℝ) ^ G₁ + 1 := by linarith [show (0 : ℝ) ≤ (B_v : ℝ) ^ G₁ by positivity]
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        rw [le_div_iff₀ hn_pos]
        nlinarith
      have hnn1 : 0 ≤ (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hnn2 : 0 ≤ (1 + Real.exp 2) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
            A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧
            (convQ α m : ℝ) ^ 2 < 2 * (K_bd : ℝ) * (n : ℝ) * (convQ α i_max : ℝ) / η} := by positivity
      have hnn3 : 0 ≤ (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh := by
        have := gaussMixC_pos; have := gaussMixRho_pos; positivity
      linarith
  have cylTuple_q_gap_le {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) (k : ℕ)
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
  have convQ_le_of_digits_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
      {B : ℝ} (hB : 1 ≤ B) {i m : ℕ} (him : i ≤ m)
      (hd : ∀ t : ℕ, t < m → (cfDigit α t : ℝ) ≤ B) :
      (convQ α m : ℝ) ≤ (2 * B) ^ (m - i) * (convQ α i : ℝ) := by
    induction m with
    | zero =>
        have : i = 0 := by omega
        subst this; simp
    | succ m ih =>
        by_cases heq : i = m + 1
        · subst heq; simp
        · have hle : i ≤ m := by omega
          have hstep : (convQ α (m + 1) : ℝ) ≤ 2 * B * (convQ α m : ℝ) := by
            cases m with
            | zero =>
                rw [show (0 : ℕ) + 1 = 1 from rfl, convQ_one, convQ_zero, Nat.cast_one, mul_one]
                linarith [hd 0 (by omega)]
            | succ k =>
                have hrec : (convQ α (k + 2) : ℝ) =
                    (cfDigit α (k + 1) : ℝ) * (convQ α (k + 1) : ℝ) + (convQ α k : ℝ) := by
                  exact_mod_cast convQ_succ (α := α) (k + 1)
                have hmono : (convQ α k : ℝ) ≤ (convQ α (k + 1) : ℝ) := by
                  exact_mod_cast convQ_mono hα0 hα1 hirr k
                have hdk : (cfDigit α (k + 1) : ℝ) ≤ B := hd (k + 1) (by omega)
                rw [hrec]
                nlinarith [Nat.cast_nonneg (α := ℝ) (convQ α (k + 1))]
          have hih := ih hle fun t ht => hd t (by omega)
          calc (convQ α (m + 1) : ℝ)
              ≤ 2 * B * (convQ α m : ℝ) := hstep
            _ ≤ 2 * B * ((2 * B) ^ (m - i) * (convQ α i : ℝ)) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ = (2 * B) ^ (m + 1 - i) * (convQ α i : ℝ) := by
                rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]; ring
  have h_good_gauss_lb :
      (1 / 8 : ℝ) ≤ ∫ x, (Ioo (0 : ℝ) (1 / 10)).indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hmeas_g : MeasurableSet (Ioo (0 : ℝ) (1 / 10)) := measurableSet_Ioo
    rw [integral_indicator hmeas_g, setIntegral_const, smul_eq_mul, mul_one]
    change (1 / 8 : ℝ) ≤ (gaussMeasure (Ioo (0 : ℝ) (1 / 10))).toReal
    have hdens : gaussMeasure (Ioo (0 : ℝ) (1 / 10)) =
        ∫⁻ x in Ioo (0 : ℝ) (1 / 10), ENNReal.ofReal ((Real.log 2)⁻¹ * (1 + x)⁻¹) := by
      dsimp only [gaussMeasure]; rw [withDensity_apply _ hmeas_g, Measure.restrict_restrict hmeas_g,
        Set.inter_eq_left.mpr (show Ioo (0 : ℝ) (1 / 10) ⊆ Ioo (0 : ℝ) 1 from fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩)]
    rw [hdens]
    have hlb : ENNReal.ofReal ((1 / 10 : ℝ) * ((Real.log 2)⁻¹ * (10 / 11 : ℝ))) ≤
        ∫⁻ x in Ioo (0 : ℝ) (1 / 10), ENNReal.ofReal ((Real.log 2)⁻¹ * (1 + x)⁻¹) := by
      calc ENNReal.ofReal ((1 / 10 : ℝ) * ((Real.log 2)⁻¹ * (10 / 11 : ℝ)))
          = ENNReal.ofReal ((Real.log 2)⁻¹ * (10 / 11 : ℝ)) * volume (Ioo (0 : ℝ) (1 / 10)) := by
              rw [Real.volume_Ioo, show (1 / 10 : ℝ) - 0 = 1 / 10 by ring,
                ← ENNReal.ofReal_mul (by positivity)]; ring_nf
        _ = ∫⁻ _ in Ioo (0 : ℝ) (1 / 10), ENNReal.ofReal ((Real.log 2)⁻¹ * (10 / 11 : ℝ)) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Ioo (0 : ℝ) (1 / 10), ENNReal.ofReal ((Real.log 2)⁻¹ * (1 + x)⁻¹) :=
              setLIntegral_mono' hmeas_g fun x hx => ENNReal.ofReal_le_ofReal <|
                mul_le_mul_of_nonneg_left
                  (by rw [show (10 / 11 : ℝ) = (1 + 1 / 10)⁻¹ by norm_num]
                      exact inv_anti₀ (by linarith [hx.1]) (by linarith [hx.2]))
                  (by positivity)
    have hto := ENNReal.toReal_mono
      (ne_top_of_le_ne_top (ne_of_lt (by
        calc ∫⁻ x in Ioo (0 : ℝ) (1 / 10), ENNReal.ofReal ((Real.log 2)⁻¹)
            = ENNReal.ofReal ((Real.log 2)⁻¹) * volume (Ioo (0 : ℝ) (1 / 10)) := setLIntegral_const _ _
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Ioo]; simp)))
        (setLIntegral_mono' hmeas_g fun x hx => ENNReal.ofReal_le_ofReal <|
          mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by linarith [hx.1])))) hlb
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    have hfrac : (1 / 8 : ℝ) ≤ (1 / 10 : ℝ) * ((Real.log 2)⁻¹ * (10 / 11 : ℝ)) := by
      have h1 : (10 / 7 : ℝ) ≤ (Real.log 2)⁻¹ := by
        rw [show (10 / 7 : ℝ) = (7 / 10)⁻¹ by norm_num]
        exact inv_anti₀ hlog2_pos hlog2_lt.le
      nlinarith
    exact hfrac.trans hto
  have reset_event_avg_tail {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
      ∃ L : ℕ, 1 ≤ L ∧
        ∀ᶠ n : ℕ in atTop,
          (1 / (rLow n : ℝ)) * ∑ j ∈ Finset.Ico L (rLow n),
            (volume.restrict (Ioo (0 : ℝ) 1)).real
              {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                ∀ i ∈ Finset.Ico (j - L) j,
                  ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
                     Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))} < δ := by
    obtain ⟨K_r, c_r, hKr_eq, hc0, hck_bd, hreset_ineq⟩ := reset_trig_lower
    let h_good : ℝ → ℝ := (Ioo (0 : ℝ) (1 / 10)).indicator (fun _ => (1 : ℝ))
    have hm_hg : Measurable h_good := measurable_const.indicator measurableSet_Ioo
    have hhg0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h_good x := fun x _ => by
      dsimp [h_good]; by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 10)
      · rw [Set.indicator_of_mem hx]; norm_num
      · rw [Set.indicator_of_notMem hx]
    have hhg1 : ∀ x ∈ Icc (0 : ℝ) 1, h_good x ≤ 1 := fun x _ => by
      dsimp [h_good]; by_cases hx : x ∈ Ioo (0 : ℝ) (1 / 10)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; norm_num
    set μg : ℝ := ∫ x, h_good x ∂gaussMeasure
    have hμg_lb : (1 / 8 : ℝ) ≤ μg := h_good_gauss_lb
    have hμg_le : μg ≤ 1 := by
      calc μg ≤ ∫ _, (1 : ℝ) ∂gaussMeasure := integral_mono_ae
            (Integrable.of_bound hm_hg.aestronglyMeasurable 1 (by
              filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
              rw [Real.norm_eq_abs, abs_of_nonneg (hhg0 x (Ioo_subset_Icc_self hx))]; exact hhg1 x (Ioo_subset_Icc_self hx)))
            (integrable_const 1)
            (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact hhg1 x (Ioo_subset_Icc_self hx))
        _ = 1 := by simp
    set L₀ : ℕ := Nat.ceil (64 * Real.log (4 / δ)) + 1
    have hL₀_pos : 1 ≤ L₀ := by omega
    have hmain_lt : (63 / 64 : ℝ) ^ L₀ < δ / 4 := by
      have h1 : (63 / 64 : ℝ) ≤ Real.exp (-(1 / 64 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 64 : ℝ))]
      have h2 : (63 / 64 : ℝ) ^ L₀ ≤ Real.exp (-(L₀ : ℝ) / 64) := by
        calc (63 / 64 : ℝ) ^ L₀ ≤ (Real.exp (-(1 / 64 : ℝ))) ^ L₀ := pow_le_pow_left₀ (by norm_num) h1 L₀
          _ = Real.exp ((L₀ : ℝ) * (-(1 / 64 : ℝ))) := (Real.exp_nat_mul _ L₀).symm
          _ = Real.exp (-(L₀ : ℝ) / 64) := by ring_nf
      have h3 : 64 * Real.log (4 / δ) < (L₀ : ℝ) := by
        have := Nat.le_ceil (64 * Real.log (4 / δ))
        have : (Nat.ceil (64 * Real.log (4 / δ)) : ℝ) + 1 = (L₀ : ℝ) := by exact_mod_cast rfl
        linarith
      have h4 : Real.exp (-(L₀ : ℝ) / 64) < Real.exp (-Real.log (4 / δ)) :=
        Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h4
      exact h2.trans_lt h4
    set N_modes : ℝ := (4000 : ℝ) ^ L₀
    have hNm_pos : 0 < N_modes := by positivity
    set η : ℝ := min (1 / 2) (δ / (48 * Real.pi * N_modes * (L₀ : ℝ)))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hη_bd : 6 * Real.pi * η ≤ δ / (8 * N_modes * (L₀ : ℝ)) := by
      have h := min_le_right (1 / 2 : ℝ) (δ / (48 * Real.pi * N_modes * (L₀ : ℝ)))
      have hpi : 0 < Real.pi := Real.pi_pos
      calc 6 * Real.pi * η ≤ 6 * Real.pi * (δ / (48 * Real.pi * N_modes * (L₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = δ / (8 * N_modes * (L₀ : ℝ)) := by field_simp [hpi.ne', hNm_pos.ne']; ring
    set ε_mix : ℝ := min (1 / 64) (δ / (8 * N_modes * (L₀ : ℝ)))
    have hεm_pos : 0 < ε_mix := lt_min (by norm_num) (by positivity)
    have htend_mix : Tendsto (fun g : ℕ => gaussMixC * gaussMixRho ^ g) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one gaussMixRho_pos.le gaussMixRho_lt_one
      simpa using h.const_mul gaussMixC
    obtain ⟨g_mix, hg_mix⟩ := Metric.tendsto_atTop.mp htend_mix ε_mix hεm_pos
    set G₁ : ℕ := max (max 2 g_mix) (Nat.ceil (4000 * (L₀ : ℝ)))
    have hG₁_2 : 2 ≤ G₁ := (le_max_left _ _).trans (le_max_left _ _)
    have hG₁_pos : 1 ≤ G₁ := by omega
    have hG₁_mix_le : gaussMixC * gaussMixRho ^ G₁ ≤ ε_mix := by
      have h := hg_mix G₁ ((le_max_right _ _).trans (le_max_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos gaussMixC_pos (pow_pos gaussMixRho_pos _))] at h
      exact h.le
    have hG₁_mix1 : gaussMixC * gaussMixRho ^ G₁ ≤ 1 := hG₁_mix_le.trans ((min_le_left _ _).trans (by norm_num))
    have hG₁_mix64 : gaussMixC * gaussMixRho ^ (2 * G₁) ≤ 1 / 64 := by
      have hpow : gaussMixRho ^ (2 * G₁) ≤ gaussMixRho ^ G₁ :=
        pow_le_pow_of_le_one gaussMixRho_pos.le gaussMixRho_lt_one.le (by omega)
      exact (mul_le_mul_of_nonneg_left hpow gaussMixC_pos.le).trans
        (hG₁_mix_le.trans (min_le_left _ _))
    have hG₁_mix_δ : gaussMixC * gaussMixRho ^ G₁ ≤ δ / (8 * N_modes * (L₀ : ℝ)) :=
      hG₁_mix_le.trans (min_le_right _ _)
    have hG₁_dom : 4000 * L₀ ≤ 2 ^ G₁ := by
      have h1 : 4000 * L₀ ≤ G₁ := by
        have : (4000 * (L₀ : ℝ)) ≤ (Nat.ceil (4000 * (L₀ : ℝ)) : ℝ) := Nat.le_ceil _
        have : 4000 * L₀ ≤ Nat.ceil (4000 * (L₀ : ℝ)) := by exact_mod_cast this
        exact this.trans (le_max_right _ _)
      exact h1.trans (Nat.lt_two_pow_self.le)
    set G_reset : ℕ := 2 * G₁
    set L : ℕ := L₀ * G_reset + G_reset + 1
    have hL_pos : 1 ≤ L := by omega
    refine ⟨L, hL_pos, ?_⟩
    let Kset : Finset ℤ := Finset.Icc (-((K_r - 1 : ℕ) : ℤ)) ((K_r - 1 : ℕ) : ℤ)
    have hKset_card : Kset.card = 3999 := by
      simp only [Kset, hKr_eq, Int.card_Icc]; norm_num; rfl
    have h0_mem : (0 : ℤ) ∈ Kset := by simp [Kset, hKr_eq]
    let Ktuples : Finset (Fin L₀ → ℤ) := Fintype.piFinset fun _ : Fin L₀ => Kset
    have hKt_card : (Ktuples.card : ℝ) ≤ N_modes := by
      have : Ktuples.card = 3999 ^ L₀ := by
        simp only [Ktuples, Fintype.card_piFinset, hKset_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [this]; dsimp [N_modes]; exact_mod_cast Nat.pow_le_pow_left (by norm_num : 3999 ≤ 4000) L₀
    let Knonzero : Finset (Fin L₀ → ℤ) := Ktuples.erase (fun _ => 0)
    have hKnz_card : (Knonzero.card : ℝ) ≤ N_modes :=
      (by exact_mod_cast Finset.card_erase_le : (Knonzero.card : ℝ) ≤ Ktuples.card).trans hKt_card
    have hfactor_eq : ∀ (α : ℝ) (n i : ℕ),
        (1 : ℝ) - h_good (gaussMap^[i] α) *
          ((∑ k ∈ Kset, c_r k * eChar k ((n : ℝ) * convTheta α i)).re - 1 / 20) =
        (∑ k ∈ Kset,
          ((if k = 0 then (1 - h_good (gaussMap^[i] α) / 4 : ℂ)
            else (-c_r k) * (h_good (gaussMap^[i] α) : ℂ)) *
            eChar k ((n : ℝ) * convTheta α i))).re := fun α n i => by
      have hsplit_sum : ∑ k ∈ Kset,
          ((if k = 0 then (1 - h_good (gaussMap^[i] α) / 4 : ℂ)
            else (-c_r k) * (h_good (gaussMap^[i] α) : ℂ)) *
            eChar k ((n : ℝ) * convTheta α i)) =
          (1 - (h_good (gaussMap^[i] α) : ℂ) / 4) +
            ∑ k ∈ Kset.erase 0, (-c_r k) * (h_good (gaussMap^[i] α) : ℂ) *
              eChar k ((n : ℝ) * convTheta α i) := by
        rw [← Finset.add_sum_erase _ _ h0_mem]
        simp only [↓reduceIte, eChar_zero, mul_one]
        congr 1; refine Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      have hsplit_p : ∑ k ∈ Kset, c_r k * eChar k ((n : ℝ) * convTheta α i) =
          ((3 / 10 : ℝ) : ℂ) + ∑ k ∈ Kset.erase 0, c_r k * eChar k ((n : ℝ) * convTheta α i) := by
        rw [← Finset.add_sum_erase _ _ h0_mem, hc0, eChar_zero, mul_one]
      rw [hsplit_sum, hsplit_p]
      have h2 : ∑ k ∈ Kset.erase 0, (-c_r k) * (h_good (gaussMap^[i] α) : ℂ) *
          eChar k ((n : ℝ) * convTheta α i) =
          (-(h_good (gaussMap^[i] α) : ℂ)) * ∑ k ∈ Kset.erase 0, c_r k * eChar k ((n : ℝ) * convTheta α i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h2, Complex.add_re, Complex.add_re]
      simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.ofReal_re,
        Complex.mul_re, Complex.neg_re, Complex.ofReal_im, Complex.neg_im, neg_zero, zero_mul, sub_zero]
      ring
    have hdom : ∀ (n j : ℕ) {α : ℝ}, α ∈ Ioo (0 : ℝ) 1 → Irrational α → L ≤ j →
        (if ∀ i ∈ Finset.Ico (j - L) j,
            ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
               Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))
          then (1 : ℝ) else 0) ≤
        (∏ s : Fin L₀,
          (∑ k ∈ Kset,
            ((if k = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
              else (-c_r k) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
              eChar k ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))).re) := by
      intro n j α hα hαi hjL
      have hle_s : ∀ s : Fin L₀,
          (if ¬ (4 * cfAlpha α (j - (L₀ - s.1) * G_reset) ≤ Int.fract ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)) ∧
                 Int.fract ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)) ∈ Icc (4 / 10 : ℝ) (9 / 10))
            then (1 : ℝ) else 0) ≤
          (∑ k ∈ Kset,
            ((if k = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
              else (-c_r k) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
              eChar k ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))).re := fun s => by
        set i := j - (L₀ - s.1) * G_reset
        rw [← hfactor_eq α n i]
        have hri := hreset_ineq ((n : ℝ) * convTheta α i)
        by_cases hg : gaussMap^[i] α ∈ Ioo (0 : ℝ) (1 / 10)
        · have hgv : h_good (gaussMap^[i] α) = 1 := Set.indicator_of_mem hg _
          rw [hgv, one_mul]
          have h4a : 4 * cfAlpha α i < 4 / 10 := by
            rw [← gaussMap_iter_eq_cfAlpha α i]; linarith [hg.2]
          by_cases hfr : Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10)
          · have hcond : 4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
                Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10) := ⟨h4a.le.trans hfr.1, hfr⟩
            rw [if_neg (not_not.mpr hcond)]
            rw [if_pos hfr] at hri; linarith
          · rw [if_pos (fun hc => hfr hc.2)]
            rw [if_neg hfr] at hri; linarith
        · have hgv : h_good (gaussMap^[i] α) = 0 := Set.indicator_of_notMem hg _
          rw [hgv, zero_mul, sub_zero]
          split_ifs <;> norm_num
      by_cases hall : ∀ i ∈ Finset.Ico (j - L) j,
          ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
             Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))
      · rw [if_pos hall]
        have h1_le : ∀ s : Fin L₀, (1 : ℝ) ≤
            (∑ k ∈ Kset,
              ((if k = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
                else (-c_r k) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
                eChar k ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))).re := fun s => by
          have hmem : j - (L₀ - s.1) * G_reset ∈ Finset.Ico (j - L) j := by
            rw [Finset.mem_Ico]
            have h1 : 1 ≤ L₀ - s.1 := by omega
            have h2 : L₀ - s.1 ≤ L₀ := by omega
            have h3 : (L₀ - s.1) * G_reset ≤ L₀ * G_reset := Nat.mul_le_mul_right G_reset h2
            have h4 : 1 * G_reset ≤ (L₀ - s.1) * G_reset := Nat.mul_le_mul_right G_reset h1
            omega
          have := hle_s s
          rwa [if_pos (hall _ hmem)] at this
        calc (1 : ℝ) = ∏ _ : Fin L₀, (1 : ℝ) := by simp
          _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun s _ => h1_le s
      · rw [if_neg hall]
        refine Finset.prod_nonneg fun s _ => ?_
        exact (by split_ifs <;> norm_num : (0 : ℝ) ≤ if _ then 1 else 0).trans (hle_s s)
    have hreal_factor : ∀ (α : ℝ) (n i : ℕ),
        (∑ k ∈ Kset,
          ((if k = 0 then (1 - h_good (gaussMap^[i] α) / 4 : ℂ)
            else (-c_r k) * (h_good (gaussMap^[i] α) : ℂ)) *
            eChar k ((n : ℝ) * convTheta α i))).re =
        (∑ k ∈ Kset,
          ((if k = 0 then (1 - h_good (gaussMap^[i] α) / 4 : ℂ)
            else (-(c_r k + starRingEnd ℂ (c_r (-k))) / 2) * (h_good (gaussMap^[i] α) : ℂ)) *
            eChar k ((n : ℝ) * convTheta α i))).re ∧
        (∑ k ∈ Kset,
          ((if k = 0 then (1 - h_good (gaussMap^[i] α) / 4 : ℂ)
            else (-(c_r k + starRingEnd ℂ (c_r (-k))) / 2) * (h_good (gaussMap^[i] α) : ℂ)) *
            eChar k ((n : ℝ) * convTheta α i))).im = 0 := fun α n i => by
      have hneg_mem : ∀ k ∈ Kset, -k ∈ Kset := fun k hk => by
        simp only [Kset, Finset.mem_Icc] at hk ⊢; omega
      have he_conj : ∀ k : ℤ, ∀ x : ℝ, starRingEnd ℂ (eChar k x) = eChar (-k) x := fun k x => by
        simp only [eChar, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast,
          map_ofNat, Int.cast_neg]
        congr 1; ring
      set Z : ℂ := ∑ k ∈ Kset,
        ((if k = 0 then (1 - h_good (gaussMap^[i] α) / 4 : ℂ)
          else (-c_r k) * (h_good (gaussMap^[i] α) : ℂ)) *
          eChar k ((n : ℝ) * convTheta α i))
      set Zs : ℂ := ∑ k ∈ Kset,
        ((if k = 0 then (1 - h_good (gaussMap^[i] α) / 4 : ℂ)
          else (-(c_r k + starRingEnd ℂ (c_r (-k))) / 2) * (h_good (gaussMap^[i] α) : ℂ)) *
          eChar k ((n : ℝ) * convTheta α i))
      have hZs_eq : Zs = (Z + starRingEnd ℂ Z) / 2 := by
        have hcZ : starRingEnd ℂ Z = ∑ k ∈ Kset,
            ((if k = 0 then (1 - h_good (gaussMap^[i] α) / 4 : ℂ)
              else (-starRingEnd ℂ (c_r (-k))) * (h_good (gaussMap^[i] α) : ℂ)) *
              eChar k ((n : ℝ) * convTheta α i)) := by
          dsimp [Z]; rw [map_sum]
          refine Finset.sum_nbij (fun k => -k) hneg_mem
            (fun _ _ _ _ h => neg_inj.mp h) (fun k hk => ⟨-k, hneg_mem k hk, neg_neg k⟩)
            fun k _ => ?_
          rw [map_mul, he_conj, neg_neg]
          by_cases hk0 : k = 0
          · subst hk0; simp [Complex.conj_ofReal, map_ofNat]
          · have hnk0 : -k ≠ 0 := neg_ne_zero.mpr hk0
            simp [hk0, hnk0]
        rw [hcZ]; dsimp [Z]; rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp [hk0]; ring
      rw [hZs_eq]
      constructor
      · rw [Complex.div_ofNat_re, Complex.add_re, Complex.conj_re]; ring
      · rw [Complex.div_ofNat_im, Complex.add_im, Complex.conj_im]; ring
    let d_r : ℤ → ℂ := fun k => -(c_r k + starRingEnd ℂ (c_r (-k))) / 2
    have hdr_bd : ∀ k ∈ Kset, ‖d_r k‖ ≤ 1 := fun k hk => by
      have hnk : -k ∈ Kset := by simp only [Kset, Finset.mem_Icc] at hk ⊢; omega
      dsimp [d_r]
      rw [norm_div, Complex.norm_ofNat, norm_neg]
      calc ‖c_r k + starRingEnd ℂ (c_r (-k))‖ / 2
          ≤ (‖c_r k‖ + ‖starRingEnd ℂ (c_r (-k))‖) / 2 :=
            div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        _ = (‖c_r k‖ + ‖c_r (-k)‖) / 2 := by rw [Complex.norm_conj]
        _ ≤ (1 + 1) / 2 := div_le_div_of_nonneg_right (add_le_add (hck_bd k hk) (hck_bd (-k) hnk)) (by norm_num)
        _ = 1 := by norm_num
    have hprod_re : ∀ (n j : ℕ) (α : ℝ),
        (∏ s : Fin L₀,
          (∑ k ∈ Kset,
            ((if k = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
              else d_r k * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
              eChar k ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))).re) =
        (∑ k ∈ Ktuples,
          ∏ s : Fin L₀,
            ((if k s = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
              else d_r (k s) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
              eChar (k s) ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))).re := fun n j α => by
      have hmul : ∀ (T : Finset (Fin L₀)) (f : Fin L₀ → ℂ), (∀ s ∈ T, (f s).im = 0) →
          (∏ s ∈ T, (f s).re) = (∏ s ∈ T, f s).re ∧ (∏ s ∈ T, f s).im = 0 := by
        intro T f hf
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
            have ⟨hre, him⟩ := ih (fun t ht => hf t (Finset.mem_cons_of_mem ht))
            have ha0 := hf a (Finset.mem_cons_self a s)
            simp only [Finset.prod_cons, Complex.mul_re, Complex.mul_im, ha0, him, mul_zero,
              zero_mul, sub_zero, add_zero, hre, and_self]
      have hm := (hmul Finset.univ
        (fun s : Fin L₀ => ∑ k ∈ Kset,
          ((if k = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
            else d_r k * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
            eChar k ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset))))
        fun s _ => (hreal_factor α n (j - (L₀ - s.1) * G_reset)).2).1
      rw [hm, Finset.prod_sum]
      congr 1
      refine Finset.sum_nbij' (fun p i => p i (Finset.mem_univ i)) (fun f i _ => f i)
        (fun p hp => Fintype.mem_piFinset.mpr fun i => Finset.mem_pi.mp hp i (Finset.mem_univ i))
        (fun f hf => Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hf i)
        (fun _ _ => rfl) (fun _ _ => rfl) fun p _ => ?_
      exact Finset.prod_attach Finset.univ fun s =>
        ((if p s (Finset.mem_univ s) = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
          else d_r (p s (Finset.mem_univ s)) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
          eChar (p s (Finset.mem_univ s)) ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))
    have hhg_const : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {i : ℕ} (hi : i < w.length),
        ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ α ∈ cylSet w, Irrational α → h_good (gaussMap^[i] α) = c := by
      intro w hw i hi
      refine ⟨if 10 ≤ w[i] then 1 else 0, by split_ifs <;> norm_num, by split_ifs <;> norm_num, fun α hα hαi => ?_⟩
      have hα01 := cylSet_subset_Ioo hw hα
      have hdw : cfDigit α i = w[i] := by
        simpa [List.get_eq_getElem] using ((mem_cylSet_iff_digits hw hα01.1 hα01.2 hαi).mp hα) ⟨i, hi⟩
      have ⟨ha0, _, hai⟩ := cfAlpha_irrational hα01.1 hα01.2 hαi i
      have hiter : gaussMap^[i] α = cfAlpha α i := gaussMap_iter_eq_cfAlpha α i
      have hiff : cfAlpha α i ∈ Ioo (0 : ℝ) (1 / 10) ↔ 10 ≤ cfDigit α i := by
        rw [Set.mem_Ioo, and_iff_right ha0]
        constructor
        · intro hlt; exact Nat.le_floor (by rw [lt_div_iff₀ ha0]; linarith : (10 : ℝ) < 1 / cfAlpha α i).le
        · intro hge
          have hne : 1 / cfAlpha α i ≠ 10 := fun he => hai ⟨1 / 10, by
            have : (1 / 10 : ℝ) = cfAlpha α i := by field_simp [ha0.ne'] at he; linarith
            simpa using this⟩
          have hgt : (10 : ℝ) < 1 / cfAlpha α i := lt_of_le_of_ne
            ((by exact_mod_cast hge : (10 : ℝ) ≤ cfDigit α i).trans (Nat.floor_le (by positivity))) hne.symm
          have := (lt_div_iff₀ ha0).mp hgt; linarith
      dsimp [h_good]; rw [hiter]
      by_cases h10 : 10 ≤ w[i]
      · rw [if_pos h10, Set.indicator_of_mem (hiff.mpr (by rw [hdw]; exact h10))]
      · rw [if_neg h10, Set.indicator_of_notMem (fun hm => h10 (by rw [← hdw]; exact hiff.mp hm))]
    have hzero_bd : ∀ n j : ℕ, L ≤ j →
        ∫ α in Ioo (0 : ℝ) 1,
          (∏ s : Fin L₀, (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4)) ≤
        (63 / 64 : ℝ) ^ L₀ := by
      intro n j hjL
      have hstep : ∀ t : ℕ, t ≤ L₀ →
          ∫ α in Ioo (0 : ℝ) 1,
            (∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < t),
              (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4)) ≤
          (63 / 64 : ℝ) ^ t := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
            have ih' := ih (by omega)
            set m_t : ℕ := j - (L₀ - t) * G_reset
            let Fprev : ℝ → ℝ := fun α =>
              ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < t),
                (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4)
            let g_t : ℝ → ℝ := fun α => 1 - h_good α / 4
            have hm_gt : Measurable g_t := measurable_const.sub (hm_hg.div_const 4)
            have hgt_bd : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g_t x ∧ g_t x ≤ 1 := fun x hx =>
              ⟨by dsimp [g_t]; linarith [hhg1 x hx], by dsimp [g_t]; linarith [hhg0 x hx]⟩
            have hm_Fp : Measurable Fprev :=
              Finset.measurable_prod _ fun s _ => measurable_const.sub
                ((hm_hg.comp (measurable_gaussMap.iterate _)).div_const 4)
            have hFp_bd : ∀ α ∈ Ioo (0 : ℝ) 1, 0 ≤ Fprev α ∧ Fprev α ≤ 1 := fun α hα =>
              ⟨Finset.prod_nonneg fun s _ => by
                  have hgm : gaussMap^[j - (L₀ - s.1) * G_reset] α ∈ Icc (0 : ℝ) 1 := by
                    cases j - (L₀ - s.1) * G_reset with
                    | zero => exact Ioo_subset_Icc_self hα
                    | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                  linarith [hhg1 _ hgm],
               Finset.prod_le_one (fun s _ => by
                  have hgm : gaussMap^[j - (L₀ - s.1) * G_reset] α ∈ Icc (0 : ℝ) 1 := by
                    cases j - (L₀ - s.1) * G_reset with
                    | zero => exact Ioo_subset_Icc_self hα
                    | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                  linarith [hhg1 _ hgm])
                (fun s _ => by
                  have hgm : gaussMap^[j - (L₀ - s.1) * G_reset] α ∈ Icc (0 : ℝ) 1 := by
                    cases j - (L₀ - s.1) * G_reset with
                    | zero => exact Ioo_subset_Icc_self hα
                    | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                  linarith [hhg0 _ hgm])⟩
            have hprod_eq : ∀ α : ℝ,
                (∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < t + 1),
                  (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4)) =
                Fprev α * g_t (gaussMap^[m_t] α) := fun α => by
              have hset : Finset.univ.filter (fun s : Fin L₀ => s.1 < t + 1) =
                  insert ⟨t, by omega⟩ (Finset.univ.filter (fun s : Fin L₀ => s.1 < t)) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              rw [hset, Finset.prod_insert (by simp)]; ring
            simp_rw [hprod_eq]
            cases t with
            | zero =>
                have hF0 : ∀ α : ℝ, Fprev α = 1 := fun α =>
                  Finset.prod_eq_one fun s hs => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; omega
                simp_rw [hF0, one_mul]
                rw [pow_one]
                let W1 := {w : List ℕ // w.length = 1 ∧ ∀ d ∈ w, 1 ≤ d}
                have hdisj1 : Pairwise fun u v : W1 => Disjoint (cylSet u.1) (cylSet v.1) :=
                  fun u v hne => cylSet_disjoint_of_ne u.2.2 v.2.2 (u.2.1.trans v.2.1.symm) fun h => hne (Subtype.ext h)
                have hts1 : ∑' w : W1, (volume (cylSet w.1)).toReal = 1 := tsum_volume_cylSet_eq_one 1
                have hm0_ge : 1 + G_reset ≤ m_t := by
                  have h1 : (L₀ - 0) * G_reset = L₀ * G_reset := by simp
                  have h2 : L₀ * G_reset + G_reset + 1 = L := rfl
                  omega
                have hμ_gt : ∫ x, g_t x ∂gaussMeasure ≤ 31 / 32 := by
                  have hi_hg : Integrable h_good gaussMeasure :=
                    Integrable.of_bound hm_hg.aestronglyMeasurable 1 (by
                      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
                      rw [Real.norm_eq_abs, abs_of_nonneg (hhg0 x (Ioo_subset_Icc_self hx))]; exact hhg1 x (Ioo_subset_Icc_self hx))
                  change ∫ x, (1 - h_good x / 4) ∂gaussMeasure ≤ 31 / 32
                  rw [integral_sub (integrable_const 1) (hi_hg.div_const 4), integral_const, integral_div]
                  simp only [probReal_univ, smul_eq_mul, one_mul]; linarith
                have hpsi_w : ∀ w : W1,
                    ∫ α in cylSet w.1, g_t (gaussMap^[m_t] α) ≤
                      (63 / 64 : ℝ) * (volume (cylSet w.1)).toReal := fun w => by
                  have hψ := psi_mixing_cyl_vol w.2.2 hm_gt zero_le_one
                    (fun x hx => by rw [abs_of_nonneg (hgt_bd x hx).1]; exact (hgt_bd x hx).2) (m_t - 1)
                  have hlen_eq : w.1.length + (m_t - 1) = m_t := by rw [w.2.1]; omega
                  rw [hlen_eq] at hψ
                  have habs_le : ∫ x, |g_t x| ∂gaussMeasure ≤ 1 := by
                    calc ∫ x, |g_t x| ∂gaussMeasure ≤ ∫ _, (1 : ℝ) ∂gaussMeasure := integral_mono_ae
                          (Integrable.of_bound hm_gt.aestronglyMeasurable 1 (by
                            filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
                            rw [Real.norm_eq_abs, abs_of_nonneg (hgt_bd x (Ioo_subset_Icc_self hx)).1]; exact (hgt_bd x (Ioo_subset_Icc_self hx)).2)).abs
                          (integrable_const 1)
                          (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
                              rw [abs_of_nonneg (hgt_bd x (Ioo_subset_Icc_self hx)).1]; exact (hgt_bd x (Ioo_subset_Icc_self hx)).2)
                      _ = 1 := by simp
                  have hcr : gaussMixC * gaussMixRho ^ (m_t - 1) ≤ 1 / 64 := by
                    have hpow : gaussMixRho ^ (m_t - 1) ≤ gaussMixRho ^ (2 * G₁) :=
                      pow_le_pow_of_le_one gaussMixRho_pos.le gaussMixRho_lt_one.le (by omega)
                    exact (mul_le_mul_of_nonneg_left hpow gaussMixC_pos.le).trans hG₁_mix64
                  have hle := (abs_le.mp hψ).2
                  have hvol_nn : 0 ≤ (volume (cylSet w.1)).toReal := ENNReal.toReal_nonneg
                  nlinarith [mul_le_mul_of_nonneg_left habs_le (mul_nonneg (mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le (m_t - 1))) hvol_nn)]
                have hae1 : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] ⋃ w : W1, cylSet w.1 := by
                  filter_upwards [ae_irrational_volume] with α hαi
                  refine propext ⟨fun hα => Set.mem_iUnion.mpr
                    ⟨⟨[cfDigit α 0], by simp, fun d hd => by simp at hd; subst hd; exact cfDigit_pos hα.1 hα.2 hαi 0⟩,
                      by simpa using cyl_mem_of_digits hα.1 hα.2 hαi 1⟩,
                    fun h => by rcases Set.mem_iUnion.mp h with ⟨w, hw⟩; exact cylSet_subset_Ioo w.2.2 hw⟩
                have hi_g : IntegrableOn (fun α => g_t (gaussMap^[m_t] α)) (Ioo (0 : ℝ) 1) volume :=
                  Integrable.of_bound (hm_gt.comp (measurable_gaussMap.iterate m_t)).aestronglyMeasurable 1 (by
                    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
                    have hgm : gaussMap^[m_t] α ∈ Icc (0 : ℝ) 1 := by
                      cases m_t with
                      | zero => exact Ioo_subset_Icc_self hα
                      | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                    rw [Real.norm_eq_abs, abs_of_nonneg (hgt_bd _ hgm).1]; exact (hgt_bd _ hgm).2)
                have hsumm1 : Summable (fun w : W1 => (volume (cylSet w.1)).toReal) := by
                  refine ENNReal.summable_toReal ?_
                  have hts : ∑' w : W1, volume (cylSet w.1) = 1 := by
                    rw [← measure_iUnion hdisj1 (fun w => measurableSet_cylSet w.2.2), ← measure_congr hae1, Real.volume_Ioo]; simp
                  rw [hts]; exact ENNReal.one_ne_top
                have hsumm_i : Summable (fun w : W1 => ∫ α in cylSet w.1, g_t (gaussMap^[m_t] α)) :=
                  Summable.of_nonneg_of_le
                    (fun w => setIntegral_nonneg (measurableSet_cylSet w.2.2) fun α hα => by
                      have hgm : gaussMap^[m_t] α ∈ Icc (0 : ℝ) 1 := by
                        cases m_t with
                        | zero => exact Ioo_subset_Icc_self (cylSet_subset_Ioo w.2.2 hα)
                        | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                      exact (hgt_bd _ hgm).1)
                    hpsi_w (hsumm1.mul_left _)
                rw [setIntegral_congr_set hae1,
                  integral_iUnion (fun w => measurableSet_cylSet w.2.2) hdisj1
                    (hi_g.mono_set (Set.iUnion_subset fun w => cylSet_subset_Ioo w.2.2))]
                calc ∑' w : W1, ∫ α in cylSet w.1, g_t (gaussMap^[m_t] α)
                    ≤ ∑' w : W1, (63 / 64 : ℝ) * (volume (cylSet w.1)).toReal :=
                      hsumm_i.tsum_le_tsum hpsi_w (hsumm1.mul_left _)
                  _ = (63 / 64 : ℝ) * ∑' w : W1, (volume (cylSet w.1)).toReal := tsum_mul_left
                  _ = 63 / 64 := by rw [hts1, mul_one]
            | succ t' =>
                set m_prev : ℕ := j - (L₀ - t') * G_reset + 1
                have hmp_lt : m_prev + G_reset ≤ m_t + 1 := by
                  have h1 : (L₀ - (t' + 1)) * G_reset + G_reset = (L₀ - t') * G_reset := by
                    have : L₀ - t' = (L₀ - (t' + 1)) + 1 := by omega
                    rw [this]; ring
                  have h2 : (L₀ - t') * G_reset ≤ L₀ * G_reset := Nat.mul_le_mul_right G_reset (by omega)
                  omega
                let Wp := {w : List ℕ // w.length = m_prev ∧ ∀ d ∈ w, 1 ≤ d}
                have hdisjp : Pairwise fun u v : Wp => Disjoint (cylSet u.1) (cylSet v.1) :=
                  fun u v hne => cylSet_disjoint_of_ne u.2.2 v.2.2 (u.2.1.trans v.2.1.symm) fun h => hne (Subtype.ext h)
                have htsp : ∑' w : Wp, (volume (cylSet w.1)).toReal = 1 := tsum_volume_cylSet_eq_one m_prev
                have haep : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] ⋃ w : Wp, cylSet w.1 := by
                  filter_upwards [ae_irrational_volume] with α hαi
                  refine propext ⟨fun hα => Set.mem_iUnion.mpr
                    ⟨⟨List.ofFn fun i : Fin m_prev => cfDigit α i.1, List.length_ofFn,
                      fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hαi i.1⟩,
                      cyl_mem_of_digits hα.1 hα.2 hαi m_prev⟩,
                    fun h => by rcases Set.mem_iUnion.mp h with ⟨w, hw⟩; exact cylSet_subset_Ioo w.2.2 hw⟩
                have hsummp : Summable (fun w : Wp => (volume (cylSet w.1)).toReal) := by
                  refine ENNReal.summable_toReal ?_
                  have hts : ∑' w : Wp, volume (cylSet w.1) = 1 := by
                    rw [← measure_iUnion hdisjp (fun w => measurableSet_cylSet w.2.2), ← measure_congr haep, Real.volume_Ioo]; simp
                  rw [hts]; exact ENNReal.one_ne_top
                have hFp_const : ∀ w : Wp, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
                    ∀ α ∈ cylSet w.1, Irrational α → Fprev α = c := fun w => by
                  let c_s : Fin L₀ → ℝ := fun s =>
                    if h : j - (L₀ - s.1) * G_reset < w.1.length then (if 10 ≤ w.1[j - (L₀ - s.1) * G_reset] then 1 else 0) else 0
                  have hc0 : ∀ s, 0 ≤ c_s s := fun s => by dsimp [c_s]; split_ifs <;> norm_num
                  have hc1 : ∀ s, c_s s ≤ 1 := fun s => by dsimp [c_s]; split_ifs <;> norm_num
                  refine ⟨∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < t' + 1), (1 - c_s s / 4),
                    Finset.prod_nonneg fun s _ => by linarith [hc1 s],
                    Finset.prod_le_one (fun s _ => by linarith [hc1 s]) (fun s _ => by linarith [hc0 s]),
                    fun α hα hαi => Finset.prod_congr rfl fun s hs => ?_⟩
                  have hs' : s.1 < t' + 1 := (Finset.mem_filter.mp hs).2
                  have hi : j - (L₀ - s.1) * G_reset < w.1.length := by
                    have h1 : (L₀ - s.1) * G_reset ≥ (L₀ - t') * G_reset := Nat.mul_le_mul_right G_reset (by omega)
                    have h2 : (L₀ - t') * G_reset ≤ L₀ * G_reset := Nat.mul_le_mul_right G_reset (by omega)
                    omega
                  have hα01 := cylSet_subset_Ioo w.2.2 hα
                  have hdw : cfDigit α (j - (L₀ - s.1) * G_reset) = w.1[j - (L₀ - s.1) * G_reset] := by
                    simpa [List.get_eq_getElem] using ((mem_cylSet_iff_digits w.2.2 hα01.1 hα01.2 hαi).mp hα) ⟨_, hi⟩
                  have ⟨ha0, _, hai⟩ := cfAlpha_irrational hα01.1 hα01.2 hαi (j - (L₀ - s.1) * G_reset)
                  have hiff : cfAlpha α (j - (L₀ - s.1) * G_reset) ∈ Ioo (0 : ℝ) (1 / 10) ↔
                      10 ≤ cfDigit α (j - (L₀ - s.1) * G_reset) := by
                    rw [Set.mem_Ioo, and_iff_right ha0]; constructor
                    · intro hlt; exact Nat.le_floor (by rw [lt_div_iff₀ ha0]; linarith : (10 : ℝ) < 1 / _).le
                    · intro hge
                      have hne : 1 / cfAlpha α (j - (L₀ - s.1) * G_reset) ≠ 10 := fun he => hai ⟨1 / 10, by
                        have : (1 / 10 : ℝ) = cfAlpha α (j - (L₀ - s.1) * G_reset) := by field_simp [ha0.ne'] at he; linarith
                        simpa using this⟩
                      have hgt : (10 : ℝ) < 1 / cfAlpha α (j - (L₀ - s.1) * G_reset) := lt_of_le_of_ne
                        ((by exact_mod_cast hge : (10 : ℝ) ≤ cfDigit α _).trans (Nat.floor_le (by positivity))) hne.symm
                      have := (lt_div_iff₀ ha0).mp hgt; linarith
                  dsimp [h_good, c_s]; rw [gaussMap_iter_eq_cfAlpha α _, dif_pos hi]
                  by_cases h10 : 10 ≤ w.1[j - (L₀ - s.1) * G_reset]
                  · rw [if_pos h10, Set.indicator_of_mem (hiff.mpr (by rw [hdw]; exact h10))]
                  · rw [if_neg h10, Set.indicator_of_notMem (fun hm => h10 (by rw [← hdw]; exact hiff.mp hm))]
                have hμ_gt : ∫ x, g_t x ∂gaussMeasure ≤ 31 / 32 := by
                  have hi_hg : Integrable h_good gaussMeasure :=
                    Integrable.of_bound hm_hg.aestronglyMeasurable 1 (by
                      filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
                      rw [Real.norm_eq_abs, abs_of_nonneg (hhg0 x (Ioo_subset_Icc_self hx))]; exact hhg1 x (Ioo_subset_Icc_self hx))
                  change ∫ x, (1 - h_good x / 4) ∂gaussMeasure ≤ 31 / 32
                  rw [integral_sub (integrable_const 1) (hi_hg.div_const 4), integral_const, integral_div]
                  simp only [probReal_univ, smul_eq_mul, one_mul]; linarith
                have hper_w : ∀ w : Wp,
                    ∫ α in cylSet w.1, Fprev α * g_t (gaussMap^[m_t] α) ≤
                      (63 / 64 : ℝ) * ∫ α in cylSet w.1, Fprev α := fun w => by
                  obtain ⟨cw, hcw0, _, hcw_eq⟩ := hFp_const w
                  have hae_w : ∀ᵐ α ∂(volume.restrict (cylSet w.1)), Irrational α := by
                    rw [ae_iff]; exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq
                      (by rw [ae_iff.mp ae_irrational_volume]))
                  have h1 : ∫ α in cylSet w.1, Fprev α * g_t (gaussMap^[m_t] α) =
                      cw * ∫ α in cylSet w.1, g_t (gaussMap^[m_t] α) := by
                    rw [← integral_const_mul]
                    refine integral_congr_ae ?_
                    filter_upwards [ae_restrict_mem (measurableSet_cylSet w.2.2), hae_w] with α hα hαi
                    rw [hcw_eq α hα hαi]
                  have h2 : ∫ α in cylSet w.1, Fprev α = cw * (volume (cylSet w.1)).toReal := by
                    rw [mul_comm, ← smul_eq_mul]
                    calc ∫ α in cylSet w.1, Fprev α = ∫ _ in cylSet w.1, cw := by
                          refine integral_congr_ae ?_
                          filter_upwards [ae_restrict_mem (measurableSet_cylSet w.2.2), hae_w] with α hα hαi
                          exact hcw_eq α hα hαi
                      _ = volume.real (cylSet w.1) • cw := setIntegral_const cw
                      _ = (volume (cylSet w.1)).toReal • cw := rfl
                  have hψ := psi_mixing_cyl_vol w.2.2 hm_gt zero_le_one
                    (fun x hx => by rw [abs_of_nonneg (hgt_bd x hx).1]; exact (hgt_bd x hx).2) (m_t - m_prev)
                  have hgap : m_prev + (m_t - m_prev) = m_t := by omega
                  have hmp_le : m_prev ≤ m_t := by omega
                  rw [w.2.1, hgap] at hψ
                  have habs_le : ∫ x, |g_t x| ∂gaussMeasure ≤ 1 := by
                    calc ∫ x, |g_t x| ∂gaussMeasure ≤ ∫ _, (1 : ℝ) ∂gaussMeasure := integral_mono_ae
                          (Integrable.of_bound hm_gt.aestronglyMeasurable 1 (by
                            filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
                            rw [Real.norm_eq_abs, abs_of_nonneg (hgt_bd x (Ioo_subset_Icc_self hx)).1]; exact (hgt_bd x (Ioo_subset_Icc_self hx)).2)).abs
                          (integrable_const 1)
                          (by filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx
                              rw [abs_of_nonneg (hgt_bd x (Ioo_subset_Icc_self hx)).1]; exact (hgt_bd x (Ioo_subset_Icc_self hx)).2)
                      _ = 1 := by simp
                  have hcr : gaussMixC * gaussMixRho ^ (m_t - m_prev) ≤ 1 / 64 := by
                    have hge : 2 * G₁ - 1 ≤ m_t - m_prev := by omega
                    have hpow : gaussMixRho ^ (m_t - m_prev) ≤ gaussMixRho ^ G₁ :=
                      pow_le_pow_of_le_one gaussMixRho_pos.le gaussMixRho_lt_one.le (by omega)
                    exact (mul_le_mul_of_nonneg_left hpow gaussMixC_pos.le).trans (hG₁_mix_le.trans (min_le_left _ _))
                  have hvol_nn : 0 ≤ (volume (cylSet w.1)).toReal := ENNReal.toReal_nonneg
                  have hle_g : ∫ α in cylSet w.1, g_t (gaussMap^[m_t] α) ≤
                      (63 / 64 : ℝ) * (volume (cylSet w.1)).toReal := by
                    have := (abs_le.mp hψ).2
                    nlinarith [mul_le_mul_of_nonneg_left habs_le
                      (mul_nonneg (mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le (m_t - m_prev))) hvol_nn)]
                  rw [h1, h2]
                  calc cw * ∫ α in cylSet w.1, g_t (gaussMap^[m_t] α)
                      ≤ cw * ((63 / 64 : ℝ) * (volume (cylSet w.1)).toReal) := mul_le_mul_of_nonneg_left hle_g hcw0
                    _ = (63 / 64 : ℝ) * (cw * (volume (cylSet w.1)).toReal) := by ring
                have hi_fg : IntegrableOn (fun α => Fprev α * g_t (gaussMap^[m_t] α)) (Ioo (0 : ℝ) 1) volume :=
                  Integrable.of_bound (hm_Fp.mul (hm_gt.comp (measurable_gaussMap.iterate m_t))).aestronglyMeasurable 1 (by
                    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
                    have hgm : gaussMap^[m_t] α ∈ Icc (0 : ℝ) 1 := by
                      cases m_t with
                      | zero => exact Ioo_subset_Icc_self hα
                      | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hFp_bd α hα).1 (hgt_bd _ hgm).1)]
                    exact mul_le_one₀ (hFp_bd α hα).2 (hgt_bd _ hgm).1 (hgt_bd _ hgm).2)
                have hi_f : IntegrableOn Fprev (Ioo (0 : ℝ) 1) volume :=
                  Integrable.of_bound hm_Fp.aestronglyMeasurable 1 (by
                    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
                    rw [Real.norm_eq_abs, abs_of_nonneg (hFp_bd α hα).1]; exact (hFp_bd α hα).2)
                have hsumm_f : Summable (fun w : Wp => ∫ α in cylSet w.1, Fprev α) :=
                  Summable.of_nonneg_of_le
                    (fun w => setIntegral_nonneg (measurableSet_cylSet w.2.2) fun α hα => (hFp_bd α (cylSet_subset_Ioo w.2.2 hα)).1)
                    (fun w => (setIntegral_mono_on (hi_f.mono_set (cylSet_subset_Ioo w.2.2))
                      (integrableOn_const (hs := volume_cylSet_ne_top w.2.2)) (measurableSet_cylSet w.2.2)
                      fun α hα => (hFp_bd α (cylSet_subset_Ioo w.2.2 hα)).2).trans_eq (by
                        rw [setIntegral_const, smul_eq_mul, mul_one]; rfl))
                    hsummp
                have hsumm_fg : Summable (fun w : Wp => ∫ α in cylSet w.1, Fprev α * g_t (gaussMap^[m_t] α)) :=
                  Summable.of_nonneg_of_le
                    (fun w => setIntegral_nonneg (measurableSet_cylSet w.2.2) fun α hα => by
                      have hgm : gaussMap^[m_t] α ∈ Icc (0 : ℝ) 1 := by
                        cases m_t with
                        | zero => exact Ioo_subset_Icc_self (cylSet_subset_Ioo w.2.2 hα)
                        | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                      exact mul_nonneg (hFp_bd α (cylSet_subset_Ioo w.2.2 hα)).1 (hgt_bd _ hgm).1)
                    hper_w (hsumm_f.mul_left _)
                rw [setIntegral_congr_set haep,
                  integral_iUnion (fun w => measurableSet_cylSet w.2.2) hdisjp
                    (hi_fg.mono_set (Set.iUnion_subset fun w => cylSet_subset_Ioo w.2.2))]
                calc ∑' w : Wp, ∫ α in cylSet w.1, Fprev α * g_t (gaussMap^[m_t] α)
                    ≤ ∑' w : Wp, (63 / 64 : ℝ) * ∫ α in cylSet w.1, Fprev α :=
                      hsumm_fg.tsum_le_tsum hper_w (hsumm_f.mul_left _)
                  _ = (63 / 64 : ℝ) * ∑' w : Wp, ∫ α in cylSet w.1, Fprev α := tsum_mul_left
                  _ = (63 / 64 : ℝ) * ∫ α in Ioo (0 : ℝ) 1, Fprev α := by
                      rw [← integral_iUnion (fun w => measurableSet_cylSet w.2.2) hdisjp
                        (hi_f.mono_set (Set.iUnion_subset fun w => cylSet_subset_Ioo w.2.2)),
                        ← setIntegral_congr_set haep]
                  _ ≤ (63 / 64 : ℝ) * (63 / 64 : ℝ) ^ (t' + 1) := mul_le_mul_of_nonneg_left ih' (by norm_num)
                  _ = (63 / 64 : ℝ) ^ (t' + 2) := by ring
      simpa [Finset.filter_true_of_mem (fun s : Fin L₀ => fun _ => s.2)] using hstep L₀ le_rfl
    have hmode_bd : ∀ (n j : ℕ) (k : Fin L₀ → ℤ) (s_star : Fin L₀),
        3 ≤ n → 1 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 3 → L ≤ j → j < rLow n →
        k ∈ Knonzero → k s_star ≠ 0 → (∀ s : Fin L₀, s_star.1 < s.1 → k s = 0) →
          ‖∫ α in Ioo (0 : ℝ) 1,
            ∏ s : Fin L₀,
              ((if k s = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
                else d_r (k s) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
                eChar (k s) ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))‖ ≤
          128 * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) / (n : ℝ) +
            (volume.restrict (Ioo (0 : ℝ) 1)).real
              {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / (Real.log (n : ℝ)) ^ 3 < (convQ α (rLow n) : ℝ)} +
            ∑ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1),
              (let m := j - (L₀ - s.1) * G_reset - G₁
               let Bv := Nat.ceil ((Real.log (n : ℝ)) ^ 2)
               let Asc := (n : ℝ) / ((Bv : ℝ) ^ G₁ * (Real.log (n : ℝ)) ^ 2)
               16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ) +
                 (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ)) +
                 (1 + Real.exp 2) * μg * (volume.restrict (Ioo (0 : ℝ) 1)).real
                   {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                     Asc * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) < (convQ α m : ℝ) ^ 2 ∧
                     (convQ α m : ℝ) ^ 2 < 2 * (K_r : ℝ) * (n : ℝ) * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) / η} +
                 (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg) := by
      intro n j k s_star hn3 hQ1_in hjL hjR hknz hks_ne hgt_zero
      have hk_mem : k ∈ Ktuples := Finset.mem_of_mem_erase hknz
      have hk_bd : ∀ s : Fin L₀, k s ∈ Kset := fun s => (Fintype.mem_piFinset.mp hk_mem) s
      let idx : Fin L₀ → ℕ := fun s => j - (L₀ - s.1) * G_reset
      have hidx_pos : ∀ s : Fin L₀, 1 ≤ idx s := fun s => by
        dsimp [idx]
        have : (L₀ - s.1) * G_reset ≤ L₀ * G_reset := Nat.mul_le_mul_right G_reset (by omega)
        omega
      have hidx_lt : ∀ s : Fin L₀, idx s < j := fun s => by
        dsimp [idx]
        have h1 : 1 * G_reset ≤ (L₀ - s.1) * G_reset := Nat.mul_le_mul_right G_reset (by omega)
        have h2 : (L₀ - s.1) * G_reset ≤ L₀ * G_reset := Nat.mul_le_mul_right G_reset (by omega)
        omega
      have hidx_gap : ∀ s₁ s₂ : Fin L₀, s₁.1 < s₂.1 → idx s₁ + G_reset = idx s₂ → True := fun _ _ _ _ => trivial
      have hidx_step : ∀ s₁ s₂ : Fin L₀, s₁.1 < s₂.1 → idx s₂ - idx s₁ = (s₂.1 - s₁.1) * G_reset := fun s₁ s₂ hlt => by
        dsimp [idx]
        have h1 : (L₀ - s₂.1) * G_reset ≤ (L₀ - s₁.1) * G_reset := Nat.mul_le_mul_right G_reset (by omega)
        have h2 : (L₀ - s₁.1) * G_reset ≤ L₀ * G_reset := Nat.mul_le_mul_right G_reset (by omega)
        have h3 : (L₀ - s₁.1) - (L₀ - s₂.1) = s₂.1 - s₁.1 := by omega
        have h4 : (L₀ - s₁.1) * G_reset = (L₀ - s₂.1) * G_reset + (s₂.1 - s₁.1) * G_reset := by
          rw [← Nat.add_mul]; congr 1; omega
        have h5 : (L₀ - s₁.1) * G_reset ≤ j := h2.trans (by omega)
        omega
      let S : Finset (ℕ × ℤ) := (Finset.univ.filter fun s : Fin L₀ => s.1 ≤ s_star.1 ∧ k s ≠ 0).image fun s => (idx s, k s)
      let S' : Finset (ℕ × ℤ) := (Finset.univ.filter fun s : Fin L₀ => s.1 < s_star.1 ∧ k s ≠ 0).image fun s => (idx s, k s)
      have hidx_inj : Function.Injective idx := fun s₁ s₂ heq => by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have := hidx_step s₁ s₂ hlt; rw [heq, Nat.sub_self] at this
          have : 1 * G_reset ≤ (s₂.1 - s₁.1) * G_reset := Nat.mul_le_mul_right G_reset (by omega)
          omega
        · have := hidx_step s₂ s₁ hgt; rw [heq, Nat.sub_self] at this
          have : 1 * G_reset ≤ (s₁.1 - s₂.1) * G_reset := Nat.mul_le_mul_right G_reset (by omega)
          omega
      have hphase_eq : ∀ α : ℝ,
          (∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 ≤ s_star.1),
            eChar (k s) ((n : ℝ) * convTheta α (idx s))) =
          eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) := fun α => by
        have h1 : ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1 =
            ∑ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 ≤ s_star.1 ∧ k s ≠ 0),
              (k s : ℝ) * convTheta α (idx s) :=
          Finset.sum_image fun s₁ _ s₂ _ h => hidx_inj (Prod.mk.inj h).1
        rw [h1, Finset.mul_sum]
        have hprod_e : ∀ (T : Finset (Fin L₀)) (f : Fin L₀ → ℝ),
            ∏ s ∈ T, eChar 1 (f s) = eChar 1 (∑ s ∈ T, f s) := fun T f => by
          induction T using Finset.cons_induction with
          | empty => simp [eChar]
          | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← eChar_add]
        rw [← hprod_e]
        symm
        rw [← Finset.prod_subset (s₁ := Finset.univ.filter fun s : Fin L₀ => s.1 ≤ s_star.1 ∧ k s ≠ 0)
          (s₂ := Finset.univ.filter fun s : Fin L₀ => s.1 ≤ s_star.1)
          (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1⟩)]
        · refine Finset.prod_congr rfl fun s _ => ?_
          simp [eChar]; ring_nf
        · intro s hs hnot
          have hs1 : s.1 ≤ s_star.1 := (Finset.mem_filter.mp hs).2
          have hks0 : k s = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hne⟩)
          simp [hks0, eChar]
      have hphase_split : ∀ α : ℝ,
          (∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) =
          (∑ p ∈ S', (p.2 : ℝ) * convTheta α p.1) + (k s_star : ℝ) * convTheta α (idx s_star) := fun α => by
        have hS_eq : S = insert (idx s_star, k s_star) S' := by
          ext p; simp only [S, S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨s, ⟨hle, hne⟩, rfl⟩
            rcases eq_or_lt_of_le hle with heq | hlt
            · left; exact Prod.ext (congrArg idx (Fin.ext heq)) (congrArg k (Fin.ext heq))
            · right; exact ⟨s, ⟨hlt, hne⟩, rfl⟩
          · rintro (rfl | ⟨s, ⟨hlt, hne⟩, rfl⟩)
            · exact ⟨s_star, ⟨le_rfl, hks_ne⟩, rfl⟩
            · exact ⟨s, ⟨hlt.le, hne⟩, rfl⟩
        have hnot_mem : (idx s_star, k s_star) ∉ S' := by
          simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
          intro s ⟨hlt, _⟩ heq; exact absurd (hidx_inj (Prod.mk.inj heq).1) (by intro h; rw [h] at hlt; omega)
        rw [hS_eq, Finset.sum_insert hnot_mem, add_comm]
      have hdom_sum : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {m : ℕ} (hwlen : w.length = m) (hm : idx s_star ≤ m),
          ∑ p ∈ S', |(p.2 : ℝ)| * ((cylTuple (w.take p.1)).2.1 : ℝ) ≤
            ((cylTuple (w.take (idx s_star))).2.1 : ℝ) / 2 := by
        intro w hw m hwlen hm
        have hsum_img : ∑ p ∈ S', |(p.2 : ℝ)| * ((cylTuple (w.take p.1)).2.1 : ℝ) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1 ∧ k s ≠ 0),
              |(k s : ℝ)| * ((cylTuple (w.take (idx s))).2.1 : ℝ) :=
          Finset.sum_image fun s₁ _ s₂ _ h => hidx_inj (Prod.mk.inj h).1
        rw [hsum_img]
        have heach : ∀ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1 ∧ k s ≠ 0),
            |(k s : ℝ)| * ((cylTuple (w.take (idx s))).2.1 : ℝ) ≤
              ((cylTuple (w.take (idx s_star))).2.1 : ℝ) / (2 * (L₀ : ℝ)) := fun s hs => by
          have hlt : s.1 < s_star.1 := (Finset.mem_filter.mp hs).2.1
          have hks : |(k s : ℝ)| ≤ 2000 := by
            have := hk_bd s; simp only [Kset, Finset.mem_Icc, hKr_eq] at this
            rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _ )
          have hgap : idx s_star - idx s ≥ 2 * G₁ := by
            have := hidx_step s s_star hlt
            have : 1 * G_reset ≤ (s_star.1 - s.1) * G_reset := Nat.mul_le_mul_right G_reset (by omega)
            omega
          have htake_eq : w.take (idx s_star) = w.take (idx s) ++ (w.drop (idx s)).take (idx s_star - idx s) := by
            have := List.take_append_drop (idx s) (w.take (idx s_star))
            rw [List.take_take, Nat.min_eq_left (by omega)] at this
            rw [← this, List.drop_take]
          have hqgap : 2 ^ G₁ * (cylTuple (w.take (idx s))).2.1 ≤ (cylTuple (w.take (idx s_star))).2.1 := by
            rw [htake_eq]
            refine cylTuple_q_gap_le
              (fun d hd => hw d (List.mem_of_mem_take hd))
              (fun d hd => hw d (List.mem_of_mem_drop (List.mem_of_mem_take hd))) G₁ ?_
            rw [List.length_take, List.length_drop, hwlen]; omega
          have hqgap_r : (2 ^ G₁ : ℝ) * ((cylTuple (w.take (idx s))).2.1 : ℝ) ≤
              ((cylTuple (w.take (idx s_star))).2.1 : ℝ) := by exact_mod_cast hqgap
          have h4L : (4000 : ℝ) * (L₀ : ℝ) ≤ (2 ^ G₁ : ℝ) := by exact_mod_cast hG₁_dom
          have hq_le : ((cylTuple (w.take (idx s))).2.1 : ℝ) ≤
              ((cylTuple (w.take (idx s_star))).2.1 : ℝ) / (4000 * (L₀ : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) (cylTuple (w.take (idx s))).2.1]
          calc |(k s : ℝ)| * ((cylTuple (w.take (idx s))).2.1 : ℝ)
              ≤ 2000 * (((cylTuple (w.take (idx s_star))).2.1 : ℝ) / (4000 * (L₀ : ℝ))) :=
                mul_le_mul hks hq_le (Nat.cast_nonneg _) (by norm_num)
            _ = ((cylTuple (w.take (idx s_star))).2.1 : ℝ) / (2 * (L₀ : ℝ)) := by
                field_simp [(by positivity : (L₀ : ℝ) ≠ 0)]; ring
        calc ∑ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1 ∧ k s ≠ 0),
                |(k s : ℝ)| * ((cylTuple (w.take (idx s))).2.1 : ℝ)
            ≤ ∑ _ ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1 ∧ k s ≠ 0),
                ((cylTuple (w.take (idx s_star))).2.1 : ℝ) / (2 * (L₀ : ℝ)) := Finset.sum_le_sum heach
          _ = ((Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1 ∧ k s ≠ 0)).card : ℝ) *
                (((cylTuple (w.take (idx s_star))).2.1 : ℝ) / (2 * (L₀ : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (L₀ : ℝ) * (((cylTuple (w.take (idx s_star))).2.1 : ℝ) / (2 * (L₀ : ℝ))) :=
              mul_le_mul_of_nonneg_right
                (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin L₀))
                (by positivity)
          _ = ((cylTuple (w.take (idx s_star))).2.1 : ℝ) / 2 := by
              have hL₀_ne : (L₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : L₀ ≠ 0)
              field_simp [hL₀_ne]
      have hΛ_any : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {m : ℕ} (hwlen : w.length = m) (hm : idx s_star ≤ m),
          ((cylTuple (w.take (idx s_star))).2.1 : ℝ) / 2 ≤
            |((∑ p ∈ S, (-1 : ℤ) ^ (p.1 + m) * p.2 * ((cylTuple (w.take p.1)).2.1 : ℤ) : ℤ) : ℝ)| := by
        intro w hw m hwlen hm
        have hS_eq : S = insert (idx s_star, k s_star) S' := by
          ext p; simp only [S, S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨s, ⟨hle, hne⟩, rfl⟩
            rcases eq_or_lt_of_le hle with heq | hlt
            · left; exact Prod.ext (congrArg idx (Fin.ext heq)) (congrArg k (Fin.ext heq))
            · right; exact ⟨s, ⟨hlt, hne⟩, rfl⟩
          · rintro (rfl | ⟨s, ⟨hlt, hne⟩, rfl⟩)
            · exact ⟨s_star, ⟨le_rfl, hks_ne⟩, rfl⟩
            · exact ⟨s, ⟨hlt.le, hne⟩, rfl⟩
        have hnot_mem : (idx s_star, k s_star) ∉ S' := by
          simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
          intro s ⟨hlt, _⟩ heq; exact absurd (hidx_inj (Prod.mk.inj heq).1) (by intro h; rw [h] at hlt; omega)
        rw [hS_eq, Finset.sum_insert hnot_mem, Int.cast_add]
        set A : ℝ := (((-1 : ℤ) ^ (idx s_star + m) * k s_star * ((cylTuple (w.take (idx s_star))).2.1 : ℤ) : ℤ) : ℝ)
        set B : ℝ := ((∑ p ∈ S', (-1 : ℤ) ^ (p.1 + m) * p.2 * ((cylTuple (w.take p.1)).2.1 : ℤ) : ℤ) : ℝ)
        have hA_lb : ((cylTuple (w.take (idx s_star))).2.1 : ℝ) ≤ |A| := by
          dsimp [A]; push_cast
          have hqn : (0 : ℝ) ≤ ((cylTuple (w.take (idx s_star))).2.1 : ℝ) := Nat.cast_nonneg _
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hqn]
          have hk1 : (1 : ℝ) ≤ |(k s_star : ℝ)| := by exact_mod_cast Int.one_le_abs hks_ne
          exact le_mul_of_one_le_left hqn hk1
        have hB_ub : |B| ≤ ((cylTuple (w.take (idx s_star))).2.1 : ℝ) / 2 := by
          dsimp [B]; push_cast
          calc |∑ p ∈ S', (-1 : ℝ) ^ (p.1 + m) * (p.2 : ℝ) * ((cylTuple (w.take p.1)).2.1 : ℝ)|
              ≤ ∑ p ∈ S', |(-1 : ℝ) ^ (p.1 + m) * (p.2 : ℝ) * ((cylTuple (w.take p.1)).2.1 : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ p ∈ S', |(p.2 : ℝ)| * ((cylTuple (w.take p.1)).2.1 : ℝ) :=
                Finset.sum_congr rfl fun p _ => by
                  have hqn : (0 : ℝ) ≤ ((cylTuple (w.take p.1)).2.1 : ℝ) := Nat.cast_nonneg _
                  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hqn]
            _ ≤ ((cylTuple (w.take (idx s_star))).2.1 : ℝ) / 2 := hdom_sum hw hwlen hm
        have hrev : |A| - |B| ≤ |A + B| := by
          have h1 := abs_sub_abs_le_abs_sub A (-B)
          rw [abs_neg, sub_neg_eq_add] at h1
          exact h1
        linarith
      have hvar_any : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {m : ℕ} (hwlen : w.length = m) (hm : idx s_star ≤ m),
          ∑ p ∈ S, |(p.2 : ℝ)| * ((cylTuple (w.take p.1)).2.1 : ℝ) ≤
            2 * (K_r : ℝ) * ((cylTuple (w.take (idx s_star))).2.1 : ℝ) := by
        intro w hw m hwlen hm
        have hS_eq : S = insert (idx s_star, k s_star) S' := by
          ext p; simp only [S, S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨s, ⟨hle, hne⟩, rfl⟩
            rcases eq_or_lt_of_le hle with heq | hlt
            · left; exact Prod.ext (congrArg idx (Fin.ext heq)) (congrArg k (Fin.ext heq))
            · right; exact ⟨s, ⟨hlt, hne⟩, rfl⟩
          · rintro (rfl | ⟨s, ⟨hlt, hne⟩, rfl⟩)
            · exact ⟨s_star, ⟨le_rfl, hks_ne⟩, rfl⟩
            · exact ⟨s, ⟨hlt.le, hne⟩, rfl⟩
        have hnot_mem : (idx s_star, k s_star) ∉ S' := by
          simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
          intro s ⟨hlt, _⟩ heq; exact absurd (hidx_inj (Prod.mk.inj heq).1) (by intro h; rw [h] at hlt; omega)
        rw [hS_eq, Finset.sum_insert hnot_mem]
        have hks : |(k s_star : ℝ)| ≤ (K_r : ℝ) := by
          have := hk_bd s_star; simp only [Kset, Finset.mem_Icc, hKr_eq] at this ⊢
          rw [abs_le]; constructor <;> exact_mod_cast (by omega : _ ≤ _)
        have hdom := hdom_sum hw hwlen hm
        have hKr1 : (1 : ℝ) ≤ (K_r : ℝ) := by subst hKr_eq; norm_num
        have hq_nn : (0 : ℝ) ≤ ((cylTuple (w.take (idx s_star))).2.1 : ℝ) := Nat.cast_nonneg _
        nlinarith
      let w0 : ℝ → ℂ := fun α =>
        (∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1),
          (if k s = 0 then (1 - h_good (gaussMap^[idx s] α) / 4 : ℂ)
            else d_r (k s) * (h_good (gaussMap^[idx s] α) : ℂ))) *
          d_r (k s_star)
      have hm_w0 : Measurable w0 :=
        (Finset.measurable_prod _ fun s _ => by
          by_cases h0 : k s = 0
          · simp only [h0, ↓reduceIte]
            exact measurable_const.sub ((Complex.measurable_ofReal.comp (hm_hg.comp (measurable_gaussMap.iterate (idx s)))).div_const 4)
          · simp only [h0, ↓reduceIte]
            exact measurable_const.mul (Complex.measurable_ofReal.comp (hm_hg.comp (measurable_gaussMap.iterate (idx s))))).mul
          measurable_const
      have hw0_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖w0 α‖ ≤ 1 := fun α hα => by
        dsimp [w0]; rw [norm_mul, norm_prod]
        refine mul_le_one₀ (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun s _ => ?_)
          (norm_nonneg _) (hdr_bd (k s_star) (hk_bd s_star))
        have hgm : gaussMap^[idx s] α ∈ Icc (0 : ℝ) 1 := by
          cases idx s with
          | zero => exact Ioo_subset_Icc_self hα
          | succ t => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
        by_cases h0 : k s = 0
        · simp only [h0, ↓reduceIte]
          rw [show (1 : ℂ) - (h_good (gaussMap^[idx s] α) : ℂ) / 4 = ((1 - h_good (gaussMap^[idx s] α) / 4 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hhg1 _ hgm])]
          linarith [hhg0 _ hgm]
        · simp only [h0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hhg0 _ hgm)]
          exact mul_le_one₀ (hdr_bd (k s) (hk_bd s)) (hhg0 _ hgm) (hhg1 _ hgm)
      let hg_dig : ℕ → ℝ → ℝ := fun i α => if 10 ≤ cfDigit α i then 1 else 0
      have hm_hgd : ∀ i : ℕ, Measurable (hg_dig i) := fun i =>
        Measurable.ite (measurableSet_le measurable_const (measurable_cfDigit i)) measurable_const measurable_const
      have hhgd_ae : ∀ i : ℕ, ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)),
          hg_dig i α = h_good (gaussMap^[i] α) := fun i => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
        have ⟨ha0, _, hai⟩ := cfAlpha_irrational hα.1 hα.2 hαi i
        have hiter : gaussMap^[i] α = cfAlpha α i := gaussMap_iter_eq_cfAlpha α i
        have hiff : cfAlpha α i ∈ Ioo (0 : ℝ) (1 / 10) ↔ 10 ≤ cfDigit α i := by
          rw [Set.mem_Ioo, and_iff_right ha0]
          constructor
          · intro hlt; exact Nat.le_floor (by rw [lt_div_iff₀ ha0]; linarith : (10 : ℝ) < 1 / cfAlpha α i).le
          · intro hge
            have hne : 1 / cfAlpha α i ≠ 10 := fun he => hai ⟨1 / 10, by
              have : (1 / 10 : ℝ) = cfAlpha α i := by field_simp [ha0.ne'] at he; linarith
              simpa using this⟩
            have hgt : (10 : ℝ) < 1 / cfAlpha α i := lt_of_le_of_ne
              ((by exact_mod_cast hge : (10 : ℝ) ≤ cfDigit α i).trans (Nat.floor_le (by positivity))) hne.symm
            have := (lt_div_iff₀ ha0).mp hgt; linarith
        dsimp [hg_dig, h_good]; rw [hiter]
        by_cases h10 : 10 ≤ cfDigit α i
        · rw [if_pos h10, Set.indicator_of_mem (hiff.mpr h10)]
        · rw [if_neg h10, Set.indicator_of_notMem (fun hm => h10 (hiff.mp hm))]
      have hhgd_bd : ∀ i α, 0 ≤ hg_dig i α ∧ hg_dig i α ≤ 1 := fun i α => by
        dsimp [hg_dig]; split_ifs <;> norm_num
      have hhgd_const_at : ∀ (w : List ℕ) (hw : ∀ d ∈ w, 1 ≤ d) (i : ℕ) (hi : i < w.length)
          {α : ℝ}, α ∈ cylSet w → hg_dig i α = if 10 ≤ w[i] then 1 else 0 := fun w hw i hi α hα => by
        rcases hα with ⟨y, hy, rfl⟩
        have hd := (cylMap_cfAlpha_and_digits hw hy).2 ⟨i, hi⟩
        dsimp [hg_dig]; rw [hd]; rfl
      let w0 : ℝ → ℂ := fun α =>
        (∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1),
          (if k s = 0 then (1 - (hg_dig (idx s) α : ℂ) / 4)
            else d_r (k s) * (hg_dig (idx s) α : ℂ))) *
          d_r (k s_star)
      have hm_w0 : Measurable w0 :=
        (Finset.measurable_prod _ fun s _ => by
          by_cases h0 : k s = 0
          · simp only [h0, ↓reduceIte]
            exact measurable_const.sub ((Complex.measurable_ofReal.comp (hm_hgd (idx s))).div_const 4)
          · simp only [h0, ↓reduceIte]
            exact measurable_const.mul (Complex.measurable_ofReal.comp (hm_hgd (idx s)))).mul
          measurable_const
      have hw0_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖w0 α‖ ≤ 1 := fun α _ => by
        dsimp [w0]; rw [norm_mul, norm_prod]
        refine mul_le_one₀ (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun s _ => ?_)
          (norm_nonneg _) (hdr_bd (k s_star) (hk_bd s_star))
        have ⟨h0, h1⟩ := hhgd_bd (idx s) α
        by_cases hk0 : k s = 0
        · simp only [hk0, ↓reduceIte]
          rw [show (1 : ℂ) - (hg_dig (idx s) α : ℂ) / 4 = ((1 - hg_dig (idx s) α / 4 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
          linarith
        · simp only [hk0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
          exact mul_le_one₀ (hdr_bd (k s) (hk_bd s)) h0 h1
      set logn : ℝ := Real.log (n : ℝ)
      have hlogn_pos : 0 < logn := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      set Q : ℝ := (n : ℝ) / logn ^ 3
      set Bv : ℕ := Nat.ceil (logn ^ 2)
      have hBv_pos : 1 ≤ Bv := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
        have h1 : logn ^ 2 ≤ (Bv : ℝ) := Nat.le_ceil (logn ^ 2)
        rw [h0, Nat.cast_zero] at h1
        exact not_lt_of_ge h1 (sq_pos_of_pos hlogn_pos))
      set Asc : ℝ := (n : ℝ) / ((Bv : ℝ) ^ G₁ * logn ^ 2)
      have hAsc_pos : 0 < Asc := by positivity
      have hpart_s : ∀ s : Fin L₀, s.1 < s_star.1 ∨ s = s_star ∨ s_star.1 < s.1 := fun s => by
        rcases lt_trichotomy s.1 s_star.1 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr h)
      have hint_eq : ∫ α in Ioo (0 : ℝ) 1,
          ∏ s : Fin L₀,
            ((if k s = 0 then (1 - h_good (gaussMap^[idx s] α) / 4 : ℂ)
              else d_r (k s) * (h_good (gaussMap^[idx s] α) : ℂ)) *
              eChar (k s) ((n : ℝ) * convTheta α (idx s))) =
        ∫ α in Ioo (0 : ℝ) 1,
          w0 α * eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
            (h_good (gaussMap^[idx s_star] α) : ℂ) *
            ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1),
              (1 - (hg_dig (idx s) α : ℂ) / 4) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr hhgd_ae] with α hα_all
        have hpart : (Finset.univ : Finset (Fin L₀)) =
            ((Finset.univ.filter fun s : Fin L₀ => s.1 < s_star.1) ∪ {s_star}) ∪
            (Finset.univ.filter fun s : Fin L₀ => s_star.1 < s.1) := by
          ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
            Finset.mem_singleton, Fin.ext_iff, true_iff]
          omega
        have hd12 : Disjoint (Finset.univ.filter fun s : Fin L₀ => s.1 < s_star.1) {s_star} :=
          Finset.disjoint_singleton_right.mpr (by simp)
        have hd123 : Disjoint ((Finset.univ.filter fun s : Fin L₀ => s.1 < s_star.1) ∪ {s_star})
            (Finset.univ.filter fun s : Fin L₀ => s_star.1 < s.1) :=
          Finset.disjoint_left.mpr fun s hs1 hs2 => by
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff] at hs1 hs2; omega
        have hle_eq : (Finset.univ.filter fun s : Fin L₀ => s.1 < s_star.1) ∪ {s_star} =
            Finset.univ.filter fun s : Fin L₀ => s.1 ≤ s_star.1 := by
          ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hpart, Finset.prod_union hd123, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have hgt1 : ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1),
            eChar (k s) ((n : ℝ) * convTheta α (idx s)) = 1 :=
          Finset.prod_eq_one fun s hs => by rw [hgt_zero s (Finset.mem_filter.mp hs).2, eChar_zero]
        have hgt2 : ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1),
            (if k s = 0 then (1 - h_good (gaussMap^[idx s] α) / 4 : ℂ)
              else d_r (k s) * (h_good (gaussMap^[idx s] α) : ℂ)) =
            ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1),
              (1 - (hg_dig (idx s) α : ℂ) / 4) :=
          Finset.prod_congr rfl fun s hs => by
            rw [hgt_zero s (Finset.mem_filter.mp hs).2, ← hα_all (idx s)]; simp
        have hle_e : ∏ s ∈ (Finset.univ.filter fun s : Fin L₀ => s.1 < s_star.1) ∪ {s_star},
            eChar (k s) ((n : ℝ) * convTheta α (idx s)) =
            eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) := by
          rw [hle_eq]; exact hphase_eq α
        have hle_w : ∏ s ∈ (Finset.univ.filter fun s : Fin L₀ => s.1 < s_star.1) ∪ {s_star},
            (if k s = 0 then (1 - h_good (gaussMap^[idx s] α) / 4 : ℂ)
              else d_r (k s) * (h_good (gaussMap^[idx s] α) : ℂ)) =
            w0 α * (h_good (gaussMap^[idx s_star] α) : ℂ) := by
          rw [Finset.prod_union hd12, Finset.prod_singleton]
          dsimp [w0]; simp only [hks_ne, ↓reduceIte]
          have : ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1),
              (if k s = 0 then (1 - h_good (gaussMap^[idx s] α) / 4 : ℂ)
                else d_r (k s) * (h_good (gaussMap^[idx s] α) : ℂ)) =
              ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1),
              (if k s = 0 then (1 - (hg_dig (idx s) α : ℂ) / 4)
                else d_r (k s) * (hg_dig (idx s) α : ℂ)) :=
            Finset.prod_congr rfl fun s _ => by rw [← hα_all (idx s)]
          rw [this]; ring
        rw [hgt1, mul_one, hgt2, hle_e, hle_w]
        have hfilt : (((Finset.univ.filter fun s : Fin L₀ => s.1 < s_star.1) ∪ {s_star}) ∪
            (Finset.univ.filter fun s : Fin L₀ => s_star.1 < s.1)) = Finset.univ := hpart.symm
        rw [← hpart]; ring
      rw [hint_eq]
      have hpeel : ∀ t : ℕ, s_star.1 < t → t ≤ L₀ →
          ‖∫ α in Ioo (0 : ℝ) 1,
            w0 α * eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
              (h_good (gaussMap^[idx s_star] α) : ℂ) *
              ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t),
                (1 - (hg_dig (idx s) α : ℂ) / 4)‖ ≤
          128 * Q / (n : ℝ) +
            (volume.restrict (Ioo (0 : ℝ) 1)).real
              {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)} +
            ∑ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t),
              (let m := idx s - G₁
               16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ) +
                 (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ)) +
                 (1 + Real.exp 2) * μg * (volume.restrict (Ioo (0 : ℝ) 1)).real
                   {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                     Asc * (convQ α (idx s_star) : ℝ) < (convQ α m : ℝ) ^ 2 ∧
                     (convQ α m : ℝ) ^ 2 < 2 * (K_r : ℝ) * (n : ℝ) * (convQ α (idx s_star) : ℝ) / η} +
                 (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg) := by
        intro t ht_gt ht_le
        induction t with
        | zero => omega
        | succ t ih =>
            by_cases hbase : t = s_star.1
            · subst hbase
              have hempty : (Finset.univ.filter fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < s_star.1 + 1) = ∅ := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
              simp only [hempty, Finset.prod_empty, mul_one, Finset.sum_empty, add_zero]
              by_cases hQ1 : 1 ≤ Q
              ·
                let f_base : ℝ → ℂ := fun α =>
                  w0 α * eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
                    (h_good (gaussMap^[idx s_star] α) : ℂ)
                have hm_fb : Measurable f_base :=
                  (hm_w0.mul ((eChar_continuous 1).measurable.comp (measurable_const.mul
                    (Finset.measurable_sum S fun p _ => measurable_const.mul (measurable_convTheta p.1))))).mul
                    (Complex.measurable_ofReal.comp (hm_hg.comp (measurable_gaussMap.iterate (idx s_star))))
                have hfb_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖f_base α‖ ≤ 1 := fun α hα => by
                  dsimp [f_base]; rw [norm_mul, norm_mul, eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
                  have hgm : gaussMap^[idx s_star] α ∈ Icc (0 : ℝ) 1 := by
                    cases idx s_star with
                    | zero => exact Ioo_subset_Icc_self hα
                    | succ r => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                  rw [abs_of_nonneg (hhg0 _ hgm)]
                  exact mul_le_one₀ (hw0_bd α hα) (hhg0 _ hgm) (hhg1 _ hgm)
                have hi_fb : IntegrableOn f_base (Ioo (0 : ℝ) 1) volume :=
                  Integrable.of_bound hm_fb.aestronglyMeasurable 1 (by
                    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα; exact hfb_bd α hα)
                let E_le : Set ℝ := {α | (convQ α (idx s_star) : ℝ) ≤ Q}
                let E_gt : Set ℝ := {α | Q < (convQ α (idx s_star) : ℝ)}
                have hm_Ele : MeasurableSet E_le :=
                  measurableSet_le ((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ (idx s_star))) measurable_const
                have hsplit_q : ∫ α in Ioo (0 : ℝ) 1, f_base α =
                    (∫ α in Ioo (0 : ℝ) 1, (if (convQ α (idx s_star) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * f_base α) +
                    (∫ α in Ioo (0 : ℝ) 1, E_gt.indicator f_base α) := by
                  have hi1 : IntegrableOn (fun α => (if (convQ α (idx s_star) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * f_base α) (Ioo (0 : ℝ) 1) volume :=
                    Integrable.of_bound ((Measurable.ite hm_Ele measurable_const measurable_const).mul hm_fb).aestronglyMeasurable 1 (by
                      filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
                      by_cases hq : (convQ α (idx s_star) : ℝ) ≤ Q <;> simp [hq, hfb_bd α hα])
                  have hi2 : IntegrableOn (E_gt.indicator f_base) (Ioo (0 : ℝ) 1) volume :=
                    hi_fb.indicator (measurableSet_lt measurable_const ((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ (idx s_star))))
                  rw [← integral_add hi1 hi2]
                  refine setIntegral_congr_fun measurableSet_Ioo fun α _ => ?_
                  by_cases hq : (convQ α (idx s_star) : ℝ) ≤ Q
                  · have hng : α ∉ E_gt := not_lt_of_ge hq
                    simp [hq, Set.indicator_of_notMem hng]
                  · have hg : α ∈ E_gt := lt_of_not_ge hq
                    simp [hq, Set.indicator_of_mem hg]
                have h1_kill : ‖∫ α in Ioo (0 : ℝ) 1,
                    (if (convQ α (idx s_star) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * f_base α‖ ≤ 128 * Q / (n : ℝ) := by
                  have hosc := osc_phase_top_kill (hidx_pos s_star) (by omega : 0 < n) hQ1
                    S' (fun p hp => by
                      simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                      rcases hp with ⟨s, ⟨hlt, _⟩, rfl⟩
                      have h1 : idx s_star - idx s = (s_star.1 - s.1) * G_reset := hidx_step s s_star hlt
                      have h2 : 1 * G_reset ≤ (s_star.1 - s.1) * G_reset := Nat.mul_le_mul_right G_reset (by omega)
                      omega)
                    (k s_star) (a := 0) (b := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
                    w0 hm_w0 hw0_bd
                    (fun w hwlen hw => by
                      let c_s : Fin L₀ → ℝ := fun s => if h : idx s < w.length then (if 10 ≤ w[idx s] then 1 else 0) else 0
                      have hc0 : ∀ s, 0 ≤ c_s s := fun s => by dsimp [c_s]; split_ifs <;> norm_num
                      have hc1 : ∀ s, c_s s ≤ 1 := fun s => by dsimp [c_s]; split_ifs <;> norm_num
                      refine ⟨(∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1),
                          (if k s = 0 then (1 - (c_s s : ℂ) / 4) else d_r (k s) * (c_s s : ℂ))) * d_r (k s_star),
                        ?_, fun α hα => ?_⟩
                      · rw [norm_mul, norm_prod]
                        refine mul_le_one₀ (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun s _ => ?_)
                          (norm_nonneg _) (hdr_bd (k s_star) (hk_bd s_star))
                        by_cases hk0 : k s = 0
                        · simp only [hk0, ↓reduceIte]
                          rw [show (1 : ℂ) - (c_s s : ℂ) / 4 = ((1 - c_s s / 4 : ℝ) : ℂ) by push_cast; rfl,
                            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hc1 s])]
                          linarith [hc0 s]
                        · simp only [hk0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 s)]
                          exact mul_le_one₀ (hdr_bd (k s) (hk_bd s)) (hc0 s) (hc1 s)
                      · dsimp [w0]; congr 1; refine Finset.prod_congr rfl fun s hs => ?_
                        have hlt := (Finset.mem_filter.mp hs).2
                        have h1 : idx s_star - idx s = (s_star.1 - s.1) * G_reset := hidx_step s s_star hlt
                        have h2 : 1 * G_reset ≤ (s_star.1 - s.1) * G_reset := Nat.mul_le_mul_right G_reset (by omega)
                        have hidx_w : idx s < w.length := by omega
                        have heq_c : hg_dig (idx s) α = c_s s := by
                          rw [hhgd_const_at w hw (idx s) hidx_w hα]; dsimp [c_s]; rw [dif_pos hidx_w]
                        rw [heq_c])
                    (fun w hwlen hw => by
                      have h := hΛ_any hw hwlen le_rfl
                      have hS_eq : S = insert (idx s_star, k s_star) S' := by
                        ext p; simp only [S, S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                        constructor
                        · rintro ⟨s, ⟨hle, hne⟩, rfl⟩
                          rcases eq_or_lt_of_le hle with heq | hlt
                          · left; exact Prod.ext (congrArg idx (Fin.ext heq)) (congrArg k (Fin.ext heq))
                          · right; exact ⟨s, ⟨hlt, hne⟩, rfl⟩
                        · rintro (rfl | ⟨s, ⟨hlt, hne⟩, rfl⟩)
                          · exact ⟨s_star, ⟨le_rfl, hks_ne⟩, rfl⟩
                          · exact ⟨s, ⟨hlt.le, hne⟩, rfl⟩
                      have hnot_mem : (idx s_star, k s_star) ∉ S' := by
                        simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
                        intro s ⟨hlt, _⟩ heq; exact absurd (hidx_inj (Prod.mk.inj heq).1) (by intro hx; rw [hx] at hlt; omega)
                      rw [hS_eq, Finset.sum_insert hnot_mem, add_comm] at h
                      have ht : w.take (idx s_star) = w := List.take_of_length_le hwlen.le
                      rw [ht] at h
                      simpa [show (-1 : ℤ) ^ (idx s_star + idx s_star) = 1 by
                        rw [← two_mul, pow_mul]; norm_num] using h)
                  have hcongr : ∫ α in Ioo (0 : ℝ) 1,
                      (if (convQ α (idx s_star) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * f_base α =
                      ∫ α in Ioo (0 : ℝ) 1,
                        (if (convQ α (idx s_star) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                        w0 α *
                        eChar 1 ((n : ℝ) * ((∑ p ∈ S', (p.2 : ℝ) * convTheta α p.1) +
                          (k s_star : ℝ) * convTheta α (idx s_star))) *
                        ((Ioo (0 : ℝ) (1 / 10)).indicator (fun _ => (1 : ℝ)) (gaussMap^[idx s_star] α) : ℂ) :=
                    setIntegral_congr_fun measurableSet_Ioo fun α _ => by
                      dsimp only [f_base, h_good]
                      rw [hphase_split α]
                      by_cases hm : gaussMap^[idx s_star] α ∈ Ioo (0 : ℝ) (1 / 10)
                      · simp only [Set.indicator_of_mem hm, Complex.ofReal_one]; ring
                      · simp only [Set.indicator_of_notMem hm, Complex.ofReal_zero]; ring
                  rwa [hcongr]
                have h2_tail : ‖∫ α in Ioo (0 : ℝ) 1, E_gt.indicator f_base α‖ ≤
                    (volume.restrict (Ioo (0 : ℝ) 1)).real
                      {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)} := by
                  have hm_gt : MeasurableSet E_gt :=
                    measurableSet_lt measurable_const ((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ (idx s_star)))
                  calc ‖∫ α in Ioo (0 : ℝ) 1, E_gt.indicator f_base α‖
                      ≤ ∫ α in Ioo (0 : ℝ) 1, ‖E_gt.indicator f_base α‖ := norm_integral_le_integral_norm _
                    _ ≤ ∫ α in Ioo (0 : ℝ) 1, E_gt.indicator (fun _ => (1 : ℝ)) α :=
                        integral_mono_ae (hi_fb.indicator hm_gt).norm
                          ((integrableOn_const (hs := by simp [Real.volume_Ioo])).indicator hm_gt) (by
                            filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
                            by_cases hg : α ∈ E_gt
                            · simp [Set.indicator_of_mem hg, hfb_bd α hα]
                            · simp [Set.indicator_of_notMem hg])
                    _ = (volume.restrict (Ioo (0 : ℝ) 1)).real E_gt := by
                        rw [integral_indicator hm_gt, setIntegral_const, smul_eq_mul, mul_one]
                    _ ≤ (volume.restrict (Ioo (0 : ℝ) 1)).real
                          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)} := by
                        have hcongr_m : (volume.restrict (Ioo (0 : ℝ) 1)).real E_gt =
                            (volume.restrict (Ioo (0 : ℝ) 1)).real (Ioo (0 : ℝ) 1 ∩ (E_gt ∩ {α | Irrational α})) := by
                          refine measureReal_congr ?_
                          filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
                          exact propext ⟨fun h => ⟨hα, h, hαi⟩, fun h => h.2.1⟩
                        rw [hcongr_m]
                        refine measureReal_mono ?_ (measure_ne_top _ _)
                        rintro α ⟨hα, hgt, hαi⟩
                        exact ⟨hα, hαi, lt_of_lt_of_le hgt (by
                          exact_mod_cast convQ_mono_le hα.1 hα.2 hαi (le_trans (hidx_lt s_star).le hjR.le))⟩
                rw [hsplit_q]
                exact (norm_add_le _ _).trans (add_le_add h1_kill h2_tail)
              · exact absurd hQ1_in hQ1
            ·
              have hih := ih (by omega) (by omega)
              set s₀ : Fin L₀ := ⟨t, by omega⟩
              set m : ℕ := idx s₀ - G₁
              have hm_eq : m + G₁ = idx s₀ := by
                have h1 : idx s₀ - idx s_star = (s₀.1 - s_star.1) * G_reset := hidx_step s_star s₀ (by dsimp [s₀]; omega)
                have h2 : 1 * G_reset ≤ (s₀.1 - s_star.1) * G_reset := Nat.mul_le_mul_right G_reset (by dsimp [s₀]; omega)
                omega
              have him_lt : idx s_star < m := by
                have h1 : idx s₀ - idx s_star = (s₀.1 - s_star.1) * G_reset := hidx_step s_star s₀ (by dsimp [s₀]; omega)
                have h2 : 1 * G_reset ≤ (s₀.1 - s_star.1) * G_reset := Nat.mul_le_mul_right G_reset (by dsimp [s₀]; omega)
                omega
              have hset_ins : (Finset.univ.filter fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t + 1) =
                  insert s₀ (Finset.univ.filter fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, s₀]; omega
              have hnot_s0 : s₀ ∉ (Finset.univ.filter fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t) := by
                simp [s₀]
              have hprod_ins : ∀ α : ℝ, (∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t + 1),
                  (1 - (hg_dig (idx s) α : ℂ) / 4)) =
                  (1 - (hg_dig (idx s₀) α : ℂ) / 4) *
                    ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t),
                      (1 - (hg_dig (idx s) α : ℂ) / 4) := fun α => by
                rw [hset_ins, Finset.prod_insert hnot_s0]
              simp_rw [hprod_ins]; rw [hset_ins, Finset.sum_insert hnot_s0]
              let w_t : ℝ → ℂ := fun α =>
                w0 α * ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t),
                  (1 - (hg_dig (idx s) α : ℂ) / 4)
              have hm_wt : Measurable w_t := hm_w0.mul (Finset.measurable_prod _ fun s _ =>
                measurable_const.sub ((Complex.measurable_ofReal.comp (hm_hgd (idx s))).div_const 4))
              have hwt_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖w_t α‖ ≤ 1 := fun α hα => by
                dsimp [w_t]; rw [norm_mul, norm_prod]
                refine mul_le_one₀ (hw0_bd α hα) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                  (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun s _ => ?_)
                have ⟨h0, h1⟩ := hhgd_bd (idx s) α
                rw [show (1 : ℂ) - (hg_dig (idx s) α : ℂ) / 4 = ((1 - hg_dig (idx s) α / 4 : ℝ) : ℂ) by push_cast; rfl,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
                linarith
              have hwt_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
                  ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ α ∈ cylSet w, w_t α = c := fun w hwlen hw => by
                let c_s : Fin L₀ → ℝ := fun s => if h : idx s < w.length then (if 10 ≤ w[idx s] then 1 else 0) else 0
                have hc0 : ∀ s, 0 ≤ c_s s := fun s => by dsimp [c_s]; split_ifs <;> norm_num
                have hc1 : ∀ s, c_s s ≤ 1 := fun s => by dsimp [c_s]; split_ifs <;> norm_num
                refine ⟨((∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s.1 < s_star.1),
                    (if k s = 0 then (1 - (c_s s : ℂ) / 4) else d_r (k s) * (c_s s : ℂ))) * d_r (k s_star)) *
                    (∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t), (1 - (c_s s : ℂ) / 4)),
                  ?_, fun α hα => ?_⟩
                · rw [norm_mul, norm_mul, norm_prod, norm_prod]
                  refine mul_le_one₀ (mul_le_one₀
                    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun s _ => ?_)
                    (norm_nonneg _) (hdr_bd (k s_star) (hk_bd s_star)))
                    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                    (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun s _ => ?_)
                  · by_cases hk0 : k s = 0
                    · simp only [hk0, ↓reduceIte]
                      rw [show (1 : ℂ) - (c_s s : ℂ) / 4 = ((1 - c_s s / 4 : ℝ) : ℂ) by push_cast; rfl,
                        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hc1 s])]
                      linarith [hc0 s]
                    · simp only [hk0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 s)]
                      exact mul_le_one₀ (hdr_bd (k s) (hk_bd s)) (hc0 s) (hc1 s)
                  · rw [show (1 : ℂ) - (c_s s : ℂ) / 4 = ((1 - c_s s / 4 : ℝ) : ℂ) by push_cast; rfl,
                      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hc1 s])]
                    linarith [hc0 s]
                · dsimp [w_t, w0]; congr 1
                  · congr 1; refine Finset.prod_congr rfl fun s hs => ?_
                    have hlt : s.1 < t := lt_trans (Finset.mem_filter.mp hs).2 (by omega)
                    have h1 : idx s₀ - idx s = (s₀.1 - s.1) * G_reset := hidx_step s s₀ (by dsimp [s₀]; exact hlt)
                    have h2 : 1 * G_reset ≤ (s₀.1 - s.1) * G_reset := Nat.mul_le_mul_right G_reset (by dsimp [s₀]; omega)
                    have hidx_w : idx s < w.length := by omega
                    have heq_c : hg_dig (idx s) α = c_s s := by
                      rw [hhgd_const_at w hw (idx s) hidx_w hα]; dsimp [c_s]; rw [dif_pos hidx_w]
                    rw [heq_c]
                  · refine Finset.prod_congr rfl fun s hs => ?_
                    have hlt : s.1 < t := (Finset.mem_filter.mp hs).2.2
                    have h1 : idx s₀ - idx s = (s₀.1 - s.1) * G_reset := hidx_step s s₀ (by dsimp [s₀]; exact hlt)
                    have h2 : 1 * G_reset ≤ (s₀.1 - s.1) * G_reset := Nat.mul_le_mul_right G_reset (by dsimp [s₀]; omega)
                    have hidx_w : idx s < w.length := by omega
                    have heq_c : hg_dig (idx s) α = c_s s := by
                      rw [hhgd_const_at w hw (idx s) hidx_w hα]; dsimp [c_s]; rw [dif_pos hidx_w]
                    rw [heq_c]
              have hdecomp : ∫ α in Ioo (0 : ℝ) 1,
                  w0 α * eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
                    (h_good (gaussMap^[idx s_star] α) : ℂ) *
                    ((1 - (hg_dig (idx s₀) α : ℂ) / 4) *
                      ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t),
                        (1 - (hg_dig (idx s) α : ℂ) / 4)) =
                  ((1 - μg / 4 : ℝ) : ℂ) * (∫ α in Ioo (0 : ℝ) 1,
                    w0 α * eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
                      (h_good (gaussMap^[idx s_star] α) : ℂ) *
                      ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t),
                        (1 - (hg_dig (idx s) α : ℂ) / 4)) -
                  ((1 / 4 : ℝ) : ℂ) * (∫ α in Ioo (0 : ℝ) 1,
                    (w_t α * (hg_dig (idx s_star) α : ℂ)) *
                      eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
                      ((h_good (gaussMap^[m + G₁] α) : ℂ) - (μg : ℂ))) := by
                have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioo]⟩
                have hi_1 : IntegrableOn (fun α => w0 α * eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
                    (h_good (gaussMap^[idx s_star] α) : ℂ) *
                    ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t),
                      (1 - (hg_dig (idx s) α : ℂ) / 4)) (Ioo (0 : ℝ) 1) volume :=
                  Integrable.of_bound
                    (((hm_w0.mul ((eChar_continuous 1).measurable.comp (measurable_const.mul
                      (Finset.measurable_sum S fun p _ => measurable_const.mul (measurable_convTheta p.1))))).mul
                      (Complex.measurable_ofReal.comp (hm_hg.comp (measurable_gaussMap.iterate (idx s_star))))).mul
                      (Finset.measurable_prod _ fun s _ =>
                        measurable_const.sub ((Complex.measurable_ofReal.comp (hm_hgd (idx s))).div_const 4))).aestronglyMeasurable 1
                    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
                        have hgm : gaussMap^[idx s_star] α ∈ Icc (0 : ℝ) 1 := by
                          cases idx s_star with
                          | zero => exact Ioo_subset_Icc_self hα
                          | succ r => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                        have heq_wt : w0 α * eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
                            (h_good (gaussMap^[idx s_star] α) : ℂ) *
                            ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t),
                              (1 - (hg_dig (idx s) α : ℂ) / 4) =
                            w_t α * eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
                              (h_good (gaussMap^[idx s_star] α) : ℂ) := by dsimp [w_t]; ring
                        rw [heq_wt, norm_mul, norm_mul, eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                          abs_of_nonneg (hhg0 _ hgm)]
                        exact mul_le_one₀ (hwt_bd α hα) (hhg0 _ hgm) (hhg1 _ hgm))
                have hi_2 : IntegrableOn (fun α => (w_t α * (hg_dig (idx s_star) α : ℂ)) *
                    eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
                    ((h_good (gaussMap^[m + G₁] α) : ℂ) - (μg : ℂ))) (Ioo (0 : ℝ) 1) volume :=
                  Integrable.of_bound
                    (((hm_wt.mul (Complex.measurable_ofReal.comp (hm_hgd (idx s_star)))).mul
                      ((eChar_continuous 1).measurable.comp (measurable_const.mul
                        (Finset.measurable_sum S fun p _ => measurable_const.mul (measurable_convTheta p.1))))).mul
                      ((Complex.measurable_ofReal.comp (hm_hg.comp (measurable_gaussMap.iterate (m + G₁)))).sub measurable_const)).aestronglyMeasurable 2
                    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
                        have hgm : gaussMap^[m + G₁] α ∈ Icc (0 : ℝ) 1 := by
                          cases m + G₁ with
                          | zero => exact Ioo_subset_Icc_self hα
                          | succ r => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
                        have ⟨h0, h1⟩ := hhgd_bd (idx s_star) α
                        rw [norm_mul, norm_mul, norm_mul, eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                          abs_of_nonneg h0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                        have hd : |h_good (gaussMap^[m + G₁] α) - μg| ≤ 2 :=
                          (abs_sub _ _).trans (by rw [abs_of_nonneg (hhg0 _ hgm), abs_of_nonneg (by linarith)]; linarith [hhg1 _ hgm])
                        exact (mul_le_mul (mul_le_one₀ (hwt_bd α hα) h0 h1) hd (abs_nonneg _) zero_le_one).trans_eq (one_mul 2))
                rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi_1.const_mul _) (hi_2.const_mul _)]
                refine integral_congr_ae ?_
                filter_upwards [hhgd_ae (idx s₀), hhgd_ae (idx s_star)] with α h0 hs
                rw [h0, hs, hm_eq]; dsimp [w_t]; push_cast; ring
              rw [hdecomp]
              have hpeel_step := peel_osc_factor him_lt hG₁_pos hBv_pos (by omega : 1 ≤ n) (by rw [hKr_eq]; norm_num : 1 ≤ K_r)
                S (fun p hp => by
                  simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  rcases hp with ⟨s, ⟨hle, _⟩, rfl⟩
                  rcases eq_or_lt_of_le hle with heq | hlt
                  · rw [Fin.ext heq]; exact him_lt
                  · have h1 : idx s_star - idx s = (s_star.1 - s.1) * G_reset := hidx_step s s_star hlt
                    have h2 : 1 * G_reset ≤ (s_star.1 - s.1) * G_reset := Nat.mul_le_mul_right G_reset (by omega)
                    omega)
                (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1)
                hη_pos hη1 hAsc_pos hG₁_mix1
                (fun α => w_t α * (hg_dig (idx s_star) α : ℂ))
                (hm_wt.mul (Complex.measurable_ofReal.comp (hm_hgd (idx s_star))))
                (fun α hα => by
                  have ⟨h0, h1⟩ := hhgd_bd (idx s_star) α
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
                  exact mul_le_one₀ (hwt_bd α hα) h0 h1)
                (fun w hwlen hw => by
                  obtain ⟨c1, hc1_bd, hc1_eq⟩ := hwt_const w hwlen hw
                  have hidx_w : idx s_star < w.length := by rw [hwlen]; exact him_lt
                  set c2 : ℝ := if 10 ≤ w[idx s_star] then 1 else 0
                  have hc2_0 : 0 ≤ c2 := by dsimp [c2]; split_ifs <;> norm_num
                  have hc2_1 : c2 ≤ 1 := by dsimp [c2]; split_ifs <;> norm_num
                  refine ⟨c1 * (c2 : ℂ), ?_, fun α hα => by
                    rw [hc1_eq α hα, hhgd_const_at w hw (idx s_star) hidx_w hα]⟩
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc2_0]
                  exact mul_le_one₀ hc1_bd hc2_0 hc2_1)
                (fun w hwlen hw => hΛ_any hw hwlen him_lt.le)
                (fun w hwlen hw => hvar_any hw hwlen him_lt.le)
              have h1_c : ‖((1 - μg / 4 : ℝ) : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hμg_le])]; linarith only [hμg_lb]
              have h2_c : ‖((1 / 4 : ℝ) : ℂ)‖ ≤ 1 := by norm_num
              have ht1_bd : ‖((1 - μg / 4 : ℝ) : ℂ) * (∫ α in Ioo (0 : ℝ) 1,
                  w0 α * eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
                    (h_good (gaussMap^[idx s_star] α) : ℂ) *
                    ∏ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t),
                      (1 - (hg_dig (idx s) α : ℂ) / 4))‖ ≤
                  128 * Q / (n : ℝ) +
                    (volume.restrict (Ioo (0 : ℝ) 1)).real
                      {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)} +
                    ∑ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1 ∧ s.1 < t),
                      (let m := idx s - G₁
                       16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ) +
                         (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ)) +
                         (1 + Real.exp 2) * μg * (volume.restrict (Ioo (0 : ℝ) 1)).real
                           {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                             Asc * (convQ α (idx s_star) : ℝ) < (convQ α m : ℝ) ^ 2 ∧
                             (convQ α m : ℝ) ^ 2 < 2 * (K_r : ℝ) * (n : ℝ) * (convQ α (idx s_star) : ℝ) / η} +
                         (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg) := by
                rw [norm_mul]
                exact ((mul_le_mul_of_nonneg_right h1_c (norm_nonneg _)).trans_eq (one_mul _)).trans hih
              have ht2_bd : ‖((1 / 4 : ℝ) : ℂ) * (∫ α in Ioo (0 : ℝ) 1,
                  (w_t α * (hg_dig (idx s_star) α : ℂ)) *
                    eChar 1 ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1) *
                    ((h_good (gaussMap^[m + G₁] α) : ℂ) - (μg : ℂ)))‖ ≤
                  16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ) +
                    (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ)) +
                    (1 + Real.exp 2) * μg * (volume.restrict (Ioo (0 : ℝ) 1)).real
                      {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                        Asc * (convQ α (idx s_star) : ℝ) < (convQ α m : ℝ) ^ 2 ∧
                        (convQ α m : ℝ) ^ 2 < 2 * (K_r : ℝ) * (n : ℝ) * (convQ α (idx s_star) : ℝ) / η} +
                    (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg := by
                rw [norm_mul]
                exact (mul_le_mul h2_c hpeel_step (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
              have htri := (norm_sub_le _ _).trans (add_le_add ht1_bd ht2_bd)
              dsimp only [s₀, m, Bv, Asc, logn, h_good, μg] at htri ⊢
              linarith only [htri]
      have := hpeel L₀ s_star.2 le_rfl
      simpa [Finset.filter_true_of_mem (fun s : Fin L₀ => fun _ => s.2)] using this
    have hQ_ev : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 1 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ∧ L + 1 ≤ rLow n := by
      have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hQ_inf : Tendsto (fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 3) atTop atTop := by
        have h1 : Tendsto (fun x : ℝ => Real.log x ^ 3 / x) atTop (𝓝 0) := by
          have ht : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 3 : ℝ)) atTop (𝓝 0) :=
            (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
          refine (by simpa using ht.pow 3 : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 3 : ℝ)) ^ 3) atTop (𝓝 0)).congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx.le]; norm_num
        have h2 := h1.comp tendsto_natCast_atTop_atTop
        refine Tendsto.congr' (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n _
                                  dsimp [Function.comp]; rw [inv_div])
          (Filter.Tendsto.inv_tendsto_nhdsGT_zero ?_)
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 ?_
        filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
        have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        exact div_pos (pow_pos this 3) hn_pos
      have hrL_inf : Tendsto rLow atTop atTop := by
        have h1 : Tendsto (fun x : ℝ => x - x ^ (3 / 4 : ℝ)) atTop atTop := by
          have hr : Tendsto (fun x : ℝ => x ^ (3 / 4 : ℝ) / x) atTop (𝓝 0) := by
            have : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
              tendsto_rpow_neg_atTop (by norm_num)
            refine this.congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            conv_rhs => rhs; rw [← Real.rpow_one x]
            rw [← Real.rpow_sub hx]; norm_num
          have h2 : Tendsto (fun x : ℝ => x * (1 - x ^ (3 / 4 : ℝ) / x)) atTop atTop :=
            Filter.Tendsto.atTop_mul_pos zero_lt_one tendsto_id (by simpa using tendsto_const_nhds.sub hr)
          refine h2.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          field_simp [hx.ne']
        have hc : 0 < 12 * Real.log 2 / Real.pi ^ 2 := by
          have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
        exact tendsto_nat_floor_atTop.comp ((h1.comp hlog_inf).const_mul_atTop hc)
      filter_upwards [eventually_ge_atTop (3 : ℕ), hQ_inf.eventually_ge_atTop 1, hrL_inf.eventually_ge_atTop (L + 1)]
        with n h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hkl_ev : ∀ᶠ n : ℕ in atTop,
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / (Real.log (n : ℝ)) ^ 3 < (convQ α (rLow n) : ℝ)} <
        δ / (16 * N_modes) := by
      have h := Metric.tendsto_atTop.mp khinchin_levy_sharp (δ / (16 * N_modes)) (by positivity)
      obtain ⟨N0, hN0⟩ := h
      filter_upwards [eventually_ge_atTop N0] with n hn
      have h1 := hN0 n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
      refine (measureReal_mono ?_ (measure_ne_top _ _)).trans_lt h1
      intro α ⟨h01, hαi, hq⟩; exact ⟨h01, hαi, Or.inl hq⟩
    set D_max : ℕ := L₀ * G_reset
    have herr_ev : ∀ᶠ n : ℕ in atTop,
        N_modes * (128 / (Real.log (n : ℝ)) ^ 3 +
          (L₀ : ℝ) * (32 / (Real.log (n : ℝ)) ^ 2 + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Real.log (n : ℝ)) ^ 2) +
            (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * (Real.log (n : ℝ)) ^ 2) +
              (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 *
                (((Real.log (n : ℝ)) ^ 2 + 1) ^ G₁ * (Real.log (n : ℝ)) ^ 2) ^ 2 *
                (2 * (Real.log (n : ℝ)) ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ)))) <
        δ / 4 := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have hrL_lb : ∀ᶠ n : ℕ in atTop, (6 * Real.log 2 / Real.pi ^ 2) * Real.log (n : ℝ) ≤ (rLow n : ℝ) := by
        filter_upwards [hlog_inf.eventually_ge_atTop (max 256 (2 * Real.pi ^ 2 / (6 * Real.log 2)))] with n hn
        set x := Real.log (n : ℝ)
        have hx256 : 256 ≤ x := (le_max_left _ _).trans hn
        have hx_big : 2 * Real.pi ^ 2 / (6 * Real.log 2) ≤ x := (le_max_right _ _).trans hn
        have h34 : x ^ (3 / 4 : ℝ) ≤ x / 4 := by
          have h1 : x ^ (1 / 4 : ℝ) ≥ 4 := by
            have : (4 : ℝ) ^ (4 : ℝ) = 256 := by norm_num
            calc (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
                  rw [← this, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hx256 (by norm_num)
          have hprod : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
            rw [← Real.rpow_add (by linarith)]; norm_num
          nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ x) (3 / 4 : ℝ)]
        have hfl := Nat.lt_floor_add_one ((12 * Real.log 2 / Real.pi ^ 2) * (x - x ^ (3 / 4 : ℝ)))
        change (6 * Real.log 2 / Real.pi ^ 2) * x ≤ (Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (x - x ^ (3 / 4 : ℝ))) : ℝ)
        have h1 : 1 ≤ (3 * Real.log 2 / Real.pi ^ 2) * x := by
          have := (div_le_iff₀ (by positivity : 0 < 6 * Real.log 2)).mp hx_big
          have hpi2 : 0 < Real.pi ^ 2 := by positivity
          rw [show (3 * Real.log 2 / Real.pi ^ 2) * x = (6 * Real.log 2 * x) / (2 * Real.pi ^ 2) by ring,
            le_div_iff₀ (by positivity)]
          linarith only [this]
        have hmul_x := mul_le_mul_of_nonneg_left (show 3 * x / 4 ≤ x - x ^ (3 / 4 : ℝ) by linarith only [h34])
          (by positivity : 0 ≤ 12 * Real.log 2 / Real.pi ^ 2)
        have h9 : (12 * Real.log 2 / Real.pi ^ 2) * (3 * x / 4) = (9 * Real.log 2 / Real.pi ^ 2) * x := by ring
        have h6 : (9 * Real.log 2 / Real.pi ^ 2) * x - (6 * Real.log 2 / Real.pi ^ 2) * x =
            (3 * Real.log 2 / Real.pi ^ 2) * x := by ring
        linarith only [hfl, h1, hmul_x, h9, h6]
      have hrL_ub : ∀ᶠ n : ℕ in atTop, (rLow n : ℝ) ≤ (12 * Real.log 2 / Real.pi ^ 2) * Real.log (n : ℝ) := by
        filter_upwards [hlog_inf.eventually_ge_atTop 1] with n hn
        have h34 : 0 ≤ (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
        have hle : (12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) ≤
            (12 * Real.log 2 / Real.pi ^ 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        by_cases hnn : 0 ≤ (12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ))
        · exact (Nat.floor_le hnn).trans hle
        · rw [show rLow n = 0 from Nat.floor_eq_zero.mpr (lt_of_lt_of_le (lt_of_not_ge hnn) zero_le_one), Nat.cast_zero]
          have hx0 : 0 ≤ Real.log (n : ℝ) := by linarith
          positivity
      have hinv_x : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hlog_inf
      have hloglog_x : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
        have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa using (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
        exact h.comp hlog_inf
      set C_const : ℝ := (2 * (K_r : ℝ) / η) ^ 2 * (2 : ℝ) ^ (2 * G₁ + 2 * D_max)
      have hCc_pos : 0 < C_const := by positivity
      set K_exp : ℝ := 4 * (G₁ : ℝ) + 4 + 4 * (D_max : ℝ)
      set c_lo : ℝ := 6 * Real.log 2 / Real.pi ^ 2
      set c_hi : ℝ := 12 * Real.log 2 / Real.pi ^ 2
      have ht_real : Tendsto (fun n : ℕ =>
          N_modes * (128 * (Real.log (n : ℝ))⁻¹ +
            (L₀ : ℝ) * (32 * (Real.log (n : ℝ))⁻¹ + (G₁ : ℝ) * Real.exp 2 / Real.log 2 * (Real.log (n : ℝ))⁻¹ +
              (1 + Real.exp 2) * (c_hi * Real.exp 2 / Real.log 2 * (Real.log (n : ℝ))⁻¹ +
                (((2 * Real.log C_const / Real.log 4 + 4) / c_lo) * (Real.log (n : ℝ))⁻¹ +
                  (2 * K_exp / (Real.log 4 * c_lo)) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))))))) atTop (𝓝 0) := by
        simpa using (((hinv_x.const_mul 128).add
          ((((hinv_x.const_mul 32).add (hinv_x.const_mul ((G₁ : ℝ) * Real.exp 2 / Real.log 2))).add
            (((hinv_x.const_mul (c_hi * Real.exp 2 / Real.log 2)).add
              ((hinv_x.const_mul ((2 * Real.log C_const / Real.log 4 + 4) / c_lo)).add
                (hloglog_x.const_mul (2 * K_exp / (Real.log 4 * c_lo))))).const_mul (1 + Real.exp 2))).const_mul (L₀ : ℝ))).const_mul N_modes)
      filter_upwards [ht_real.eventually (gt_mem_nhds (by positivity : 0 < δ / 4)),
        hrL_lb, hrL_ub, hlog_inf.eventually_ge_atTop 2] with n hlt hlo hhi hx2
      set x := Real.log (n : ℝ)
      have hx_pos : 0 < x := by linarith
      have hc_lo_pos : 0 < c_lo := by positivity
      have hrL_pos : 0 < (rLow n : ℝ) := lt_of_lt_of_le (by positivity) hlo
      have hlog_bd : Real.log ((2 * (K_r : ℝ) / η) ^ 2 *
          ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 * (2 * x ^ 2) ^ (2 * D_max)) ≤
          Real.log C_const + K_exp * Real.log x := by
        have hx21 : x ^ 2 + 1 ≤ 2 * x ^ 2 := by nlinarith
        have harg_le : (2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 * (2 * x ^ 2) ^ (2 * D_max) ≤
            C_const * x ^ (4 * G₁ + 4 + 4 * D_max) := by
          have h1 : (x ^ 2 + 1) ^ G₁ ≤ (2 * x ^ 2) ^ G₁ := pow_le_pow_left₀ (by positivity) hx21 G₁
          have h2 : ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 ≤ ((2 * x ^ 2) ^ G₁ * x ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity)) 2
          calc (2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 * (2 * x ^ 2) ^ (2 * D_max)
              ≤ (2 * (K_r : ℝ) / η) ^ 2 * ((2 * x ^ 2) ^ G₁ * x ^ 2) ^ 2 * (2 * x ^ 2) ^ (2 * D_max) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
            _ = C_const * x ^ (4 * G₁ + 4 + 4 * D_max) := by
                dsimp [C_const]; rw [mul_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add]
                simp only [← pow_mul]; ring
        have hlog := Real.log_le_log (by positivity) harg_le
        rw [Real.log_mul hCc_pos.ne' (by positivity), Real.log_pow] at hlog
        simpa [K_exp] using hlog
      have ht1 : 128 / x ^ 3 ≤ 128 * x⁻¹ := by
        rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left (inv_anti₀ hx_pos (by nlinarith)) (by norm_num)
      have ht2 : 32 / x ^ 2 ≤ 32 * x⁻¹ := by
        rw [div_eq_mul_inv]; refine mul_le_mul_of_nonneg_left (inv_anti₀ hx_pos (by nlinarith)) (by norm_num)
      have ht3 : (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) ≤ (G₁ : ℝ) * Real.exp 2 / Real.log 2 * x⁻¹ := by
        rw [show (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) = (G₁ : ℝ) * Real.exp 2 / Real.log 2 * (x ^ 2)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hx_pos (by nlinarith)) (by positivity)
      have ht4 : (rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) ≤ c_hi * Real.exp 2 / Real.log 2 * x⁻¹ := by
        calc (rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2)
            ≤ (c_hi * x) * Real.exp 2 / (Real.log 2 * x ^ 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhi (Real.exp_pos 2).le) (by positivity)
          _ = c_hi * Real.exp 2 / Real.log 2 * x⁻¹ := by field_simp [hx_pos.ne', hlog2_pos.ne']
      have ht5 : (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
            (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ) ≤
          ((2 * Real.log C_const / Real.log 4 + 4) / c_lo) * x⁻¹ +
            (2 * K_exp / (Real.log 4 * c_lo)) * (Real.log x / x) := by
        have hnum : 2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
            (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2) ≤
            2 * (Real.log C_const + K_exp * Real.log x) / Real.log 4 + 4 := by
          have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bd (by norm_num : (0 : ℝ) ≤ 2)) hlog4_pos.le
          have hrew : 2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
              (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2) =
              2 * Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
              (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 4 := by ring
          rw [hrew]; exact add_le_add hd le_rfl
        have hpos_num : 0 ≤ 2 * (Real.log C_const + K_exp * Real.log x) / Real.log 4 + 4 := by
          have h1 : 1 ≤ (2 * (K_r : ℝ) / η) ^ 2 := by
            have : (1 : ℝ) ≤ 2 * (K_r : ℝ) / η := by
              rw [le_div_iff₀ hη_pos, one_mul]
              have hKr1 : (1 : ℝ) ≤ (K_r : ℝ) := by rw [hKr_eq]; norm_num
              exact hη1.trans (by linarith only [hKr1])
            nlinarith
          have hC1 : 1 ≤ C_const := by dsimp [C_const]; exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by norm_num))
          have := Real.log_nonneg hC1; have := Real.log_nonneg (by linarith : 1 ≤ x); positivity
        calc _ ≤ (2 * (Real.log C_const + K_exp * Real.log x) / Real.log 4 + 4) / (rLow n : ℝ) :=
              div_le_div_of_nonneg_right hnum hrL_pos.le
          _ ≤ (2 * (Real.log C_const + K_exp * Real.log x) / Real.log 4 + 4) / (c_lo * x) :=
              div_le_div_of_nonneg_left hpos_num (by positivity) hlo
          _ = ((2 * Real.log C_const / Real.log 4 + 4) / c_lo) * x⁻¹ +
                (2 * K_exp / (Real.log 4 * c_lo)) * (Real.log x / x) := by
              field_simp [hc_lo_pos.ne', hx_pos.ne', hlog4_pos.ne']; ring
      refine lt_of_le_of_lt ?_ hlt
      gcongr
    filter_upwards [hQ_ev, hkl_ev, herr_ev] with n ⟨hn3, hQ1, hrL_ge⟩ hkl herr
    have _ := hQ1
    set x : ℝ := Real.log (n : ℝ)
    have hx_pos : 0 < x := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hrL_pos : (0 : ℝ) < (rLow n : ℝ) := by exact_mod_cast (show 0 < rLow n by omega)
    set Bv : ℕ := Nat.ceil (x ^ 2)
    set Asc : ℝ := (n : ℝ) / ((Bv : ℝ) ^ G₁ * x ^ 2)
    set Bsc : ℝ := 2 * (K_r : ℝ) * (n : ℝ) / η
    have hBv_ge : x ^ 2 ≤ (Bv : ℝ) := Nat.le_ceil _
    have hBv_le : (Bv : ℝ) ≤ x ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hBv_pos : (0 : ℝ) < (Bv : ℝ) := by linarith [sq_pos_of_pos hx_pos]
    have hAsc_pos : 0 < Asc := by positivity
    have hmid_avg : ∀ (s_star s : Fin L₀), s_star.1 < s.1 →
        (1 / (rLow n : ℝ)) * ∑ j ∈ Finset.Ico L (rLow n),
          (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
              Asc * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) < (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 ∧
              (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 <
                2 * (K_r : ℝ) * (n : ℝ) * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) / η} ≤
        (rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
          (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
            (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ) := fun s_star s hss => by
      let E_big : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ ∀ t < rLow n, (cfDigit α t : ℝ) ≤ x ^ 2}
      let E_bad : Set ℝ := ⋃ t ∈ Finset.range (rLow n), {α : ℝ | x ^ 2 < (cfDigit α t : ℝ)}
      have hx2_1 : 1 ≤ x ^ 2 := by
        have : (1 : ℝ) ≤ x := by
          have h1 : (Real.exp 1) ≤ (n : ℝ) := by
            have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
            exact he.le.trans h3
          exact (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < n by omega))).mpr h1
        nlinarith
      have hbad_vol : (volume.restrict (Ioo (0 : ℝ) 1)).real E_bad ≤ (rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) := by
        calc (volume.restrict (Ioo (0 : ℝ) 1)).real E_bad
            ≤ ∑ t ∈ Finset.range (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | x ^ 2 < (cfDigit α t : ℝ)} :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _ ∈ Finset.range (rLow n), Real.exp 2 / (Real.log 2 * x ^ 2) :=
              Finset.sum_le_sum fun t _ => volume_digit_gt t hx2_1
          _ = (rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      set A' : ℝ := Asc ^ 2 / (2 * x ^ 2) ^ (2 * D_max)
      set B' : ℝ := Bsc ^ 2
      have hA'_pos : 0 < A' := by positivity
      have hA'_le_B' : A' ≤ B' := by
        have hAsc_le : Asc ≤ (n : ℝ) := by
          dsimp [Asc]; refine div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith))
        have hBsc_ge : (n : ℝ) ≤ Bsc := by
          dsimp [Bsc]; rw [le_div_iff₀ hη_pos]
          have hKr1 : (1 : ℝ) ≤ (K_r : ℝ) := by rw [hKr_eq]; norm_num
          nlinarith
        have hA_le_A : A' ≤ Asc ^ 2 := div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith))
        exact hA_le_A.trans (pow_le_pow_left₀ hAsc_pos.le (hAsc_le.trans hBsc_ge) 2)
      have hBA_le : B' / A' ≤ (2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 * (2 * x ^ 2) ^ (2 * D_max) := by
        have h1 : B' / A' = (2 * (K_r : ℝ) / η) ^ 2 * ((Bv : ℝ) ^ G₁ * x ^ 2) ^ 2 * (2 * x ^ 2) ^ (2 * D_max) := by
          dsimp [B', A', Bsc, Asc]
          field_simp [hη_pos.ne', hx_pos.ne', hBv_pos.ne', (by positivity : (n : ℝ) ≠ 0)]
        rw [h1]
        gcongr
      let M_j : ℕ → Set ℝ := fun j =>
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          Asc * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) < (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 ∧
          (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 <
            2 * (K_r : ℝ) * (n : ℝ) * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) / η}
      let N_j : ℕ → Set ℝ := fun j =>
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          A' < (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 ∧
          (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 < B'}
      have hsub_j : ∀ j ∈ Finset.Ico L (rLow n), M_j j ⊆ E_bad ∪ N_j j := fun j hj α hα => by
        by_cases hb : α ∈ E_bad
        · exact Or.inl hb
        · right
          have hdig : ∀ t < rLow n, (cfDigit α t : ℝ) ≤ x ^ 2 := fun t ht => by
            by_contra hgt; push Not at hgt
            exact hb (Set.mem_biUnion (Finset.mem_range.mpr ht) hgt)
          have ⟨h01, hαi, hlo, hhi⟩ := hα
          set i_s := j - (L₀ - s_star.1) * G_reset
          set m_s := j - (L₀ - s.1) * G_reset - G₁
          have hjL : L ≤ j := (Finset.mem_Ico.mp hj).1
          have hjR : j < rLow n := (Finset.mem_Ico.mp hj).2
          have him : i_s ≤ m_s := by
            have h1 : (L₀ - s.1) * G_reset ≤ (L₀ - s_star.1) * G_reset := Nat.mul_le_mul_right G_reset (by omega)
            have h2 : (L₀ - s_star.1) * G_reset - (L₀ - s.1) * G_reset = (s.1 - s_star.1) * G_reset := by
              rw [← Nat.sub_mul]; congr 1; omega
            have h3 : G_reset ≤ (s.1 - s_star.1) * G_reset := Nat.le_mul_of_pos_left _ (by omega)
            have h4 : (L₀ - s_star.1) * G_reset ≤ D_max := Nat.mul_le_mul_right G_reset (by omega)
            omega
          have hmd : m_s - i_s ≤ D_max := by
            have h4 : (L₀ - s_star.1) * G_reset ≤ D_max := Nat.mul_le_mul_right G_reset (by omega)
            omega
          have hqm_le : (convQ α m_s : ℝ) ≤ (2 * x ^ 2) ^ D_max * (convQ α i_s : ℝ) := by
            have h1 := convQ_le_of_digits_le h01.1 h01.2 hαi hx2_1 him (fun t ht => hdig t (by omega))
            have h2 : (2 * x ^ 2) ^ (m_s - i_s) ≤ (2 * x ^ 2) ^ D_max :=
              pow_le_pow_right₀ (by linarith) hmd
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
          have hqis_le : (convQ α i_s : ℝ) ≤ (convQ α m_s : ℝ) := by
            exact_mod_cast convQ_mono_le h01.1 h01.2 hαi him
          have hqm_pos : (0 : ℝ) < (convQ α m_s : ℝ) := by exact_mod_cast convQ_pos h01.1 h01.2 hαi m_s
          refine ⟨h01, hαi, ?_, ?_⟩
          · have h1 : Asc * (convQ α m_s : ℝ) < (2 * x ^ 2) ^ D_max * (convQ α m_s : ℝ) ^ 2 := by
              have hmul_lo := mul_lt_mul_of_pos_left hlo (pow_pos (by positivity : (0 : ℝ) < 2 * x ^ 2) D_max)
              have hrew_r : (2 * x ^ 2) ^ D_max * (Asc * (convQ α i_s : ℝ)) =
                  Asc * ((2 * x ^ 2) ^ D_max * (convQ α i_s : ℝ)) := by ring
              rw [hrew_r] at hmul_lo
              exact (mul_le_mul_of_nonneg_left hqm_le hAsc_pos.le).trans_lt hmul_lo
            have h2 : Asc < (2 * x ^ 2) ^ D_max * (convQ α m_s : ℝ) :=
              lt_of_mul_lt_mul_right (by simpa [mul_assoc, sq] using h1) hqm_pos.le
            have h3 := pow_lt_pow_left₀ h2 hAsc_pos.le (by norm_num : 2 ≠ 0)
            rw [mul_pow, ← pow_mul] at h3
            dsimp [A']
            exact (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm D_max 2] at h3; rw [mul_comm] at h3; exact h3)
          · have hhi' : (convQ α m_s : ℝ) ^ 2 < Bsc * (convQ α i_s : ℝ) := by
              have heq : 2 * (K_r : ℝ) * (n : ℝ) * (convQ α i_s : ℝ) / η = Bsc * (convQ α i_s : ℝ) := by
                dsimp [Bsc]; ring
              rwa [← heq]
            have h1 : (convQ α m_s : ℝ) ^ 2 < Bsc * (convQ α m_s : ℝ) :=
              hhi'.trans_le (mul_le_mul_of_nonneg_left hqis_le (by positivity : 0 ≤ Bsc))
            have h2 : (convQ α m_s : ℝ) < Bsc :=
              lt_of_mul_lt_mul_right (by simpa [sq] using h1) hqm_pos.le
            exact pow_lt_pow_left₀ h2 hqm_pos.le (by norm_num : 2 ≠ 0)
      have hsum_N : ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (N_j j) ≤
          2 * (Real.log (B' / A') / Real.log 4) + 2 := by
        have hm_Nj : ∀ j : ℕ, MeasurableSet (N_j j) := fun j => by
          have heq : N_j j = ((Ioo (0 : ℝ) 1 ∩ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∩
              {α | A' < (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2}) ∩
              {α | (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 < B'} := by
            ext α; simp only [N_j, Irrational, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo,
              Set.mem_compl_iff, Set.mem_range, not_exists, and_assoc]
          rw [heq]
          exact ((measurableSet_Ioo.inter (MeasurableSet.compl (Set.countable_range _).measurableSet)).inter
            (measurableSet_lt measurable_const (((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ _)).pow_const 2))).inter
            (measurableSet_lt (((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ _)).pow_const 2) measurable_const)
        have hrew_sum : ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (N_j j) =
            ∫ α in Ioo (0 : ℝ) 1, ∑ j ∈ Finset.Ico L (rLow n), (N_j j).indicator (fun _ => (1 : ℝ)) α := by
          rw [integral_finsetSum _ fun j _ =>
            (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).indicator (hm_Nj j)]
          refine Finset.sum_congr rfl fun j _ => by
            rw [integral_indicator (hm_Nj j), setIntegral_const, smul_eq_mul, mul_one]
        rw [hrew_sum]
        calc ∫ α in Ioo (0 : ℝ) 1, ∑ j ∈ Finset.Ico L (rLow n), (N_j j).indicator (fun _ => (1 : ℝ)) α
            ≤ ∫ _ in Ioo (0 : ℝ) 1, (2 * (Real.log (B' / A') / Real.log 4) + 2) :=
              integral_mono_ae (integrable_finsetSum _ fun j _ =>
                (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioo])).indicator (hm_Nj j))
                (integrableOn_const (C := (2 * (Real.log (B' / A') / Real.log 4) + 2)) (hs := by simp [Real.volume_Ioo])) (by
                  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
                  let φ : ℕ → ℕ := fun j => j - (L₀ - s.1) * G_reset - G₁
                  have hφ_inj : Set.InjOn φ (Finset.Ico L (rLow n) : Set ℕ) := fun j1 hj1 j2 hj2 heq => by
                    have h1 : (L₀ - s.1) * G_reset + G₁ ≤ j1 := by
                      have := (Finset.mem_Ico.mp hj1).1
                      have : (L₀ - s.1) * G_reset ≤ L₀ * G_reset := Nat.mul_le_mul_right G_reset (by omega)
                      omega
                    have h2 : (L₀ - s.1) * G_reset + G₁ ≤ j2 := by
                      have := (Finset.mem_Ico.mp hj2).1
                      have : (L₀ - s.1) * G_reset ≤ L₀ * G_reset := Nat.mul_le_mul_right G_reset (by omega)
                      omega
                    dsimp [φ] at heq; omega
                  classical
                  have hcard_le : (∑ j ∈ Finset.Ico L (rLow n), (N_j j).indicator (fun _ => (1 : ℝ)) α) ≤
                      (((Finset.range (rLow n)).filter fun m => A' < (convQ α m : ℝ) ^ 2 ∧ (convQ α m : ℝ) ^ 2 < B').card : ℝ) := by
                    rw [show (∑ j ∈ Finset.Ico L (rLow n), (N_j j).indicator (fun _ => (1 : ℝ)) α) =
                      (((Finset.Ico L (rLow n)).filter fun j => α ∈ N_j j).card : ℝ) by
                        rw [Finset.card_filter, Nat.cast_sum]
                        refine Finset.sum_congr rfl fun j _ => by by_cases hj : α ∈ N_j j <;> simp [hj]]
                    have himg : ((Finset.Ico L (rLow n)).filter fun j => α ∈ N_j j).image φ ⊆
                        (Finset.range (rLow n)).filter fun m => A' < (convQ α m : ℝ) ^ 2 ∧ (convQ α m : ℝ) ^ 2 < B' := by
                      intro m hm
                      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
                      have ⟨hjI, hN⟩ := Finset.mem_filter.mp hj
                      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hjI).2; dsimp [φ]; omega), hN.2.2⟩
                    exact_mod_cast (Finset.card_image_of_injOn (hφ_inj.mono fun _ h => (Finset.mem_filter.mp h).1)).symm.le.trans
                      (Finset.card_le_card himg)
                  exact hcard_le.trans (mid_count_bound hα.1 hα.2 hαi hA'_pos hA'_le_B' (rLow n)))
          _ = 2 * (Real.log (B' / A') / Real.log 4) + 2 := by
              rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]; norm_num
      have hsum_M : ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (M_j j) ≤
          (rLow n : ℝ) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2)) +
            (2 * (Real.log (B' / A') / Real.log 4) + 2) := by
        have h1 : ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (M_j j) ≤
            ∑ j ∈ Finset.Ico L (rLow n),
              ((volume.restrict (Ioo (0 : ℝ) 1)).real E_bad + (volume.restrict (Ioo (0 : ℝ) 1)).real (N_j j)) :=
          Finset.sum_le_sum fun j hj => (measureReal_mono (hsub_j j hj) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
        have hcard : ((Finset.Ico L (rLow n)).card : ℝ) ≤ (rLow n : ℝ) := by
          exact_mod_cast (by simp [Nat.card_Ico] : (Finset.Ico L (rLow n)).card ≤ rLow n)
        have := mul_le_mul hcard hbad_vol measureReal_nonneg (Nat.cast_nonneg _)
        linarith
      have hlog_mono : Real.log (B' / A') ≤ Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 * (2 * x ^ 2) ^ (2 * D_max)) :=
        Real.log_le_log (by positivity) hBA_le
      have hdiv := mul_le_mul_of_nonneg_left hsum_M (by positivity : 0 ≤ 1 / (rLow n : ℝ))
      have hdiv2 : (2 * (Real.log (B' / A') / Real.log 4) + 2) / (rLow n : ℝ) ≤
          (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 * (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ) := by
        have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
        exact div_le_div_of_nonneg_right (by linarith [div_le_div_of_nonneg_right hlog_mono hlog4.le]) hrL_pos.le
      calc (1 / (rLow n : ℝ)) * ∑ j ∈ Finset.Ico L (rLow n), (volume.restrict (Ioo (0 : ℝ) 1)).real (M_j j)
          ≤ (rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
              (2 * (Real.log (B' / A') / Real.log 4) + 2) / (rLow n : ℝ) := by
            have : (1 / (rLow n : ℝ)) * ((rLow n : ℝ) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2)) +
                (2 * (Real.log (B' / A') / Real.log 4) + 2)) =
              (rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
                (2 * (Real.log (B' / A') / Real.log 4) + 2) / (rLow n : ℝ) := by
              field_simp [hrL_pos.ne']
            linarith
        _ ≤ _ := add_le_add le_rfl hdiv2
    have hper_j : ∀ j ∈ Finset.Ico L (rLow n),
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
            ∀ i ∈ Finset.Ico (j - L) j,
              ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
                 Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))} ≤
        (63 / 64 : ℝ) ^ L₀ +
          ∑ k ∈ Knonzero,
            ‖∫ α in Ioo (0 : ℝ) 1,
              ∏ s : Fin L₀,
                ((if k s = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
                  else d_r (k s) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
                  eChar (k s) ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))‖ := fun j hj => by
      have hjL : L ≤ j := (Finset.mem_Ico.mp hj).1
      let S_j : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
        ∀ i ∈ Finset.Ico (j - L) j,
          ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
             Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))}
      let term_k : (Fin L₀ → ℤ) → ℝ → ℂ := fun k α =>
        ∏ s : Fin L₀,
          ((if k s = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
            else d_r (k s) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
            eChar (k s) ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))
      have hm_tk : ∀ k ∈ Ktuples, Measurable (term_k k) := fun k _ =>
        Finset.measurable_prod _ fun s _ =>
          have hm_fac : Measurable (fun α =>
              (if k s = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
                else d_r (k s) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ))) := by
            by_cases h0 : k s = 0
            · simp only [h0, ↓reduceIte]
              exact measurable_const.sub ((Complex.measurable_ofReal.comp (hm_hg.comp (measurable_gaussMap.iterate _))).div_const 4)
            · simp only [h0, ↓reduceIte]
              exact measurable_const.mul (Complex.measurable_ofReal.comp (hm_hg.comp (measurable_gaussMap.iterate _)))
          hm_fac.mul ((eChar_continuous (k s)).measurable.comp (measurable_const.mul (measurable_convTheta _)))
      have hi_tk : ∀ k ∈ Ktuples, IntegrableOn (term_k k) (Ioo (0 : ℝ) 1) volume := fun k hk =>
        Integrable.of_bound (hm_tk k hk).aestronglyMeasurable 1 (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
          dsimp [term_k]; rw [norm_prod]
          refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun s _ => ?_
          rw [norm_mul, eChar_norm, mul_one]
          have hgm : gaussMap^[j - (L₀ - s.1) * G_reset] α ∈ Icc (0 : ℝ) 1 := by
            cases j - (L₀ - s.1) * G_reset with
            | zero => exact Ioo_subset_Icc_self hα
            | succ r => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
          by_cases h0 : k s = 0
          · simp only [h0, ↓reduceIte]
            rw [show (1 : ℂ) - (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ) / 4 =
              ((1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hhg1 _ hgm])]
            linarith [hhg0 _ hgm]
          · simp only [h0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hhg0 _ hgm)]
            exact mul_le_one₀ (hdr_bd (k s) (Fintype.mem_piFinset.mp hk s)) (hhg0 _ hgm) (hhg1 _ hgm))
      have hm_Sj : MeasurableSet S_j := by
        have heq : S_j = (Ioo (0 : ℝ) 1 ∩ (Set.range ((↑) : ℚ → ℝ))ᶜ) ∩
            ⋂ i ∈ Finset.Ico (j - L) j,
              {α | ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
                Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))} := by
          ext α; simp only [S_j, Irrational, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo,
            Set.mem_compl_iff, Set.mem_range, not_exists, Set.mem_iInter, and_assoc]
        rw [heq]
        refine (measurableSet_Ioo.inter (MeasurableSet.compl (Set.countable_range _).measurableSet)).inter ?_
        refine Finset.measurableSet_biInter _ fun i _ => MeasurableSet.compl ?_
        have hm_fr : Measurable (fun α => Int.fract ((n : ℝ) * convTheta α i)) :=
          measurable_fract.comp (measurable_const.mul (measurable_convTheta i))
        have hm_cf : Measurable (fun α => 4 * cfAlpha α i) := by
          have heq_f : (fun α => 4 * cfAlpha α i) = fun α => 4 * gaussMap^[i] α :=
            funext fun α => by rw [gaussMap_iter_eq_cfAlpha]
          rw [heq_f]; exact measurable_const.mul (measurable_gaussMap.iterate i)
        exact (measurableSet_le hm_cf hm_fr).inter (hm_fr measurableSet_Icc)
      have hvol_eq : (volume.restrict (Ioo (0 : ℝ) 1)).real S_j =
          ∫ α in Ioo (0 : ℝ) 1, S_j.indicator (fun _ => (1 : ℝ)) α := by
        rw [integral_indicator hm_Sj, setIntegral_const, smul_eq_mul, mul_one]
      rw [hvol_eq]
      have hi_re : ∀ k ∈ Ktuples, IntegrableOn (fun α => (term_k k α).re) (Ioo (0 : ℝ) 1) volume :=
        fun k hk => Complex.reCLM.integrable_comp (hi_tk k hk)
      have hle_sum : ∫ α in Ioo (0 : ℝ) 1, S_j.indicator (fun _ => (1 : ℝ)) α ≤
          ∫ α in Ioo (0 : ℝ) 1, ∑ k ∈ Ktuples, (term_k k α).re := by
        refine integral_mono_ae ((integrableOn_const (hs := by simp [Real.volume_Ioo])).indicator hm_Sj)
          (integrable_finsetSum _ hi_re) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
        have h1 := hdom n j hα hαi hjL
        have h2 : (∏ s : Fin L₀,
            (∑ k ∈ Kset,
              ((if k = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
                else (-c_r k) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
                eChar k ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))).re) =
            ∑ k ∈ Ktuples, (term_k k α).re := by
          have hrf : ∀ s : Fin L₀,
              (∑ k ∈ Kset,
                ((if k = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
                  else (-c_r k) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
                  eChar k ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))).re =
              (∑ k ∈ Kset,
                ((if k = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
                  else d_r k * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
                  eChar k ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))).re :=
            fun s => (hreal_factor α n (j - (L₀ - s.1) * G_reset)).1
          simp_rw [hrf]; rw [hprod_re n j α, Complex.re_sum]
        have hind : S_j.indicator (fun _ => (1 : ℝ)) α =
            if ∀ i ∈ Finset.Ico (j - L) j,
                ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
                   Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))
            then 1 else 0 := by
          by_cases hp : ∀ i ∈ Finset.Ico (j - L) j,
              ¬ (4 * cfAlpha α i ≤ Int.fract ((n : ℝ) * convTheta α i) ∧
                 Int.fract ((n : ℝ) * convTheta α i) ∈ Icc (4 / 10 : ℝ) (9 / 10))
          · rw [Set.indicator_of_mem (show α ∈ S_j from ⟨hα, hαi, hp⟩), if_pos hp]
          · rw [Set.indicator_of_notMem (show α ∉ S_j from fun h => hp h.2.2), if_neg hp]
        linarith
      rw [integral_finsetSum Ktuples hi_re,
        ← Finset.add_sum_erase _ _ (Fintype.mem_piFinset.mpr fun _ => h0_mem)] at hle_sum
      have h0_eq : ∫ α in Ioo (0 : ℝ) 1, (term_k (fun _ => 0) α).re =
          ∫ α in Ioo (0 : ℝ) 1, ∏ s : Fin L₀, (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4) :=
        setIntegral_congr_fun measurableSet_Ioo fun α _ => by
          dsimp [term_k]
          rw [show (∏ s : Fin L₀, (1 - (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ) / 4) *
                eChar 0 ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset))) =
              ((∏ s : Fin L₀, (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4) : ℝ) : ℂ) by
            rw [Complex.ofReal_prod]
            refine Finset.prod_congr rfl fun s _ => ?_
            rw [eChar_zero, mul_one]; push_cast; rfl, Complex.ofReal_re]
      have hnz_le : ∑ k ∈ Knonzero, ∫ α in Ioo (0 : ℝ) 1, (term_k k α).re ≤
          ∑ k ∈ Knonzero, ‖∫ α in Ioo (0 : ℝ) 1, term_k k α‖ :=
        Finset.sum_le_sum fun k hk => by
          have hre := integral_re (hi_tk k (Finset.mem_of_mem_erase hk))
          rw [show ∫ α in Ioo (0 : ℝ) 1, (term_k k α).re = (∫ α in Ioo (0 : ℝ) 1, term_k k α).re by
            simpa using hre]
          exact Complex.re_le_norm _
      exact hle_sum.trans (add_le_add (h0_eq.le.trans (hzero_bd n j hjL)) hnz_le)
    have hsum_tot := Finset.sum_le_sum hper_j
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at hsum_tot
    have hnz_avg : (1 / (rLow n : ℝ)) * ∑ k ∈ Knonzero, ∑ j ∈ Finset.Ico L (rLow n),
        ‖∫ α in Ioo (0 : ℝ) 1,
          ∏ s : Fin L₀,
            ((if k s = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
              else d_r (k s) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
              eChar (k s) ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))‖ ≤
        N_modes * (128 / x ^ 3 +
          (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ x⁻¹ ^ 3 * (n : ℝ) < (convQ α (rLow n) : ℝ)} +
          (L₀ : ℝ) * (32 / x ^ 2 + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
            (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
              (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
                (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ)) +
            (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁))) := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Knonzero, (1 / (rLow n : ℝ)) * ∑ j ∈ Finset.Ico L (rLow n), _
          ≤ ∑ _ ∈ Knonzero, (128 / x ^ 3 +
              (volume.restrict (Ioo (0 : ℝ) 1)).real
                {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ x⁻¹ ^ 3 * (n : ℝ) < (convQ α (rLow n) : ℝ)} +
              (L₀ : ℝ) * (32 / x ^ 2 + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
                (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
                  (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
                    (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ)) +
                (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁))) := by
            refine Finset.sum_le_sum fun k hknz => ?_
            have hsupp_ne : (Finset.univ.filter fun s : Fin L₀ => k s ≠ 0).Nonempty := by
              by_contra hem
              apply Finset.ne_of_mem_erase hknz; funext s; by_contra hs
              exact hem ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
            set s_star : Fin L₀ := (Finset.univ.filter fun s : Fin L₀ => k s ≠ 0).max' hsupp_ne
            have hks_ne : k s_star ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hsupp_ne)).2
            have hgt_zero : ∀ s : Fin L₀, s_star.1 < s.1 → k s = 0 := fun s hs => by
              by_contra hne
              exact not_lt_of_ge (Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)) hs
            have hper_eq : ∀ j ∈ Finset.Ico L (rLow n),
                ‖∫ α in Ioo (0 : ℝ) 1,
                  ∏ s : Fin L₀,
                    ((if k s = 0 then (1 - h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) / 4 : ℂ)
                      else d_r (k s) * (h_good (gaussMap^[j - (L₀ - s.1) * G_reset] α) : ℂ)) *
                      eChar (k s) ((n : ℝ) * convTheta α (j - (L₀ - s.1) * G_reset)))‖ ≤
                128 / x ^ 3 +
                  (volume.restrict (Ioo (0 : ℝ) 1)).real
                    {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / x ^ 3 < (convQ α (rLow n) : ℝ)} +
                  ∑ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1),
                    (16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ) +
                      (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ)) +
                      (1 + Real.exp 2) * μg * (volume.restrict (Ioo (0 : ℝ) 1)).real
                        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                          Asc * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) <
                            (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 ∧
                          (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 <
                            2 * (K_r : ℝ) * (n : ℝ) * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) / η} +
                      (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg) := fun j hj => by
              have hb := hmode_bd n j k s_star hn3 hQ1 (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 hknz hks_ne hgt_zero
              have hsimp : 128 * ((n : ℝ) / x ^ 3) / (n : ℝ) = 128 / x ^ 3 := by
                field_simp [(by positivity : (n : ℝ) ≠ 0)]
              dsimp only [Bv, Asc, x] at hb hsimp ⊢
              rw [hsimp] at hb; exact hb
            have hsum_k := Finset.sum_le_sum hper_eq
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at hsum_k
            have hmul_k := mul_le_mul_of_nonneg_left hsum_k (by positivity : 0 ≤ 1 / (rLow n : ℝ))
            have hcard_Ico : ((Finset.Ico L (rLow n)).card : ℝ) / (rLow n : ℝ) ≤ 1 := by
              rw [div_le_one hrL_pos]
              exact_mod_cast (by simp [Nat.card_Ico] : (Finset.Ico L (rLow n)).card ≤ rLow n)
            have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have hlog4p : 0 < Real.log 4 := Real.log_pos (by norm_num)
            have hB'A'_ge1 : 1 ≤ (2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
                (2 * x ^ 2) ^ (2 * D_max) := by
              have h1 : (1 : ℝ) ≤ 2 * (K_r : ℝ) / η := by
                rw [le_div_iff₀ hη_pos, one_mul]
                have hKr1 : (1 : ℝ) ≤ (K_r : ℝ) := by rw [hKr_eq]; norm_num
                exact hη1.trans (by linarith only [hKr1])
              have hx1 : 1 ≤ x := by
                have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ))
                have hlog3 : 1 ≤ Real.log 3 := by
                  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
                  exact Real.exp_one_lt_d9.le.trans (by norm_num)
                exact hlog3.trans hle
              have hx2_1 : 1 ≤ x ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hx1 hx1
              have h2 : 1 ≤ (x ^ 2 + 1) ^ G₁ * x ^ 2 :=
                one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hx2_1])) hx2_1
              have h3 : 1 ≤ (2 * x ^ 2) ^ (2 * D_max) := one_le_pow₀ (by linarith only [hx2_1])
              exact one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h2)) h3
            have hnn_log : 0 ≤ Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
                (2 * x ^ 2) ^ (2 * D_max)) := Real.log_nonneg hB'A'_ge1
            have hnn_mix : 0 ≤ 6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁ :=
              add_nonneg (by positivity) (mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le _))
            have hnn_in : 0 ≤ 32 / x ^ 2 + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
                (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
                  (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
                    (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ)) +
                (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) :=
              add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
                (mul_nonneg (by positivity) (add_nonneg (by positivity)
                  (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (div_nonneg hnn_log hlog4p.le) (by norm_num))) hrL_pos.le)))) hnn_mix
            have hsum_s : (1 / (rLow n : ℝ)) * ∑ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1),
                ∑ j ∈ Finset.Ico L (rLow n),
                  (16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ) +
                    (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ)) +
                    (1 + Real.exp 2) * μg * (volume.restrict (Ioo (0 : ℝ) 1)).real
                      {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                        Asc * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) <
                          (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 ∧
                        (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 <
                          2 * (K_r : ℝ) * (n : ℝ) * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) / η} +
                    (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg) ≤
                (L₀ : ℝ) * (32 / x ^ 2 + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
                  (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
                    (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
                      (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ)) +
                  (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁)) := by
              rw [Finset.mul_sum]
              calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1),
                      (32 / x ^ 2 + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
                        (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
                          (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
                            (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ)) +
                        (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁)) := by
                    refine Finset.sum_le_sum fun s hs => ?_
                    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
                      Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul,
                      ← Finset.mul_sum]
                    have ha1 : 16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ) ≤ 32 / x ^ 2 := by
                      have hBv1 : (1 : ℝ) ≤ (Bv : ℝ) := by exact_mod_cast (show 1 ≤ Bv by
                        by_contra h0; push Not at h0
                        have hbv0 : Bv = 0 := by omega
                        have hge : x ^ 2 ≤ 0 := by simpa [hbv0] using hBv_ge
                        exact not_lt_of_ge hge (sq_pos_of_pos hx_pos))
                      have h1 : (Bv : ℝ) ^ G₁ + 1 ≤ 2 * (Bv : ℝ) ^ G₁ := by linarith [one_le_pow₀ hBv1 (n := G₁)]
                      dsimp [Asc]
                      have heq : 16 * (2 * (Bv : ℝ) ^ G₁) * ((n : ℝ) / ((Bv : ℝ) ^ G₁ * x ^ 2)) / (n : ℝ) = 32 / x ^ 2 := by
                        field_simp [hBv_pos.ne', hx_pos.ne', (by positivity : (n : ℝ) ≠ 0)]; ring
                      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 16))
                        (by positivity : 0 ≤ (n : ℝ) / ((Bv : ℝ) ^ G₁ * x ^ 2))
                      calc _ ≤ 16 * (2 * (Bv : ℝ) ^ G₁) * ((n : ℝ) / ((Bv : ℝ) ^ G₁ * x ^ 2)) / (n : ℝ) :=
                            div_le_div_of_nonneg_right hmul (Nat.cast_nonneg n)
                        _ = 32 / x ^ 2 := heq
                    have ha2 : (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ)) ≤
                        (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) :=
                      div_le_div_of_nonneg_left (by positivity) (by positivity)
                        (mul_le_mul_of_nonneg_left hBv_ge hlog2p.le)
                    have ha3 := hmid_avg s_star s (Finset.mem_filter.mp hs).2
                    have h4 := mul_le_of_le_one_right hnn_mix hμg_le
                    have h3_le : (1 + Real.exp 2) * μg * ((1 / (rLow n : ℝ)) *
                        ∑ j ∈ Finset.Ico L (rLow n),
                          (volume.restrict (Ioo (0 : ℝ) 1)).real
                            {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                              Asc * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) <
                                (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 ∧
                              (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 <
                                2 * (K_r : ℝ) * (n : ℝ) * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) / η}) ≤
                        (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
                          (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
                            (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ)) :=
                      mul_le_mul (mul_le_of_le_one_right (by positivity) hμg_le) ha3
                        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => measureReal_nonneg)) (by positivity)
                    have hrew_lhs : (1 / (rLow n : ℝ)) *
                        ((((Finset.Ico L (rLow n)).card : ℝ) * (16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ)) +
                          ((Finset.Ico L (rLow n)).card : ℝ) * ((G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ)))) +
                          (1 + Real.exp 2) * μg * ∑ j ∈ Finset.Ico L (rLow n),
                            (volume.restrict (Ioo (0 : ℝ) 1)).real
                              {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                                Asc * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) <
                                  (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 ∧
                                (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 <
                                  2 * (K_r : ℝ) * (n : ℝ) * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) / η} +
                          ((Finset.Ico L (rLow n)).card : ℝ) * ((6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg)) =
                        ((Finset.Ico L (rLow n)).card : ℝ) / (rLow n : ℝ) * (16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ)) +
                        ((Finset.Ico L (rLow n)).card : ℝ) / (rLow n : ℝ) * ((G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ))) +
                        (1 + Real.exp 2) * μg * ((1 / (rLow n : ℝ)) * ∑ j ∈ Finset.Ico L (rLow n),
                          (volume.restrict (Ioo (0 : ℝ) 1)).real
                            {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                              Asc * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) <
                                (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 ∧
                              (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 <
                                2 * (K_r : ℝ) * (n : ℝ) * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) / η}) +
                        ((Finset.Ico L (rLow n)).card : ℝ) / (rLow n : ℝ) * ((6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg) := by ring
                    rw [hrew_lhs]
                    have hc1 : ((Finset.Ico L (rLow n)).card : ℝ) / (rLow n : ℝ) * (16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ)) ≤ 32 / x ^ 2 :=
                      (mul_le_of_le_one_left (by positivity) hcard_Ico).trans ha1
                    have hc2 : ((Finset.Ico L (rLow n)).card : ℝ) / (rLow n : ℝ) * ((G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ))) ≤
                        (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) :=
                      (mul_le_of_le_one_left (by positivity) hcard_Ico).trans ha2
                    have hc4 : ((Finset.Ico L (rLow n)).card : ℝ) / (rLow n : ℝ) * ((6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg) ≤
                        6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁ :=
                      (mul_le_of_le_one_left (mul_nonneg hnn_mix (by linarith [hμg_lb])) hcard_Ico).trans h4
                    exact add_le_add (add_le_add (add_le_add hc1 hc2) h3_le) hc4
                _ ≤ (L₀ : ℝ) * _ := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right
                      (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin L₀)) hnn_in
            have heq_q : x⁻¹ ^ 3 * (n : ℝ) = (n : ℝ) / x ^ 3 := by ring
            rw [heq_q]
            have hnn_c : 0 ≤ 128 / x ^ 3 + (volume.restrict (Ioo (0 : ℝ) 1)).real
                {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / x ^ 3 < (convQ α (rLow n) : ℝ)} :=
              add_nonneg (by positivity) measureReal_nonneg
            have hrew_k : (1 / (rLow n : ℝ)) *
                (((Finset.Ico L (rLow n)).card : ℝ) * (128 / x ^ 3 + (volume.restrict (Ioo (0 : ℝ) 1)).real
                  {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / x ^ 3 < (convQ α (rLow n) : ℝ)}) +
                  ∑ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1),
                    ∑ j ∈ Finset.Ico L (rLow n),
                      (16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ) +
                        (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ)) +
                        (1 + Real.exp 2) * μg * (volume.restrict (Ioo (0 : ℝ) 1)).real
                          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                            Asc * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) <
                              (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 ∧
                            (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 <
                              2 * (K_r : ℝ) * (n : ℝ) * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) / η} +
                        (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg)) =
                ((Finset.Ico L (rLow n)).card : ℝ) / (rLow n : ℝ) * (128 / x ^ 3 + (volume.restrict (Ioo (0 : ℝ) 1)).real
                  {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / x ^ 3 < (convQ α (rLow n) : ℝ)}) +
                (1 / (rLow n : ℝ)) * ∑ s ∈ Finset.univ.filter (fun s : Fin L₀ => s_star.1 < s.1),
                  ∑ j ∈ Finset.Ico L (rLow n),
                    (16 * ((Bv : ℝ) ^ G₁ + 1) * Asc / (n : ℝ) +
                      (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Bv : ℝ)) +
                      (1 + Real.exp 2) * μg * (volume.restrict (Ioo (0 : ℝ) 1)).real
                        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                          Asc * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) <
                            (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 ∧
                          (convQ α (j - (L₀ - s.1) * G_reset - G₁) : ℝ) ^ 2 <
                            2 * (K_r : ℝ) * (n : ℝ) * (convQ α (j - (L₀ - s_star.1) * G_reset) : ℝ) / η} +
                      (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μg) := by ring
            exact hmul_k.trans (hrew_k.le.trans (add_le_add (mul_le_of_le_one_left hnn_c hcard_Ico) hsum_s))
        _ = (Knonzero.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ N_modes * _ := mul_le_mul_of_nonneg_right hKnz_card (by
            have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have hlog4p : 0 < Real.log 4 := Real.log_pos (by norm_num)
            have hB'A'_ge1 : 1 ≤ (2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
                (2 * x ^ 2) ^ (2 * D_max) := by
              have h1 : (1 : ℝ) ≤ 2 * (K_r : ℝ) / η := by
                rw [le_div_iff₀ hη_pos, one_mul]
                have hKr1 : (1 : ℝ) ≤ (K_r : ℝ) := by rw [hKr_eq]; norm_num
                exact hη1.trans (by linarith only [hKr1])
              have hx1 : 1 ≤ x := by
                have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hn3 : (3 : ℝ) ≤ (n : ℝ))
                have hlog3 : 1 ≤ Real.log 3 := by
                  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
                  exact Real.exp_one_lt_d9.le.trans (by norm_num)
                exact hlog3.trans hle
              have hx2_1 : 1 ≤ x ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hx1 hx1
              exact one_le_mul_of_one_le_of_one_le
                (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1)
                  (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hx2_1])) hx2_1)))
                (one_le_pow₀ (by linarith only [hx2_1]))
            have hnn_log := Real.log_nonneg hB'A'_ge1
            have hnn_mix : 0 ≤ 6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁ :=
              add_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hη_pos.le)
                (mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le _))
            exact add_nonneg (add_nonneg (div_nonneg (by norm_num) (pow_nonneg hx_pos.le 3)) measureReal_nonneg)
              (mul_nonneg (Nat.cast_nonneg L₀) (add_nonneg (add_nonneg (add_nonneg
                (div_nonneg (by norm_num) (sq_nonneg x))
                (div_nonneg (mul_nonneg (Nat.cast_nonneg G₁) (Real.exp_pos 2).le) (mul_nonneg hlog2p.le (sq_nonneg x))))
                (mul_nonneg (add_nonneg zero_le_one (Real.exp_pos 2).le) (add_nonneg
                  (div_nonneg (mul_nonneg (Nat.cast_nonneg (rLow n)) (Real.exp_pos 2).le) (mul_nonneg hlog2p.le (sq_nonneg x)))
                  (div_nonneg (mul_nonneg (by norm_num) (add_nonneg (div_nonneg hnn_log hlog4p.le) (by norm_num))) hrL_pos.le))))
                hnn_mix)))
    have hcard_Ico : ((Finset.Ico L (rLow n)).card : ℝ) / (rLow n : ℝ) ≤ 1 := by
      rw [div_le_one hrL_pos]
      exact_mod_cast (by simp [Nat.card_Ico] : (Finset.Ico L (rLow n)).card ≤ rLow n)
    have hhigh_lt : N_modes * (L₀ : ℝ) * (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) ≤ δ / 4 := by
      have h1 : 6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁ ≤ δ / (4 * N_modes * (L₀ : ℝ)) := by
        have hrew : δ / (8 * N_modes * (L₀ : ℝ)) + δ / (8 * N_modes * (L₀ : ℝ)) = δ / (4 * N_modes * (L₀ : ℝ)) := by ring
        linarith only [hη_bd, hG₁_mix_δ, hrew]
      calc N_modes * (L₀ : ℝ) * (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁)
          ≤ N_modes * (L₀ : ℝ) * (δ / (4 * N_modes * (L₀ : ℝ))) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ / 4 := by field_simp [hNm_pos.ne', (by positivity : (L₀ : ℝ) ≠ 0)]
    have hkl_lt : N_modes * (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ x⁻¹ ^ 3 * (n : ℝ) < (convQ α (rLow n) : ℝ)} < δ / 16 := by
      have heq_q : x⁻¹ ^ 3 * (n : ℝ) = (n : ℝ) / x ^ 3 := by ring
      rw [heq_q]
      calc N_modes * (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / x ^ 3 < (convQ α (rLow n) : ℝ)}
          < N_modes * (δ / (16 * N_modes)) := mul_lt_mul_of_pos_left hkl hNm_pos
        _ = δ / 16 := by field_simp [hNm_pos.ne']
    have hfinal := mul_le_mul_of_nonneg_left hsum_tot (by positivity : 0 ≤ 1 / (rLow n : ℝ))
    have hzero_term : (1 / (rLow n : ℝ)) * (((Finset.Ico L (rLow n)).card : ℝ) * (63 / 64 : ℝ) ^ L₀) ≤ (63 / 64 : ℝ) ^ L₀ := by
      have heq : (1 / (rLow n : ℝ)) * (((Finset.Ico L (rLow n)).card : ℝ) * (63 / 64 : ℝ) ^ L₀) =
          ((Finset.Ico L (rLow n)).card : ℝ) / (rLow n : ℝ) * (63 / 64 : ℝ) ^ L₀ := by ring
      rw [heq]; exact (mul_le_mul_of_nonneg_right hcard_Ico (by positivity)).trans_eq (one_mul _)
    have hcomb : N_modes * (128 / x ^ 3 +
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ x⁻¹ ^ 3 * (n : ℝ) < (convQ α (rLow n) : ℝ)} +
        (L₀ : ℝ) * (32 / x ^ 2 + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
          (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
            (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
              (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ)) +
          (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁))) =
        N_modes * (128 / x ^ 3 +
          (L₀ : ℝ) * (32 / x ^ 2 + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
            (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) +
              (2 * (Real.log ((2 * (K_r : ℝ) / η) ^ 2 * ((x ^ 2 + 1) ^ G₁ * x ^ 2) ^ 2 *
                (2 * x ^ 2) ^ (2 * D_max)) / Real.log 4 + 2)) / (rLow n : ℝ)))) +
        N_modes * (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ x⁻¹ ^ 3 * (n : ℝ) < (convQ α (rLow n) : ℝ)} +
        N_modes * (L₀ : ℝ) * (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) := by ring
    linarith only [hfinal, hzero_term, hnz_avg, hcomb, hmain_lt, hhigh_lt, hkl_lt, herr, hδ]
  refine ⟨peel_osc_factor, cylTuple_q_gap_le, convQ_le_of_digits_le, h_good_gauss_lb, reset_event_avg_tail⟩

set_option maxHeartbeats 8000000 in
lemma poisson_small_bundle :
  let cfAlpha : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x))
  let cfDigit : ℝ → ℕ → ℕ := fun α j => ⌊1 / cfAlpha α j⌋₊
  let convPair2 : ℝ → ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun α =>
    Nat.rec ((0, 1), (1, cfDigit α 0)) (fun j st =>
      (st.2, (cfDigit α (j + 1) * st.2.1 + st.1.1, cfDigit α (j + 1) * st.2.2 + st.1.2)))
  let convPair : ℝ → ℕ → ℕ × ℕ := fun α j => (convPair2 α j).1
  let convP : ℝ → ℕ → ℕ := fun α j => (convPair α j).1
  let convQ : ℝ → ℕ → ℕ := fun α j => (convPair α j).2
  let convQPrev : ℝ → ℕ → ℕ := fun α => Nat.rec 0 (fun j _ => convQ α j)
  let convTheta : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun j th => cfAlpha α (j + 1) * th)
  let convThetaPrev : ℝ → ℕ → ℝ := fun α => Nat.rec 1 (fun j _ => convTheta α j)
  let sawSum : ℝ → ℕ → ℝ := fun α n => ∑ k ∈ Icc 1 n, ((1 : ℝ) / 2 - Int.fract (α * k))
  let recN : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * cfAlpha α j⌋₊)
  let recU : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (recN α n j) * cfAlpha α j)
  let recErr : ℝ → ℕ → ℕ → ℝ := fun α n j => (n : ℝ) * convThetaPrev α j - Nat.cast (recN α n j)
  let recTerm : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (recU α n j / cfAlpha α j) * (1 - recU α n j) - recU α n j / 2
  let gaussMap : ℝ → ℝ := fun x => Int.fract (1 / x)
  let gaussDensity : ℝ → ℝ := fun x => (Real.log 2)⁻¹ * (1 + x)⁻¹
  let gaussMeasure : Measure ℝ := (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (gaussDensity x))
  let cylTuple : List ℕ → ℕ × ℕ × ℕ × ℕ := List.rec (0, 1, 1, 0) (fun d _ st =>
    let (p, q, p', q') := st; (q, d * q + p, q', d * q' + p'))
  let cylMap : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; ((p : ℝ) + (p' : ℝ) * y) / ((q : ℝ) + (q' : ℝ) * y)
  let cylWeight : List ℕ → ℝ → ℝ := fun w y => let (p, q, p', q') := cylTuple w; (1 + y) / (((q + p : ℝ) + (q' + p' : ℝ) * y) * ((q : ℝ) + (q' : ℝ) * y))
  let transferOp : (ℝ → ℝ) → ℝ → ℝ := fun g x => ∑' d : ℕ, cylWeight [d + 1] x * g (cylMap [d + 1] x)
  let gaussDelta : ℝ := (1 / 4 : ℝ) * Real.exp (-3 / 2)
  let renormP2 : (ℝ → ℝ) → ℝ → ℝ := fun g x => (transferOp (transferOp g) x - gaussDelta) / (1 - gaussDelta)
  let gaussMixRho : ℝ := Real.sqrt (1 - gaussDelta)
  let gaussMixC : ℝ := (Real.exp 2 - 1) / gaussMixRho
  let InCone2 : (ℝ → ℝ) → Prop := fun g => (∀ x ∈ Icc (0 : ℝ) 1, 0 < g x) ∧ Measurable g ∧ (∫ x, g x ∂gaussMeasure = 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x ≤ Real.exp (2 * |x - y|) * g y
  let gaussInvDensity : ℝ → ℝ := fun x => Real.log 2 * (1 + x)
  let cylSet : List ℕ → Set ℝ := fun w => cylMap w '' Ioo (0 : ℝ) 1
  let truncNegLog : ℝ → ℝ → ℝ := fun L x => 1 + min (-Real.log x) L
  let eChar : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  let fcoeff : (ℝ → ℂ) → ℤ → ℂ := fun g k => ∫ u in (0 : ℝ)..1, g u * eChar (-k) u
  let fejerKernel : ℕ → ℝ → ℝ := fun K x => (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, eChar (j : ℤ) x‖ ^ 2
  let periodicBump : ℝ → ℝ → ℝ := fun δ t => max 0 (min 1 ((2 * δ - min (Int.fract t) (1 - Int.fract t)) / δ))
  let badRatioSet : ℕ → ℕ → ℕ → ℝ → Set ℝ := fun j K B₀ δ' =>
    {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ ((B₀ : ℝ) < (cfDigit α (j - 1) : ℝ) ∨
      ∃ k₁ k₂ : ℤ, (k₁ ≠ 0 ∨ k₂ ≠ 0) ∧ |k₁| ≤ K ∧ |k₂| ≤ K ∧
        |(k₂ : ℝ) * (convQ α j : ℝ) - (k₁ : ℝ) * Nat.cast (convQPrev α j)| < δ' * (convQ α j : ℝ))}
  let rLow : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  let rHigh : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) + (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)))
  (∀ (α : ℝ), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k)) ∧
  (∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ cylSet w = Ioo a b) ∧
  (∀ {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x)
    (hfb : Integrable f gaussMeasure), ∫ x in Ioo (0 : ℝ) 1, f x ≤ 2 * Real.log 2 * ∫ x, f x ∂gaussMeasure) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog eChar fcoeff fejerKernel periodicBump badRatioSet rLow rHigh
  obtain ⟨_, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_5, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_6, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_7, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_8, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle
  have convQ_zero : ∀ {α : ℝ}, convQ α 0 = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_3
  have convP_zero : ∀ {α : ℝ}, convP α 0 = 0 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_4
  have convQ_one : ∀ {α : ℝ}, convQ α 1 = cfDigit α 0 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_5
  have convP_one : ∀ {α : ℝ}, convP α 1 = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_6
  have convQ_succ : ∀ {α : ℝ} (j : ℕ), convQ α (j + 1) = cfDigit α j * convQ α j + convQPrev α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_7
  have convP_succ : ∀ {α : ℝ} (j : ℕ), convP α (j + 1) = cfDigit α j * convP α j + (match j with | 0 => 1 | k + 1 => convP α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_8
  obtain ⟨_, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0
  obtain ⟨_, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_3, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle
  have cylSet_eq_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w = Ioo (min (cylMap w 0) (cylMap w 1)) (max (cylMap w 0) (cylMap w 1)) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_3
  have cylSet_subset_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle
  obtain ⟨_, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := poisson_core_bundle
  have cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
  have cylTuple_cons_eq : ∀ (d : ℕ) (r : List ℕ), cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := fun _ _ => rfl
  obtain ⟨_, _, _, _, _, _⟩ := poisson_tail_bundle
  obtain ⟨_, _, _, _, _⟩ := poisson_peel_bundle
  obtain ⟨_, _, _, _, _⟩ := poisson_reset_bundle
  have cylTuple_eq_convPair_any (α : ℝ) :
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
  have cylSet_eq_Ioo_bounds {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) :
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ cylSet w = Ioo a b := by
    have heq := cylSet_eq_Ioo hw
    have hsub : cylSet w ⊆ Ioo (0 : ℝ) 1 := cylSet_subset_Ioo hw
    have hne : (cylSet w).Nonempty := ⟨cylMap w (1 / 2), 1 / 2, by norm_num, rfl⟩
    rw [heq] at hsub hne
    obtain ⟨x, hx⟩ := hne
    have hle := (Set.Ioo_subset_Ioo_iff (hx.1.trans hx.2)).mp hsub
    exact ⟨min (cylMap w 0) (cylMap w 1), max (cylMap w 0) (cylMap w 1), hle.1, hx.1.trans hx.2, hle.2, heq⟩
  have integral_vol_le_gauss {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x)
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
  refine ⟨cylTuple_eq_convPair_any, cylSet_eq_Ioo_bounds, integral_vol_le_gauss⟩

theorem main : H1 → H2 → OMA.R_Erdos1002_erdos_1002_R1_H1_R2.H2 := fun h1 h2 => h2 h1

end OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H2_R1
