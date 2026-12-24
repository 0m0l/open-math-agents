import OMAReductions.R_Erdos1002_erdos_1002_R1_H1_R2
import Mathlib

open Filter Finset MeasureTheory ProbabilityTheory Set BigOperators
open scoped Topology ENNReal NNReal Real

namespace OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1

def H1 : Prop := let ec : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)); ∀ {t ε ρ : ℝ} {J : ℕ}, 0 < ε → 1 < ρ → 1 ≤ J → ∀ (sgn : ℝ), |sgn| = 1 → let u : ℕ → ℝ := fun r => ε * ρ ^ r; let M_hi : ℝ := u J; let fp : ℝ → ℂ := fun y => ∫ v in (0 : ℝ)..1, (ec 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v)) - 1); ‖(∑ r ∈ Finset.range J, ((1 / u r - 1 / u (r + 1) : ℝ) : ℂ) * fp (u r)) - ∫ y in Ioo ε M_hi, fp y / ((y ^ 2 : ℝ) : ℂ)‖ ≤ |t| * (ρ - 1) * Real.log (M_hi / ε)

def H2 : Prop := (let ec : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)); ∀ {t ε ρ : ℝ} {J : ℕ}, 0 < ε → 1 < ρ → 1 ≤ J → ∀ (sgn : ℝ), |sgn| = 1 → let u : ℕ → ℝ := fun r => ε * ρ ^ r; let M_hi : ℝ := u J; let fp : ℝ → ℂ := fun y => ∫ v in (0 : ℝ)..1, (ec 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v)) - 1); ‖(∑ r ∈ Finset.range J, ((1 / u r - 1 / u (r + 1) : ℝ) : ℂ) * fp (u r)) - ∫ y in Ioo ε M_hi, fp y / ((y ^ 2 : ℝ) : ℂ)‖ ≤ |t| * (ρ - 1) * Real.log (M_hi / ε)) → (let ca : ℝ → ℕ → ℝ := fun α => Nat.rec α (fun _ x => Int.fract (1 / x)); let cd : ℝ → ℕ → ℕ := fun α j => ⌊1 / ca α j⌋₊; let rn : ℝ → ℕ → ℕ → ℕ := fun α n => Nat.rec n (fun j k => ⌊(k : ℝ) * ca α j⌋₊); let ru : ℝ → ℕ → ℕ → ℝ := fun α n j => Int.fract (Nat.cast (rn α n j) * ca α j); let rt : ℝ → ℕ → ℕ → ℝ := fun α n j => (1 / 2 : ℝ) * (ru α n j / ca α j) * (1 - ru α n j) - ru α n j / 2; let rL : ℕ → ℕ := fun n => Nat.floor ((12 * Real.log 2 / Real.pi ^ 2) * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ))); let ec : ℤ → ℝ → ℂ := fun k u => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)); ∀ {t ε δ : ℝ}, 0 < ε → ε < 1 / 2 → 0 < δ → ∀ᶠ n : ℕ in atTop, ‖(∫ α in Ioo (0 : ℝ) 1, ec 1 ((t / (2 * Real.pi * Real.log (n : ℝ))) * ∑ j ∈ Finset.range (rL n), (-1 : ℝ) ^ j * (if ε * Real.log (n : ℝ) < (cd α j : ℝ) then rt α n j else 0))) - Complex.exp (-((|t| : ℝ) : ℂ) / (2 * Real.pi))‖ < t ^ 2 * ε + δ)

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
  (∀ (u v : List ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d), (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1) ∧
  (∀ (u : List ℕ) (d₁ d₂ : ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂), 2 * (cylTuple u).2.1 ≤ (cylTuple (u ++ [d₁, d₂])).2.1) ∧
  (∀ {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α) (m : ℕ),
    let w := List.ofFn (fun i : Fin m => cfDigit α i.1)
    cylTuple w = (convP α m, convQ α m,
      (match m with | 0 => 1 | k + 1 => convP α k),
      (match m with | 0 => 0 | k + 1 => convQ α k))) ∧
  (∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), 2 * convQ α m ≤ convQ α (m + 2)) ∧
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
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_4, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_8, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_10, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_11, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_14, _, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_31, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_32, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_35, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_38, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle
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
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_0, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_1, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_2, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_6, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_7, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_18, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_19, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_20, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_21, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_22, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_23⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle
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
  refine ⟨cylTuple_append, cylTuple_q_append_ge, cylTuple_q_two_step, cylTuple_q_of_take_eq, convQ_two_step, convQ_mono_le, volume_cylSet_ne_top, cyl_mem_of_digits, cyl_sum_inv_q_le, cyl_integral_change_var_sub, cf_gold_osc_bound_sub, mid_count_bound, tail_neg_log_gauss_le, khinchin_levy_quant, khinchin_levy_sharp_pow⟩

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
  obtain ⟨_t_poisson_core_bundle_0, _, _, _, _, _, _t_poisson_core_bundle_6, _, _, _, _t_poisson_core_bundle_10, _, _, _, _⟩ := poisson_core_bundle
  have cylTuple_append : ∀ (u v : List ℕ),
    let (p₁, q₁, p₁', q₁') := cylTuple u
    let (p₂, q₂, p₂', q₂') := cylTuple v
    cylTuple (u ++ v) =
      (p₁ * q₂ + p₁' * p₂, q₁ * q₂ + q₁' * p₂, p₁ * q₂' + p₁' * p₂', q₁ * q₂' + q₁' * p₂') := _t_poisson_core_bundle_0
  have volume_cylSet_ne_top : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), volume (cylSet w) ≠ ⊤ := _t_poisson_core_bundle_6
  have cf_gold_osc_bound_sub : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (_hne : w ≠ [])
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, p.1 < w.length)
    (Λ : ℤ)
    (hΛ : Λ = ∑ p ∈ S, (-1 : ℤ) ^ (p.1 + w.length) * p.2 * ((cylTuple (w.take p.1)).2.1 : ℤ))
    (hn : 0 < n) (hΛ_ne : Λ ≠ 0), ‖∫ α in cylMap w '' Ioo a b,
        Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1))‖ ≤
      4 / ((n : ℝ) * |(Λ : ℝ)|) := _t_poisson_core_bundle_10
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
  obtain ⟨_, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle
  have measurable_convQ : ∀ (k : ℕ), Measurable (fun α : ℝ => convQ α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3
  have measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  obtain ⟨_, _, _, _, _, _, _t_poisson_core_bundle_6, _t_poisson_core_bundle_7, _t_poisson_core_bundle_8, _t_poisson_core_bundle_9, _, _, _, _, _⟩ := poisson_core_bundle
  have volume_cylSet_ne_top : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), volume (cylSet w) ≠ ⊤ := _t_poisson_core_bundle_6
  have cyl_mem_of_digits : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), α ∈ cylSet (List.ofFn (fun i : Fin m => cfDigit α i.1)) := _t_poisson_core_bundle_7
  have cyl_sum_inv_q_le : ∀ {m : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) (F : Finset (List ℕ))
    (hF_len : ∀ w ∈ F, w.length = m) (hF_pos : ∀ w ∈ F, ∀ d ∈ w, 1 ≤ d)
    (hF_q : ∀ w ∈ F, ((cylTuple w).2.1 : ℝ) ≤ Q), ∑ w ∈ F, (1 : ℝ) / ((cylTuple w).2.1 : ℝ) ≤ 16 * Q := _t_poisson_core_bundle_8
  have cyl_integral_change_var_sub : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (_hb1 : b ≤ 1) {F : ℝ → ℂ}, ‖∫ α in cylMap w '' Ioo a b, F α‖ =
      ‖∫ y in a..b,
        ((1 / (((cylTuple w).2.1 : ℝ) + ((cylTuple w).2.2.2 : ℝ) * y) ^ 2 : ℝ) : ℂ) *
          F (cylMap w y)‖ := _t_poisson_core_bundle_9
  have cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
  have cylTuple_cons_eq : ∀ (d : ℕ) (r : List ℕ), cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := fun _ _ => rfl
  obtain ⟨_, _, _t_poisson_tail_bundle_2, _t_poisson_tail_bundle_3, _, _⟩ := poisson_tail_bundle
  have cylSet_append_Ioo_eq : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1), cylSet w ∩ gaussMap^[w.length] ⁻¹' Ioo a b = cylMap w '' Ioo a b := _t_poisson_tail_bundle_2
  have cylMap_append_eq : ∀ {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) {y : ℝ} (hy : 0 ≤ y), cylMap (u ++ v) y = cylMap u (cylMap v y) := _t_poisson_tail_bundle_3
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
  refine ⟨tsum_volume_cylSet_eq_one, cyl_card_q_le_sub, ae_irrational_volume, osc_phase_top_kill⟩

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
    (hk : 2 * k ≤ v.length), 2 ^ k * (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog eChar fcoeff fejerKernel periodicBump badRatioSet rLow rHigh
  obtain ⟨_, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_9, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle
  have cfDigit_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1
  have convQ_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < convQ α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_9
  obtain ⟨_, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0
  have ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7
  have cylTuple_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    let (p, q, p', q') := cylTuple w
    0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q') := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9
  have measurable_gaussMap : Measurable gaussMap := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26
  have gaussMixRho_pos : 0 < gaussMixRho := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34
  have gaussMixC_pos : 0 < gaussMixC := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36
  obtain ⟨_, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_14, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle
  have measurableSet_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), MeasurableSet (cylSet w) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4
  have cylSet_subset_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5
  have cylTuple_eq_convPair : ∀ {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9
  have cylSet_disjoint_of_ne : ∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂), Disjoint (cylSet w₁) (cylSet w₂) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10
  have mem_cylSet_iff_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), α ∈ cylSet w ↔ ∀ i : Fin w.length, cfDigit α i.1 = w.get i := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11
  have vol_cyl_nonneg_bounds : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ N)
    (m : ℕ), Real.exp (-2) * (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure ≤
        ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ∧
      ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ≤
        Real.exp 2 * (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_14
  have volume_digit_gt : ∀ (j : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
      Real.exp 2 / (Real.log 2 * L) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle
  have eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0
  have eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4
  obtain ⟨_, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle
  have measurable_cfDigit : ∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2
  have measurable_convQ : ∀ (k : ℕ), Measurable (fun α : ℝ => convQ α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3
  have measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  obtain ⟨_, _t_poisson_core_bundle_1, _t_poisson_core_bundle_2, _, _, _, _t_poisson_core_bundle_6, _t_poisson_core_bundle_7, _, _, _t_poisson_core_bundle_10, _, _, _, _⟩ := poisson_core_bundle
  have cylTuple_q_append_ge : ∀ (u v : List ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d), (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1 := _t_poisson_core_bundle_1
  have cylTuple_q_two_step : ∀ (u : List ℕ) (d₁ d₂ : ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂), 2 * (cylTuple u).2.1 ≤ (cylTuple (u ++ [d₁, d₂])).2.1 := _t_poisson_core_bundle_2
  have volume_cylSet_ne_top : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), volume (cylSet w) ≠ ⊤ := _t_poisson_core_bundle_6
  have cyl_mem_of_digits : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), α ∈ cylSet (List.ofFn (fun i : Fin m => cfDigit α i.1)) := _t_poisson_core_bundle_7
  have cf_gold_osc_bound_sub : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (_hne : w ≠ [])
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, p.1 < w.length)
    (Λ : ℤ)
    (hΛ : Λ = ∑ p ∈ S, (-1 : ℤ) ^ (p.1 + w.length) * p.2 * ((cylTuple (w.take p.1)).2.1 : ℤ))
    (hn : 0 < n) (hΛ_ne : Λ ≠ 0), ‖∫ α in cylMap w '' Ioo a b,
        Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1))‖ ≤
      4 / ((n : ℝ) * |(Λ : ℝ)|) := _t_poisson_core_bundle_10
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
  obtain ⟨_t_poisson_peel_bundle_0, _t_poisson_peel_bundle_1, _t_poisson_peel_bundle_2, _⟩ := poisson_peel_bundle
  have tsum_volume_cylSet_eq_one : ∀ (m : ℕ), ∑' w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, (volume (cylSet w.1)).toReal = 1 := _t_poisson_peel_bundle_0
  have cyl_card_q_le_sub : ∀ {u : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) {k : ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
    (F : Finset (List ℕ)) (hF_len : ∀ v ∈ F, v.length = k) (hF_pos : ∀ v ∈ F, ∀ d ∈ v, 1 ≤ d)
    (hF_q : ∀ v ∈ F, ((cylTuple (u ++ v)).2.1 : ℝ) ≤ Q), (F.card : ℝ) ≤ 2 * Q ^ 2 * (volume (cylSet u)).toReal := _t_poisson_peel_bundle_1
  have ae_irrational_volume : ∀ᵐ α : ℝ ∂volume, Irrational α := _t_poisson_peel_bundle_2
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
  refine ⟨peel_osc_factor, cylTuple_q_gap_le⟩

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
  (∀ (j d : ℕ) (hd : 1 ≤ d), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | cfDigit α j = d} ≤
      Real.exp 2 / (Real.log 2 * (d : ℝ) ^ 2)) ∧
  (∀ (α : ℝ), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k)) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog eChar fcoeff fejerKernel periodicBump badRatioSet rLow rHigh
  obtain ⟨_, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_5, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_6, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_7, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_8, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle
  have convQ_zero : ∀ {α : ℝ}, convQ α 0 = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_3
  have convP_zero : ∀ {α : ℝ}, convP α 0 = 0 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_4
  have convQ_one : ∀ {α : ℝ}, convQ α 1 = cfDigit α 0 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_5
  have convP_one : ∀ {α : ℝ}, convP α 1 = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_6
  have convQ_succ : ∀ {α : ℝ} (j : ℕ), convQ α (j + 1) = cfDigit α j * convQ α j + convQPrev α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_7
  have convP_succ : ∀ {α : ℝ} (j : ℕ), convP α (j + 1) = cfDigit α j * convP α j + (match j with | 0 => 1 | k + 1 => convP α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_8
  obtain ⟨_, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0
  have gaussMap_iter_eq_cfAlpha : ∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2
  have ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_15, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_17, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle
  have volume_preimage_gaussMap_le : ∀ {B : Set ℝ} (hB : MeasurableSet B) (j : ℕ), (volume.restrict (Ioo (0 : ℝ) 1)).real (gaussMap^[j] ⁻¹' B) ≤
      Real.exp 2 * gaussMeasure.real B := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_15
  have gaussMeasure_digit_eq_bounds : ∀ (d : ℕ) (hd : 1 ≤ d), (1 / (2 * Real.log 2 * ((d : ℝ) + 1) ^ 2) ≤ gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d}) ∧
      (gaussMeasure.real {α ∈ Ioo (0 : ℝ) 1 | cfDigit α 0 = d} ≤ 1 / (Real.log 2 * (d : ℝ) ^ 2)) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_17
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle
  obtain ⟨_, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle
  have measurable_cfDigit : ∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := poisson_core_bundle
  have cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
  have cylTuple_cons_eq : ∀ (d : ℕ) (r : List ℕ), cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := fun _ _ => rfl
  obtain ⟨_, _, _, _, _, _⟩ := poisson_tail_bundle
  obtain ⟨_, _, _, _⟩ := poisson_peel_bundle
  obtain ⟨_, _⟩ := poisson_reset_bundle
  have volume_digit_eq_le (j d : ℕ) (hd : 1 ≤ d) :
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
  refine ⟨volume_digit_eq_le, cylTuple_eq_convPair_any⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
lemma poisson_large_p1a_bundle :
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
  (∀ (z : ℕ → ℂ) (hz : ∀ j, ‖1 + z j‖ ≤ 1), ∀ (r T : ℕ),
      ‖(∏ j ∈ Finset.range r, (1 + z j)) -
          ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ T), ∏ j ∈ S, z j‖ ≤
        ∑ S ∈ (Finset.range r).powersetCard (T + 1), ∏ j ∈ S, ‖z j‖) ∧
  (∀ {m i_max G₁ B_v n K_bd : ℕ}
    (him : i_max < m) (hG₁_pos : 1 ≤ G₁) (hBv : 1 ≤ B_v) (hn : 1 ≤ n) (hKbd : 1 ≤ K_bd)
    (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < m)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {η A_scale : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 < A_scale)
    (hG₁ : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
    (E : Set ℝ) (hE_m : MeasurableSet E) (hE_sub : E ⊆ Ioo (0 : ℝ) 1)
    (weight_fn : ℝ → ℂ) (hw_meas : Measurable weight_fn)
    (hw_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖weight_fn α‖ ≤ 1)
    (hw_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (∀ α ∈ cylSet w, weight_fn α = c) ∧
        (c ≠ 0 → ∀ α ∈ cylSet w, Irrational α → α ∈ E))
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
          (E ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
            A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧
            (convQ α m : ℝ) ^ 2 < 2 * (K_bd : ℝ) * (n : ℝ) * (convQ α i_max : ℝ) / η}) +
        (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real E) ∧
  (∀ {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b), |gaussMeasure.real (Ioo (1 / b) (1 / a)) - (1 / Real.log 2) * (1 / a - 1 / b)| ≤
      (1 / (Real.log 2 * a)) * (1 / a - 1 / b)) ∧
  (∀ {w₁ w₂ : ℂ} (h1 : w₁.re ≤ 0) (h2 : w₂.re ≤ 0), ‖Complex.exp w₁ - Complex.exp w₂‖ ≤ ‖w₁ - w₂‖) ∧
  (∀ {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1), ∀ m : ℕ, ‖u ^ m - v ^ m‖ ≤ (m : ℝ) * ‖u - v‖) ∧
  (∀ (t : ℝ), (12 / Real.pi ^ 2) *
      (∫ v in Ioo (0 : ℝ) 1,
        ∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) =
      |t| / (2 * Real.pi)) ∧
  (∀ {t ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) (hεM : ε < M), |(12 / Real.pi ^ 2) *
        (∫ v in Ioo (0 : ℝ) 1,
          ∫ y in Ioo ε M, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) -
        |t| / (2 * Real.pi)| ≤
      t ^ 2 * ε + 3 / M) ∧
  (∀ (r G_sep : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real
      (⋃ j₁ ∈ Finset.range r, ⋃ d ∈ Finset.Icc 1 G_sep,
        {α | L < (cfDigit α j₁ : ℝ) ∧ L < (cfDigit α (j₁ + d) : ℝ)}) ≤
      (r : ℝ) * (G_sep : ℝ) * (Real.exp 2 / (Real.log 2 * L)) ^ 2) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog eChar fcoeff fejerKernel periodicBump badRatioSet rLow rHigh
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_0, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_9, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle
  have cfAlpha_irrational : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < cfAlpha α j ∧ cfAlpha α j < 1 ∧ Irrational (cfAlpha α j) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_0
  have cfDigit_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1
  have convQ_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < convQ α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_9
  obtain ⟨_, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_4, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0
  have gaussMap_iter_eq_cfAlpha : ∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2
  have gaussDensity_pos : ∀ {x : ℝ} (hx : 0 ≤ x), 0 < gaussDensity x := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_3
  have gaussDensity_le : ∀ {x : ℝ} (hx : 0 ≤ x), gaussDensity x ≤ (Real.log 2)⁻¹ := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_4
  have ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7
  have cylTuple_bounds : ∀ w : List ℕ, (∀ d ∈ w, 1 ≤ d) →
    let (p, q, p', q') := cylTuple w
    0 < q ∧ q' ≤ q ∧ p ≤ q ∧ (w ≠ [] → p' ≤ q' ∧ p' ≤ p ∧ 1 ≤ q') := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_9
  have measurable_gaussMap : Measurable gaussMap := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26
  have gaussMixRho_pos : 0 < gaussMixRho := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34
  have gaussMixC_pos : 0 < gaussMixC := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36
  obtain ⟨_, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_14, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle
  have measurableSet_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), MeasurableSet (cylSet w) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4
  have cylSet_subset_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5
  have cylTuple_eq_convPair : ∀ {α : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1) (_hirr : Irrational α), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_9
  have cylSet_disjoint_of_ne : ∀ {w₁ w₂ : List ℕ} (h₁ : ∀ d ∈ w₁, 1 ≤ d) (h₂ : ∀ d ∈ w₂, 1 ≤ d)
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂), Disjoint (cylSet w₁) (cylSet w₂) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10
  have mem_cylSet_iff_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), α ∈ cylSet w ↔ ∀ i : Fin w.length, cfDigit α i.1 = w.get i := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11
  have vol_cyl_nonneg_bounds : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {h : ℝ → ℝ} (hh : Measurable h)
    {N : ℝ} (hN : 0 ≤ N) (hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x) (hhb : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ N)
    (m : ℕ), Real.exp (-2) * (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure ≤
        ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ∧
      ∫ x in cylSet w, h (gaussMap^[w.length + m] x) ≤
        Real.exp 2 * (volume (cylSet w)).toReal * ∫ x, h x ∂gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_14
  have volume_digit_gt : ∀ (j : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j : ℝ)} ≤
      Real.exp 2 / (Real.log 2 * L) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle
  have eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0
  have eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_0, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle
  have ae_irrational_Ioo : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational α := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_0
  have measurable_cfDigit : ∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2
  have measurable_convQ : ∀ (k : ℕ), Measurable (fun α : ℝ => convQ α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3
  have measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  obtain ⟨_, _, _, _, _, _, _t_poisson_core_bundle_6, _t_poisson_core_bundle_7, _, _, _t_poisson_core_bundle_10, _, _, _, _⟩ := poisson_core_bundle
  have volume_cylSet_ne_top : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), volume (cylSet w) ≠ ⊤ := _t_poisson_core_bundle_6
  have cyl_mem_of_digits : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), α ∈ cylSet (List.ofFn (fun i : Fin m => cfDigit α i.1)) := _t_poisson_core_bundle_7
  have cf_gold_osc_bound_sub : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) (_hne : w ≠ [])
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (n : ℕ) (S : Finset (ℕ × ℤ)) (hS : ∀ p ∈ S, p.1 < w.length)
    (Λ : ℤ)
    (hΛ : Λ = ∑ p ∈ S, (-1 : ℤ) ^ (p.1 + w.length) * p.2 * ((cylTuple (w.take p.1)).2.1 : ℤ))
    (hn : 0 < n) (hΛ_ne : Λ ≠ 0), ‖∫ α in cylMap w '' Ioo a b,
        Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℝ) * ∑ p ∈ S, (p.2 : ℝ) * convTheta α p.1))‖ ≤
      4 / ((n : ℝ) * |(Λ : ℝ)|) := _t_poisson_core_bundle_10
  have cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
  have cylTuple_cons_eq : ∀ (d : ℕ) (r : List ℕ), cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := fun _ _ => rfl
  have integral_one_sub_cos_div_sq := @OMA.R_Erdos1002_erdos_1002_R1_H1_R2.integral_one_sub_cos_div_sq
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
  obtain ⟨_t_poisson_peel_bundle_0, _t_poisson_peel_bundle_1, _t_poisson_peel_bundle_2, _⟩ := poisson_peel_bundle
  have tsum_volume_cylSet_eq_one : ∀ (m : ℕ), ∑' w : {w : List ℕ // w.length = m ∧ ∀ d ∈ w, 1 ≤ d}, (volume (cylSet w.1)).toReal = 1 := _t_poisson_peel_bundle_0
  have cyl_card_q_le_sub : ∀ {u : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) {k : ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
    (F : Finset (List ℕ)) (hF_len : ∀ v ∈ F, v.length = k) (hF_pos : ∀ v ∈ F, ∀ d ∈ v, 1 ≤ d)
    (hF_q : ∀ v ∈ F, ((cylTuple (u ++ v)).2.1 : ℝ) ≤ Q), (F.card : ℝ) ≤ 2 * Q ^ 2 * (volume (cylSet u)).toReal := _t_poisson_peel_bundle_1
  have ae_irrational_volume : ∀ᵐ α : ℝ ∂volume, Irrational α := _t_poisson_peel_bundle_2
  obtain ⟨_, _⟩ := poisson_reset_bundle
  obtain ⟨_, _⟩ := poisson_small_bundle
  have prod_one_add_sub_trunc_le (z : ℕ → ℂ) (hz : ∀ j, ‖1 + z j‖ ≤ 1) :
      ∀ (r T : ℕ),
        ‖(∏ j ∈ Finset.range r, (1 + z j)) -
            ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ T), ∏ j ∈ S, z j‖ ≤
          ∑ S ∈ (Finset.range r).powersetCard (T + 1), ∏ j ∈ S, ‖z j‖ := by
    intro r
    induction r with
    | zero =>
        intro T
        have h1 : (Finset.range 0).powerset.filter (fun S => S.card ≤ T) = {∅} := by
          ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.range_zero, Finset.subset_empty, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by subst h; simp⟩⟩
        rw [Finset.prod_range_zero, h1, Finset.sum_singleton, Finset.prod_empty, sub_self, norm_zero]
        exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _
    | succ r ih =>
        intro T
        have hps_card : ∀ k : ℕ,
            (Finset.range (r + 1)).powersetCard (k + 1) =
              (Finset.range r).powersetCard (k + 1) ∪
                ((Finset.range r).powersetCard k).image (insert r) := fun k => by
          ext S; simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hsub, hcard⟩
            by_cases hr : r ∈ S
            · right
              refine ⟨S.erase r, ⟨fun x hx => ?_, ?_⟩, Finset.insert_erase hr⟩
              · have h1 := hsub (Finset.mem_of_mem_erase hx)
                have h2 := Finset.ne_of_mem_erase hx
                simp only [Finset.mem_range] at h1 ⊢; omega
              · rw [Finset.card_erase_of_mem hr, hcard]; simp
            · left
              refine ⟨fun x hx => ?_, hcard⟩
              have h1 := hsub hx
              simp only [Finset.mem_range] at h1 ⊢
              exact lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) (fun he => hr (he ▸ hx))
          · rintro (⟨hsub, hcard⟩ | ⟨A, ⟨hsub, hcard⟩, rfl⟩)
            · exact ⟨fun x hx => Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hsub hx)) (Nat.lt_succ_self r)), hcard⟩
            · have hnr : r ∉ A := fun h => lt_irrefl r (Finset.mem_range.mp (hsub h))
              exact ⟨fun x hx => by
                rcases Finset.mem_insert.mp hx with hx_eq | hxA
                · rw [hx_eq]; exact Finset.mem_range.mpr (Nat.lt_succ_self r)
                · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hsub hxA)) (Nat.lt_succ_self r)),
                by rw [Finset.card_insert_of_notMem hnr, hcard]⟩
        have hdisj_card : ∀ k : ℕ,
            Disjoint ((Finset.range r).powersetCard (k + 1))
              (((Finset.range r).powersetCard k).image (insert r)) := fun k =>
          Finset.disjoint_left.mpr fun S h1 h2 => by
            obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp h2
            exact lt_irrefl r (Finset.mem_range.mp ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self r A)))
        have hinj_ins : ∀ k : ℕ,
            Set.InjOn (insert r) (((Finset.range r).powersetCard k : Finset (Finset ℕ)) : Set (Finset ℕ)) :=
          fun k A hA B hB heq => by
            have hnrA : r ∉ A := fun h => lt_irrefl r (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 h))
            have hnrB : r ∉ B := fun h => lt_irrefl r (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hB).1 h))
            have h1 := congrArg (fun S => S.erase r) heq
            simpa [Finset.erase_insert hnrA, Finset.erase_insert hnrB] using h1
        have hsum_card_succ : ∀ k : ℕ,
            ∑ S ∈ (Finset.range (r + 1)).powersetCard (k + 1), ∏ j ∈ S, ‖z j‖ =
              (∑ S ∈ (Finset.range r).powersetCard (k + 1), ∏ j ∈ S, ‖z j‖) +
                ‖z r‖ * ∑ S ∈ (Finset.range r).powersetCard k, ∏ j ∈ S, ‖z j‖ := fun k => by
          rw [hps_card k, Finset.sum_union (hdisj_card k), Finset.sum_image (hinj_ins k), Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun A hA => ?_
          have hnr : r ∉ A := fun h => lt_irrefl r (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hA).1 h))
          rw [Finset.prod_insert hnr]
        cases T with
        | zero =>
            have h0 : ∀ m : ℕ, (Finset.range m).powerset.filter (fun S => S.card ≤ 0) = {∅} := fun m => by
              ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Nat.le_zero, Finset.card_eq_zero, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨by subst h; exact Finset.empty_subset _, h⟩⟩
            rw [h0 (r + 1), Finset.sum_singleton, Finset.prod_empty, Finset.prod_range_succ]
            have hid : (∏ j ∈ Finset.range r, (1 + z j)) * (1 + z r) - 1 =
                ((∏ j ∈ Finset.range r, (1 + z j)) - 1) * (1 + z r) + z r := by ring
            rw [hid]
            have hih := ih 0
            rw [h0 r, Finset.sum_singleton, Finset.prod_empty] at hih
            have hsc := hsum_card_succ 0
            rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, mul_one] at hsc
            rw [hsc]
            calc ‖((∏ j ∈ Finset.range r, (1 + z j)) - 1) * (1 + z r) + z r‖
                ≤ ‖(∏ j ∈ Finset.range r, (1 + z j)) - 1‖ * ‖1 + z r‖ + ‖z r‖ :=
                  (norm_add_le _ _).trans (by rw [norm_mul])
              _ ≤ ‖(∏ j ∈ Finset.range r, (1 + z j)) - 1‖ * 1 + ‖z r‖ :=
                  add_le_add (mul_le_mul_of_nonneg_left (hz r) (norm_nonneg _)) le_rfl
              _ ≤ (∑ S ∈ (Finset.range r).powersetCard 1, ∏ j ∈ S, ‖z j‖) + ‖z r‖ := by linarith
        | succ T =>
            have hsplit : (Finset.range (r + 1)).powerset.filter (fun S => S.card ≤ T + 1) =
                (Finset.range r).powerset.filter (fun S => S.card ≤ T + 1) ∪
                  ((Finset.range r).powerset.filter (fun S => S.card ≤ T)).image (insert r) := by
              ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
              constructor
              · rintro ⟨hsub, hcard⟩
                by_cases hr : r ∈ S
                · right
                  refine ⟨S.erase r, ⟨fun x hx => ?_, ?_⟩, Finset.insert_erase hr⟩
                  · have h1 := Finset.mem_range.mp (hsub (Finset.mem_of_mem_erase hx))
                    have h2 := Finset.ne_of_mem_erase hx
                    exact Finset.mem_range.mpr (by omega)
                  · rw [Finset.card_erase_of_mem hr]; omega
                · left
                  refine ⟨fun x hx => ?_, hcard⟩
                  have h1 := Finset.mem_range.mp (hsub hx)
                  exact Finset.mem_range.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) (fun he => hr (he ▸ hx)))
              · rintro (⟨hsub, hcard⟩ | ⟨A, ⟨hsub, hcard⟩, rfl⟩)
                · exact ⟨fun x hx => Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hsub hx)) (Nat.lt_succ_self r)), hcard⟩
                · have hnr : r ∉ A := fun h => lt_irrefl r (Finset.mem_range.mp (hsub h))
                  exact ⟨fun x hx => by
                    rcases Finset.mem_insert.mp hx with hx_eq | hxA
                    · rw [hx_eq]; exact Finset.mem_range.mpr (Nat.lt_succ_self r)
                    · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp (hsub hxA)) (Nat.lt_succ_self r)),
                    by rw [Finset.card_insert_of_notMem hnr]; omega⟩
            have hdisj : Disjoint ((Finset.range r).powerset.filter (fun S => S.card ≤ T + 1))
                (((Finset.range r).powerset.filter (fun S => S.card ≤ T)).image (insert r)) :=
              Finset.disjoint_left.mpr fun S h1 h2 => by
                obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp h2
                exact lt_irrefl r (Finset.mem_range.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1 (Finset.mem_insert_self r A)))
            have hinj : Set.InjOn (insert r)
                (((Finset.range r).powerset.filter (fun S => S.card ≤ T) : Finset (Finset ℕ)) : Set (Finset ℕ)) :=
              fun A hA B hB heq => by
                have hnrA : r ∉ A := fun h => lt_irrefl r (Finset.mem_range.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 h))
                have hnrB : r ∉ B := fun h => lt_irrefl r (Finset.mem_range.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 h))
                have h1 := congrArg (fun S => S.erase r) heq
                simpa [Finset.erase_insert hnrA, Finset.erase_insert hnrB] using h1
            have hE_succ : ∑ S ∈ (Finset.range (r + 1)).powerset.filter (fun S => S.card ≤ T + 1), ∏ j ∈ S, z j =
                (∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ T + 1), ∏ j ∈ S, z j) +
                  z r * ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ T), ∏ j ∈ S, z j := by
              rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun A hA => ?_
              have hnr : r ∉ A := fun h => lt_irrefl r (Finset.mem_range.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 h))
              rw [Finset.prod_insert hnr]
            have hE_diff : (∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ T + 1), ∏ j ∈ S, z j) -
                (∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ T), ∏ j ∈ S, z j) =
                ∑ S ∈ (Finset.range r).powersetCard (T + 1), ∏ j ∈ S, z j := by
              have hu : (Finset.range r).powerset.filter (fun S => S.card ≤ T + 1) =
                  (Finset.range r).powerset.filter (fun S => S.card ≤ T) ∪
                    (Finset.range r).powersetCard (T + 1) := by
                ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, Finset.mem_powersetCard]
                constructor
                · rintro ⟨hsub, hcard⟩
                  rcases Nat.eq_or_lt_of_le hcard with he | hlt
                  · exact Or.inr ⟨hsub, he⟩
                  · exact Or.inl ⟨hsub, Nat.lt_succ_iff.mp hlt⟩
                · rintro (⟨hsub, hcard⟩ | ⟨hsub, hcard⟩)
                  · exact ⟨hsub, by omega⟩
                  · exact ⟨hsub, by omega⟩
              have hd : Disjoint ((Finset.range r).powerset.filter (fun S => S.card ≤ T))
                  ((Finset.range r).powersetCard (T + 1)) :=
                Finset.disjoint_left.mpr fun S h1 h2 => by
                  have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_powersetCard.mp h2).2; omega
              rw [hu, Finset.sum_union hd]; ring
            set Pr := ∏ j ∈ Finset.range r, (1 + z j)
            set E1 := ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ T + 1), ∏ j ∈ S, z j
            set E0 := ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ T), ∏ j ∈ S, z j
            have hid : Pr * (1 + z r) - (E1 + z r * E0) = (Pr - E1) * (1 + z r) + z r * (E1 - E0) := by ring
            rw [Finset.prod_range_succ, hE_succ, hid, hE_diff, hsum_card_succ (T + 1)]
            have hih := ih (T + 1)
            have hbd1 : ‖∑ S ∈ (Finset.range r).powersetCard (T + 1), ∏ j ∈ S, z j‖ ≤
                ∑ S ∈ (Finset.range r).powersetCard (T + 1), ∏ j ∈ S, ‖z j‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => by rw [norm_prod])
            calc ‖(Pr - E1) * (1 + z r) + z r * ∑ S ∈ (Finset.range r).powersetCard (T + 1), ∏ j ∈ S, z j‖
                ≤ ‖Pr - E1‖ * ‖1 + z r‖ + ‖z r‖ * ‖∑ S ∈ (Finset.range r).powersetCard (T + 1), ∏ j ∈ S, z j‖ :=
                  (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
              _ ≤ ‖Pr - E1‖ * 1 + ‖z r‖ * ∑ S ∈ (Finset.range r).powersetCard (T + 1), ∏ j ∈ S, ‖z j‖ :=
                  add_le_add (mul_le_mul_of_nonneg_left (hz r) (norm_nonneg _))
                    (mul_le_mul_of_nonneg_left hbd1 (norm_nonneg _))
              _ ≤ (∑ S ∈ (Finset.range r).powersetCard (T + 2), ∏ j ∈ S, ‖z j‖) +
                    ‖z r‖ * ∑ S ∈ (Finset.range r).powersetCard (T + 1), ∏ j ∈ S, ‖z j‖ := by
                  linarith
  have peel_osc_factor_supp {m i_max G₁ B_v n K_bd : ℕ}
      (him : i_max < m) (hG₁_pos : 1 ≤ G₁) (hBv : 1 ≤ B_v) (hn : 1 ≤ n) (hKbd : 1 ≤ K_bd)
      (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < m)
      {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
      {η A_scale : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 < A_scale)
      (hG₁ : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
      (E : Set ℝ) (hE_m : MeasurableSet E) (hE_sub : E ⊆ Ioo (0 : ℝ) 1)
      (weight_fn : ℝ → ℂ) (hw_meas : Measurable weight_fn)
      (hw_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖weight_fn α‖ ≤ 1)
      (hw_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
        ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (∀ α ∈ cylSet w, weight_fn α = c) ∧
          (c ≠ 0 → ∀ α ∈ cylSet w, Irrational α → α ∈ E))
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
            (E ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
              A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧
              (convQ α m : ℝ) ^ 2 < 2 * (K_bd : ℝ) * (n : ℝ) * (convQ α i_max : ℝ) / η}) +
          (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real E := by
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
    have hAB_case : A_scale < B_scale →
        ‖∫ α in Ioo (0 : ℝ) 1, G α‖ ≤
          16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
            (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
            (1 + Real.exp 2) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real
              (E ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧
                (convQ α m : ℝ) ^ 2 < 2 * (K_bd : ℝ) * (n : ℝ) * (convQ α i_max : ℝ) / η}) +
            (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real E := fun hAB => by
      have hd1 : Disjoint Mlow Mmid := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2.2 h2.2.2.1
      have hd2 : Disjoint (Mlow ∪ Mmid) Mhigh := Set.disjoint_left.mpr fun x h1 h2 => by
        rcases h1 with h | h
        · have hqp : (0 : ℝ) < (convQ x i_max : ℝ) := by exact_mod_cast convQ_pos h.1.1 h.1.2 h.2.1 i_max
          linarith [mul_lt_mul_of_pos_right hAB hqp, h.2.2, h2.2.2]
        · exact not_le_of_gt h.2.2.2 h2.2.2
      have hsplit : ∫ α in Ioo (0 : ℝ) 1, G α =
          (∫ α in Mlow, G α) + (∫ α in Mmid, G α) + (∫ α in Mhigh, G α) := by
        have hae_u : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] ((Mlow ∪ Mmid) ∪ Mhigh : Set ℝ) := by
          filter_upwards [ae_irrational_volume] with α hαi
          refine propext ⟨fun hα => ?_, fun h => by rcases h with (h | h) | h <;> exact h.1⟩
          by_cases h1 : (convQ α m : ℝ) ^ 2 ≤ A_scale * (convQ α i_max : ℝ)
          · exact Or.inl (Or.inl ⟨hα, hαi, h1⟩)
          · by_cases h2 : (convQ α m : ℝ) ^ 2 < B_scale * (convQ α i_max : ℝ)
            · exact Or.inl (Or.inr ⟨hα, hαi, lt_of_not_ge h1, h2⟩)
            · exact Or.inr ⟨hα, hαi, le_of_not_gt h2⟩
        rw [setIntegral_congr_set hae_u,
          setIntegral_union hd2 hm_Mhigh (hG_int.mono_set (by rintro _ (h | h) <;> exact h.1))
            (hG_int.mono_set fun _ h => h.1),
          setIntegral_union hd1 hm_Mmid (hG_int.mono_set fun _ h => h.1) (hG_int.mono_set fun _ h => h.1)]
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
          have hae_W : (⋃ w : W, cylSet w.1) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
            have hsub : (⋃ w : W, cylSet w.1) ⊆ Ioo (0 : ℝ) 1 := Set.iUnion_subset fun w => cylSet_subset_Ioo w.2.2
            refine ae_eq_of_subset_of_measure_ge hsub ?_
              (MeasurableSet.iUnion fun w => measurableSet_cylSet w.2.2).nullMeasurableSet (by simp [Real.volume_Ioo])
            have hq0 : volume {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} = 0 :=
              nonpos_iff_eq_zero.mp ((measure_mono fun α h => by simpa [Irrational] using h.2).trans_eq
                ((Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume))
            calc volume (Ioo (0 : ℝ) 1)
                ≤ volume ((⋃ w : W, cylSet w.1) ∪ {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α}) :=
                  measure_mono fun α hα => by
                    by_cases hi : Irrational α
                    · left; exact Set.mem_iUnion.mpr
                        ⟨⟨List.ofFn fun i : Fin m => cfDigit α i.1, by simp,
                          fun d hd => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd; exact cfDigit_pos hα.1 hα.2 hi i.1⟩,
                          cyl_mem_of_digits hα.1 hα.2 hi m⟩
                    · right; exact ⟨hα, hi⟩
              _ ≤ volume (⋃ w : W, cylSet w.1) + volume {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} := measure_union_le _ _
              _ = volume (⋃ w : W, cylSet w.1) := by rw [hq0, add_zero]
          rw [← measure_iUnion hdisjW (fun w => measurableSet_cylSet w.2.2), measure_congr hae_W, Real.volume_Ioo]; simp
        rw [hts]; exact ENNReal.one_ne_top
      have hsub_ae : ∀ (P : W → Prop) (M : Set ℝ),
          (∀ w : W, ∀ α ∈ cylSet w.1, Irrational α → (α ∈ M ↔ P w)) →
          (∀ α ∈ M, α ∈ Ioo (0 : ℝ) 1 ∧ Irrational α) →
          M =ᵐ[volume] ⋃ w : {w : W // P w}, cylSet w.1.1 := fun P M hMP hM0 => by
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
          ‖∫ α in M, G α‖ ≤ ∑' w : {w : W // P w}, ‖∫ α in cylSet w.1.1, G α‖ := fun P M hae hsumm => by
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
                dsimp [G]; rw [norm_mul, norm_mul, eChar_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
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
          hsub_ae Plow Mlow (fun w α hα hαi => by
            have ⟨hq1, hq2⟩ := hq_cyl w hα hαi
            have h01 := cylSet_subset_Ioo w.2.2 hα
            simp [Mlow, Plow, h01.1, h01.2, hαi, hq1, hq2]) (fun _ h => ⟨h.1, h.2.1⟩)
        have hsumm_low : Summable (fun w : Wlow => ‖∫ α in cylSet w.1.1, G α‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hbd_G_cyl w.1)
            ((hsumm_vol_W.comp_injective Subtype.val_injective).mul_left ((1 + Real.exp 2) * μh))
        have hper_w : ∀ w : Wlow, ‖∫ α in cylSet w.1.1, G α‖ ≤
            8 * ((B_v : ℝ) ^ G₁ + 1) / ((n : ℝ) * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)) +
              ∑ t ∈ Finset.range G₁, (volume.restrict (cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} := fun w => by
          obtain ⟨c_w, hcw_bd, hcw_eq, _⟩ := hw_const w.1.1 w.1.2.1 w.1.2.2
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
                (by filter_upwards [ae_restrict_mem (measurableSet_cylSet w.1.2.2)] with α _
                    rw [norm_mul, eChar_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
                    dsimp [h]; by_cases hx : gaussMap^[w.1.1.length + G₁] α ∈ Ioo a b <;> simp [Set.indicator, hx])
            have hi2 : Integrable (fun α => (μh : ℂ) *
                eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)) (volume.restrict (cylSet w.1.1)) :=
              Integrable.of_bound (measurable_const.mul hm_e).aestronglyMeasurable 1
                (Eventually.of_forall fun _ => by
                  rw [norm_mul, eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμh_nn]; exact hμh_le)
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
            have hce : (fun α : ℝ => eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1)) =
                fun α => Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((n : ℂ) * ((∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1 : ℝ) : ℂ))) :=
              funext fun _ => by simp [eChar]
            rw [hce]
            exact cf_gold_osc_bound_sub w.1.2.2 (by intro he; have := w.1.2.1; rw [he] at this; simp at this; omega)
              le_rfl zero_le_one le_rfl n S (fun s hs => by rw [w.1.2.1]; exact hS s hs) Λ (by rw [w.1.2.1]) hn hΛ_ne
          have hinv_le : 4 / ((n : ℝ) * |(Λ : ℝ)|) ≤ 8 / ((n : ℝ) * q_max) := by
            rw [show (8 : ℝ) / ((n : ℝ) * q_max) = 4 / ((n : ℝ) * (q_max / 2)) by
              field_simp [(by positivity : (n : ℝ) ≠ 0), hqm_pos.ne']; ring]
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hΛ_ge (Nat.cast_nonneg n))
          have h1_le : 4 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * |(Λ : ℝ)|) ≤ 8 * (B_v : ℝ) ^ G₁ / ((n : ℝ) * q_max) := by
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
          rw [w.1.2.1]; exact (mul_le_mul hcw_bd htot (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hfin_bd : ∀ F : Finset Wlow,
            ∑ w ∈ F, ‖∫ α in cylSet w.1.1, G α‖ ≤
              16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
                (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) := fun F => by
          have h1 := Finset.sum_le_sum fun w (_ : w ∈ F) => hper_w w
          rw [Finset.sum_add_distrib] at h1
          have hsum1 : ∑ w ∈ F, 8 * ((B_v : ℝ) ^ G₁ + 1) / ((n : ℝ) * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)) ≤
              16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) := by
            set C0 : ℝ := 8 * ((B_v : ℝ) ^ G₁ + 1) / (n : ℝ)
            have hrw : ∑ w ∈ F, 8 * ((B_v : ℝ) ^ G₁ + 1) / ((n : ℝ) * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)) =
                C0 * ∑ w ∈ F, 1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by dsimp [C0]; ring
            rw [hrw]
            let U_F : Finset (List ℕ) := F.image (fun w => w.1.1.take i_max)
            have hfib : ∑ w ∈ F, 1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) =
                ∑ u ∈ U_F, ∑ w ∈ F.filter (fun w => w.1.1.take i_max = u),
                  1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) := by
              symm; exact Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem _ hw) _
            have hper_u : ∀ u ∈ U_F, ∑ w ∈ F.filter (fun w => w.1.1.take i_max = u),
                  1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) ≤ 2 * A_scale * (volume (cylSet u)).toReal := fun u hu => by
              obtain ⟨w0, _, rfl⟩ := Finset.mem_image.mp hu
              set u0 := w0.1.1.take i_max
              have hu0_pos : ∀ d ∈ u0, 1 ≤ d := fun d hd => w0.1.2.2 d (List.mem_of_mem_take hd)
              have hq0_pos : (0 : ℝ) < ((cylTuple u0).2.1 : ℝ) := by exact_mod_cast (cylTuple_bounds u0 hu0_pos).1
              let Vu : Finset (List ℕ) := (F.filter (fun w => w.1.1.take i_max = u0)).image (fun w => w.1.1.drop i_max)
              have hcard_eq : (F.filter (fun w => w.1.1.take i_max = u0)).card = Vu.card := by
                symm; refine Finset.card_image_of_injOn fun w1 hw1 w2 hw2 heq => by
                  apply Subtype.ext; apply Subtype.ext
                  rw [← List.take_append_drop i_max w1.1.1, ← List.take_append_drop i_max w2.1.1,
                    (Finset.mem_filter.mp hw1).2, (Finset.mem_filter.mp hw2).2, heq]
              have hVu_bd := cyl_card_q_le_sub hu0_pos (Real.sqrt_nonneg (A_scale * ((cylTuple u0).2.1 : ℝ)))
                Vu (k := m - i_max)
                (fun v hv => by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv; simp [w.1.2.1])
                (fun v hv d hd => by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv; exact w.1.2.2 d (List.mem_of_mem_drop hd))
                (fun v hv => by
                  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
                  have ht : w.1.1.take i_max = u0 := (Finset.mem_filter.mp hw).2
                  rw [show u0 ++ w.1.1.drop i_max = w.1.1 by rw [← ht]; exact List.take_append_drop i_max w.1.1]
                  exact (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr (by have := w.2; dsimp [Plow] at this; rwa [ht] at this))
              rw [Real.sq_sqrt (by positivity)] at hVu_bd
              calc ∑ w ∈ F.filter (fun w => w.1.1.take i_max = u0), 1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)
                  = ∑ _ ∈ F.filter (fun w => w.1.1.take i_max = u0), 1 / ((cylTuple u0).2.1 : ℝ) :=
                    Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
                _ = (Vu.card : ℝ) / ((cylTuple u0).2.1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]; ring
                _ ≤ (2 * (A_scale * ((cylTuple u0).2.1 : ℝ)) * (volume (cylSet u0)).toReal) / ((cylTuple u0).2.1 : ℝ) :=
                    div_le_div_of_nonneg_right hVu_bd hq0_pos.le
                _ = 2 * A_scale * (volume (cylSet u0)).toReal := by field_simp [hq0_pos.ne']
            have hdisjU : Set.PairwiseDisjoint (U_F : Set (List ℕ)) cylSet := fun u1 hu1 u2 hu2 hne => by
              obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp hu1
              obtain ⟨w2, _, rfl⟩ := Finset.mem_image.mp hu2
              exact cylSet_disjoint_of_ne (fun d hd => w1.1.2.2 d (List.mem_of_mem_take hd))
                (fun d hd => w2.1.2.2 d (List.mem_of_mem_take hd))
                (by simp [w1.1.2.1, w2.1.2.1, him.le]) hne
            have hsumU : ∑ u ∈ U_F, (volume (cylSet u)).toReal ≤ 1 := by
              have hle : volume (⋃ u ∈ U_F, cylSet u) ≤ volume (Ioo (0 : ℝ) 1) :=
                measure_mono (Set.iUnion₂_subset fun u hu => by
                  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
                  exact cylSet_subset_Ioo fun d hd => w.1.2.2 d (List.mem_of_mem_take hd))
              rw [measure_biUnion_finset hdisjU (fun u hu => by
                obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
                exact measurableSet_cylSet fun d hd => w.1.2.2 d (List.mem_of_mem_take hd)), Real.volume_Ioo] at hle
              have hr := ENNReal.toReal_mono (by simp) hle
              rw [ENNReal.toReal_sum fun u hu => by
                obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
                exact volume_cylSet_ne_top fun d hd => w.1.2.2 d (List.mem_of_mem_take hd)] at hr
              simpa using hr
            have htot : ∑ u ∈ U_F, ∑ w ∈ F.filter (fun w => w.1.1.take i_max = u),
                1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ) ≤ 2 * A_scale :=
              (Finset.sum_le_sum hper_u).trans (by
                rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hsumU (by positivity)).trans_eq (mul_one _))
            calc C0 * ∑ w ∈ F, 1 / ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)
                ≤ C0 * (2 * A_scale) := by rw [hfib]; exact mul_le_mul_of_nonneg_left htot (by positivity)
              _ = 16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) := by dsimp [C0]; ring
          have hsum2 : ∑ w ∈ F, ∑ t ∈ Finset.range G₁,
                (volume.restrict (cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} ≤
              (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) := by
            rw [Finset.sum_comm]
            calc ∑ t ∈ Finset.range G₁, ∑ w ∈ F,
                    (volume.restrict (cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)}
                ≤ ∑ _ ∈ Finset.range G₁, Real.exp 2 / (Real.log 2 * (B_v : ℝ)) := Finset.sum_le_sum fun t _ => by
                  have hm_t : MeasurableSet {α : ℝ | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} :=
                    measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit (m + t)))
                  have hvol_eq : ∑ w ∈ F, (volume.restrict (cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} =
                      (volume.restrict (⋃ w ∈ F, cylSet w.1.1)).real {α | (B_v : ℝ) < (cfDigit α (m + t) : ℝ)} := by
                    simp only [Measure.real, Measure.restrict_apply hm_t, Set.inter_iUnion]
                    rw [measure_biUnion_finset (fun u _ v _ hne => (hdisjW (fun h => hne (Subtype.ext h))).mono
                        Set.inter_subset_right Set.inter_subset_right)
                      (fun w _ => hm_t.inter (measurableSet_cylSet w.1.2.2)),
                      ENNReal.toReal_sum fun w _ => ne_top_of_le_ne_top (volume_cylSet_ne_top w.1.2.2) (measure_mono Set.inter_subset_right)]
                  rw [hvol_eq]
                  refine (ENNReal.toReal_mono (by
                    rw [Measure.restrict_apply hm_t]; exact ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono Set.inter_subset_right)) ?_).trans
                    (volume_digit_gt (m + t) (by exact_mod_cast hBv))
                  rw [Measure.restrict_apply hm_t, Measure.restrict_apply hm_t]
                  exact measure_mono (Set.inter_subset_inter_right _ (Set.iUnion₂_subset fun w _ => cylSet_subset_Ioo w.1.2.2))
              _ = (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          linarith
        exact (hnorm_iUnion Plow Mlow hae_low hsumm_low).trans (hsumm_low.tsum_le_of_sum_le hfin_bd)
      have hbd_mid : ‖∫ α in Mmid, G α‖ ≤
          (1 + Real.exp 2) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real (E ∩ Mmid) := by
        let Pmid : W → Prop := fun w =>
          A_scale * ((cylTuple (w.1.take i_max)).2.1 : ℝ) < ((cylTuple w.1).2.1 : ℝ) ^ 2 ∧
          ((cylTuple w.1).2.1 : ℝ) ^ 2 < B_scale * ((cylTuple (w.1.take i_max)).2.1 : ℝ)
        let Wmid := {w : W // Pmid w}
        have hae_mid : Mmid =ᵐ[volume] ⋃ w : Wmid, cylSet w.1.1 :=
          hsub_ae Pmid Mmid (fun w α hα hαi => by
            have ⟨hq1, hq2⟩ := hq_cyl w hα hαi
            have h01 := cylSet_subset_Ioo w.2.2 hα
            simp [Mmid, Pmid, h01.1, h01.2, hαi, hq1, hq2]) (fun _ h => ⟨h.1, h.2.1⟩)
        have hsumm_mid : Summable (fun w : Wmid => ‖∫ α in cylSet w.1.1, G α‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hbd_G_cyl w.1)
            ((hsumm_vol_W.comp_injective Subtype.val_injective).mul_left ((1 + Real.exp 2) * μh))
        have hper_m : ∀ w : Wmid, ‖∫ α in cylSet w.1.1, G α‖ ≤
            (1 + Real.exp 2) * μh * (volume (cylSet w.1.1 ∩ E)).toReal := fun w => by
          obtain ⟨cw, _, hcw_eq, hcw_supp⟩ := hw_const w.1.1 w.1.2.1 w.1.2.2
          by_cases h0 : cw = 0
          · have hz : ∫ α in cylSet w.1.1, G α = 0 := by
              refine setIntegral_eq_zero_of_forall_eq_zero fun α hα => ?_
              dsimp [G]; rw [hcw_eq α hα, h0, zero_mul, zero_mul]
            rw [hz, norm_zero]; positivity
          · have hae_sub : (cylSet w.1.1 : Set ℝ) =ᵐ[volume] (cylSet w.1.1 ∩ E : Set ℝ) := by
              filter_upwards [ae_irrational_volume] with α hαi
              exact propext ⟨fun h => ⟨h, hcw_supp h0 α h hαi⟩, fun h => h.1⟩
            have hb := hbd_G_cyl w.1
            rwa [measure_congr hae_sub] at hb
        have hvol_le : ∑' w : Wmid, (volume (cylSet w.1.1 ∩ E)).toReal ≤ (volume.restrict (Ioo (0 : ℝ) 1)).real (E ∩ Mmid) := by
          have hsumm_e : Summable (fun w : Wmid => (volume (cylSet w.1.1 ∩ E)).toReal) :=
            Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
              (fun w => ENNReal.toReal_mono (volume_cylSet_ne_top w.1.2.2) (measure_mono Set.inter_subset_left))
              (hsumm_vol_W.comp_injective Subtype.val_injective)
          have hts : ∑' w : Wmid, volume (cylSet w.1.1 ∩ E) = volume (E ∩ Mmid) := by
            have hae_e : ((⋃ w : Wmid, cylSet w.1.1 ∩ E) : Set ℝ) =ᵐ[volume] ((E ∩ Mmid) : Set ℝ) := by
              filter_upwards [hae_mid.symm] with α hα
              change (α ∈ ⋃ w : Wmid, cylSet w.1.1 ∩ E) = (α ∈ E ∩ Mmid)
              have hu : (α ∈ ⋃ w : Wmid, cylSet w.1.1 ∩ E) ↔ (α ∈ ⋃ w : Wmid, cylSet w.1.1) ∧ α ∈ E := by
                simp [Set.mem_iUnion]
              exact propext (hu.trans (by rw [show (α ∈ ⋃ w : Wmid, cylSet w.1.1) ↔ α ∈ Mmid from iff_of_eq hα]; exact and_comm))
            rw [← measure_iUnion (fun u v hne => (hdisjW (fun h => hne (Subtype.ext h))).mono
                Set.inter_subset_left Set.inter_subset_left)
              (fun w => (measurableSet_cylSet w.1.2.2).inter hE_m), measure_congr hae_e]
          rw [← ENNReal.tsum_toReal_eq (fun w => ne_top_of_le_ne_top (volume_cylSet_ne_top w.1.2.2) (measure_mono Set.inter_subset_left)), hts]
          simp only [Measure.real, Measure.restrict_apply (hE_m.inter hm_Mmid)]
          rw [Set.inter_eq_left.mpr (Set.inter_subset_left.trans hE_sub)]
        have hsumm_e : Summable (fun w : Wmid => (volume (cylSet w.1.1 ∩ E)).toReal) :=
          Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
            (fun w => ENNReal.toReal_mono (volume_cylSet_ne_top w.1.2.2) (measure_mono Set.inter_subset_left))
            (hsumm_vol_W.comp_injective Subtype.val_injective)
        calc ‖∫ α in Mmid, G α‖
            ≤ ∑' w : Wmid, ‖∫ α in cylSet w.1.1, G α‖ := hnorm_iUnion Pmid Mmid hae_mid hsumm_mid
          _ ≤ ∑' w : Wmid, (1 + Real.exp 2) * μh * (volume (cylSet w.1.1 ∩ E)).toReal :=
              hsumm_mid.tsum_le_tsum hper_m (hsumm_e.mul_left _)
          _ = (1 + Real.exp 2) * μh * ∑' w : Wmid, (volume (cylSet w.1.1 ∩ E)).toReal := tsum_mul_left
          _ ≤ (1 + Real.exp 2) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real (E ∩ Mmid) :=
              mul_le_mul_of_nonneg_left hvol_le (by positivity)
      have hbd_high : ‖∫ α in Mhigh, G α‖ ≤
          (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real E := by
        let Phigh : W → Prop := fun w => B_scale * ((cylTuple (w.1.take i_max)).2.1 : ℝ) ≤ ((cylTuple w.1).2.1 : ℝ) ^ 2
        let Whigh := {w : W // Phigh w}
        have hae_high : Mhigh =ᵐ[volume] ⋃ w : Whigh, cylSet w.1.1 :=
          hsub_ae Phigh Mhigh (fun w α hα hαi => by
            have ⟨hq1, hq2⟩ := hq_cyl w hα hαi
            have h01 := cylSet_subset_Ioo w.2.2 hα
            simp [Mhigh, Phigh, h01.1, h01.2, hαi, hq1, hq2]) (fun _ h => ⟨h.1, h.2.1⟩)
        have hsumm_high : Summable (fun w : Whigh => ‖∫ α in cylSet w.1.1, G α‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hbd_G_cyl w.1)
            ((hsumm_vol_W.comp_injective Subtype.val_injective).mul_left ((1 + Real.exp 2) * μh))
        have hper_h : ∀ w : Whigh, ‖∫ α in cylSet w.1.1, G α‖ ≤
            (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * (volume (cylSet w.1.1 ∩ E)).toReal := fun w => by
          obtain ⟨c_w, hcw_bd, hcw_eq, hcw_supp⟩ := hw_const w.1.1 w.1.2.1 w.1.2.2
          by_cases h0 : c_w = 0
          · have hz : ∫ α in cylSet w.1.1, G α = 0 := by
              refine setIntegral_eq_zero_of_forall_eq_zero fun α hα => ?_
              dsimp [G]; rw [hcw_eq α hα, h0, zero_mul, zero_mul]
            rw [hz, norm_zero]; have := gaussMixC_pos; have := gaussMixRho_pos; positivity
          · have hae_sub : (cylSet w.1.1 : Set ℝ) =ᵐ[volume] (cylSet w.1.1 ∩ E : Set ℝ) := by
              filter_upwards [ae_irrational_volume] with α hαi
              exact propext ⟨fun h => ⟨h, hcw_supp h0 α h hαi⟩, fun h => h.1⟩
            have hrew : ∫ α in cylSet w.1.1, G α =
                c_w * ∫ α in cylSet w.1.1, eChar 1 ((n : ℝ) * ∑ s ∈ S, (s.2 : ℝ) * convTheta α s.1) *
                  ((h (gaussMap^[w.1.1.length + G₁] α) : ℂ) - ((∫ x, h x ∂gaussMeasure : ℝ) : ℂ)) := by
              rw [← integral_const_mul]
              refine setIntegral_congr_fun (measurableSet_cylSet w.1.2.2) fun α hα => ?_
              dsimp only [G, μh]; rw [hcw_eq α hα, w.1.2.1]; ring
            have hhigh : (n : ℝ) * (∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.1.1.take s.1)).2.1 : ℝ)) /
                ((cylTuple w.1.1).2.1 : ℝ) ^ 2 ≤ η := by
              have hv := hvar_ub w.1.1 w.1.2.1 w.1.2.2
              have hqw_pos : (0 : ℝ) < ((cylTuple w.1.1).2.1 : ℝ) := by exact_mod_cast (cylTuple_bounds w.1.1 w.1.2.2).1
              rw [div_le_iff₀ (sq_pos_of_pos hqw_pos)]
              calc (n : ℝ) * ∑ s ∈ S, |(s.2 : ℝ)| * ((cylTuple (w.1.1.take s.1)).2.1 : ℝ)
                  ≤ (n : ℝ) * (2 * (K_bd : ℝ) * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)) :=
                    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)
                _ = η * (B_scale * ((cylTuple (w.1.1.take i_max)).2.1 : ℝ)) := by dsimp [B_scale]; field_simp [hη.ne']
                _ ≤ η * ((cylTuple w.1.1).2.1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left w.2 hη.le
            rw [hrew, norm_mul, ← measure_congr hae_sub]
            have hp := peel_osc_cyl_high w.1.2.2 n S (fun s hs => by rw [w.1.2.1]; exact hS s hs)
              h hm_h hh0 hh1 G₁ hη hG₁ hhigh
            exact (mul_le_mul hcw_bd hp (norm_nonneg _) zero_le_one).trans_eq (by ring)
        have hsumm_e : Summable (fun w : Whigh => (volume (cylSet w.1.1 ∩ E)).toReal) :=
          Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
            (fun w => ENNReal.toReal_mono (volume_cylSet_ne_top w.1.2.2) (measure_mono Set.inter_subset_left))
            (hsumm_vol_W.comp_injective Subtype.val_injective)
        have hvol_le : ∑' w : Whigh, (volume (cylSet w.1.1 ∩ E)).toReal ≤ (volume.restrict (Ioo (0 : ℝ) 1)).real E := by
          have hts : ∑' w : Whigh, volume (cylSet w.1.1 ∩ E) ≤ volume E := by
            rw [← measure_iUnion (fun u v hne => (hdisjW (fun h => hne (Subtype.ext h))).mono
                Set.inter_subset_left Set.inter_subset_left)
              (fun w => (measurableSet_cylSet w.1.2.2).inter hE_m)]
            exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)
          rw [← ENNReal.tsum_toReal_eq (fun w => ne_top_of_le_ne_top (volume_cylSet_ne_top w.1.2.2) (measure_mono Set.inter_subset_left))]
          simp only [Measure.real, Measure.restrict_apply hE_m, Set.inter_eq_left.mpr hE_sub]
          exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono hE_sub)) hts
        have hc_nn : 0 ≤ (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh := by
          have := gaussMixC_pos; have := gaussMixRho_pos; positivity
        calc ‖∫ α in Mhigh, G α‖
            ≤ ∑' w : Whigh, ‖∫ α in cylSet w.1.1, G α‖ := hnorm_iUnion Phigh Mhigh hae_high hsumm_high
          _ ≤ ∑' w : Whigh, (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * (volume (cylSet w.1.1 ∩ E)).toReal :=
              hsumm_high.tsum_le_tsum hper_h (hsumm_e.mul_left _)
          _ = (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * ∑' w : Whigh, (volume (cylSet w.1.1 ∩ E)).toReal := tsum_mul_left
          _ ≤ _ := mul_le_mul_of_nonneg_left hvol_le hc_nn
      have hMmid_rw : Mmid = {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧
          (convQ α m : ℝ) ^ 2 < 2 * (K_bd : ℝ) * (n : ℝ) * (convQ α i_max : ℝ) / η} := by
        ext α; simp only [Mmid, B_scale, div_mul_eq_mul_div]
      rw [hsplit]
      have htri := (norm_add_le ((∫ α in Mlow, G α) + ∫ α in Mmid, G α) (∫ α in Mhigh, G α)).trans
        (add_le_add (norm_add_le (∫ α in Mlow, G α) (∫ α in Mmid, G α)) le_rfl)
      rw [hMmid_rw] at htri hbd_mid ⊢
      linarith [hbd_low, hbd_mid, hbd_high]
    by_cases hAB : A_scale < B_scale
    · exact hAB_case hAB
    · push Not at hAB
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
      have h1 : 2 ≤ 16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) := by
        have hK1 : (1 : ℝ) ≤ K_bd := by exact_mod_cast hKbd
        have hB_ge : 2 * (n : ℝ) ≤ B_scale := by
          dsimp [B_scale]; rw [le_div_iff₀ hη]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hA_ge : 2 * (n : ℝ) ≤ A_scale := hB_ge.trans hAB
        have hBv1 : (1 : ℝ) ≤ (B_v : ℝ) ^ G₁ := one_le_pow₀ (by exact_mod_cast hBv)
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
        nlinarith
      have := gaussMixC_pos; have := gaussMixRho_pos
      have hrest : 0 ≤ (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
          (1 + Real.exp 2) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real
            (E ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
              A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧
              (convQ α m : ℝ) ^ 2 < 2 * (K_bd : ℝ) * (n : ℝ) * (convQ α i_max : ℝ) / η}) +
          (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real E := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      linarith
  have gaussMeasure_Ioo_inv_approx {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
      |gaussMeasure.real (Ioo (1 / b) (1 / a)) - (1 / Real.log 2) * (1 / a - 1 / b)| ≤
        (1 / (Real.log 2 * a)) * (1 / a - 1 / b) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hb : 0 < b := by linarith
    have hap : 0 < a := by linarith
    have hinv_le : 1 / b ≤ 1 / a := one_div_le_one_div_of_le hap hab
    have hinv_ge : 0 ≤ 1 / b := by positivity
    have hinv_hi : 1 / a ≤ 1 := (div_le_one hap).mpr ha
    have hm_gd : Measurable (fun x : ℝ => ENNReal.ofReal (gaussDensity x)) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_const.add measurable_id).inv))
    have hval : gaussMeasure.real (Ioo (1 / b) (1 / a)) =
        (1 / Real.log 2) * ∫ x in (1 / b)..(1 / a), 1 / (1 + x) := by
      simp only [Measure.real, gaussMeasure, withDensity_apply _ measurableSet_Ioo]
      have hsub : Ioo (1 / b) (1 / a) ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨lt_of_le_of_lt hinv_ge hx.1, lt_of_lt_of_le hx.2 hinv_hi⟩
      have hrew : ∫⁻ x in Ioo (1 / b) (1 / a), ENNReal.ofReal (gaussDensity x) =
          ENNReal.ofReal (∫ x in Ioo (1 / b) (1 / a), (1 / Real.log 2) * (1 / (1 + x))) := by
        have hi : IntegrableOn (fun x : ℝ => (1 / Real.log 2) * (1 / (1 + x))) (Ioo (1 / b) (1 / a)) volume :=
          Integrable.of_bound (measurable_const.mul (measurable_const.div (measurable_const.add measurable_id))).aestronglyMeasurable
            (1 / Real.log 2) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
              have h1x : 0 < 1 + x := by linarith [hx.1, hinv_ge]
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg zero_le_one h1x.le))]
              exact mul_le_of_le_one_right (by positivity) ((div_le_one h1x).mpr (by linarith [hx.1, hinv_ge])))
        rw [ofReal_integral_eq_lintegral_ofReal hi (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have h1x : 0 < 1 + x := by linarith [hx.1, hinv_ge]
          exact mul_nonneg (by positivity) (div_nonneg zero_le_one h1x.le))]
        refine setLIntegral_congr_fun measurableSet_Ioo fun x _ => by
          dsimp [gaussDensity]; ring_nf
      rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub, hrew,
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x hx => by
          have h1x : 0 < 1 + x := by linarith [hx.1, hinv_ge]
          exact mul_nonneg (by positivity) (div_nonneg zero_le_one h1x.le)),
        integral_const_mul, intervalIntegral.integral_of_le hinv_le,
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    rw [hval, show (1 / Real.log 2) * (1 / a - 1 / b) = (1 / Real.log 2) * ∫ _ in (1 / b)..(1 / a), (1 : ℝ) by simp]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have hi_inv : IntervalIntegrable (fun x : ℝ => 1 / (1 + x)) volume (1 / b) (1 / a) :=
      (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id) fun x hx => by
        rw [Set.uIcc_of_le hinv_le] at hx; dsimp; linarith [hx.1, hinv_ge]).intervalIntegrable
    rw [← intervalIntegral.integral_sub hi_inv intervalIntegrable_const]
    calc (1 / Real.log 2) * |∫ x in (1 / b)..(1 / a), (1 / (1 + x) - 1)|
        ≤ (1 / Real.log 2) * ∫ x in (1 / b)..(1 / a), |1 / (1 + x) - 1| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hinv_le) (by positivity)
      _ ≤ (1 / Real.log 2) * ∫ _ in (1 / b)..(1 / a), (1 / a) :=
          mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hinv_le (hi_inv.sub intervalIntegrable_const).abs
            intervalIntegrable_const fun x hx => by
              have hp : 0 < 1 + x := by linarith [hx.1, hinv_ge]
              rw [show 1 / (1 + x) - 1 = -(x / (1 + x)) by field_simp [hp.ne']; ring, abs_neg,
                abs_of_nonneg (div_nonneg (hinv_ge.trans hx.1) hp.le)]
              exact (div_le_self (hinv_ge.trans hx.1) (by linarith [hx.1, hinv_ge])).trans hx.2) (by positivity)
      _ = (1 / (Real.log 2 * a)) * (1 / a - 1 / b) := by simp; ring
  have norm_exp_sub_exp_le_of_re_nonpos {w₁ w₂ : ℂ} (h1 : w₁.re ≤ 0) (h2 : w₂.re ≤ 0) :
      ‖Complex.exp w₁ - Complex.exp w₂‖ ≤ ‖w₁ - w₂‖ := by
    let g : ℝ → ℂ := fun s => Complex.exp (w₂ + (s : ℂ) * (w₁ - w₂))
    have hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt g ((w₁ - w₂) * Complex.exp (w₂ + (s : ℂ) * (w₁ - w₂))) s := fun s _ => by
      have hlin : HasDerivAt (fun x : ℝ => w₂ + (x : ℂ) * (w₁ - w₂)) (w₁ - w₂) s := by
        have h1' : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
        simpa using (h1'.mul_const (w₁ - w₂)).const_add w₂
      simpa [g, mul_comm] using hlin.cexp
    have hbd : ∀ s ∈ Ico (0 : ℝ) 1, ‖(w₁ - w₂) * Complex.exp (w₂ + (s : ℂ) * (w₁ - w₂))‖ ≤ ‖w₁ - w₂‖ := fun s hs => by
      rw [norm_mul, Complex.norm_exp]
      have hre : (w₂ + (s : ℂ) * (w₁ - w₂)).re ≤ 0 := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
        nlinarith [hs.1, hs.2]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (fun s hs => (hd s hs).hasDerivWithinAt)
      (fun s hs => by
        have : ‖(w₁ - w₂) * Complex.exp (w₂ + (s : ℂ) * (w₁ - w₂))‖ ≤ ‖w₁ - w₂‖ := by
          rw [norm_mul, Complex.norm_exp]
          have hre : (w₂ + (s : ℂ) * (w₁ - w₂)).re ≤ 0 := by
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
            nlinarith [hs.1, hs.2]
          exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
        exact this)
      (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    simpa [g] using hmv
  let rec norm_pow_sub_pow_le {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      ∀ m : ℕ, ‖u ^ m - v ^ m‖ ≤ (m : ℝ) * ‖u - v‖
    | 0 => by simp
    | m + 1 => by
        have ih := norm_pow_sub_pow_le hu hv m
        have hid : u ^ (m + 1) - v ^ (m + 1) = (u ^ m - v ^ m) * u + v ^ m * (u - v) := by ring
        rw [hid, Nat.cast_add, Nat.cast_one]
        calc ‖(u ^ m - v ^ m) * u + v ^ m * (u - v)‖
            ≤ ‖u ^ m - v ^ m‖ * ‖u‖ + ‖v‖ ^ m * ‖u - v‖ :=
              (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_pow])
          _ ≤ ((m : ℝ) * ‖u - v‖) * 1 + 1 * ‖u - v‖ :=
              add_le_add (mul_le_mul ih hu (norm_nonneg _) (by positivity))
                (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hv) (norm_nonneg _))
          _ = ((m : ℝ) + 1) * ‖u - v‖ := by ring
  have cauchy_exponent_eq (t : ℝ) :
      (12 / Real.pi ^ 2) *
        (∫ v in Ioo (0 : ℝ) 1,
          ∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) =
        |t| / (2 * Real.pi) := by
    have hinner : ∀ v ∈ Ioo (0 : ℝ) 1,
        ∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2 =
          (Real.pi / 4) * |t| * (v * (1 - v)) := fun v hv => by
      have heq : (fun y : ℝ => (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) =
          fun y => (1 - Real.cos ((t * v * (1 - v) / 2) * y)) / y ^ 2 := funext fun y => by ring_nf
      rw [heq, integral_one_sub_cos_div_sq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_mul, abs_mul, abs_of_pos hv.1, abs_of_pos (sub_pos.mpr hv.2)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hquad : ∫ v in (0 : ℝ)..1, v * (1 - v) = 1 / 6 := by
      have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 3) (v * (1 - v)) v :=
        fun v _ => (((hasDerivAt_pow 2 v).div_const 2).sub ((hasDerivAt_pow 3 v).div_const 3)).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun v : ℝ => v * (1 - v)).intervalIntegrable _ _)]
      norm_num
    rw [hquad]; field_simp [Real.pi_ne_zero]; ring
  have cauchy_exponent_trunc_err {t ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) (hεM : ε < M) :
      |(12 / Real.pi ^ 2) *
          (∫ v in Ioo (0 : ℝ) 1,
            ∫ y in Ioo ε M, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) -
          |t| / (2 * Real.pi)| ≤
        t ^ 2 * ε + 3 / M := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h1c_nn : ∀ θ : ℝ, 0 ≤ 1 - Real.cos θ := fun θ => by linarith [Real.cos_le_one θ]
    have h1c_sq : ∀ θ : ℝ, 1 - Real.cos θ ≤ θ ^ 2 / 2 := fun θ => by
      have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
      linarith
    have h1c_2 : ∀ θ : ℝ, 1 - Real.cos θ ≤ 2 := fun θ => by linarith [Real.neg_one_le_cos θ]
    have hi_Ioi : ∀ v ∈ Ioo (0 : ℝ) 1,
        IntegrableOn (fun y : ℝ => (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) (Ioi 0) volume := fun v hv => by
      set c := t * v * (1 - v) / 2
      have h1 : IntegrableOn (fun y : ℝ => (1 - Real.cos (c * y)) / y ^ 2) (Ioc 0 1) volume :=
        (integrableOn_const (C := c ^ 2 / 2) (hs := by simp [Real.volume_Ioc])).mono'
          (((continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).measurable).div
            (measurable_id.pow_const 2)).aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h1c_nn _) (sq_nonneg _))]
            calc (1 - Real.cos (c * y)) / y ^ 2 ≤ ((c * y) ^ 2 / 2) / y ^ 2 :=
                  div_le_div_of_nonneg_right (h1c_sq _) (sq_nonneg _)
              _ = c ^ 2 / 2 := by field_simp [hy.1.ne'])
      have h2 : IntegrableOn (fun y : ℝ => (1 - Real.cos (c * y)) / y ^ 2) (Ioi 1) volume :=
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 2).mono'
          (((continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).measurable).div
            (measurable_id.pow_const 2)).aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h1c_nn _) (sq_nonneg _)),
              show y ^ (-2 : ℝ) = (y ^ 2)⁻¹ by rw [Real.rpow_neg (by linarith [hy.out] : 0 ≤ y)]; norm_cast]
            calc (1 - Real.cos (c * y)) / y ^ 2 ≤ 2 / y ^ 2 := div_le_div_of_nonneg_right (h1c_2 _) (sq_nonneg _)
              _ = 2 * (y ^ 2)⁻¹ := by ring)
      have hu : Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      have hfun : (fun y : ℝ => (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) =
          fun y => (1 - Real.cos (c * y)) / y ^ 2 := funext fun y => by dsimp [c]; ring_nf
      rw [hfun, hu]; exact h1.union h2
    have hdiff_v : ∀ v ∈ Ioo (0 : ℝ) 1,
        0 ≤ (∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) -
              (∫ y in Ioo ε M, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) ∧
        (∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) -
              (∫ y in Ioo ε M, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) ≤
          t ^ 2 * ε / 8 + 2 / M := fun v hv => by
      let g : ℝ → ℝ := fun y => (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2
      have hg_nn : ∀ y, 0 ≤ g y := fun y => div_nonneg (h1c_nn _) (sq_nonneg _)
      have hgi := hi_Ioi v hv
      have hu1 : Ioi (0 : ℝ) = (Ioc 0 ε ∪ Ioc ε M) ∪ Ioi M := by
        rw [Ioc_union_Ioc_eq_Ioc hε.le hεM.le, Ioc_union_Ioi_eq_Ioi (by linarith)]
      have hd1 : Disjoint (Ioc 0 ε) (Ioc ε M) := Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h2.1 h1.2
      have hd2 : Disjoint (Ioc 0 ε ∪ Ioc ε M) (Ioi M) := Set.disjoint_left.mpr fun _ h1 h2 => by
        rcases h1 with h | h <;> linarith [h.2, h2.out]
      have hsp : ∫ y in Ioi (0 : ℝ), g y = (∫ y in Ioc 0 ε, g y) + (∫ y in Ioc ε M, g y) + (∫ y in Ioi M, g y) := by
        rw [hu1, setIntegral_union hd2 measurableSet_Ioi
            (hgi.mono_set (by rw [hu1]; exact Set.subset_union_left))
            (hgi.mono_set (by rw [hu1]; exact Set.subset_union_right)),
          setIntegral_union hd1 measurableSet_Ioc
            (hgi.mono_set (by rw [hu1]; exact Set.subset_union_left.trans Set.subset_union_left))
            (hgi.mono_set (by rw [hu1]; exact Set.subset_union_right.trans Set.subset_union_left))]
      have heq_Ioo : ∫ y in Ioo ε M, g y = ∫ y in Ioc ε M, g y := MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc
      rw [heq_Ioo, show (∫ y in Ioi (0 : ℝ), g y) - ∫ y in Ioc ε M, g y = (∫ y in Ioc 0 ε, g y) + ∫ y in Ioi M, g y by linarith]
      have hnn : 0 ≤ (∫ y in Ioc 0 ε, g y) + ∫ y in Ioi M, g y :=
        add_nonneg (setIntegral_nonneg measurableSet_Ioc fun y _ => hg_nn y)
          (setIntegral_nonneg measurableSet_Ioi fun y _ => hg_nn y)
      have hhead : ∫ y in Ioc 0 ε, g y ≤ t ^ 2 * ε / 8 := by
        have hvq : 0 ≤ v * (1 - v) ∧ v * (1 - v) ≤ 1 / 4 :=
          ⟨mul_nonneg hv.1.le (by linarith [hv.2]), by nlinarith [sq_nonneg (v - 1 / 2)]⟩
        calc ∫ y in Ioc 0 ε, g y ≤ ∫ _ in Ioc 0 ε, (t ^ 2 / 8) :=
              setIntegral_mono_on (hgi.mono_set (by rw [hu1]; exact Set.subset_union_left.trans Set.subset_union_left))
                (integrableOn_const (C := t ^ 2 / 8) (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc fun y hy => by
                  dsimp [g]
                  calc (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2
                      ≤ ((t * v * (1 - v) * y / 2) ^ 2 / 2) / y ^ 2 := div_le_div_of_nonneg_right (h1c_sq _) (sq_nonneg _)
                    _ = t ^ 2 * (v * (1 - v)) ^ 2 / 8 := by field_simp [hy.1.ne']; ring
                    _ ≤ t ^ 2 * (1 / 4) ^ 2 / 8 := by
                        have : (v * (1 - v)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hvq.1 hvq.2 2
                        nlinarith [sq_nonneg t]
                    _ ≤ t ^ 2 / 8 := by nlinarith [sq_nonneg t]
          _ = t ^ 2 * ε / 8 := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hε.le]; ring
      have htail : ∫ y in Ioi M, g y ≤ 2 / M := by
        have hi_r : IntegrableOn (fun y : ℝ => 2 * y ^ (-2 : ℝ)) (Ioi M) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith)).const_mul 2
        have hval_r : ∫ y in Ioi M, 2 * y ^ (-2 : ℝ) = 2 / M := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith)]
          norm_num; rw [Real.rpow_neg_one]; ring
        calc ∫ y in Ioi M, g y ≤ ∫ y in Ioi M, 2 * y ^ (-2 : ℝ) :=
              setIntegral_mono_on (hgi.mono_set (by rw [hu1]; exact Set.subset_union_right)) hi_r measurableSet_Ioi fun y hy => by
                dsimp [g]; rw [show y ^ (-2 : ℝ) = (y ^ 2)⁻¹ by rw [Real.rpow_neg (by linarith [hy.out] : 0 ≤ y)]; norm_cast]
                calc (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2 ≤ 2 / y ^ 2 := div_le_div_of_nonneg_right (h1c_2 _) (sq_nonneg _)
                  _ = 2 * (y ^ 2)⁻¹ := by ring
          _ = 2 / M := hval_r
      exact ⟨hnn, add_le_add hhead htail⟩
    rw [← cauchy_exponent_eq t, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have hi_full : IntegrableOn (fun v : ℝ => ∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2)
        (Ioo (0 : ℝ) 1) volume := by
      have heq : EqOn (fun v : ℝ => ∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2)
          (fun v => (Real.pi / 4) * |t| * (v * (1 - v))) (Ioo 0 1) := fun v hv => by
        have harg : (∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) =
            ∫ y in Ioi (0 : ℝ), (1 - Real.cos ((t * v * (1 - v) / 2) * y)) / y ^ 2 := by
          congr 1; ext y; ring_nf
        dsimp only
        rw [harg, integral_one_sub_cos_div_sq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_mul, abs_mul, abs_of_pos hv.1, abs_of_pos (sub_pos.mpr hv.2)]; ring
      exact (((continuous_const.mul (continuous_id.mul (continuous_const.sub continuous_id))).integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
        heq.symm measurableSet_Ioo
    have hi_tr : IntegrableOn (fun v : ℝ => ∫ y in Ioo ε M, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2)
        (Ioo (0 : ℝ) 1) volume := by
      have hprod : Integrable (fun p : ℝ × ℝ => (1 - Real.cos (t * p.1 * (1 - p.1) * p.2 / 2)) / p.2 ^ 2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo ε M))) :=
        Integrable.of_bound
          (((continuous_const.sub (Real.continuous_cos.comp
            ((((continuous_const.mul continuous_fst).mul (continuous_const.sub continuous_fst)).mul continuous_snd).div_const 2))).measurable).div
            (measurable_snd.pow_const 2)).aestronglyMeasurable
          (2 / ε ^ 2) (by
            have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo ε M))),
                p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo ε M := by
              rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
            filter_upwards [hmem] with p hp
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h1c_nn _) (sq_nonneg _))]
            exact div_le_div₀ (by norm_num) (h1c_2 _) (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hp.2.1.le 2))
      exact hprod.integral_prod_left
    rw [abs_sub_comm, show (∫ v in Ioo (0 : ℝ) 1, ∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) -
          (∫ v in Ioo (0 : ℝ) 1, ∫ y in Ioo ε M, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) =
        ∫ v in Ioo (0 : ℝ) 1, ((∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) -
          (∫ y in Ioo ε M, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2)) from (integral_sub hi_full hi_tr).symm]
    have hnn : 0 ≤ ∫ v in Ioo (0 : ℝ) 1, ((∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) -
        (∫ y in Ioo ε M, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2)) :=
      setIntegral_nonneg measurableSet_Ioo fun v hv => (hdiff_v v hv).1
    rw [abs_of_nonneg hnn]
    have hbd : ∫ v in Ioo (0 : ℝ) 1, ((∫ y in Ioi (0 : ℝ), (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) -
        (∫ y in Ioo ε M, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2)) ≤ t ^ 2 * ε / 8 + 2 / M := by
      calc _ ≤ ∫ _ in Ioo (0 : ℝ) 1, (t ^ 2 * ε / 8 + 2 / M) :=
            setIntegral_mono_on (hi_full.sub hi_tr) (integrableOn_const (C := t ^ 2 * ε / 8 + 2 / M) (hs := by simp [Real.volume_Ioo]))
              measurableSet_Ioo fun v hv => (hdiff_v v hv).2
        _ = t ^ 2 * ε / 8 + 2 / M := by rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]; norm_num
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have h12pi : 12 / Real.pi ^ 2 ≤ 4 / 3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc (12 / Real.pi ^ 2) * _ ≤ (4 / 3) * (t ^ 2 * ε / 8 + 2 / M) :=
          mul_le_mul h12pi hbd hnn (by norm_num)
      _ ≤ t ^ 2 * ε + 3 / M := by
          have htε : 0 ≤ t ^ 2 * ε := mul_nonneg (sq_nonneg t) hε.le
          have hM_inv : 0 < 1 / M := div_pos zero_lt_one (by linarith)
          have h2M : (4 / 3 : ℝ) * (2 / M) ≤ 3 / M := by
            rw [show (4 / 3 : ℝ) * (2 / M) = (8 / 3) * (1 / M) by ring, show 3 / M = 3 * (1 / M) by ring]
            linarith
          linarith
  have large_digits_nonsep_prob (r G_sep : ℕ) {L : ℝ} (hL : 1 ≤ L) :
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        (⋃ j₁ ∈ Finset.range r, ⋃ d ∈ Finset.Icc 1 G_sep,
          {α | L < (cfDigit α j₁ : ℝ) ∧ L < (cfDigit α (j₁ + d) : ℝ)}) ≤
        (r : ℝ) * (G_sep : ℝ) * (Real.exp 2 / (Real.log 2 * L)) ^ 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpair : ∀ (j₁ d : ℕ), 1 ≤ d →
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α | L < (cfDigit α j₁ : ℝ) ∧ L < (cfDigit α (j₁ + d) : ℝ)} ≤
          (Real.exp 2 / (Real.log 2 * L)) ^ 2 := fun j₁ d hd => by
      set c_L : ℝ := 1 / ((Nat.floor L : ℝ) + 1)
      have hcL_pos : 0 < c_L := by positivity
      have hcL_le : c_L ≤ 1 / L := one_div_le_one_div_of_le (by linarith) (Nat.lt_floor_add_one L).le
      have hcL_le1 : c_L ≤ 1 := hcL_le.trans ((div_le_one (by linarith)).mpr hL)
      let h : ℝ → ℝ := (Ioo (0 : ℝ) c_L).indicator (fun _ => (1 : ℝ))
      have hm_h : Measurable h := measurable_const.indicator measurableSet_Ioo
      have hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x := fun x _ => by
        dsimp [h]; rw [Set.indicator]; split_ifs <;> norm_num
      have hh1 : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ 1 := fun x _ => by
        dsimp [h]; rw [Set.indicator]; split_ifs <;> norm_num
      have hdig_iff : ∀ k α, α ∈ Ioo (0 : ℝ) 1 → Irrational α →
          (L < (cfDigit α k : ℝ) ↔ gaussMap^[k] α ∈ Ioo (0 : ℝ) c_L) := fun k α hα hαi => by
        have ⟨ha0, _, hai⟩ := cfAlpha_irrational hα.1 hα.2 hαi k
        rw [gaussMap_iter_eq_cfAlpha α k]
        have hfl_le : (cfDigit α k : ℝ) ≤ 1 / cfAlpha α k := Nat.floor_le (by positivity)
        have hfl_lt : 1 / cfAlpha α k < (cfDigit α k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hne_m : 1 / cfAlpha α k ≠ ((Nat.floor L + 1 : ℕ) : ℝ) := fun hm =>
          hai ⟨1 / ((Nat.floor L + 1 : ℕ) : ℚ), by
            have hp : (0 : ℝ) < (Nat.floor L + 1 : ℕ) := by positivity
            push_cast at hm ⊢; field_simp [ha0.ne', hp.ne'] at hm ⊢; linarith⟩
        constructor
        · intro hlt
          have hn1 : Nat.floor L + 1 ≤ cfDigit α k := by
            have : Nat.floor L < cfDigit α k := by
              by_contra hge; push Not at hge
              have h1 : (cfDigit α k : ℝ) ≤ (Nat.floor L : ℝ) := by exact_mod_cast hge
              linarith [Nat.floor_le (by linarith : 0 ≤ L)]
            omega
          have h1 : (Nat.floor L : ℝ) + 1 < 1 / cfAlpha α k :=
            lt_of_le_of_ne ((by exact_mod_cast hn1 : (Nat.floor L : ℝ) + 1 ≤ cfDigit α k).trans hfl_le)
              (by push_cast at hne_m; exact hne_m.symm)
          exact ⟨ha0, (lt_div_iff₀ (by positivity)).mpr (by have := (lt_div_iff₀ ha0).mp h1; linarith)⟩
        · rintro ⟨_, hhi⟩
          have h1 : (Nat.floor L : ℝ) + 1 < 1 / cfAlpha α k :=
            (lt_div_iff₀ ha0).mpr (by have := (lt_div_iff₀ (by positivity)).mp hhi; linarith)
          have hn1 : Nat.floor L + 1 ≤ cfDigit α k := Nat.le_floor (by push_cast; linarith)
          have hnr : (Nat.floor L : ℝ) + 1 ≤ (cfDigit α k : ℝ) := by exact_mod_cast hn1
          linarith [Nat.lt_floor_add_one L]
      let W := {w : List ℕ // w.length = j₁ + 1 ∧ ∀ a ∈ w, 1 ≤ a}
      let Wbig := {w : W // L < (w.1[j₁]'(by omega) : ℝ)}
      have hdisj : Pairwise fun u v : Wbig => Disjoint (cylSet u.1.1) (cylSet v.1.1) :=
        fun u v hne => cylSet_disjoint_of_ne u.1.2.2 v.1.2.2 (u.1.2.1.trans v.1.2.1.symm)
          (fun he => hne (Subtype.ext (Subtype.ext he)))
      have hae_E1 : {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α j₁ : ℝ)} =ᵐ[volume] ⋃ w : Wbig, cylSet w.1.1 := by
        filter_upwards [ae_irrational_volume] with α hαi
        refine propext ⟨fun ⟨hα, hgt⟩ => ?_, fun hu => ?_⟩
        · let w : W := ⟨List.ofFn fun i : Fin (j₁ + 1) => cfDigit α i.1, by simp,
            fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact cfDigit_pos hα.1 hα.2 hαi i.1⟩
          exact Set.mem_iUnion.mpr ⟨⟨w, by dsimp [w]; rw [List.getElem_ofFn]; exact hgt⟩, cyl_mem_of_digits hα.1 hα.2 hαi (j₁ + 1)⟩
        · obtain ⟨w, hmem⟩ := Set.mem_iUnion.mp hu
          have hα01 := cylSet_subset_Ioo w.1.2.2 hmem
          have hd := (mem_cylSet_iff_digits w.1.2.2 hα01.1 hα01.2 hαi).mp hmem ⟨j₁, by rw [w.1.2.1]; omega⟩
          exact ⟨hα01, by rw [hd]; exact w.2⟩
      have hμh : ∫ x, h x ∂gaussMeasure ≤ 1 / (Real.log 2 * L) := by
        have hm_gd : Measurable (fun x : ℝ => ENNReal.ofReal (gaussDensity x)) :=
          ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_const.add measurable_id).inv))
        dsimp only [gaussMeasure]; rw [integral_withDensity_eq_integral_toReal_smul hm_gd (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        calc ∫ x in Ioo (0 : ℝ) 1, (ENNReal.ofReal (gaussDensity x)).toReal • h x
            ≤ ∫ x in Ioo (0 : ℝ) 1, (Real.log 2)⁻¹ * h x :=
              setIntegral_mono_on
                (Integrable.of_bound ((ENNReal.measurable_toReal.comp hm_gd).mul hm_h).aestronglyMeasurable (Real.log 2)⁻¹ (by
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
                  have hg0 := (gaussDensity_pos hx.1.le).le
                  rw [smul_eq_mul, ENNReal.toReal_ofReal hg0, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg0 (hh0 x (Ioo_subset_Icc_self hx)))]
                  exact (mul_le_mul (gaussDensity_le hx.1.le) (hh1 x (Ioo_subset_Icc_self hx)) (hh0 x (Ioo_subset_Icc_self hx)) (by positivity)).trans_eq (mul_one _)))
                (Integrable.of_bound (measurable_const.mul hm_h).aestronglyMeasurable (Real.log 2)⁻¹ (by
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hh0 x (Ioo_subset_Icc_self hx)))]
                  exact mul_le_of_le_one_right (by positivity) (hh1 x (Ioo_subset_Icc_self hx))))
                measurableSet_Ioo fun x hx => by
                  rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussDensity_pos hx.1.le).le]
                  exact mul_le_mul_of_nonneg_right (gaussDensity_le hx.1.le) (hh0 x (Ioo_subset_Icc_self hx))
          _ = (Real.log 2)⁻¹ * ∫ x in Ioo (0 : ℝ) 1, h x := integral_const_mul _ _
          _ = (Real.log 2)⁻¹ * c_L := by
              congr 1; dsimp [h]
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
                Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hcL_le1),
                setIntegral_const, Real.volume_real_Ioo_of_le hcL_pos.le]; simp
          _ ≤ (Real.log 2)⁻¹ * (1 / L) := mul_le_mul_of_nonneg_left hcL_le (by positivity)
          _ = 1 / (Real.log 2 * L) := by ring
      have hrew : (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α | L < (cfDigit α j₁ : ℝ) ∧ L < (cfDigit α (j₁ + d) : ℝ)} =
          ∫ α in {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α j₁ : ℝ)}, h (gaussMap^[j₁ + d] α) := by
        have hm_s : MeasurableSet {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α (j₁ + d) : ℝ) ∧ L < (cfDigit α j₁ : ℝ)} :=
          measurableSet_Ioo.inter ((measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit (j₁ + d)))).inter
            (measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j₁))))
        have hm_e1 : MeasurableSet {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α j₁ : ℝ)} :=
          measurableSet_Ioo.inter (measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j₁)))
        have hm_pair : MeasurableSet {α : ℝ | L < (cfDigit α j₁ : ℝ) ∧ L < (cfDigit α (j₁ + d) : ℝ)} :=
          (measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j₁))).inter
            (measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit (j₁ + d))))
        calc (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j₁ : ℝ) ∧ L < (cfDigit α (j₁ + d) : ℝ)}
            = ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | L < (cfDigit α j₁ : ℝ) ∧ L < (cfDigit α (j₁ + d) : ℝ)}).indicator (fun _ => (1 : ℝ)) α := by
              rw [integral_indicator hm_pair, setIntegral_const, smul_eq_mul, mul_one]
          _ = ∫ α in Ioo (0 : ℝ) 1, ({α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α j₁ : ℝ)}).indicator (fun α => h (gaussMap^[j₁ + d] α)) α := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
              by_cases h1 : L < (cfDigit α j₁ : ℝ)
              · have hm1 : α ∈ {x ∈ Ioo (0 : ℝ) 1 | L < (cfDigit x j₁ : ℝ)} := ⟨hα, h1⟩
                rw [Set.indicator_of_mem hm1]
                by_cases h2 : L < (cfDigit α (j₁ + d) : ℝ)
                · rw [Set.indicator_of_mem (show α ∈ {x : ℝ | L < (cfDigit x j₁ : ℝ) ∧ L < (cfDigit x (j₁ + d) : ℝ)} from ⟨h1, h2⟩)]; dsimp [h]; rw [Set.indicator_of_mem ((hdig_iff (j₁ + d) α hα hαi).mp h2)]
                · rw [Set.indicator_of_notMem (fun hm => h2 hm.2)]; dsimp [h]
                  rw [Set.indicator_of_notMem (fun hm => h2 ((hdig_iff (j₁ + d) α hα hαi).mpr hm))]
              · rw [Set.indicator_of_notMem (fun hm => h1 hm.1), Set.indicator_of_notMem (fun hm => h1 hm.2)]
          _ = ∫ α in {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α j₁ : ℝ)}, h (gaussMap^[j₁ + d] α) := by
              rw [integral_indicator hm_e1, Measure.restrict_restrict hm_e1, Set.inter_eq_left.mpr (fun _ h => h.1)]
      have hi_h : IntegrableOn (fun α => h (gaussMap^[j₁ + d] α)) (Ioo (0 : ℝ) 1) volume :=
        Integrable.of_bound (hm_h.comp (measurable_gaussMap.iterate (j₁ + d))).aestronglyMeasurable 1 (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with α _
          dsimp [h]; rw [Set.indicator]; split_ifs <;> norm_num)
      have hsumm_w : Summable (fun w : Wbig => (volume (cylSet w.1.1)).toReal) :=
        ENNReal.summable_toReal (by
          rw [← measure_iUnion hdisj fun w => measurableSet_cylSet w.1.2.2, ← measure_congr hae_E1]
          exact ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono fun _ h => h.1))
      rw [hrew, setIntegral_congr_set hae_E1,
        integral_iUnion (fun w => measurableSet_cylSet w.1.2.2) hdisj
          (hi_h.mono_set (Set.iUnion_subset fun w => cylSet_subset_Ioo w.1.2.2))]
      calc ∑' w : Wbig, ∫ α in cylSet w.1.1, h (gaussMap^[j₁ + d] α)
          ≤ ∑' w : Wbig, Real.exp 2 * (volume (cylSet w.1.1)).toReal * ∫ x, h x ∂gaussMeasure :=
            (Summable.of_nonneg_of_le
              (fun w => setIntegral_nonneg (measurableSet_cylSet w.1.2.2) fun α _ => hh0 _ (by
                rw [show j₁ + d = (j₁ + d - 1) + 1 by omega, Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩))
              (fun w => by
                have hb := (vol_cyl_nonneg_bounds w.1.2.2 hm_h zero_le_one hh0 hh1 (d - 1)).2
                rwa [show w.1.1.length + (d - 1) = j₁ + d by rw [w.1.2.1]; omega] at hb)
              ((hsumm_w.mul_left (Real.exp 2)).mul_right _)).tsum_le_tsum
              (fun w => by
                have hb := (vol_cyl_nonneg_bounds w.1.2.2 hm_h zero_le_one hh0 hh1 (d - 1)).2
                rwa [show w.1.1.length + (d - 1) = j₁ + d by rw [w.1.2.1]; omega] at hb)
              ((hsumm_w.mul_left (Real.exp 2)).mul_right _)
        _ = Real.exp 2 * (∫ x, h x ∂gaussMeasure) * ∑' w : Wbig, (volume (cylSet w.1.1)).toReal := by
            rw [← tsum_mul_left]; refine tsum_congr fun _ => by ring
        _ = Real.exp 2 * (∫ x, h x ∂gaussMeasure) * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j₁ : ℝ)} := by
            congr 1
            have hts : ∑' w : Wbig, volume (cylSet w.1.1) = volume {α ∈ Ioo (0 : ℝ) 1 | L < (cfDigit α j₁ : ℝ)} := by
              rw [← measure_iUnion hdisj fun w => measurableSet_cylSet w.1.2.2, ← measure_congr hae_E1]
            rw [← ENNReal.tsum_toReal_eq fun w => volume_cylSet_ne_top w.1.2.2, hts]
            simp only [Measure.real]
            have hm_j1 : MeasurableSet {α : ℝ | L < (cfDigit α j₁ : ℝ)} :=
              measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j₁))
            rw [Measure.restrict_apply hm_j1]
            congr 1; congr 1; ext α; simp [and_comm]
        _ ≤ Real.exp 2 * (1 / (Real.log 2 * L)) * (Real.exp 2 / (Real.log 2 * L)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hμh (Real.exp_pos 2).le)
              (volume_digit_gt j₁ hL) measureReal_nonneg (by positivity)
        _ = (Real.exp 2 / (Real.log 2 * L)) ^ 2 := by ring
    calc _ ≤ ∑ j₁ ∈ Finset.range r, (volume.restrict (Ioo (0 : ℝ) 1)).real
              (⋃ d ∈ Finset.Icc 1 G_sep, {α | L < (cfDigit α j₁ : ℝ) ∧ L < (cfDigit α (j₁ + d) : ℝ)}) :=
            measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j₁ ∈ Finset.range r, ∑ d ∈ Finset.Icc 1 G_sep,
            (volume.restrict (Ioo (0 : ℝ) 1)).real {α | L < (cfDigit α j₁ : ℝ) ∧ L < (cfDigit α (j₁ + d) : ℝ)} :=
            Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.range r, ∑ _ ∈ Finset.Icc 1 G_sep, (Real.exp 2 / (Real.log 2 * L)) ^ 2 :=
            Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun d hd => hpair j₁ d (Finset.mem_Icc.mp hd).1
      _ = (r : ℝ) * (G_sep : ℝ) * (Real.exp 2 / (Real.log 2 * L)) ^ 2 := by
            simp [Nat.card_Icc]; ring
  refine ⟨prod_one_add_sub_trunc_le, peel_osc_factor_supp, gaussMeasure_Ioo_inv_approx, norm_exp_sub_exp_le_of_re_nonpos, norm_pow_sub_pow_le, cauchy_exponent_eq, cauchy_exponent_trunc_err, large_digits_nonsep_prob⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
lemma poisson_large_p1b_bundle :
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
  (∀ {A η_f : ℝ} (hη : 0 < η_f) {K_f : ℕ}
    (hKf_ge : 2 / (η_f * (min (1 / 4) (η_f / (4 * Real.pi * (|A| + 1)))) ^ 2) ≤ (K_f : ℝ)),
    let S := Finset.Icc (-((K_f - 1 : ℕ) : ℤ)) ((K_f - 1 : ℕ) : ℤ)
    let g : ℝ → ℂ := fun v => eChar 1 (A * (Int.fract v * (1 - Int.fract v))) - 1
    ∃ c : ℤ → ℂ,
      c 0 = (∫ v in (0 : ℝ)..1, g v) ∧
      (∀ k ∈ S, ‖c k‖ ≤ 2) ∧
      (∀ v : ℝ, ‖g v - ∑ k ∈ S, c k * eChar k v‖ ≤ η_f)) ∧
  (∀ {L : ℝ} (hL : 1 ≤ L), ∀ (s : ℕ) (j : Fin s → ℕ), StrictMono j →
      (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin s, L < (cfDigit α (j i) : ℝ)} ≤
        (Real.exp 2 / (Real.log 2 * L)) ^ s) ∧
  (∀ {G₁ : ℕ} (hρ_lt : gaussMixC * gaussMixRho ^ G₁ < 1), ∀ (s : ℕ) (j lo hi : Fin s → ℕ),
      (∀ h0 : 0 < s, G₁ ≤ j ⟨0, h0⟩) →
      (∀ i : Fin s, lo i ≤ hi i) →
      (∀ i : ℕ, (hi' : i + 1 < s) → j ⟨i, by omega⟩ + G₁ + 1 ≤ j ⟨i + 1, hi'⟩) →
      let μh : Fin s → ℝ := fun i =>
        ∫ x, (Ioo (1 / ((hi i : ℝ) + 1)) (1 / ((lo i : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure
      (1 - gaussMixC * gaussMixRho ^ G₁) ^ s * (∏ i : Fin s, μh i) ≤
          (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α | ∀ i : Fin s, lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} ∧
        (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α | ∀ i : Fin s, lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} ≤
          (1 + gaussMixC * gaussMixRho ^ G₁) ^ s * (∏ i : Fin s, μh i)) ∧
  (∀ (r m : ℕ) {L : ℝ} (hL : 1 ≤ L),
    let X : ℝ → ℝ := fun α => ∑ j ∈ Finset.range r, if L < (cfDigit α j : ℝ) then (1 : ℝ) else 0
    ∫ α in Ioo (0 : ℝ) 1, (X α) ^ m ≤
      (max 1 m : ℝ) ^ m * Real.exp ((r : ℝ) * Real.exp 2 / (Real.log 2 * L))) ∧
  (∀ {s T G₁ G_sep B_v n K_f : ℕ}
    (hs : 1 ≤ s) (hsT : s ≤ T) (hG₁_pos : 1 ≤ G₁) (hBv : 1 ≤ B_v) (hn : 1 ≤ n) (hKf : 1 ≤ K_f)
    (hG_sep : G₁ + 1 ≤ G_sep) (hG_pow : 2 * T * K_f ≤ 2 ^ ((G_sep - 1) / 2))
    (hG₁ : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
    (j lo hi : Fin s → ℕ) (k : Fin s → ℤ)
    (hj0 : G_sep ≤ j ⟨0, hs⟩)
    (hgap : ∀ i : ℕ, (hi' : i + 1 < s) → j ⟨i, by omega⟩ + G_sep ≤ j ⟨i + 1, hi'⟩)
    (hlohi : ∀ i, lo i ≤ hi i)
    (hk_bd : ∀ i, |k i| ≤ K_f)
    (i_last : Fin s) (hk_last : k i_last ≠ 0)
    (hk_after : ∀ i : Fin s, i_last.1 < i.1 → k i = 0)
    {Q η_p A_scale : ℝ} (hQ : 1 ≤ Q) (hηp : 0 < η_p) (hηp1 : η_p ≤ 1) (hA : 0 < A_scale),
    let μh : Fin s → ℝ := fun i =>
      ∫ x, (Ioo (1 / ((hi i : ℝ) + 1)) (1 / ((lo i : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure
    let E_pre : Fin s → Set ℝ := fun i =>
      {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 → lo t < cfDigit α (j t) ∧ cfDigit α (j t) ≤ hi t}
    ‖∫ α in Ioo (0 : ℝ) 1,
        (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        (∏ i : Fin s,
          (if lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i then (1 : ℝ) else 0 : ℂ) *
          eChar (k i) ((n : ℝ) * convTheta α (j i)))‖ ≤
      (∏ i ∈ Finset.univ.filter (fun i : Fin s => i_last.1 < i.1), μh i) * (128 * Q / (n : ℝ)) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => i_last.1 < i.1),
          (∏ r ∈ Finset.univ.filter (fun r : Fin s => i.1 < r.1), μh r) *
          (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
            (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
            (1 + Real.exp 2) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real
              (E_pre i ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                A_scale * (convQ α (j i_last) : ℝ) < (convQ α (j i - G₁) : ℝ) ^ 2 ∧
                (convQ α (j i - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α (j i_last) : ℝ) / η_p}) +
            (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real (E_pre i))) := by
  intro cfAlpha cfDigit convPair2 convPair convP convQ convQPrev convTheta convThetaPrev sawSum recN recU recErr recTerm gaussMap gaussDensity gaussMeasure cylTuple cylMap cylWeight transferOp gaussDelta renormP2 gaussMixRho gaussMixC InCone2 gaussInvDensity cylSet truncNegLog eChar fcoeff fejerKernel periodicBump badRatioSet rLow rHigh
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_0, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle
  have cfAlpha_irrational : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < cfAlpha α j ∧ cfAlpha α j < 1 ∧ Irrational (cfAlpha α j) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_0
  have cfDigit_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (j : ℕ), 1 ≤ cfDigit α j := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle_1
  obtain ⟨_, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_4, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26, _, _, _, _, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_35, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle
  have isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_0
  have gaussMap_iter_eq_cfAlpha : ∀ (α : ℝ), ∀ k : ℕ, gaussMap^[k] α = cfAlpha α k := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_2
  have gaussDensity_pos : ∀ {x : ℝ} (hx : 0 ≤ x), 0 < gaussDensity x := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_3
  have gaussDensity_le : ∀ {x : ℝ} (hx : 0 ≤ x), gaussDensity x ≤ (Real.log 2)⁻¹ := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_4
  have ae_mem_Ioo_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_7
  have measurable_gaussMap : Measurable gaussMap := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_26
  have gaussMixRho_pos : 0 < gaussMixRho := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_34
  have gaussMixRho_lt_one : gaussMixRho < 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_35
  have gaussMixC_pos : 0 < gaussMixC := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle_36
  obtain ⟨_, _, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5, _, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_10, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_11, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_13, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_14, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_16, _, _, _, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle
  have measurableSet_cylSet : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), MeasurableSet (cylSet w) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_4
  have cylSet_subset_Ioo : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), cylSet w ⊆ Ioo (0 : ℝ) 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_5
  have cylMap_cfAlpha_and_digits : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1), gaussMap^[w.length] (cylMap w y) = y ∧
      ∀ i : Fin w.length, cfDigit (cylMap w y) i.1 = w.get i := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_mixing_bundle_8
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
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_1, _, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_5, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_6, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_7, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_8, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_9, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_10, _, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle
  have eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_0
  have eChar_add : ∀ (k : ℤ) (u v : ℝ), eChar k (u + v) = eChar k u * eChar k v := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_1
  have eChar_zero : ∀ (u : ℝ), eChar 0 u = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_3
  have eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_4
  have fejerKernel_nonneg : ∀ (K : ℕ) (x : ℝ), 0 ≤ fejerKernel K x := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_5
  have fejerKernel_continuous : ∀ (K : ℕ), Continuous (fejerKernel K) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_6
  have fejerKernel_integral : ∀ {K : ℕ} (hK : 1 ≤ K), ∫ x in (0 : ℝ)..1, fejerKernel K x = 1 := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_7
  have fejerKernel_le_tail : ∀ {K : ℕ} (hK : 1 ≤ K) {δ x : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hx : x ∈ Icc δ (1 - δ)), fejerKernel K x ≤ 1 / (4 * (K : ℝ) * δ ^ 2) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_8
  have fejerKernel_le_deg : ∀ (K : ℕ) (hK : 1 ≤ K) (u : ℝ), fejerKernel K u ≤ (K : ℝ) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_9
  have fejer_conv_eq_trig_poly_complex : ∀ {K : ℕ} (hK : 1 ≤ K) {B : ℝ} (f : ℝ → ℂ)
    (hf_m : Measurable f) (hf_per : ∀ x : ℝ, f (x + 1) = f x) (hf_bd : ∀ x : ℝ, ‖f x‖ ≤ B) (t : ℝ), ∫ y in (0 : ℝ)..1, f (t - y) * ((fejerKernel K y : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-((K - 1 : ℕ) : ℤ)) ((K - 1 : ℕ) : ℤ),
        (((1 - |(k : ℝ)| / (K : ℝ) : ℝ) : ℂ) * fcoeff f k) * eChar k t := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle_10
  obtain ⟨_t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_0, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_1, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3, _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4, _, _, _⟩ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle
  have ae_irrational_Ioo : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational α := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_0
  have eChar_sub_norm_le : ∀ (x y : ℝ), ‖eChar 1 x - eChar 1 y‖ ≤ 2 * Real.pi * |x - y| := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_1
  have measurable_cfDigit : ∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_2
  have measurable_convQ : ∀ (k : ℕ), Measurable (fun α : ℝ => convQ α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_3
  have measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k) := _t_OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle_4
  haveI : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
  obtain ⟨_, _t_poisson_core_bundle_1, _, _, _, _, _t_poisson_core_bundle_6, _t_poisson_core_bundle_7, _, _, _, _, _, _, _⟩ := poisson_core_bundle
  have cylTuple_q_append_ge : ∀ (u v : List ℕ) (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d), (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1 := _t_poisson_core_bundle_1
  have volume_cylSet_ne_top : ∀ {w : List ℕ} (hw : ∀ d ∈ w, 1 ≤ d), volume (cylSet w) ≠ ⊤ := _t_poisson_core_bundle_6
  have cyl_mem_of_digits : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (m : ℕ), α ∈ cylSet (List.ofFn (fun i : Fin m => cfDigit α i.1)) := _t_poisson_core_bundle_7
  have cylTuple_nil_eq : cylTuple [] = (0, 1, 1, 0) := rfl
  have cylTuple_cons_eq : ∀ (d : ℕ) (r : List ℕ), cylTuple (d :: r) = (let (p, q, p', q') := cylTuple r; (q, d * q + p, q', d * q' + p')) := fun _ _ => rfl
  obtain ⟨_, _, _, _, _, _⟩ := poisson_tail_bundle
  obtain ⟨_, _, _t_poisson_peel_bundle_2, _t_poisson_peel_bundle_3⟩ := poisson_peel_bundle
  have ae_irrational_volume : ∀ᵐ α : ℝ ∂volume, Irrational α := _t_poisson_peel_bundle_2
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
      128 * Q / (n : ℝ) := _t_poisson_peel_bundle_3
  obtain ⟨_, _t_poisson_reset_bundle_1⟩ := poisson_reset_bundle
  have cylTuple_q_gap_le : ∀ {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) (k : ℕ)
    (hk : 2 * k ≤ v.length), 2 ^ k * (cylTuple u).2.1 ≤ (cylTuple (u ++ v)).2.1 := _t_poisson_reset_bundle_1
  obtain ⟨_, _t_poisson_small_bundle_1⟩ := poisson_small_bundle
  have cylTuple_eq_convPair_any : ∀ (α : ℝ), ∀ k : ℕ,
      cylTuple (List.ofFn (fun i : Fin k => cfDigit α i.1)) =
        (convP α k, convQ α k,
          (match k with | 0 => 1 | j + 1 => convP α j),
          convQPrev α k) := _t_poisson_small_bundle_1
  obtain ⟨_, _t_poisson_large_p1a_bundle_1, _, _, _, _, _, _⟩ := poisson_large_p1a_bundle
  have peel_osc_factor_supp : ∀ {m i_max G₁ B_v n K_bd : ℕ}
    (him : i_max < m) (hG₁_pos : 1 ≤ G₁) (hBv : 1 ≤ B_v) (hn : 1 ≤ n) (hKbd : 1 ≤ K_bd)
    (S : Finset (ℕ × ℤ)) (hS : ∀ s ∈ S, s.1 < m)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    {η A_scale : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hA : 0 < A_scale)
    (hG₁ : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
    (E : Set ℝ) (hE_m : MeasurableSet E) (hE_sub : E ⊆ Ioo (0 : ℝ) 1)
    (weight_fn : ℝ → ℂ) (hw_meas : Measurable weight_fn)
    (hw_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖weight_fn α‖ ≤ 1)
    (hw_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (∀ α ∈ cylSet w, weight_fn α = c) ∧
        (c ≠ 0 → ∀ α ∈ cylSet w, Irrational α → α ∈ E))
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
          (E ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
            A_scale * (convQ α i_max : ℝ) < (convQ α m : ℝ) ^ 2 ∧
            (convQ α m : ℝ) ^ 2 < 2 * (K_bd : ℝ) * (n : ℝ) * (convQ α i_max : ℝ) / η}) +
        (6 * Real.pi * η + gaussMixC * gaussMixRho ^ G₁) * μh * (volume.restrict (Ioo (0 : ℝ) 1)).real E := _t_poisson_large_p1a_bundle_1
  have fejer_exp_quad_approx {A η_f : ℝ} (hη : 0 < η_f) {K_f : ℕ}
      (hKf_ge : 2 / (η_f * (min (1 / 4) (η_f / (4 * Real.pi * (|A| + 1)))) ^ 2) ≤ (K_f : ℝ)) :
      let S := Finset.Icc (-((K_f - 1 : ℕ) : ℤ)) ((K_f - 1 : ℕ) : ℤ)
      let g : ℝ → ℂ := fun v => eChar 1 (A * (Int.fract v * (1 - Int.fract v))) - 1
      ∃ c : ℤ → ℂ,
        c 0 = (∫ v in (0 : ℝ)..1, g v) ∧
        (∀ k ∈ S, ‖c k‖ ≤ 2) ∧
        (∀ v : ℝ, ‖g v - ∑ k ∈ S, c k * eChar k v‖ ≤ η_f) := by
    intro S g
    set η_u : ℝ := min (1 / 4) (η_f / (4 * Real.pi * (|A| + 1)))
    have hηu_pos : 0 < η_u := lt_min (by norm_num) (by positivity)
    have hηu_4 : η_u ≤ 1 / 4 := min_le_left _ _
    have hKf1 : 1 ≤ K_f := by
      by_contra h0
      have hKz : K_f = 0 := by omega
      rw [hKz, Nat.cast_zero] at hKf_ge
      linarith [div_pos (by norm_num : (0 : ℝ) < 2) (mul_pos hη (sq_pos_of_pos hηu_pos))]
    have hg_per : ∀ v : ℝ, g (v + 1) = g v := fun v => by simp [g, Int.fract_add_one]
    have hg_bd : ∀ v : ℝ, ‖g v‖ ≤ 2 := fun v =>
      (norm_sub_le _ _).trans (by rw [eChar_norm, norm_one]; norm_num)
    have hg_cont : Continuous g := by
      refine (Continuous.sub ?_ continuous_const)
      have hq : Continuous fun v : ℝ => Int.fract v * (1 - Int.fract v) := by
        rw [continuous_iff_continuousAt]; intro v
        by_cases hv : Int.fract v = 0
        · rw [Metric.continuousAt_iff]; intro ε hε
          refine ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun x hx => ?_⟩
          rw [hv, zero_mul, Real.dist_eq, sub_zero]
          have hx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
          have hx1 : Int.fract x < 1 := Int.fract_lt_one x
          rw [abs_of_nonneg (mul_nonneg hx0 (by linarith))]
          have hfx : Int.fract x = Int.fract (x - v) := by
            have h1 : x = (x - v) + (⌊v⌋ : ℝ) := by linarith [Int.fract_add_floor v, hv]
            calc Int.fract x = Int.fract ((x - v) + (⌊v⌋ : ℝ)) := congrArg Int.fract h1
              _ = Int.fract (x - v) := Int.fract_add_intCast (x - v) ⌊v⌋
          rw [hfx]
          have hd : |x - v| < min (1 / 2) ε := by rwa [Real.dist_eq] at hx
          have hmin : min (Int.fract (x - v)) (1 - Int.fract (x - v)) ≤ |x - v| := by
            have hfl := Int.fract_add_floor (x - v)
            by_cases hpos : 0 ≤ x - v
            · have h1 : Int.fract (x - v) = x - v := Int.fract_eq_self.mpr ⟨hpos, (abs_lt.mp (hd.trans_le (min_le_left _ _))).2.trans (by norm_num)⟩
              exact (min_le_left _ _).trans (by rw [h1, abs_of_nonneg hpos])
            · push Not at hpos
              have h1 : Int.fract (x - v) = x - v + 1 := by
                conv_lhs => rw [show x - v = (x - v + 1) + ((-1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
                exact Int.fract_eq_self.mpr ⟨by linarith [(abs_lt.mp (hd.trans_le (min_le_left _ _))).1], by linarith⟩
              exact (min_le_right _ _).trans (by rw [h1, abs_of_neg hpos]; linarith)
          have hprod : Int.fract (x - v) * (1 - Int.fract (x - v)) ≤ min (Int.fract (x - v)) (1 - Int.fract (x - v)) :=
            le_min (mul_le_of_le_one_right (Int.fract_nonneg _) (by linarith [Int.fract_nonneg (x - v)]))
              (mul_le_of_le_one_left (by linarith [Int.fract_lt_one (x - v)]) (Int.fract_lt_one _).le)
          exact (hprod.trans hmin).trans_lt (hd.trans_le (min_le_right _ _))
        · have hfr_c : ContinuousAt Int.fract v := by
            have hlt0 : 0 < Int.fract v := lt_of_le_of_ne (Int.fract_nonneg v) (Ne.symm hv)
            have hlt1 : Int.fract v < 1 := Int.fract_lt_one v
            exact (show ContinuousAt (fun x : ℝ => x - (⌊v⌋ : ℝ)) v from continuousAt_id.sub continuousAt_const).congr (by
              filter_upwards [Metric.ball_mem_nhds v (lt_min hlt0 (sub_pos.mpr hlt1))] with x hx
              rw [Metric.mem_ball, Real.dist_eq] at hx
              have hlo : (⌊v⌋ : ℝ) < x := by linarith [Int.fract_add_floor v, (abs_lt.mp hx).1, min_le_left (Int.fract v) (1 - Int.fract v)]
              have hhi : x < (⌊v⌋ : ℝ) + 1 := by linarith [Int.fract_add_floor v, (abs_lt.mp hx).2, min_le_right (Int.fract v) (1 - Int.fract v)]
              have hfl : ⌊x⌋ = ⌊v⌋ := Int.floor_eq_iff.mpr ⟨hlo.le, hhi⟩
              simp [Int.fract, hfl])
          exact hfr_c.mul (continuousAt_const.sub hfr_c)
      exact (eChar_continuous 1).comp (continuous_const.mul hq)
    let c : ℤ → ℂ := fun k => (((1 - |(k : ℝ)| / (K_f : ℝ) : ℝ) : ℂ) * fcoeff g k)
    refine ⟨c, ?_, ?_, ?_⟩
    · simp [c, fcoeff, eChar_zero]
    · intro k hk
      simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hKf_pos : (0 : ℝ) < K_f := by exact_mod_cast hKf1
      have hkle : |(k : ℝ)| ≤ K_f := by
        simp only [S, Finset.mem_Icc] at hk
        rw [abs_le]; exact ⟨by exact_mod_cast (by omega : -(K_f : ℤ) ≤ k), by exact_mod_cast (by omega : k ≤ (K_f : ℤ))⟩
      have hwt : |1 - |(k : ℝ)| / (K_f : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hKf_pos).mpr hkle))]
        linarith [div_nonneg (abs_nonneg (k : ℝ)) hKf_pos.le]
      have hfc : ‖fcoeff g k‖ ≤ 2 := by
        simpa [fcoeff] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2)
          (f := fun u => g u * eChar (-k) u) fun u _ => by rw [norm_mul, eChar_norm, mul_one]; exact hg_bd u
      exact (mul_le_mul hwt hfc (norm_nonneg _) zero_le_one).trans_eq (one_mul 2)
    · intro v
      have hP := fejer_conv_eq_trig_poly_complex hKf1 g hg_cont.measurable hg_per hg_bd v
      dsimp only [S, c]; rw [← hP]
      have h1 : g v = ∫ u in (0 : ℝ)..1, g v * ((fejerKernel K_f u : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, fejerKernel_integral hKf1]; simp
      have hi_sub : IntervalIntegrable (fun u : ℝ => (g v - g (v - u)) * ((fejerKernel K_f u : ℝ) : ℂ)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact Integrable.of_bound
          ((continuous_const.sub (hg_cont.comp (continuous_const.sub continuous_id))).mul
            (Complex.continuous_ofReal.comp (fejerKernel_continuous K_f))).aestronglyMeasurable
          (4 * (K_f : ℝ)) (Eventually.of_forall fun u => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg K_f u)]
            exact mul_le_mul ((norm_sub_le _ _).trans (by linarith [hg_bd v, hg_bd (v - u)]))
              (fejerKernel_le_deg K_f hKf1 u) (fejerKernel_nonneg K_f u) (by norm_num))
      have hrew : g v - ∫ u in (0 : ℝ)..1, g (v - u) * ((fejerKernel K_f u : ℝ) : ℂ) =
          ∫ u in (0 : ℝ)..1, (g v - g (v - u)) * ((fejerKernel K_f u : ℝ) : ℂ) := by
        conv_lhs => lhs; rw [h1]
        have hsub := intervalIntegral.integral_sub
          (a := (0 : ℝ)) (b := 1) (μ := volume)
          (f := fun u : ℝ => g v * ((fejerKernel K_f u : ℝ) : ℂ))
          (g := fun u : ℝ => g (v - u) * ((fejerKernel K_f u : ℝ) : ℂ))
          ((continuous_const.mul (Complex.continuous_ofReal.comp (fejerKernel_continuous K_f))).intervalIntegrable 0 1)
          (((hg_cont.comp (continuous_const.sub continuous_id)).mul
            (Complex.continuous_ofReal.comp (fejerKernel_continuous K_f))).intervalIntegrable 0 1)
        rw [← hsub]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      rw [hrew]
      have hq_lip : ∀ u : ℝ, |Int.fract v * (1 - Int.fract v) - Int.fract (v - u) * (1 - Int.fract (v - u))| ≤
          min (Int.fract u) (1 - Int.fract u) := fun u => by
        have hq_diff : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
            |a * (1 - a) - b * (1 - b)| ≤ |a - b| := fun a b ha hb => by
          rw [show a * (1 - a) - b * (1 - b) = (1 - a - b) * (a - b) by ring, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith [ha.2, hb.2], by linarith [ha.1, hb.1]⟩)
        have hv0 : 0 ≤ Int.fract v := Int.fract_nonneg v; have hv1 : Int.fract v < 1 := Int.fract_lt_one v
        have hvu0 : 0 ≤ Int.fract (v - u) := Int.fract_nonneg _; have hvu1 : Int.fract (v - u) < 1 := Int.fract_lt_one _
        have hfu0 : 0 ≤ Int.fract u := Int.fract_nonneg _; have hfu1 : Int.fract u < 1 := Int.fract_lt_one _
        have hd_int : ∃ m : ℤ, Int.fract v - Int.fract (v - u) = (m : ℝ) + Int.fract u :=
          ⟨⌊v - u⌋ + ⌊u⌋ - ⌊v⌋, by push_cast; linarith [Int.fract_add_floor v, Int.fract_add_floor (v - u), Int.fract_add_floor u]⟩
        obtain ⟨m, hm⟩ := hd_int
        have hm_cases : m = 0 ∨ m = -1 := by
          have hlo : -2 < (m : ℝ) := by linarith
          have hhi : (m : ℝ) < 1 := by linarith
          have : -2 < m := by exact_mod_cast hlo
          have : m < 1 := by exact_mod_cast hhi
          omega
        by_cases h1 : Int.fract u ≤ 1 - Int.fract u
        · rw [min_eq_left h1]
          rcases hm_cases with rfl | rfl
          · rw [Int.cast_zero, zero_add] at hm
            exact (hq_diff _ _ ⟨hv0, hv1.le⟩ ⟨hvu0, hvu1.le⟩).trans (by rw [hm, abs_of_nonneg hfu0])
          · rw [Int.cast_neg, Int.cast_one] at hm
            have hsum : Int.fract v + (1 - Int.fract (v - u)) = Int.fract u := by linarith
            have ha : Int.fract v * (1 - Int.fract v) ≤ Int.fract v := mul_le_of_le_one_right hv0 (by linarith)
            have hb : Int.fract (v - u) * (1 - Int.fract (v - u)) ≤ 1 - Int.fract (v - u) := mul_le_of_le_one_left (by linarith) hvu1.le
            exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        · push Not at h1; rw [min_eq_right h1.le]
          rcases hm_cases with rfl | rfl
          · rw [Int.cast_zero, zero_add] at hm
            have hsum : (1 - Int.fract v) + Int.fract (v - u) = 1 - Int.fract u := by linarith
            have ha : Int.fract v * (1 - Int.fract v) ≤ 1 - Int.fract v := mul_le_of_le_one_left (by linarith) hv1.le
            have hb : Int.fract (v - u) * (1 - Int.fract (v - u)) ≤ Int.fract (v - u) := mul_le_of_le_one_right hvu0 (by linarith)
            exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
          · rw [Int.cast_neg, Int.cast_one] at hm
            exact (hq_diff _ _ ⟨hv0, hv1.le⟩ ⟨hvu0, hvu1.le⟩).trans (by rw [hm, show (-1 : ℝ) + Int.fract u = -(1 - Int.fract u) by ring, abs_neg, abs_of_pos (by linarith)])
      have hnorm_le : ‖∫ u in (0 : ℝ)..1, (g v - g (v - u)) * ((fejerKernel K_f u : ℝ) : ℂ)‖ ≤
          ∫ u in (0 : ℝ)..1, ‖g v - g (v - u)‖ * fejerKernel K_f u := by
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg K_f u)]
      have hdom_i : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => ‖g v - g (v - u)‖ * fejerKernel K_f u) volume a b :=
        fun a b => ((continuous_const.sub (hg_cont.comp (continuous_const.sub continuous_id))).norm.mul
          (fejerKernel_continuous K_f)).intervalIntegrable a b
      have hnear : ∀ u : ℝ, min (Int.fract u) (1 - Int.fract u) ≤ η_u → ‖g v - g (v - u)‖ ≤ η_f / 2 := fun u hu => by
        dsimp [g]; rw [sub_sub_sub_cancel_right]
        have h1 := eChar_sub_norm_le (A * (Int.fract v * (1 - Int.fract v))) (A * (Int.fract (v - u) * (1 - Int.fract (v - u))))
        rw [← mul_sub, abs_mul] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hq_lip u).trans hu) (abs_nonneg A)) (by positivity))
        have hηu_bd : η_u ≤ η_f / (4 * Real.pi * (|A| + 1)) := min_le_right _ _
        calc _ ≤ 2 * Real.pi * (|A| + 1) * η_u := by nlinarith [Real.pi_pos, hηu_pos]
          _ ≤ 2 * Real.pi * (|A| + 1) * (η_f / (4 * Real.pi * (|A| + 1))) := mul_le_mul_of_nonneg_left hηu_bd (by positivity)
          _ = η_f / 2 := by field_simp [Real.pi_ne_zero, (by positivity : |A| + 1 ≠ 0)]; ring
      have hi1 : ∫ u in (0 : ℝ)..η_u, ‖g v - g (v - u)‖ * fejerKernel K_f u ≤
          (η_f / 2) * ∫ u in (0 : ℝ)..η_u, fejerKernel K_f u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hηu_pos.le (hdom_i _ _)
          (((fejerKernel_continuous K_f).intervalIntegrable _ _).const_mul _) fun u hu => by
            by_cases he : u = η_u
            · subst he; exact mul_le_mul_of_nonneg_right (hnear η_u ((min_le_left _ _).trans (by rw [Int.fract_eq_self.mpr ⟨hηu_pos.le, by linarith⟩]))) (fejerKernel_nonneg _ _)
            · exact mul_le_mul_of_nonneg_right (hnear u ((min_le_left _ _).trans (by rw [Int.fract_eq_self.mpr ⟨hu.1, by linarith [hu.2, hηu_4]⟩]; exact hu.2))) (fejerKernel_nonneg _ _)
      have hi3 : ∫ u in (1 - η_u)..1, ‖g v - g (v - u)‖ * fejerKernel K_f u ≤
          (η_f / 2) * ∫ u in (1 - η_u)..1, fejerKernel K_f u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith) (hdom_i _ _)
          (((fejerKernel_continuous K_f).intervalIntegrable _ _).const_mul _) fun u hu => by
            by_cases he : u = 1
            · subst he; exact mul_le_mul_of_nonneg_right (hnear 1 (by simp; linarith)) (fejerKernel_nonneg _ _)
            · exact mul_le_mul_of_nonneg_right (hnear u ((min_le_right _ _).trans (by rw [Int.fract_eq_self.mpr ⟨by linarith [hu.1], lt_of_le_of_ne hu.2 he⟩]; linarith [hu.1]))) (fejerKernel_nonneg _ _)
      have hi2 : ∫ u in η_u..(1 - η_u), ‖g v - g (v - u)‖ * fejerKernel K_f u ≤ η_f / 2 := by
        calc _ ≤ ∫ _ in η_u..(1 - η_u), (4 * (1 / (4 * (K_f : ℝ) * η_u ^ 2))) :=
              intervalIntegral.integral_mono_on (by linarith) (hdom_i _ _) intervalIntegrable_const fun u hu =>
                mul_le_mul ((norm_sub_le _ _).trans (by linarith [hg_bd v, hg_bd (v - u)]))
                  (fejerKernel_le_tail hKf1 hηu_pos (by linarith) hu) (fejerKernel_nonneg _ _) (by norm_num)
          _ ≤ 1 / ((K_f : ℝ) * η_u ^ 2) := by
              simp only [intervalIntegral.integral_const, smul_eq_mul]
              have hsimp : 4 * (1 / (4 * (K_f : ℝ) * η_u ^ 2)) = 1 / ((K_f : ℝ) * η_u ^ 2) := by ring
              rw [hsimp]; nlinarith [show (0 : ℝ) ≤ 1 / ((K_f : ℝ) * η_u ^ 2) by positivity]
          _ ≤ η_f / 2 := by
              have h1 : 2 ≤ (K_f : ℝ) * (η_f * η_u ^ 2) := (div_le_iff₀ (mul_pos hη (sq_pos_of_pos hηu_pos))).mp hKf_ge
              rw [div_le_div_iff₀ (by positivity : 0 < (K_f : ℝ) * η_u ^ 2) (by norm_num)]
              linarith
      have hfk_sp := intervalIntegral.integral_add_adjacent_intervals
        ((fejerKernel_continuous K_f).intervalIntegrable (μ := volume) 0 η_u)
        ((fejerKernel_continuous K_f).intervalIntegrable (μ := volume) η_u (1 - η_u))
      have hfk_sp2 := intervalIntegral.integral_add_adjacent_intervals
        ((fejerKernel_continuous K_f).intervalIntegrable (μ := volume) 0 (1 - η_u))
        ((fejerKernel_continuous K_f).intervalIntegrable (μ := volume) (1 - η_u) 1)
      have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (hdom_i 0 η_u) (hdom_i η_u (1 - η_u)))
      have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (hdom_i 0 (1 - η_u)) (hdom_i (1 - η_u) 1))
      have hfk_mid_nn : 0 ≤ ∫ u in η_u..(1 - η_u), fejerKernel K_f u :=
        intervalIntegral.integral_nonneg (by linarith) fun u _ => fejerKernel_nonneg _ _
      have hfk_tot := fejerKernel_integral hKf1
      have hsum_near : (∫ u in (0 : ℝ)..η_u, fejerKernel K_f u) + (∫ u in (1 - η_u)..1, fejerKernel K_f u) ≤ 1 := by linarith
      have h13 : (∫ u in (0 : ℝ)..η_u, ‖g v - g (v - u)‖ * fejerKernel K_f u) +
          (∫ u in (1 - η_u)..1, ‖g v - g (v - u)‖ * fejerKernel K_f u) ≤ η_f / 2 := by
        have hsum13 := add_le_add hi1 hi3
        rw [← mul_add] at hsum13
        exact hsum13.trans ((mul_le_mul_of_nonneg_left hsum_near (by linarith : 0 ≤ η_f / 2)).trans_eq (mul_one _))
      linarith
  let rec vol_prod_ind_digits_le {L : ℝ} (hL : 1 ≤ L) :
      ∀ (s : ℕ) (j : Fin s → ℕ), StrictMono j →
        (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin s, L < (cfDigit α (j i) : ℝ)} ≤
          (Real.exp 2 / (Real.log 2 * L)) ^ s
    | 0, _, _ => by
        simp only [pow_zero, IsEmpty.forall_iff, Set.setOf_true, Measure.real, Measure.restrict_apply_univ,
          Real.volume_Ioo]; norm_num
    | s + 1, j, hj => by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        let j' : Fin s → ℕ := fun i => j i.castSucc
        have hj' : StrictMono j' := fun a b h => hj h
        have ih := vol_prod_ind_digits_le hL s j' hj'
        let m : ℕ := j ⟨s, Nat.lt_succ_self s⟩
        cases s with
        | zero =>
            have heq : {α : ℝ | ∀ i : Fin 1, L < (cfDigit α (j i) : ℝ)} = {α | L < (cfDigit α m : ℝ)} := by
              ext α; simp [m]
            rw [heq, pow_one]; exact volume_digit_gt m hL
        | succ s0 =>
            set m0 := j ⟨s0, by omega⟩ + 1
            have hm0_le : m0 ≤ m := hj (by show s0 < s0 + 1; omega)
            set c_L : ℝ := 1 / ((Nat.floor L : ℝ) + 1)
            have hcL_pos : 0 < c_L := by positivity
            have hcL_le : c_L ≤ 1 / L := one_div_le_one_div_of_le (by linarith) (Nat.lt_floor_add_one L).le
            have hcL_le1 : c_L ≤ 1 := hcL_le.trans ((div_le_one (by linarith)).mpr hL)
            let h : ℝ → ℝ := (Ioo (0 : ℝ) c_L).indicator (fun _ => (1 : ℝ))
            have hm_h : Measurable h := measurable_const.indicator measurableSet_Ioo
            have hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x := fun x _ => by
              dsimp [h]; rw [Set.indicator]; split_ifs <;> norm_num
            have hh1 : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ 1 := fun x _ => by
              dsimp [h]; rw [Set.indicator]; split_ifs <;> norm_num
            have hμh : ∫ x, h x ∂gaussMeasure ≤ 1 / (Real.log 2 * L) := by
              have hm_gd : Measurable (fun x : ℝ => ENNReal.ofReal (gaussDensity x)) :=
                ENNReal.measurable_ofReal.comp (measurable_const.mul ((measurable_const.add measurable_id).inv))
              dsimp only [gaussMeasure]; rw [integral_withDensity_eq_integral_toReal_smul hm_gd (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
              calc ∫ x in Ioo (0 : ℝ) 1, (ENNReal.ofReal (gaussDensity x)).toReal • h x
                  ≤ ∫ x in Ioo (0 : ℝ) 1, (Real.log 2)⁻¹ * h x :=
                    setIntegral_mono_on
                      (Integrable.of_bound ((ENNReal.measurable_toReal.comp hm_gd).mul hm_h).aestronglyMeasurable (Real.log 2)⁻¹ (by
                        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
                        have hg0 := (gaussDensity_pos hx.1.le).le
                        rw [smul_eq_mul, ENNReal.toReal_ofReal hg0, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg0 (hh0 x (Ioo_subset_Icc_self hx)))]
                        exact (mul_le_mul (gaussDensity_le hx.1.le) (hh1 x (Ioo_subset_Icc_self hx)) (hh0 x (Ioo_subset_Icc_self hx)) (by positivity)).trans_eq (mul_one _)))
                      (Integrable.of_bound (measurable_const.mul hm_h).aestronglyMeasurable (Real.log 2)⁻¹ (by
                        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
                        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hh0 x (Ioo_subset_Icc_self hx)))]
                        exact mul_le_of_le_one_right (by positivity) (hh1 x (Ioo_subset_Icc_self hx))))
                      measurableSet_Ioo fun x hx => by
                        rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussDensity_pos hx.1.le).le]
                        exact mul_le_mul_of_nonneg_right (gaussDensity_le hx.1.le) (hh0 x (Ioo_subset_Icc_self hx))
                _ = (Real.log 2)⁻¹ * ∫ x in Ioo (0 : ℝ) 1, h x := integral_const_mul _ _
                _ = (Real.log 2)⁻¹ * c_L := by
                    congr 1; dsimp [h]
                    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
                      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hcL_le1),
                      setIntegral_const, Real.volume_real_Ioo_of_le hcL_pos.le]; simp
                _ ≤ (Real.log 2)⁻¹ * (1 / L) := mul_le_mul_of_nonneg_left hcL_le (by positivity)
                _ = 1 / (Real.log 2 * L) := by ring
            let W := {w : List ℕ // w.length = m0 ∧ ∀ a ∈ w, 1 ≤ a}
            let Wgood := {w : W // ∀ i : Fin (s0 + 1), L < (w.1[j' i]'(by
              have : j' i ≤ j' ⟨s0, Nat.lt_succ_self s0⟩ := hj'.monotone (by simp [Fin.le_def]; omega)
              rw [w.2.1]; dsimp [m0, j'] at this ⊢; omega) : ℝ)}
            have hdisj : Pairwise fun u v : Wgood => Disjoint (cylSet u.1.1) (cylSet v.1.1) :=
              fun u v hne => cylSet_disjoint_of_ne u.1.2.2 v.1.2.2 (u.1.2.1.trans v.1.2.1.symm)
                (fun he => hne (Subtype.ext (Subtype.ext he)))
            let Eprev : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | ∀ i : Fin (s0 + 1), L < (cfDigit α (j' i) : ℝ)}
            have hae_prev : Eprev =ᵐ[volume] ⋃ w : Wgood, cylSet w.1.1 := by
              filter_upwards [ae_irrational_volume] with α hαi
              refine propext ⟨fun ⟨hα, hall⟩ => ?_, fun hu => ?_⟩
              · let w : W := ⟨List.ofFn fun k : Fin m0 => cfDigit α k.1, List.length_ofFn,
                  fun a ha => by obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha; exact cfDigit_pos hα.1 hα.2 hαi k.1⟩
                exact Set.mem_iUnion.mpr ⟨⟨w, fun i => by dsimp [w]; rw [List.getElem_ofFn]; exact hall i⟩, cyl_mem_of_digits hα.1 hα.2 hαi m0⟩
              · obtain ⟨w, hmem⟩ := Set.mem_iUnion.mp hu
                have hα01 := cylSet_subset_Ioo w.1.2.2 hmem
                refine ⟨hα01, fun i => ?_⟩
                have hi_lt : j' i < w.1.1.length := by
                  have : j' i ≤ j' ⟨s0, Nat.lt_succ_self s0⟩ := hj'.monotone (by simp [Fin.le_def]; omega)
                  rw [w.1.2.1]; dsimp [m0, j'] at this ⊢; omega
                have hd := (mem_cylSet_iff_digits w.1.2.2 hα01.1 hα01.2 hαi).mp hmem ⟨j' i, hi_lt⟩
                rw [hd]; exact w.2 i
            have hrew : (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin (s0 + 2), L < (cfDigit α (j i) : ℝ)} =
                ∫ α in Eprev, h (gaussMap^[m] α) := by
              have hm_ep : MeasurableSet Eprev := by
                have hrew_ep : Eprev = Ioo (0 : ℝ) 1 ∩ ⋂ i : Fin (s0 + 1), {α : ℝ | L < (cfDigit α (j' i) : ℝ)} := by
                  ext α; simp [Eprev]
                rw [hrew_ep]
                exact measurableSet_Ioo.inter (MeasurableSet.iInter fun i =>
                  measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit (j' i))))
              have hm_all : MeasurableSet {α : ℝ | ∀ i : Fin (s0 + 2), L < (cfDigit α (j i) : ℝ)} := by
                have hrew_a : {α : ℝ | ∀ i : Fin (s0 + 2), L < (cfDigit α (j i) : ℝ)} = ⋂ i : Fin (s0 + 2), {α : ℝ | L < (cfDigit α (j i) : ℝ)} := by
                  ext α; simp
                rw [hrew_a]
                exact MeasurableSet.iInter fun i =>
                  measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit (j i)))
              rw [show (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin (s0 + 2), L < (cfDigit α (j i) : ℝ)} =
                  ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | ∀ i : Fin (s0 + 2), L < (cfDigit α (j i) : ℝ)}).indicator (fun _ => (1 : ℝ)) α by
                rw [integral_indicator hm_all, setIntegral_const, smul_eq_mul, mul_one]]
              rw [show ∫ α in Eprev, h (gaussMap^[m] α) = ∫ α in Ioo (0 : ℝ) 1, Eprev.indicator (fun α => h (gaussMap^[m] α)) α by
                rw [integral_indicator hm_ep, Measure.restrict_restrict hm_ep, Set.inter_eq_left.mpr (fun _ h => h.1)]]
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
              have ⟨ha0, _, hai⟩ := cfAlpha_irrational hα.1 hα.2 hαi m
              have hm_iff : L < (cfDigit α m : ℝ) ↔ gaussMap^[m] α ∈ Ioo (0 : ℝ) c_L := by
                rw [gaussMap_iter_eq_cfAlpha α m]
                have hfl_le : (cfDigit α m : ℝ) ≤ 1 / cfAlpha α m := Nat.floor_le (by positivity)
                have hne_m : 1 / cfAlpha α m ≠ ((Nat.floor L + 1 : ℕ) : ℝ) := fun hm =>
                  hai ⟨1 / ((Nat.floor L + 1 : ℕ) : ℚ), by
                    have hp : (0 : ℝ) < (Nat.floor L + 1 : ℕ) := by positivity
                    push_cast at hm ⊢; field_simp [ha0.ne', hp.ne'] at hm ⊢; linarith⟩
                constructor
                · intro hlt
                  have hn1 : Nat.floor L + 1 ≤ cfDigit α m := by
                    have : Nat.floor L < cfDigit α m := by
                      by_contra hge; push Not at hge
                      have h1 : (cfDigit α m : ℝ) ≤ (Nat.floor L : ℝ) := by exact_mod_cast hge
                      linarith [Nat.floor_le (by linarith : 0 ≤ L)]
                    omega
                  have h1 : (Nat.floor L : ℝ) + 1 < 1 / cfAlpha α m :=
                    lt_of_le_of_ne ((by exact_mod_cast hn1 : (Nat.floor L : ℝ) + 1 ≤ cfDigit α m).trans hfl_le)
                      (by push_cast at hne_m; exact hne_m.symm)
                  exact ⟨ha0, (lt_div_iff₀ (by positivity)).mpr (by have := (lt_div_iff₀ ha0).mp h1; linarith)⟩
                · rintro ⟨_, hhi⟩
                  have h1 : (Nat.floor L : ℝ) + 1 < 1 / cfAlpha α m :=
                    (lt_div_iff₀ ha0).mpr (by have := (lt_div_iff₀ (by positivity)).mp hhi; linarith)
                  have hn1 : Nat.floor L + 1 ≤ cfDigit α m := Nat.le_floor (by push_cast; linarith)
                  have hnr : (Nat.floor L : ℝ) + 1 ≤ (cfDigit α m : ℝ) := by exact_mod_cast hn1
                  linarith [Nat.lt_floor_add_one L]
              by_cases h1 : ∀ i : Fin (s0 + 1), L < (cfDigit α (j' i) : ℝ)
              · rw [Set.indicator_of_mem (show α ∈ Eprev from ⟨hα, h1⟩)]
                by_cases h2 : L < (cfDigit α m : ℝ)
                · rw [Set.indicator_of_mem (show α ∈ {α : ℝ | ∀ i : Fin (s0 + 2), L < (cfDigit α (j i) : ℝ)} from
                    Fin.forall_fin_succ'.mpr ⟨h1, h2⟩)]; dsimp [h]; rw [Set.indicator_of_mem (hm_iff.mp h2)]
                · rw [Set.indicator_of_notMem (fun (hh : ∀ i : Fin (s0 + 2), L < (cfDigit α (j i) : ℝ)) => h2 (hh ⟨s0 + 1, Nat.lt_succ_self _⟩))]; dsimp [h]
                  rw [Set.indicator_of_notMem (fun hh => h2 (hm_iff.mpr hh))]
              · rw [Set.indicator_of_notMem (fun (hh : ∀ i : Fin (s0 + 2), L < (cfDigit α (j i) : ℝ)) => h1 fun i => hh i.castSucc),
                  Set.indicator_of_notMem (fun (hh : α ∈ Eprev) => h1 hh.2)]
            have hsumm_w : Summable (fun w : Wgood => (volume (cylSet w.1.1)).toReal) :=
              ENNReal.summable_toReal (by
                rw [← measure_iUnion hdisj fun w => measurableSet_cylSet w.1.2.2, ← measure_congr hae_prev]
                exact ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono fun _ h => h.1))
            have hi_h : IntegrableOn (fun α => h (gaussMap^[m] α)) (Ioo (0 : ℝ) 1) volume :=
              Integrable.of_bound (hm_h.comp (measurable_gaussMap.iterate m)).aestronglyMeasurable 1 (by
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with α _
                dsimp [h]; rw [Set.indicator]; split_ifs <;> norm_num)
            rw [hrew, setIntegral_congr_set hae_prev,
              integral_iUnion (fun w => measurableSet_cylSet w.1.2.2) hdisj
                (hi_h.mono_set (Set.iUnion_subset fun w => cylSet_subset_Ioo w.1.2.2))]
            have hper_w : ∀ w : Wgood, ∫ α in cylSet w.1.1, h (gaussMap^[m] α) ≤
                Real.exp 2 * (volume (cylSet w.1.1)).toReal * ∫ x, h x ∂gaussMeasure := fun w => by
              have hb := (vol_cyl_nonneg_bounds w.1.2.2 hm_h zero_le_one hh0 hh1 (m - m0)).2
              rwa [show w.1.1.length + (m - m0) = m by rw [w.1.2.1]; omega] at hb
            calc ∑' w : Wgood, ∫ α in cylSet w.1.1, h (gaussMap^[m] α)
                ≤ ∑' w : Wgood, Real.exp 2 * (volume (cylSet w.1.1)).toReal * ∫ x, h x ∂gaussMeasure :=
                  (Summable.of_nonneg_of_le
                    (fun w => setIntegral_nonneg (measurableSet_cylSet w.1.2.2) fun α hα => hh0 _ (by
                      cases hm' : m with
                      | zero => exact Ioo_subset_Icc_self (cylSet_subset_Ioo w.1.2.2 hα)
                      | succ k => rw [Function.iterate_succ_apply']; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩))
                    hper_w ((hsumm_w.mul_left (Real.exp 2)).mul_right _)).tsum_le_tsum hper_w
                    ((hsumm_w.mul_left (Real.exp 2)).mul_right _)
              _ = Real.exp 2 * (∫ x, h x ∂gaussMeasure) * ∑' w : Wgood, (volume (cylSet w.1.1)).toReal := by
                  rw [← tsum_mul_left]; refine tsum_congr fun _ => by ring
              _ = Real.exp 2 * (∫ x, h x ∂gaussMeasure) * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin (s0 + 1), L < (cfDigit α (j' i) : ℝ)} := by
                  congr 1
                  have hts : ∑' w : Wgood, volume (cylSet w.1.1) = volume Eprev := by
                    rw [← measure_iUnion hdisj fun w => measurableSet_cylSet w.1.2.2, ← measure_congr hae_prev]
                  rw [← ENNReal.tsum_toReal_eq fun w => volume_cylSet_ne_top w.1.2.2, hts]
                  simp only [Measure.real]
                  have hm_s0 : MeasurableSet {α : ℝ | ∀ i : Fin (s0 + 1), L < (cfDigit α (j' i) : ℝ)} := by
                    rw [show {α : ℝ | ∀ i : Fin (s0 + 1), L < (cfDigit α (j' i) : ℝ)} = ⋂ i : Fin (s0 + 1), {α : ℝ | L < (cfDigit α (j' i) : ℝ)} by ext; simp]
                    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit (j' i)))
                  rw [Measure.restrict_apply hm_s0]
                  congr 1; congr 1; ext α; simp [Eprev, and_comm]
              _ ≤ Real.exp 2 * (1 / (Real.log 2 * L)) * (Real.exp 2 / (Real.log 2 * L)) ^ (s0 + 1) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hμh (Real.exp_pos 2).le) ih measureReal_nonneg (by positivity)
              _ = (Real.exp 2 / (Real.log 2 * L)) ^ (s0 + 2) := by rw [pow_succ']; ring
  have vol_prod_ind_digit_Ioc_approx {G₁ : ℕ} (hρ_lt : gaussMixC * gaussMixRho ^ G₁ < 1) :
      ∀ (s : ℕ) (j lo hi : Fin s → ℕ),
        (∀ h0 : 0 < s, G₁ ≤ j ⟨0, h0⟩) →
        (∀ i : Fin s, lo i ≤ hi i) →
        (∀ i : ℕ, (hi' : i + 1 < s) → j ⟨i, by omega⟩ + G₁ + 1 ≤ j ⟨i + 1, hi'⟩) →
        let μh : Fin s → ℝ := fun i =>
          ∫ x, (Ioo (1 / ((hi i : ℝ) + 1)) (1 / ((lo i : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure
        (1 - gaussMixC * gaussMixRho ^ G₁) ^ s * (∏ i : Fin s, μh i) ≤
            (volume.restrict (Ioo (0 : ℝ) 1)).real
              {α | ∀ i : Fin s, lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} ∧
          (volume.restrict (Ioo (0 : ℝ) 1)).real
              {α | ∀ i : Fin s, lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} ≤
            (1 + gaussMixC * gaussMixRho ^ G₁) ^ s * (∏ i : Fin s, μh i) := by
    have hdig_Ioc_iff : ∀ (k lo hi : ℕ) (α : ℝ), α ∈ Ioo (0 : ℝ) 1 → Irrational α →
        ((lo < cfDigit α k ∧ cfDigit α k ≤ hi) ↔
          gaussMap^[k] α ∈ Ioo (1 / ((hi : ℝ) + 1)) (1 / ((lo : ℝ) + 1))) := fun k lo hi α hα hαi => by
      have ⟨ha0, _, hai⟩ := cfAlpha_irrational hα.1 hα.2 hαi k
      rw [gaussMap_iter_eq_cfAlpha α k]
      have hfl_le : (cfDigit α k : ℝ) ≤ 1 / cfAlpha α k := Nat.floor_le (by positivity)
      have hfl_lt : 1 / cfAlpha α k < (cfDigit α k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hne_nat : ∀ m : ℕ, 1 / cfAlpha α k ≠ (m : ℝ) := fun m hm => by
        have hm1 : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, Nat.cast_zero] at hm; linarith [div_pos zero_lt_one ha0]
        exact hai ⟨1 / (m : ℚ), by
          have hmp : (0 : ℝ) < m := by exact_mod_cast hm1
          push_cast; field_simp [ha0.ne', hmp.ne'] at hm ⊢; linarith⟩
      constructor
      · rintro ⟨h1, h2⟩
        have hlo' : ((lo : ℝ) + 1) < 1 / cfAlpha α k :=
          lt_of_le_of_ne ((by exact_mod_cast h1 : (lo : ℝ) + 1 ≤ cfDigit α k).trans hfl_le)
            (by have := (hne_nat (lo + 1)).symm; push_cast at this; exact this)
        have hhi' : 1 / cfAlpha α k < (hi : ℝ) + 1 :=
          hfl_lt.trans_le (by exact_mod_cast Nat.add_le_add_right h2 1)
        exact ⟨(div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ ha0).mp hhi'; linarith),
          (lt_div_iff₀ (by positivity)).mpr (by have := (lt_div_iff₀ ha0).mp hlo'; linarith)⟩
      · rintro ⟨h1, h2⟩
        have hlo' : (lo : ℝ) + 1 < 1 / cfAlpha α k :=
          (lt_div_iff₀ ha0).mpr (by have := (lt_div_iff₀ (by positivity)).mp h2; linarith)
        have hhi' : 1 / cfAlpha α k < (hi : ℝ) + 1 :=
          (div_lt_iff₀ ha0).mpr (by have := (div_lt_iff₀ (by positivity)).mp h1; linarith)
        have h1' : lo + 1 ≤ cfDigit α k := Nat.le_floor (by push_cast; linarith)
        have h2' : cfDigit α k < hi + 1 := by exact_mod_cast (hfl_le.trans_lt hhi')
        omega
    have hlast_step : ∀ (m₀ : ℕ) (E : Set ℝ),
        (∀ w : List ℕ, w.length = m₀ → (∀ d ∈ w, 1 ≤ d) →
          (∀ α ∈ cylSet w, Irrational α → α ∈ E) ∨ (∀ α ∈ cylSet w, Irrational α → α ∉ E)) →
        E ⊆ Ioo (0 : ℝ) 1 → MeasurableSet E →
        ∀ (m : ℕ), m₀ + G₁ ≤ m →
        ∀ (lo hi : ℕ), lo ≤ hi →
        let μlh := ∫ x, (Ioo (1 / ((hi : ℝ) + 1)) (1 / ((lo : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure
        (1 - gaussMixC * gaussMixRho ^ G₁) * (volume.restrict (Ioo (0 : ℝ) 1)).real E * μlh ≤
            (volume.restrict (Ioo (0 : ℝ) 1)).real (E ∩ {α | lo < cfDigit α m ∧ cfDigit α m ≤ hi}) ∧
          (volume.restrict (Ioo (0 : ℝ) 1)).real (E ∩ {α | lo < cfDigit α m ∧ cfDigit α m ≤ hi}) ≤
            (1 + gaussMixC * gaussMixRho ^ G₁) * (volume.restrict (Ioo (0 : ℝ) 1)).real E * μlh := by
      intro m₀ E hE_cyl hE_sub hm_E m hm_gap lo hi hlohi μlh
      set ρ_g := gaussMixC * gaussMixRho ^ G₁
      set c : ℝ := 1 / ((hi : ℝ) + 1)
      set d : ℝ := 1 / ((lo : ℝ) + 1)
      have hcd : c ≤ d := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hlohi 1)
      have hd1 : d ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) lo])
      let h : ℝ → ℝ := (Ioo c d).indicator (fun _ => (1 : ℝ))
      have hm_h : Measurable h := measurable_const.indicator measurableSet_Ioo
      have hh0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ h x := fun x _ => by
        dsimp [h]; by_cases hx : x ∈ Ioo c d <;> simp [Set.indicator, hx]
      have hh1 : ∀ x ∈ Icc (0 : ℝ) 1, h x ≤ 1 := fun x _ => by
        dsimp [h]; by_cases hx : x ∈ Ioo c d <;> simp [Set.indicator, hx]
      have habs_μ : ∫ x, |h x| ∂gaussMeasure = μlh := integral_congr_ae (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x hx; exact abs_of_nonneg (hh0 x (Ioo_subset_Icc_self hx)))
      let W := {w : List ℕ // w.length = m₀ ∧ ∀ k ∈ w, 1 ≤ k}
      let WE := {w : W // ∀ α ∈ cylSet w.1, Irrational α → α ∈ E}
      have hdisj : Pairwise fun u v : WE => Disjoint (cylSet u.1.1) (cylSet v.1.1) :=
        fun u v hne => cylSet_disjoint_of_ne u.1.2.2 v.1.2.2 (u.1.2.1.trans v.1.2.1.symm)
          (fun he => hne (Subtype.ext (Subtype.ext he)))
      have hae_E : E =ᵐ[volume] ⋃ w : WE, cylSet w.1.1 := by
        filter_upwards [ae_irrational_volume] with α hαi
        refine propext ⟨fun hα => ?_, fun hu => ?_⟩
        · have h01 := hE_sub hα
          let w : W := ⟨List.ofFn fun k : Fin m₀ => cfDigit α k.1, by simp,
            fun k hk => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk; exact cfDigit_pos h01.1 h01.2 hαi i.1⟩
          have hmem : α ∈ cylSet w.1 := cyl_mem_of_digits h01.1 h01.2 hαi m₀
          refine Set.mem_iUnion.mpr ⟨⟨w, ?_⟩, hmem⟩
          rcases hE_cyl w.1 w.2.1 w.2.2 with hin | hout
          · exact hin
          · exact absurd hα (hout α hmem hαi)
        · obtain ⟨w, hmem⟩ := Set.mem_iUnion.mp hu
          exact w.2 α hmem hαi
      have hsumm_w : Summable (fun w : WE => (volume (cylSet w.1.1)).toReal) :=
        ENNReal.summable_toReal (by
          rw [← measure_iUnion hdisj fun w => measurableSet_cylSet w.1.2.2, ← measure_congr hae_E]
          exact ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono hE_sub))
      have hvol_E : ∑' w : WE, (volume (cylSet w.1.1)).toReal = (volume.restrict (Ioo (0 : ℝ) 1)).real E := by
        have hts : ∑' w : WE, volume (cylSet w.1.1) = volume E := by
          rw [← measure_iUnion hdisj fun w => measurableSet_cylSet w.1.2.2, ← measure_congr hae_E]
        rw [← ENNReal.tsum_toReal_eq fun w => volume_cylSet_ne_top w.1.2.2, hts]
        simp only [Measure.real, Measure.restrict_apply hm_E, Set.inter_eq_left.mpr hE_sub]
      have hi_h : IntegrableOn (fun α => h (gaussMap^[m] α)) (Ioo (0 : ℝ) 1) volume :=
        Integrable.of_bound (hm_h.comp (measurable_gaussMap.iterate m)).aestronglyMeasurable 1 (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with α _
          dsimp [h]; by_cases hx : gaussMap^[m] α ∈ Ioo c d <;> simp [Set.indicator, hx])
      have hrew : (volume.restrict (Ioo (0 : ℝ) 1)).real (E ∩ {α | lo < cfDigit α m ∧ cfDigit α m ≤ hi}) =
          ∑' w : WE, ∫ α in cylSet w.1.1, h (gaussMap^[m] α) := by
        have hm_d : MeasurableSet {α : ℝ | lo < cfDigit α m ∧ cfDigit α m ≤ hi} :=
          (measurableSet_lt measurable_const (measurable_cfDigit m)).inter
            (measurableSet_le (measurable_cfDigit m) measurable_const)
        have h1 : (volume.restrict (Ioo (0 : ℝ) 1)).real (E ∩ {α | lo < cfDigit α m ∧ cfDigit α m ≤ hi}) =
            ∫ α in E, h (gaussMap^[m] α) := by
          rw [show ∫ α in E, h (gaussMap^[m] α) = ∫ α in Ioo (0 : ℝ) 1, E.indicator (fun α => h (gaussMap^[m] α)) α by
            rw [integral_indicator hm_E, Measure.restrict_restrict hm_E, Set.inter_eq_left.mpr hE_sub]]
          rw [show (volume.restrict (Ioo (0 : ℝ) 1)).real (E ∩ {α | lo < cfDigit α m ∧ cfDigit α m ≤ hi}) =
              ∫ α in Ioo (0 : ℝ) 1, (E ∩ {α | lo < cfDigit α m ∧ cfDigit α m ≤ hi}).indicator (fun _ => (1 : ℝ)) α by
            rw [integral_indicator (hm_E.inter hm_d), setIntegral_const, smul_eq_mul, mul_one]]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
          by_cases h1' : α ∈ E
          · rw [Set.indicator_of_mem h1']
            by_cases h2' : lo < cfDigit α m ∧ cfDigit α m ≤ hi
            · rw [Set.indicator_of_mem (show α ∈ E ∩ {α | lo < cfDigit α m ∧ cfDigit α m ≤ hi} from ⟨h1', h2'⟩)]; dsimp [h]; rw [Set.indicator_of_mem ((hdig_Ioc_iff m lo hi α hα hαi).mp h2')]
            · rw [Set.indicator_of_notMem (fun (hh : α ∈ E ∩ {α | lo < cfDigit α m ∧ cfDigit α m ≤ hi}) => h2' hh.2)]; dsimp [h]
              rw [Set.indicator_of_notMem (fun hh => h2' ((hdig_Ioc_iff m lo hi α hα hαi).mpr hh))]
          · rw [Set.indicator_of_notMem h1', Set.indicator_of_notMem (fun (hh : α ∈ E ∩ {α | lo < cfDigit α m ∧ cfDigit α m ≤ hi}) => h1' hh.1)]
        rw [h1, setIntegral_congr_set hae_E,
          integral_iUnion (fun w => measurableSet_cylSet w.1.2.2) hdisj
            (hi_h.mono_set (Set.iUnion_subset fun w => cylSet_subset_Ioo w.1.2.2))]
      have hμ_nn : 0 ≤ μlh := integral_nonneg_of_ae (by
        filter_upwards [ae_mem_Ioo_gaussMeasure] with x _
        rw [Set.indicator]; split_ifs <;> norm_num)
      have hper : ∀ w : WE,
          (1 - ρ_g) * (volume (cylSet w.1.1)).toReal * μlh ≤ ∫ α in cylSet w.1.1, h (gaussMap^[m] α) ∧
          ∫ α in cylSet w.1.1, h (gaussMap^[m] α) ≤ (1 + ρ_g) * (volume (cylSet w.1.1)).toReal * μlh := fun w => by
        have hpsi := psi_mixing_cyl_vol w.1.2.2 hm_h zero_le_one
          (fun x hx => by rw [abs_of_nonneg (hh0 x hx)]; exact hh1 x hx) (m - m₀)
        rw [show w.1.1.length + (m - m₀) = m by rw [w.1.2.1]; omega, habs_μ] at hpsi
        have hmono : gaussMixRho ^ (m - m₀) ≤ gaussMixRho ^ G₁ :=
          pow_le_pow_of_le_one gaussMixRho_pos.le gaussMixRho_lt_one.le (by omega)
        have hbd := hpsi.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono gaussMixC_pos.le) ENNReal.toReal_nonneg) hμ_nn)
        exact ⟨by linarith [(abs_le.mp hbd).1], by linarith [(abs_le.mp hbd).2]⟩
      have hsumm_i : Summable (fun w : WE => ∫ α in cylSet w.1.1, h (gaussMap^[m] α)) :=
        Summable.of_nonneg_of_le
          (fun w => setIntegral_nonneg (measurableSet_cylSet w.1.2.2) fun α _ => by
            dsimp [h]; by_cases hx : gaussMap^[m] α ∈ Ioo c d <;> simp [Set.indicator, hx])
          (fun w => (hper w).2) ((hsumm_w.mul_left (1 + ρ_g)).mul_right μlh)
      rw [hrew]
      constructor
      · calc (1 - ρ_g) * (volume.restrict (Ioo (0 : ℝ) 1)).real E * μlh
            = ∑' w : WE, (1 - ρ_g) * (volume (cylSet w.1.1)).toReal * μlh := by
              rw [← hvol_E, ← tsum_mul_left, ← tsum_mul_right]
          _ ≤ ∑' w : WE, ∫ α in cylSet w.1.1, h (gaussMap^[m] α) :=
              ((hsumm_w.mul_left (1 - ρ_g)).mul_right μlh).tsum_le_tsum (fun w => (hper w).1) hsumm_i
      · calc ∑' w : WE, ∫ α in cylSet w.1.1, h (gaussMap^[m] α)
            ≤ ∑' w : WE, (1 + ρ_g) * (volume (cylSet w.1.1)).toReal * μlh :=
              hsumm_i.tsum_le_tsum (fun w => (hper w).2) ((hsumm_w.mul_left (1 + ρ_g)).mul_right μlh)
          _ = (1 + ρ_g) * (volume.restrict (Ioo (0 : ℝ) 1)).real E * μlh := by
              rw [← hvol_E, ← tsum_mul_left, ← tsum_mul_right]
    intro s
    induction s with
    | zero => intro _ _ _ _ _ _; simp [Real.volume_Ioo]
    | succ s ih =>
        intro j lo hi hj0 hlohi hgap μh
        set ρ_g := gaussMixC * gaussMixRho ^ G₁
        have hρ0 : 0 ≤ ρ_g := by have := gaussMixC_pos; have := gaussMixRho_pos; positivity
        have hμ_nn : ∀ i, 0 ≤ μh i := fun i => integral_nonneg_of_ae (by
          filter_upwards [ae_mem_Ioo_gaussMeasure] with x _
          rw [Set.indicator]; split_ifs <;> norm_num)
        cases s with
        | zero =>
            have h := hlast_step 0 (Ioo (0 : ℝ) 1) (fun w _ hw => Or.inl fun α hα _ => cylSet_subset_Ioo hw hα)
              Subset.rfl measurableSet_Ioo (j 0) (by simpa using hj0 (Nat.zero_lt_succ 0)) (lo 0) (hi 0) (hlohi 0)
            have hvol1 : (volume.restrict (Ioo (0 : ℝ) 1)).real (Ioo (0 : ℝ) 1) = 1 := by simp [Measure.real, Real.volume_Ioo]
            have hm_0 : MeasurableSet {α : ℝ | lo 0 < cfDigit α (j 0) ∧ cfDigit α (j 0) ≤ hi 0} :=
              (measurableSet_lt measurable_const (measurable_cfDigit (j 0))).inter
                (measurableSet_le (measurable_cfDigit (j 0)) measurable_const)
            have hm_f1 : MeasurableSet {α : ℝ | ∀ i : Fin 1, lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} := by
              rw [show {α : ℝ | ∀ i : Fin 1, lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} = ⋂ i : Fin 1, {α : ℝ | lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} by ext; simp]
              exact MeasurableSet.iInter fun i =>
                (measurableSet_lt measurable_const (measurable_cfDigit (j i))).inter (measurableSet_le (measurable_cfDigit (j i)) measurable_const)
            have hset : (volume.restrict (Ioo (0 : ℝ) 1)).real (Ioo (0 : ℝ) 1 ∩ {α | lo 0 < cfDigit α (j 0) ∧ cfDigit α (j 0) ≤ hi 0}) =
                (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin 1, lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} := by
              simp only [Measure.real]
              rw [Measure.restrict_apply (measurableSet_Ioo.inter hm_0), Measure.restrict_apply hm_f1]
              congr 1; congr 1; ext α; simp [and_comm]
            rw [hvol1, mul_one, hset] at h; dsimp only [μh]; rw [Fin.prod_univ_one, pow_one, pow_one]; dsimp only at h; simpa only [mul_one] using h
        | succ s0 =>
            let j' : Fin (s0 + 1) → ℕ := fun i => j i.castSucc
            let lo' : Fin (s0 + 1) → ℕ := fun i => lo i.castSucc
            let hi' : Fin (s0 + 1) → ℕ := fun i => hi i.castSucc
            have hih := ih j' lo' hi' (fun _ => hj0 (Nat.zero_lt_succ _)) (fun i => hlohi i.castSucc)
              (fun i hi'' => hgap i (by omega))
            let Eprev : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | ∀ i : Fin (s0 + 1), lo' i < cfDigit α (j' i) ∧ cfDigit α (j' i) ≤ hi' i}
            set m₀ := j' ⟨s0, Nat.lt_succ_self s0⟩ + 1
            have hE_cyl : ∀ w : List ℕ, w.length = m₀ → (∀ d ∈ w, 1 ≤ d) →
                (∀ α ∈ cylSet w, Irrational α → α ∈ Eprev) ∨ (∀ α ∈ cylSet w, Irrational α → α ∉ Eprev) := by
              classical
              intro w hwlen hwpos
              have hi_lt : ∀ i : Fin (s0 + 1), j' i < w.length := fun i => by
                have hmono : ∀ a b : Fin (s0 + 1), a ≤ b → j' a ≤ j' b := fun a b hab => by
                  rcases eq_or_lt_of_le hab with rfl | hlt; · exact le_rfl
                  · have hstep : ∀ d : ℕ, (hd : a.1 + d < s0 + 1) → j' a ≤ j' ⟨a.1 + d, hd⟩ := fun d hd => by
                      induction d with
                      | zero => simp
                      | succ d ihd =>
                          have h1 := ihd (by omega)
                          have h2 := hgap (a.1 + d) (by omega)
                          have heq : j' ⟨a.1 + (d + 1), hd⟩ = j ⟨a.1 + d + 1, by omega⟩ := rfl
                          have heq' : j' ⟨a.1 + d, by omega⟩ = j ⟨a.1 + d, by omega⟩ := rfl
                          exact h1.trans (by rw [heq', heq]; omega)
                    exact (hstep (b.1 - a.1) (by omega)).trans_eq (congrArg j' (Fin.ext (by dsimp; omega)))
                have := hmono i ⟨s0, Nat.lt_succ_self s0⟩ (by simp [Fin.le_def]; omega)
                rw [hwlen]; dsimp [m₀]; omega
              by_cases hc : ∀ i : Fin (s0 + 1), lo' i < w[j' i]'(hi_lt i) ∧ w[j' i]'(hi_lt i) ≤ hi' i
              · left; intro α hα hαi
                have h01 := cylSet_subset_Ioo hwpos hα
                have hd := (mem_cylSet_iff_digits hwpos h01.1 h01.2 hαi).mp hα
                exact ⟨h01, fun i => by rw [hd ⟨j' i, hi_lt i⟩]; exact hc i⟩
              · right; intro α hα hαi hmem
                have h01 := cylSet_subset_Ioo hwpos hα
                have hd := (mem_cylSet_iff_digits hwpos h01.1 h01.2 hαi).mp hα
                exact hc fun i => by have := hmem.2 i; rwa [hd ⟨j' i, hi_lt i⟩] at this
            have hm_E : MeasurableSet Eprev := by
              have hrew_ep : Eprev = Ioo (0 : ℝ) 1 ∩ ⋂ i : Fin (s0 + 1), {α : ℝ | lo' i < cfDigit α (j' i) ∧ cfDigit α (j' i) ≤ hi' i} := by
                ext α; simp [Eprev]
              rw [hrew_ep]
              exact measurableSet_Ioo.inter (MeasurableSet.iInter fun i =>
                (measurableSet_lt measurable_const (measurable_cfDigit (j' i))).inter
                  (measurableSet_le (measurable_cfDigit (j' i)) measurable_const))
            have hst := hlast_step m₀ Eprev hE_cyl (fun _ h => h.1) hm_E (j ⟨s0 + 1, Nat.lt_succ_self _⟩)
              (by have := hgap s0 (by omega); dsimp [m₀, j']; omega)
              (lo ⟨s0 + 1, Nat.lt_succ_self _⟩) (hi ⟨s0 + 1, Nat.lt_succ_self _⟩) (hlohi _)
            have hE_eq : (volume.restrict (Ioo (0 : ℝ) 1)).real Eprev =
                (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin (s0 + 1), lo' i < cfDigit α (j' i) ∧ cfDigit α (j' i) ≤ hi' i} := by
              have hm_ep' : MeasurableSet {α : ℝ | ∀ i : Fin (s0 + 1), lo' i < cfDigit α (j' i) ∧ cfDigit α (j' i) ≤ hi' i} := by
                rw [show {α : ℝ | ∀ i : Fin (s0 + 1), lo' i < cfDigit α (j' i) ∧ cfDigit α (j' i) ≤ hi' i} = ⋂ i : Fin (s0 + 1), {α : ℝ | lo' i < cfDigit α (j' i) ∧ cfDigit α (j' i) ≤ hi' i} by ext; simp]
                exact MeasurableSet.iInter fun i =>
                  (measurableSet_lt measurable_const (measurable_cfDigit (j' i))).inter
                    (measurableSet_le (measurable_cfDigit (j' i)) measurable_const)
              simp only [Measure.real, Measure.restrict_apply hm_E, Set.inter_eq_left.mpr (fun (_ : ℝ) (h : _ ∈ Eprev) => h.1)]
              rw [Measure.restrict_apply hm_ep']
              congr 1; congr 1; ext α; simp [Eprev, and_comm]
            have htot_eq : (volume.restrict (Ioo (0 : ℝ) 1)).real
                  (Eprev ∩ {α | lo ⟨s0 + 1, Nat.lt_succ_self _⟩ < cfDigit α (j ⟨s0 + 1, Nat.lt_succ_self _⟩) ∧
                    cfDigit α (j ⟨s0 + 1, Nat.lt_succ_self _⟩) ≤ hi ⟨s0 + 1, Nat.lt_succ_self _⟩}) =
                (volume.restrict (Ioo (0 : ℝ) 1)).real
                  {α | ∀ i : Fin (s0 + 2), lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} := by
              have hm_last : MeasurableSet {α : ℝ | lo ⟨s0 + 1, Nat.lt_succ_self _⟩ < cfDigit α (j ⟨s0 + 1, Nat.lt_succ_self _⟩) ∧
                  cfDigit α (j ⟨s0 + 1, Nat.lt_succ_self _⟩) ≤ hi ⟨s0 + 1, Nat.lt_succ_self _⟩} :=
                (measurableSet_lt measurable_const (measurable_cfDigit _)).inter
                  (measurableSet_le (measurable_cfDigit _) measurable_const)
              have hm_tot : MeasurableSet {α : ℝ | ∀ i : Fin (s0 + 2), lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} := by
                rw [show {α : ℝ | ∀ i : Fin (s0 + 2), lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} = ⋂ i : Fin (s0 + 2), {α : ℝ | lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i} by ext; simp]
                exact MeasurableSet.iInter fun i =>
                  (measurableSet_lt measurable_const (measurable_cfDigit (j i))).inter
                    (measurableSet_le (measurable_cfDigit (j i)) measurable_const)
              simp only [Measure.real]
              rw [Measure.restrict_apply (hm_E.inter hm_last), Measure.restrict_apply hm_tot]
              congr 1; congr 1; ext α; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Eprev]
              constructor
              · rintro ⟨⟨⟨h01, hp⟩, ⟨h1, h2⟩⟩, _⟩
                refine ⟨fun i => ?_, h01⟩
                by_cases hi : i.1 < s0 + 1
                · exact hp ⟨i.1, hi⟩
                · have hie : i = ⟨s0 + 1, Nat.lt_succ_self _⟩ := Fin.ext (by have := i.2; dsimp; omega)
                  rw [hie]; exact ⟨h1, h2⟩
              · rintro ⟨hall, h01⟩
                exact ⟨⟨⟨h01, fun i => hall i.castSucc⟩, hall ⟨s0 + 1, Nat.lt_succ_self _⟩⟩, h01⟩
            rw [hE_eq, htot_eq] at hst
            have hprod_eq : ∏ i : Fin (s0 + 2), μh i = (∏ i : Fin (s0 + 1), μh i.castSucc) * μh ⟨s0 + 1, Nat.lt_succ_self _⟩ :=
              Fin.prod_univ_castSucc μh
            rw [hprod_eq, pow_succ, pow_succ]
            constructor
            · calc (1 - ρ_g) ^ (s0 + 1) * (1 - ρ_g) * ((∏ i : Fin (s0 + 1), μh i.castSucc) * μh ⟨s0 + 1, Nat.lt_succ_self _⟩)
                  = (1 - ρ_g) * ((1 - ρ_g) ^ (s0 + 1) * ∏ i : Fin (s0 + 1), μh i.castSucc) * μh ⟨s0 + 1, Nat.lt_succ_self _⟩ := by ring
                _ ≤ (1 - ρ_g) * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin (s0 + 1), lo' i < cfDigit α (j' i) ∧ cfDigit α (j' i) ≤ hi' i} *
                      μh ⟨s0 + 1, Nat.lt_succ_self _⟩ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hih.1 (by linarith)) (hμ_nn _)
                _ ≤ _ := hst.1
            · calc _ ≤ (1 + ρ_g) * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin (s0 + 1), lo' i < cfDigit α (j' i) ∧ cfDigit α (j' i) ≤ hi' i} *
                      μh ⟨s0 + 1, Nat.lt_succ_self _⟩ := hst.2
                _ ≤ (1 + ρ_g) * ((1 + ρ_g) ^ (s0 + 1) * ∏ i : Fin (s0 + 1), μh i.castSucc) * μh ⟨s0 + 1, Nat.lt_succ_self _⟩ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hih.2 (by linarith)) (hμ_nn _)
                _ = (1 + ρ_g) ^ (s0 + 1) * (1 + ρ_g) * ((∏ i : Fin (s0 + 1), μh i.castSucc) * μh ⟨s0 + 1, Nat.lt_succ_self _⟩) := by ring
  have moment_count_big_digits_le (r m : ℕ) {L : ℝ} (hL : 1 ≤ L) :
      let X : ℝ → ℝ := fun α => ∑ j ∈ Finset.range r, if L < (cfDigit α j : ℝ) then (1 : ℝ) else 0
      ∫ α in Ioo (0 : ℝ) 1, (X α) ^ m ≤
        (max 1 m : ℝ) ^ m * Real.exp ((r : ℝ) * Real.exp 2 / (Real.log 2 * L)) := by
    intro X
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpt : ∀ α : ℝ, (X α) ^ m ≤
        (max 1 m : ℝ) ^ m * ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ m),
          ∏ j ∈ S, if L < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := fun α => by
      have hpow : (X α) ^ m = ∑ f : Fin m → Fin r, ∏ a : Fin m, if L < (cfDigit α (f a).1 : ℝ) then (1 : ℝ) else 0 := by
        dsimp [X]; rw [← Fin.sum_univ_eq_sum_range (n := r) (fun j => if L < (cfDigit α j : ℝ) then (1 : ℝ) else 0)]
        exact Fintype.sum_pow (fun j : Fin r => if L < (cfDigit α j.1 : ℝ) then (1 : ℝ) else 0) m
      rw [hpow]
      let imgS : (Fin m → Fin r) → Finset ℕ := fun f => Finset.univ.image (fun a => (f a).1)
      have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin m → Fin r)),
          imgS f ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ m) := fun f _ => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, ?_⟩
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_range.mpr (f a).2
        · exact (Finset.card_image_le).trans (by simp)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      have hcardS : S.card ≤ m := (Finset.mem_filter.mp hS).2
      have hterm_eq : ∀ f ∈ Finset.univ.filter (fun f : Fin m → Fin r => imgS f = S),
          (∏ a : Fin m, if L < (cfDigit α (f a).1 : ℝ) then (1 : ℝ) else 0) =
            ∏ j ∈ S, if L < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := fun f hf => by
        have himg : imgS f = S := (Finset.mem_filter.mp hf).2
        by_cases hall : ∀ j ∈ S, L < (cfDigit α j : ℝ)
        · rw [Finset.prod_eq_one fun a _ => if_pos (hall (f a).1 (by rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a))),
            Finset.prod_eq_one fun j hj => if_pos (hall j hj)]
        · push Not at hall; obtain ⟨j₀, hj₀, hnot⟩ := hall
          have hj₀' : j₀ ∈ imgS f := himg.symm ▸ hj₀
          obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp hj₀'
          rw [Finset.prod_eq_zero (Finset.mem_univ a₀) (if_neg (by rw [ha₀]; linarith)),
            Finset.prod_eq_zero hj₀ (if_neg (by linarith))]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
      have hcard_fib : (Finset.univ.filter (fun f : Fin m → Fin r => imgS f = S)).card ≤ S.card ^ m := by
        let sub : Finset (Fin m → Fin r) := Finset.univ.filter fun f => ∀ a : Fin m, (f a).1 ∈ S
        have h1 : Finset.univ.filter (fun f : Fin m → Fin r => imgS f = S) ⊆ sub := fun f hf =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => by
            rw [← (Finset.mem_filter.mp hf).2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
        have h2 : sub.card ≤ S.card ^ m := by
          by_cases hSne : S.Nonempty
          · obtain ⟨s0, hs0⟩ := hSne
            let ψ : (Fin m → Fin r) → (Fin m → S) := fun f a =>
              if h : (f a).1 ∈ S then ⟨(f a).1, h⟩ else ⟨s0, hs0⟩
            have hinj : Set.InjOn ψ (sub : Set (Fin m → Fin r)) := fun f1 hf1 f2 hf2 heq => by
              funext a; apply Fin.ext
              have h1' := (Finset.mem_filter.mp hf1).2 a
              have h2' := (Finset.mem_filter.mp hf2).2 a
              have := congrArg (fun g : Fin m → S => (g a).1) heq
              simpa [ψ, h1', h2'] using this
            calc sub.card = (sub.image ψ).card := (Finset.card_image_of_injOn hinj).symm
              _ ≤ Fintype.card (Fin m → S) := Finset.card_le_univ _
              _ = S.card ^ m := by simp
          · rw [Finset.not_nonempty_iff_eq_empty.mp hSne] at h1 ⊢
            cases m with
            | zero => simp [sub]
            | succ k =>
                have hemp : sub = ∅ := Finset.eq_empty_of_forall_notMem fun f hf => by
                  have h0 := (Finset.mem_filter.mp hf).2 ⟨0, Nat.zero_lt_succ k⟩
                  have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
                  rw [hSe] at h0; exact Finset.notMem_empty _ h0
                have hcard0 : sub.card = 0 := by rw [hemp]; simp
                rw [hcard0]; exact Nat.zero_le _
        exact (Finset.card_le_card h1).trans h2
      have hpow_le : (S.card : ℝ) ^ m ≤ (max 1 m : ℝ) ^ m :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcardS.trans (le_max_right 1 m)) m
      exact (by exact_mod_cast hcard_fib : ((Finset.univ.filter _).card : ℝ) ≤ (S.card : ℝ) ^ m).trans hpow_le
    have hm_X : Measurable X := Finset.measurable_sum (Finset.range r) fun j _ =>
      Measurable.ite (measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j)))
        measurable_const measurable_const
    have hi_prod : ∀ S : Finset ℕ, IntegrableOn (fun α => ∏ j ∈ S, if L < (cfDigit α j : ℝ) then (1 : ℝ) else 0)
        (Ioo (0 : ℝ) 1) volume := fun S =>
      Integrable.of_bound (Finset.measurable_prod S fun j _ =>
        Measurable.ite (measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit j)))
          measurable_const measurable_const).aestronglyMeasurable 1 (Eventually.of_forall fun α => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)]
        exact Finset.prod_le_one (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num))
    have hS_bd : ∀ S : Finset ℕ, ∫ α in Ioo (0 : ℝ) 1, (∏ j ∈ S, if L < (cfDigit α j : ℝ) then (1 : ℝ) else 0) ≤
        (Real.exp 2 / (Real.log 2 * L)) ^ S.card := fun S => by
      let e := S.orderIsoOfFin rfl
      let j : Fin S.card → ℕ := fun i => (e i).1
      have hj : StrictMono j := fun a b h => e.strictMono h
      have hrew : ∫ α in Ioo (0 : ℝ) 1, (∏ k ∈ S, if L < (cfDigit α k : ℝ) then (1 : ℝ) else 0) =
          (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin S.card, L < (cfDigit α (j i) : ℝ)} := by
        have hm_s : MeasurableSet {α : ℝ | ∀ i : Fin S.card, L < (cfDigit α (j i) : ℝ)} := by
          rw [show {α : ℝ | ∀ i : Fin S.card, L < (cfDigit α (j i) : ℝ)} = ⋂ i : Fin S.card, {α : ℝ | L < (cfDigit α (j i) : ℝ)} by ext; simp]
          exact MeasurableSet.iInter fun i =>
            measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (measurable_cfDigit (j i)))
        rw [show (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin S.card, L < (cfDigit α (j i) : ℝ)} =
            ∫ α in Ioo (0 : ℝ) 1, ({α : ℝ | ∀ i : Fin S.card, L < (cfDigit α (j i) : ℝ)}).indicator (fun _ => (1 : ℝ)) α by
          rw [integral_indicator hm_s, setIntegral_const, smul_eq_mul, mul_one]]
        refine setIntegral_congr_fun measurableSet_Ioo fun α _ => ?_
        by_cases hall : ∀ k ∈ S, L < (cfDigit α k : ℝ)
        · rw [Finset.prod_eq_one fun k hk => if_pos (hall k hk),
            Set.indicator_of_mem (show α ∈ {α : ℝ | ∀ i : Fin S.card, L < (cfDigit α (j i) : ℝ)} from fun i => hall (j i) (e i).2)]
        · push Not at hall; obtain ⟨k0, hk0, hnot⟩ := hall
          let hi0 := e.symm ⟨k0, hk0⟩
          rw [Finset.prod_eq_zero hk0 (if_neg (by linarith)),
            Set.indicator_of_notMem (fun h => by
              have := h hi0; have heq : j hi0 = k0 := congrArg Subtype.val (e.apply_symm_apply ⟨k0, hk0⟩)
              rw [heq] at this; linarith)]
      rw [hrew]; exact vol_prod_ind_digits_le hL S.card j hj
    have hsum_bd : ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ m),
          (Real.exp 2 / (Real.log 2 * L)) ^ S.card ≤
        Real.exp ((r : ℝ) * Real.exp 2 / (Real.log 2 * L)) := by
      set u : ℝ := (r : ℝ) * Real.exp 2 / (Real.log 2 * L)
      have hu0 : 0 ≤ u := by positivity
      have hsplit : (Finset.range r).powerset.filter (fun S => S.card ≤ m) =
          (Finset.range (m + 1)).biUnion fun t => (Finset.range r).powersetCard t := by
        ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨fun ⟨h1, h2⟩ => ⟨S.card, by omega, h1, rfl⟩, fun ⟨t, ht, h1, h2⟩ => ⟨h1, by omega⟩⟩
      rw [hsplit, Finset.sum_biUnion fun a _ b _ hne => Finset.disjoint_left.mpr fun S h1 h2 =>
        hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)]
      calc ∑ t ∈ Finset.range (m + 1), ∑ S ∈ (Finset.range r).powersetCard t, (Real.exp 2 / (Real.log 2 * L)) ^ S.card
          = ∑ t ∈ Finset.range (m + 1), (r.choose t : ℝ) * (Real.exp 2 / (Real.log 2 * L)) ^ t :=
            Finset.sum_congr rfl fun t _ => by
              rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2],
                Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range (m + 1), u ^ t / (t.factorial : ℝ) := Finset.sum_le_sum fun t _ => by
              have hch : (r.choose t : ℝ) ≤ (r : ℝ) ^ t / (t.factorial : ℝ) := by
                rw [le_div_iff₀ (by positivity : (0 : ℝ) < t.factorial)]
                have := Nat.descFactorial_eq_factorial_mul_choose r t
                have hle : r.descFactorial t ≤ r ^ t := Nat.descFactorial_le_pow r t
                have : (t.factorial * r.choose t : ℕ) ≤ r ^ t := by omega
                exact_mod_cast (by linarith [mul_comm (r.choose t) t.factorial] : r.choose t * t.factorial ≤ r ^ t)
              calc (r.choose t : ℝ) * (Real.exp 2 / (Real.log 2 * L)) ^ t
                  ≤ ((r : ℝ) ^ t / (t.factorial : ℝ)) * (Real.exp 2 / (Real.log 2 * L)) ^ t :=
                    mul_le_mul_of_nonneg_right hch (by positivity)
                _ = u ^ t / (t.factorial : ℝ) := by dsimp [u]; rw [mul_div_assoc, mul_pow]; ring
        _ ≤ Real.exp u := Real.sum_le_exp_of_nonneg hu0 (m + 1)
    have hi_X : IntegrableOn (fun α => (X α) ^ m) (Ioo (0 : ℝ) 1) volume :=
      Integrable.of_bound (hm_X.pow_const m).aestronglyMeasurable ((r : ℝ) ^ m) (Eventually.of_forall fun α => by
        have hX0 : 0 ≤ X α := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have hXr : X α ≤ r := by
          calc X α ≤ ∑ _ ∈ Finset.range r, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
            _ = r := by simp
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hX0 m)]
        exact pow_le_pow_left₀ hX0 hXr m)
    calc ∫ α in Ioo (0 : ℝ) 1, (X α) ^ m
        ≤ ∫ α in Ioo (0 : ℝ) 1, (max 1 m : ℝ) ^ m *
            ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ m),
              ∏ j ∈ S, if L < (cfDigit α j : ℝ) then (1 : ℝ) else 0 :=
          setIntegral_mono_on hi_X ((integrable_finsetSum _ fun S _ => hi_prod S).const_mul _)
            measurableSet_Ioo fun α _ => hpt α
      _ = (max 1 m : ℝ) ^ m * ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ m),
            ∫ α in Ioo (0 : ℝ) 1, ∏ j ∈ S, if L < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := by
          rw [integral_const_mul, integral_finsetSum _ fun S _ => hi_prod S]
      _ ≤ (max 1 m : ℝ) ^ m * ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ m),
            (Real.exp 2 / (Real.log 2 * L)) ^ S.card :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => hS_bd S) (by positivity)
      _ ≤ (max 1 m : ℝ) ^ m * Real.exp ((r : ℝ) * Real.exp 2 / (Real.log 2 * L)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
  have peel_tuple_osc_bound {s T G₁ G_sep B_v n K_f : ℕ}
      (hs : 1 ≤ s) (hsT : s ≤ T) (hG₁_pos : 1 ≤ G₁) (hBv : 1 ≤ B_v) (hn : 1 ≤ n) (hKf : 1 ≤ K_f)
      (hG_sep : G₁ + 1 ≤ G_sep) (hG_pow : 2 * T * K_f ≤ 2 ^ ((G_sep - 1) / 2))
      (hG₁ : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
      (j lo hi : Fin s → ℕ) (k : Fin s → ℤ)
      (hj0 : G_sep ≤ j ⟨0, hs⟩)
      (hgap : ∀ i : ℕ, (hi' : i + 1 < s) → j ⟨i, by omega⟩ + G_sep ≤ j ⟨i + 1, hi'⟩)
      (hlohi : ∀ i, lo i ≤ hi i)
      (hk_bd : ∀ i, |k i| ≤ K_f)
      (i_last : Fin s) (hk_last : k i_last ≠ 0)
      (hk_after : ∀ i : Fin s, i_last.1 < i.1 → k i = 0)
      {Q η_p A_scale : ℝ} (hQ : 1 ≤ Q) (hηp : 0 < η_p) (hηp1 : η_p ≤ 1) (hA : 0 < A_scale) :
      let μh : Fin s → ℝ := fun i =>
        ∫ x, (Ioo (1 / ((hi i : ℝ) + 1)) (1 / ((lo i : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure
      let E_pre : Fin s → Set ℝ := fun i =>
        {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 → lo t < cfDigit α (j t) ∧ cfDigit α (j t) ≤ hi t}
      ‖∫ α in Ioo (0 : ℝ) 1,
          (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
          (∏ i : Fin s,
            (if lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i then (1 : ℝ) else 0 : ℂ) *
            eChar (k i) ((n : ℝ) * convTheta α (j i)))‖ ≤
        (∏ i ∈ Finset.univ.filter (fun i : Fin s => i_last.1 < i.1), μh i) * (128 * Q / (n : ℝ)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin s => i_last.1 < i.1),
            (∏ r ∈ Finset.univ.filter (fun r : Fin s => i.1 < r.1), μh r) *
            (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
              (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
              (1 + Real.exp 2) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real
                (E_pre i ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                  A_scale * (convQ α (j i_last) : ℝ) < (convQ α (j i - G₁) : ℝ) ^ 2 ∧
                  (convQ α (j i - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α (j i_last) : ℝ) / η_p}) +
              (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real (E_pre i)) := by
    intro μh E_pre
    have hT1 : 1 ≤ T := hs.trans hsT
    have hj_mono : ∀ a b : Fin s, a.1 ≤ b.1 → j a ≤ j b := fun a b hab => by
      have hstep : ∀ d : ℕ, (hd : a.1 + d < s) → j a ≤ j ⟨a.1 + d, hd⟩ := fun d hd => by
        induction d with
        | zero => simp
        | succ d ihd =>
            have h1 := ihd (by omega)
            have h2 := hgap (a.1 + d) (by omega)
            exact h1.trans (by
              have hidx : (⟨a.1 + d + 1, hd⟩ : Fin s) = ⟨a.1 + (d + 1), hd⟩ := rfl
              rw [← hidx]; omega)
      exact (hstep (b.1 - a.1) (by omega)).trans_eq (congrArg j (Fin.ext (by dsimp; omega)))
    have hj_gap_any : ∀ a b : Fin s, a.1 < b.1 → j a + G_sep ≤ j b := fun a b hab => by
      have h1 := hgap a.1 (by omega)
      have h2 := hj_mono ⟨a.1 + 1, by omega⟩ b (by dsimp; omega)
      exact h1.trans h2
    have hj_pos : ∀ i : Fin s, 1 ≤ j i := fun i => by
      have := hj_mono ⟨0, hs⟩ i (Nat.zero_le _); omega
    let h : Fin s → ℝ → ℝ := fun i => (Ioo (1 / ((hi i : ℝ) + 1)) (1 / ((lo i : ℝ) + 1))).indicator (fun _ => (1 : ℝ))
    have hμ_bounds : ∀ i : Fin s, 0 ≤ μh i ∧ μh i ≤ 1 := fun i => by
      have hm_h : Measurable (h i) := measurable_const.indicator measurableSet_Ioo
      have h01 : ∀ x, 0 ≤ h i x ∧ h i x ≤ 1 := fun x => by
        dsimp only [h]; rw [Set.indicator]; split_ifs <;> norm_num
      refine ⟨integral_nonneg fun x => (h01 x).1, ?_⟩
      calc μh i ≤ ∫ _, (1 : ℝ) ∂gaussMeasure := integral_mono
            (Integrable.of_bound hm_h.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]; exact (h01 x).2))
            (integrable_const 1) (fun x => (h01 x).2)
        _ = 1 := by simp
    have hdig_Ioc_iff : ∀ (i : Fin s) (α : ℝ), α ∈ Ioo (0 : ℝ) 1 → Irrational α →
        ((lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i) ↔
          gaussMap^[j i] α ∈ Ioo (1 / ((hi i : ℝ) + 1)) (1 / ((lo i : ℝ) + 1))) := fun i α hα hαi => by
      have ⟨ha0, _, hai⟩ := cfAlpha_irrational hα.1 hα.2 hαi (j i)
      rw [gaussMap_iter_eq_cfAlpha α (j i)]
      have hfl_le : (cfDigit α (j i) : ℝ) ≤ 1 / cfAlpha α (j i) := Nat.floor_le (by positivity)
      have hfl_lt : 1 / cfAlpha α (j i) < (cfDigit α (j i) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hne_nat : ∀ m : ℕ, 1 / cfAlpha α (j i) ≠ (m : ℝ) := fun m hm => by
        have hm1 : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, Nat.cast_zero] at hm; linarith [div_pos zero_lt_one ha0]
        exact hai ⟨1 / (m : ℚ), by
          have hmp : (0 : ℝ) < m := by exact_mod_cast hm1
          push_cast; field_simp [ha0.ne', hmp.ne'] at hm ⊢; linarith⟩
      constructor
      · rintro ⟨h1, h2⟩
        have hlo' : (lo i : ℝ) + 1 < 1 / cfAlpha α (j i) :=
          lt_of_le_of_ne ((by exact_mod_cast h1 : (lo i : ℝ) + 1 ≤ cfDigit α (j i)).trans hfl_le)
            (by have := (hne_nat (lo i + 1)).symm; push_cast at this; exact this)
        have hhi' : 1 / cfAlpha α (j i) < (hi i : ℝ) + 1 := hfl_lt.trans_le (by exact_mod_cast Nat.add_le_add_right h2 1)
        exact ⟨(div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ ha0).mp hhi'; linarith),
          (lt_div_iff₀ (by positivity)).mpr (by have := (lt_div_iff₀ ha0).mp hlo'; linarith)⟩
      · rintro ⟨h1, h2⟩
        have hlo' : (lo i : ℝ) + 1 < 1 / cfAlpha α (j i) := (lt_div_iff₀ ha0).mpr (by have := (lt_div_iff₀ (by positivity)).mp h2; linarith)
        have hhi' : 1 / cfAlpha α (j i) < (hi i : ℝ) + 1 := (div_lt_iff₀ ha0).mpr (by have := (div_lt_iff₀ (by positivity)).mp h1; linarith)
        have h1' : lo i + 1 ≤ cfDigit α (j i) := Nat.le_floor (by push_cast; linarith)
        have h2' : cfDigit α (j i) < hi i + 1 := by exact_mod_cast (hfl_le.trans_lt hhi')
        omega
    let S_pre : Finset (ℕ × ℤ) := (Finset.univ.filter fun t : Fin s => t.1 < i_last.1).image (fun t => (j t, k t))
    let S_all : Finset (ℕ × ℤ) := (Finset.univ.filter fun t : Fin s => t.1 ≤ i_last.1).image (fun t => (j t, k t))
    have hj_inj : Function.Injective j := fun a b heq => by
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have := hj_gap_any a b hlt; omega
      · have := hj_gap_any b a hgt; omega
    have hS_all_eq : S_all = insert (j i_last, k i_last) S_pre := by
      ext p; simp only [S_all, S_pre, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨t, hle, rfl⟩
        rcases eq_or_lt_of_le hle with heq | hlt
        · left; exact congrArg (fun x => (j x, k x)) (Fin.ext heq)
        · right; exact ⟨t, hlt, rfl⟩
      · rintro (rfl | ⟨t, hlt, rfl⟩)
        · exact ⟨i_last, le_rfl, rfl⟩
        · exact ⟨t, hlt.le, rfl⟩
    have hnot_pre : (j i_last, k i_last) ∉ S_pre := by
      simp only [S_pre, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro t hlt heq; have := hj_inj (Prod.mk.inj heq).1; rw [this] at hlt; omega
    have hΛ_bound : ∀ (m : ℕ) (w : List ℕ), j i_last ≤ m → w.length = m → (∀ d ∈ w, 1 ≤ d) →
        ((cylTuple (w.take (j i_last))).2.1 : ℝ) / 2 ≤
          |((∑ p ∈ S_all, (-1 : ℤ) ^ (p.1 + m) * p.2 * ((cylTuple (w.take p.1)).2.1 : ℤ) : ℤ) : ℝ)| := fun m w hjm hwlen hwpos => by
      rw [hS_all_eq, Finset.sum_insert hnot_pre]
      have hq_last_nn : (0 : ℝ) ≤ ((cylTuple (w.take (j i_last))).2.1 : ℝ) := Nat.cast_nonneg _
      have hmain : ((cylTuple (w.take (j i_last))).2.1 : ℝ) ≤
          |((-1 : ℝ) ^ (j i_last + m) * (k i_last : ℝ) * ((cylTuple (w.take (j i_last))).2.1 : ℝ))| := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hq_last_nn]
        have hk1 : (1 : ℝ) ≤ |(k i_last : ℝ)| := by exact_mod_cast Int.one_le_abs hk_last
        nlinarith
      have hrest : |∑ p ∈ S_pre, (-1 : ℝ) ^ (p.1 + m) * (p.2 : ℝ) * ((cylTuple (w.take p.1)).2.1 : ℝ)| ≤
          ((cylTuple (w.take (j i_last))).2.1 : ℝ) / 2 := by
        calc _ ≤ ∑ p ∈ S_pre, |(-1 : ℝ) ^ (p.1 + m) * (p.2 : ℝ) * ((cylTuple (w.take p.1)).2.1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin s => t.1 < i_last.1),
                (K_f : ℝ) * ((cylTuple (w.take (j t))).2.1 : ℝ) := by
              rw [Finset.sum_image (fun a _ b _ heq => hj_inj (Prod.mk.inj heq).1)]
              refine Finset.sum_le_sum fun t _ => ?_
              have hq_nn : (0 : ℝ) ≤ ((cylTuple (w.take (j t))).2.1 : ℝ) := Nat.cast_nonneg _
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hq_nn]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk_bd t) (Nat.cast_nonneg _)
          _ ≤ ∑ _ ∈ Finset.univ.filter (fun t : Fin s => t.1 < i_last.1),
                ((cylTuple (w.take (j i_last))).2.1 : ℝ) / (2 * (T : ℝ)) := Finset.sum_le_sum fun t ht => by
              have hlt : t.1 < i_last.1 := (Finset.mem_filter.mp ht).2
              have hgp : j t + G_sep ≤ j i_last := hj_gap_any t i_last hlt
              have hsplit : w.take (j i_last) = w.take (j t) ++ (w.take (j i_last)).drop (j t) := by
                rw [show w.take (j t) = (w.take (j i_last)).take (j t) by rw [List.take_take, Nat.min_eq_left (by omega)],
                  List.take_append_drop]
              have hq_gap : 2 ^ ((G_sep - 1) / 2) * (cylTuple (w.take (j t))).2.1 ≤ (cylTuple (w.take (j i_last))).2.1 := by
                rw [hsplit]
                exact cylTuple_q_gap_le (fun d hd => hwpos d (List.mem_of_mem_take hd))
                  (fun d hd => hwpos d (List.mem_of_mem_take (List.mem_of_mem_drop hd)))
                  ((G_sep - 1) / 2) (by
                    rw [List.length_drop, List.length_take, Nat.min_eq_left (by omega)]; omega)
              have hmul : 2 * T * K_f * (cylTuple (w.take (j t))).2.1 ≤ (cylTuple (w.take (j i_last))).2.1 :=
                (Nat.mul_le_mul_right _ hG_pow).trans hq_gap
              have hmul_r : 2 * (T : ℝ) * (K_f : ℝ) * ((cylTuple (w.take (j t))).2.1 : ℝ) ≤
                  ((cylTuple (w.take (j i_last))).2.1 : ℝ) := by exact_mod_cast hmul
              rw [le_div_iff₀ (by positivity : 0 < 2 * (T : ℝ))]; linarith
          _ = ((Finset.univ.filter (fun t : Fin s => t.1 < i_last.1)).card : ℝ) *
                (((cylTuple (w.take (j i_last))).2.1 : ℝ) / (2 * (T : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (T : ℝ) * (((cylTuple (w.take (j i_last))).2.1 : ℝ) / (2 * (T : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp; exact hsT))) (by positivity)
          _ = ((cylTuple (w.take (j i_last))).2.1 : ℝ) / 2 := by field_simp [(by positivity : (T : ℝ) ≠ 0)]
      push_cast
      have hrev := abs_sub_abs_le_abs_sub
        ((-1 : ℝ) ^ (j i_last + m) * (k i_last : ℝ) * ((cylTuple (w.take (j i_last))).2.1 : ℝ))
        (-(∑ p ∈ S_pre, (-1 : ℝ) ^ (p.1 + m) * (p.2 : ℝ) * ((cylTuple (w.take p.1)).2.1 : ℝ)))
      rw [sub_neg_eq_add, abs_neg] at hrev; linarith
    have hvar_bd : ∀ (m : ℕ) (w : List ℕ), j i_last ≤ m → w.length = m → (∀ d ∈ w, 1 ≤ d) →
        ∑ p ∈ S_all, |(p.2 : ℝ)| * ((cylTuple (w.take p.1)).2.1 : ℝ) ≤
          2 * ((T * K_f : ℕ) : ℝ) * ((cylTuple (w.take (j i_last))).2.1 : ℝ) := fun m w hjm hwlen hwpos => by
      rw [Finset.sum_image (fun a _ b _ heq => hj_inj (Prod.mk.inj heq).1)]
      calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun t : Fin s => t.1 ≤ i_last.1),
              (K_f : ℝ) * ((cylTuple (w.take (j i_last))).2.1 : ℝ) := Finset.sum_le_sum fun t ht => by
            have hle : j t ≤ j i_last := hj_mono t i_last (Finset.mem_filter.mp ht).2
            have hsplit : w.take (j i_last) = w.take (j t) ++ (w.take (j i_last)).drop (j t) := by
              rw [show w.take (j t) = (w.take (j i_last)).take (j t) by rw [List.take_take, Nat.min_eq_left hle],
                List.take_append_drop]
            have hqle : (cylTuple (w.take (j t))).2.1 ≤ (cylTuple (w.take (j i_last))).2.1 := by
              rw [hsplit]
              exact cylTuple_q_append_ge _ _ (fun d hd => hwpos d (List.mem_of_mem_take hd))
                (fun d hd => hwpos d (List.mem_of_mem_take (List.mem_of_mem_drop hd)))
            exact mul_le_mul (by exact_mod_cast hk_bd t) (by exact_mod_cast hqle) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = ((Finset.univ.filter (fun t : Fin s => t.1 ≤ i_last.1)).card : ℝ) * ((K_f : ℝ) * ((cylTuple (w.take (j i_last))).2.1 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (T : ℝ) * ((K_f : ℝ) * ((cylTuple (w.take (j i_last))).2.1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp; exact hsT))) (by positivity)
        _ ≤ 2 * ((T * K_f : ℕ) : ℝ) * ((cylTuple (w.take (j i_last))).2.1 : ℝ) := by
            push_cast
            have hnn : 0 ≤ (T : ℝ) * (K_f : ℝ) * ((cylTuple (w.take (j i_last))).2.1 : ℝ) := by positivity
            linarith
    let indD : Fin s → ℝ → ℂ := fun i α =>
      if lo i < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi i then (1 : ℝ) else 0
    have hm_indD : ∀ i : Fin s, Measurable (indD i) := fun i =>
      Measurable.ite ((measurableSet_lt measurable_const (measurable_cfDigit (j i))).inter
        (measurableSet_le (measurable_cfDigit (j i)) measurable_const)) measurable_const measurable_const
    let w_base : ℝ → ℂ := fun α =>
      (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < i_last.1), indD i α * eChar (k i) ((n : ℝ) * convTheta α (j i))
    have hphase_all : ∀ α : ℝ,
        (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 ≤ i_last.1), eChar (k i) ((n : ℝ) * convTheta α (j i))) =
          eChar 1 ((n : ℝ) * ∑ p ∈ S_all, (p.2 : ℝ) * convTheta α p.1) := fun α => by
      rw [Finset.sum_image (fun a _ b _ heq => hj_inj (Prod.mk.inj heq).1)]
      have hprod : ∀ F : Finset (Fin s),
          (∏ i ∈ F, eChar (k i) ((n : ℝ) * convTheta α (j i))) =
            eChar 1 ((n : ℝ) * ∑ i ∈ F, (k i : ℝ) * convTheta α (j i)) := fun F => by
        classical
        induction F using Finset.induction_on with
        | empty => simp [eChar]
        | insert a F' hna ihF =>
            rw [Finset.prod_insert hna, Finset.sum_insert hna, ihF,
              show eChar (k a) ((n : ℝ) * convTheta α (j a)) = eChar 1 ((n : ℝ) * ((k a : ℝ) * convTheta α (j a))) by
                simp [eChar]; ring_nf, ← eChar_add]; congr 1; ring
      exact hprod _
    have hpeel : ∀ t : ℕ, i_last.1 + 1 ≤ t → t ≤ s →
        ‖∫ α in Ioo (0 : ℝ) 1,
            (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < t), indD i α * eChar (k i) ((n : ℝ) * convTheta α (j i)))‖ ≤
          (∏ i ∈ Finset.univ.filter (fun i : Fin s => i_last.1 < i.1 ∧ i.1 < t), μh i) * (128 * Q / (n : ℝ)) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin s => i_last.1 < i.1 ∧ i.1 < t),
              (∏ r ∈ Finset.univ.filter (fun r : Fin s => i.1 < r.1 ∧ r.1 < t), μh r) *
              (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
                (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
                (1 + Real.exp 2) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real
                  (E_pre i ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                    A_scale * (convQ α (j i_last) : ℝ) < (convQ α (j i - G₁) : ℝ) ^ 2 ∧
                    (convQ α (j i - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α (j i_last) : ℝ) / η_p}) +
                (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real (E_pre i)) := by
      intro t
      induction t with
      | zero => intro h; omega
      | succ t iht =>
          intro hlo hhi
          by_cases hbase : t = i_last.1
          · subst hbase
            have hemp : (Finset.univ.filter fun i : Fin s => i_last.1 < i.1 ∧ i.1 < i_last.1 + 1) = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
            rw [hemp, Finset.prod_empty, one_mul, Finset.sum_empty, add_zero]
            let w0 : ℝ → ℂ := fun α =>
              ∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < i_last.1), indD i α
            have hm_w0 : Measurable w0 := Finset.measurable_prod _ fun i _ => hm_indD i
            have hw0_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖w0 α‖ ≤ 1 := fun α _ => by
              dsimp [w0]; rw [norm_prod]
              exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => by dsimp [indD]; split_ifs <;> norm_num
            have hw0_const : ∀ w : List ℕ, w.length = j i_last → (∀ d ∈ w, 1 ≤ d) →
                ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ α ∈ cylSet w, w0 α = c := fun w hwlen hwpos => by
              classical
              have hlt_w : ∀ i : Fin s, i.1 < i_last.1 → j i < w.length := fun i hlt => by
                have := hj_gap_any i i_last hlt; omega
              let c : ℂ := ∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < i_last.1),
                if h : j i < w.length then
                  (if lo i < w[j i]'h ∧ w[j i]'h ≤ hi i then (1 : ℝ) else 0 : ℂ) else 0
              refine ⟨c, ?_, fun α hα => ?_⟩
              · dsimp [c]; rw [norm_prod]
                exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => by split_ifs <;> norm_num
              · dsimp [w0, c]; refine Finset.prod_congr rfl fun i hi' => ?_
                have hlt := (Finset.mem_filter.mp hi').2
                have hjlt := hlt_w i hlt
                rw [dif_pos hjlt]
                rcases hα with ⟨y, hy, rfl⟩
                have hd : cfDigit (cylMap w y) (j i) = w[j i]'hjlt := by
                  simpa [List.get_eq_getElem] using (cylMap_cfAlpha_and_digits hwpos hy).2 ⟨j i, hjlt⟩
                dsimp [indD]; rw [hd]
            have hosc := osc_phase_top_kill (hj_pos i_last) (by omega : 0 < n) hQ S_pre
              (fun p hp => by
                simp only [S_pre, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                rcases hp with ⟨r, hr, rfl⟩; have := hj_gap_any r i_last hr; omega)
              (k i_last)
              (a := 1 / ((hi i_last : ℝ) + 1)) (b := 1 / ((lo i_last : ℝ) + 1))
              (by positivity) (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hlohi i_last) 1))
              ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (lo i_last)]))
              w0 hm_w0 hw0_bd hw0_const
              (fun w hwlen hwpos => by
                have h := hΛ_bound (j i_last) w le_rfl hwlen hwpos
                rw [hS_all_eq, Finset.sum_insert hnot_pre, add_comm, List.take_of_length_le hwlen.le] at h
                simpa [show (-1 : ℤ) ^ (j i_last + j i_last) = 1 by rw [← two_mul, pow_mul]; norm_num] using h)
            have heq_i : ∫ α in Ioo (0 : ℝ) 1,
                (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < i_last.1 + 1), indD i α * eChar (k i) ((n : ℝ) * convTheta α (j i))) =
                ∫ α in Ioo (0 : ℝ) 1,
                  (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * w0 α *
                  eChar 1 ((n : ℝ) * ((∑ p ∈ S_pre, (p.2 : ℝ) * convTheta α p.1) + (k i_last : ℝ) * convTheta α (j i_last))) *
                  ((Ioo (1 / ((hi i_last : ℝ) + 1)) (1 / ((lo i_last : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) (gaussMap^[j i_last] α) : ℂ) := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
              have hset : (Finset.univ.filter fun i : Fin s => i.1 < i_last.1 + 1) =
                  Finset.univ.filter fun i : Fin s => i.1 ≤ i_last.1 := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              rw [hset, Finset.prod_mul_distrib, hphase_all α, hS_all_eq, Finset.sum_insert hnot_pre, add_comm]
              have hsp : (Finset.univ.filter fun i : Fin s => i.1 ≤ i_last.1) =
                  insert i_last (Finset.univ.filter fun i : Fin s => i.1 < i_last.1) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
              rw [hsp, Finset.prod_insert (by simp)]
              have hid_eq : indD i_last α =
                  ((Ioo (1 / ((hi i_last : ℝ) + 1)) (1 / ((lo i_last : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) (gaussMap^[j i_last] α) : ℂ) := by
                dsimp [indD]
                by_cases hc : lo i_last < cfDigit α (j i_last) ∧ cfDigit α (j i_last) ≤ hi i_last
                · rw [if_pos hc, Set.indicator_of_mem ((hdig_Ioc_iff i_last α hα hαi).mp hc)]
                · rw [if_neg hc, Set.indicator_of_notMem (fun hm => hc ((hdig_Ioc_iff i_last α hα hαi).mpr hm))]
              rw [hid_eq]; dsimp [w0]; ring
            rwa [heq_i]
          ·
            have hih := iht (by omega) (by omega)
            let i₀ : Fin s := ⟨t, by omega⟩
            set m : ℕ := j i₀ - G₁
            have hgap_m : j i_last + 1 ≤ m := by
              have := hj_gap_any i_last i₀ (by dsimp [i₀]; omega); omega
            have hm_eq : m + G₁ = j i₀ := by
              have := hj_gap_any i_last i₀ (by dsimp [i₀]; omega); omega
            have hset_ins : (Finset.univ.filter fun i : Fin s => i.1 < t + 1) =
                insert i₀ (Finset.univ.filter fun i : Fin s => i.1 < t) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]; omega
            have hset_ins2 : (Finset.univ.filter fun i : Fin s => i_last.1 < i.1 ∧ i.1 < t + 1) =
                insert i₀ (Finset.univ.filter fun i : Fin s => i_last.1 < i.1 ∧ i.1 < t) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]; omega
            have hnot_i0 : i₀ ∉ Finset.univ.filter (fun i : Fin s => i.1 < t) := by simp [i₀]
            have hnot_i02 : i₀ ∉ Finset.univ.filter (fun i : Fin s => i_last.1 < i.1 ∧ i.1 < t) := by simp [i₀]
            let w_t : ℝ → ℂ := fun α =>
              (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
              ∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < t), indD i α
            have hm_wt : Measurable w_t :=
              (Measurable.ite (measurableSet_le ((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ (j i_last))) measurable_const)
                measurable_const measurable_const).mul
              (Finset.measurable_prod _ fun i _ => hm_indD i)
            have hwt_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ‖w_t α‖ ≤ 1 := fun α _ => by
              dsimp [w_t]; rw [norm_mul, norm_prod]
              exact mul_le_one₀ (by split_ifs <;> norm_num) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => by dsimp [indD]; split_ifs <;> norm_num)
            have hm_Ep : MeasurableSet (E_pre i₀) := by
              rw [show E_pre i₀ = Ioo (0 : ℝ) 1 ∩ ⋂ r : Fin s, ⋂ (_ : r.1 < i₀.1),
                  {α : ℝ | lo r < cfDigit α (j r) ∧ cfDigit α (j r) ≤ hi r} by ext; simp [E_pre]]
              exact measurableSet_Ioo.inter (MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
                (measurableSet_lt measurable_const (measurable_cfDigit (j r))).inter
                  (measurableSet_le (measurable_cfDigit (j r)) measurable_const))
            have hwt_const : ∀ w : List ℕ, w.length = m → (∀ d ∈ w, 1 ≤ d) →
                ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (∀ α ∈ cylSet w, w_t α = c) ∧
                  (c ≠ 0 → ∀ α ∈ cylSet w, Irrational α → α ∈ E_pre i₀) := fun w hwlen hwpos => by
              classical
              have hlt_w : ∀ r : Fin s, r.1 < t → j r < w.length := fun r hr => by
                have := hj_gap_any r i₀ (by dsimp [i₀]; exact hr); omega
              let c : ℂ :=
                (if ((cylTuple (w.take (j i_last))).2.1 : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                ∏ r ∈ Finset.univ.filter (fun r : Fin s => r.1 < t),
                  if h : j r < w.length then
                    (if lo r < w[j r]'h ∧ w[j r]'h ≤ hi r then (1 : ℝ) else 0 : ℂ) else 0
              refine ⟨c, ?_, fun α hα => ?_, fun hc α hα _ => ?_⟩
              · dsimp [c]; rw [norm_mul, norm_prod]
                exact mul_le_one₀ (by split_ifs <;> norm_num) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                  (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => by split_ifs <;> norm_num)
              · rcases hα with ⟨y, hy, rfl⟩
                have hq_eq : convQ (cylMap w y) (j i_last) = (cylTuple (w.take (j i_last))).2.1 := by
                  have htake : List.ofFn (fun r : Fin (j i_last) => cfDigit (cylMap w y) r.1) = w.take (j i_last) :=
                    List.ext_getElem (by simp [Nat.min_eq_left (by omega : j i_last ≤ w.length)]) fun r hr1 _ => by
                      rw [List.length_ofFn] at hr1
                      simp only [List.getElem_ofFn, List.getElem_take]
                      simpa [List.get_eq_getElem] using (cylMap_cfAlpha_and_digits hwpos hy).2 ⟨r, Nat.lt_of_lt_of_le hr1 (by omega)⟩
                  have hp := cylTuple_eq_convPair_any (cylMap w y) (j i_last)
                  rw [htake] at hp; exact (congrArg (fun p => p.2.1) hp).symm
                dsimp [w_t, c]; rw [hq_eq]; congr 1
                refine Finset.prod_congr rfl fun r hr => ?_
                have hjlt := hlt_w r (Finset.mem_filter.mp hr).2
                rw [dif_pos hjlt]
                have hd : cfDigit (cylMap w y) (j r) = w[j r]'hjlt := by
                  simpa [List.get_eq_getElem] using (cylMap_cfAlpha_and_digits hwpos hy).2 ⟨j r, hjlt⟩
                dsimp [indD]; rw [hd]
              · refine ⟨cylSet_subset_Ioo hwpos hα, fun r hr => ?_⟩
                have hjlt := hlt_w r hr
                have hrc : lo r < w[j r]'hjlt ∧ w[j r]'hjlt ≤ hi r := by
                  by_contra hnot; apply hc; dsimp [c]
                  rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩) (by rw [dif_pos hjlt, if_neg hnot])]
                  simp
                rcases hα with ⟨y, hy, rfl⟩
                have hd : cfDigit (cylMap w y) (j r) = w[j r]'hjlt := by
                  simpa [List.get_eq_getElem] using (cylMap_cfAlpha_and_digits hwpos hy).2 ⟨j r, hjlt⟩
                rwa [hd]
            have hpeel_step := peel_osc_factor_supp (m := m) (i_max := j i_last) (G₁ := G₁) (B_v := B_v) (n := n) (K_bd := T * K_f)
              (by omega) hG₁_pos hBv hn (Nat.mul_pos hT1 hKf) S_all
              (fun p hp => by
                simp only [S_all, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                rcases hp with ⟨r, hr, rfl⟩; have := hj_mono r i_last hr; omega)
              (a := 1 / ((hi i₀ : ℝ) + 1)) (b := 1 / ((lo i₀ : ℝ) + 1))
              (by positivity) (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hlohi i₀) 1))
              ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (lo i₀)]))
              hηp hηp1 hA hG₁ (E_pre i₀) hm_Ep (fun _ h => h.1) w_t hm_wt hwt_bd hwt_const
              (fun w hwlen hwpos => hΛ_bound m w (by omega) hwlen hwpos)
              (fun w hwlen hwpos => hvar_bd m w (by omega) hwlen hwpos)
            have hdecomp : ∫ α in Ioo (0 : ℝ) 1,
                (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < t + 1), indD i α * eChar (k i) ((n : ℝ) * convTheta α (j i))) =
                (μh i₀ : ℂ) * (∫ α in Ioo (0 : ℝ) 1,
                  (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                  (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < t), indD i α * eChar (k i) ((n : ℝ) * convTheta α (j i)))) +
                (∫ α in Ioo (0 : ℝ) 1,
                  w_t α * eChar 1 ((n : ℝ) * ∑ p ∈ S_all, (p.2 : ℝ) * convTheta α p.1) *
                    ((h i₀ (gaussMap^[m + G₁] α) : ℂ) - (μh i₀ : ℂ))) := by
              have hprod_ph : ∀ α : ℝ,
                  (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < t), eChar (k i) ((n : ℝ) * convTheta α (j i))) =
                    eChar 1 ((n : ℝ) * ∑ p ∈ S_all, (p.2 : ℝ) * convTheta α p.1) := fun α => by
                rw [← hphase_all α]; symm
                refine Finset.prod_subset (fun i hi' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  lt_of_le_of_lt (Finset.mem_filter.mp hi').2 (by omega)⟩) fun i hi' hnot => ?_
                have hgt : i_last.1 < i.1 := by
                  have := (Finset.mem_filter.mp hi').2
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; exact hnot
                rw [hk_after i hgt, eChar_zero]
              have hfn_eq : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)),
                  (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                  (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < t + 1), indD i α * eChar (k i) ((n : ℝ) * convTheta α (j i))) =
                  (μh i₀ : ℂ) * ((if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                    (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < t), indD i α * eChar (k i) ((n : ℝ) * convTheta α (j i)))) +
                  w_t α * eChar 1 ((n : ℝ) * ∑ p ∈ S_all, (p.2 : ℝ) * convTheta α p.1) *
                    ((h i₀ (gaussMap^[m + G₁] α) : ℂ) - (μh i₀ : ℂ)) := by
                filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi
                rw [hset_ins, Finset.prod_insert hnot_i0, hk_after i₀ (by dsimp [i₀]; omega), eChar_zero, mul_one,
                  Finset.prod_mul_distrib, hprod_ph α, hm_eq]
                have hid_eq : indD i₀ α = (h i₀ (gaussMap^[j i₀] α) : ℂ) := by
                  change (if lo i₀ < cfDigit α (j i₀) ∧ cfDigit α (j i₀) ≤ hi i₀ then (1 : ℝ) else 0 : ℂ) =
                    (((Ioo (1 / ((hi i₀ : ℝ) + 1)) (1 / ((lo i₀ : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) (gaussMap^[j i₀] α) : ℝ) : ℂ)
                  by_cases hc : lo i₀ < cfDigit α (j i₀) ∧ cfDigit α (j i₀) ≤ hi i₀
                  · rw [if_pos hc, Set.indicator_of_mem ((hdig_Ioc_iff i₀ α hα hαi).mp hc)]
                  · rw [if_neg hc, Set.indicator_of_notMem (fun hm => hc ((hdig_Ioc_iff i₀ α hα hαi).mpr hm))]
                    simp
                rw [hid_eq]; dsimp [w_t]; ring
              have hi1 : IntegrableOn (fun α => (μh i₀ : ℂ) * ((if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                  (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < t), indD i α * eChar (k i) ((n : ℝ) * convTheta α (j i))))) (Ioo (0 : ℝ) 1) volume :=
                Integrable.of_bound ((measurable_const.mul ((Measurable.ite (measurableSet_le ((measurable_of_countable (fun r : ℕ => (r : ℝ))).comp (measurable_convQ (j i_last))) measurable_const)
                  measurable_const measurable_const).mul (Finset.measurable_prod _ fun i _ => (hm_indD i).mul ((eChar_continuous (k i)).measurable.comp ((measurable_convTheta (j i)).const_mul (n : ℝ))))))).aestronglyMeasurable
                  1 (Eventually.of_forall fun α => by
                    rw [norm_mul, norm_mul, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_bounds i₀).1]
                    refine mul_le_one₀ (hμ_bounds i₀).2 (by positivity) (mul_le_one₀ (by split_ifs <;> norm_num) (by positivity)
                      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => by rw [norm_mul, eChar_norm, mul_one]; dsimp [indD]; split_ifs <;> norm_num)))
              have hi2 : IntegrableOn (fun α => w_t α * eChar 1 ((n : ℝ) * ∑ p ∈ S_all, (p.2 : ℝ) * convTheta α p.1) *
                  ((h i₀ (gaussMap^[m + G₁] α) : ℂ) - (μh i₀ : ℂ))) (Ioo (0 : ℝ) 1) volume :=
                Integrable.of_bound ((hm_wt.mul ((eChar_continuous 1).measurable.comp ((Finset.measurable_sum S_all fun p _ =>
                  (measurable_convTheta p.1).const_mul (p.2 : ℝ)).const_mul (n : ℝ)))).mul
                  ((Complex.measurable_ofReal.comp ((measurable_const.indicator measurableSet_Ioo).comp (measurable_gaussMap.iterate (m + G₁)))).sub measurable_const)).aestronglyMeasurable
                  2 (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
                        rw [norm_mul, norm_mul, eChar_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
                        have hd : |h i₀ (gaussMap^[m + G₁] α) - μh i₀| ≤ 2 :=
                          (abs_sub _ _).trans (by
                            have h01 : 0 ≤ h i₀ (gaussMap^[m + G₁] α) ∧ h i₀ (gaussMap^[m + G₁] α) ≤ 1 := by
                              dsimp only [h]; rw [Set.indicator]; split_ifs <;> norm_num
                            rw [abs_of_nonneg h01.1, abs_of_nonneg (hμ_bounds i₀).1]; linarith [h01.2, (hμ_bounds i₀).2])
                        exact (mul_le_mul (hwt_bd α hα) hd (abs_nonneg _) zero_le_one).trans_eq (one_mul 2))
              rw [integral_congr_ae hfn_eq, integral_add hi1 hi2, integral_const_mul]
            rw [hdecomp, hset_ins2, Finset.prod_insert hnot_i02, Finset.sum_insert hnot_i02]
            have htop0 : (Finset.univ.filter fun r : Fin s => i₀.1 < r.1 ∧ r.1 < t + 1) = ∅ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, i₀]; omega
            rw [htop0, Finset.prod_empty, one_mul]
            have hprod_upd : ∀ i ∈ Finset.univ.filter (fun i : Fin s => i_last.1 < i.1 ∧ i.1 < t),
                (∏ r ∈ Finset.univ.filter (fun r : Fin s => i.1 < r.1 ∧ r.1 < t + 1), μh r) =
                  μh i₀ * ∏ r ∈ Finset.univ.filter (fun r : Fin s => i.1 < r.1 ∧ r.1 < t), μh r := fun i hi' => by
              have hlt_it : i.1 < t := (Finset.mem_filter.mp hi').2.2
              have hs_eq : (Finset.univ.filter fun r : Fin s => i.1 < r.1 ∧ r.1 < t + 1) =
                  insert i₀ (Finset.univ.filter fun r : Fin s => i.1 < r.1 ∧ r.1 < t) := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]; omega
              rw [hs_eq, Finset.prod_insert (by simp [i₀])]
            have hsum_upd : ∑ i ∈ Finset.univ.filter (fun i : Fin s => i_last.1 < i.1 ∧ i.1 < t),
                  (∏ r ∈ Finset.univ.filter (fun r : Fin s => i.1 < r.1 ∧ r.1 < t + 1), μh r) *
                  (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
                    (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
                    (1 + Real.exp 2) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real
                      (E_pre i ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                        A_scale * (convQ α (j i_last) : ℝ) < (convQ α (j i - G₁) : ℝ) ^ 2 ∧
                        (convQ α (j i - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α (j i_last) : ℝ) / η_p}) +
                    (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real (E_pre i)) =
                μh i₀ * ∑ i ∈ Finset.univ.filter (fun i : Fin s => i_last.1 < i.1 ∧ i.1 < t),
                  (∏ r ∈ Finset.univ.filter (fun r : Fin s => i.1 < r.1 ∧ r.1 < t), μh r) *
                  (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
                    (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
                    (1 + Real.exp 2) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real
                      (E_pre i ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                        A_scale * (convQ α (j i_last) : ℝ) < (convQ α (j i - G₁) : ℝ) ^ 2 ∧
                        (convQ α (j i - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α (j i_last) : ℝ) / η_p}) +
                    (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real (E_pre i)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi' => by rw [hprod_upd i hi']; ring
            rw [hsum_upd]
            have h1 := mul_le_mul_of_nonneg_left hih (hμ_bounds i₀).1
            have htri := norm_add_le
              ((μh i₀ : ℂ) * ∫ α in Ioo (0 : ℝ) 1,
                (if (convQ α (j i_last) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < t), indD i α * eChar (k i) ((n : ℝ) * convTheta α (j i))))
              (∫ α in Ioo (0 : ℝ) 1, w_t α * eChar 1 ((n : ℝ) * ∑ p ∈ S_all, (p.2 : ℝ) * convTheta α p.1) *
                ((h i₀ (gaussMap^[m + G₁] α) : ℂ) - (μh i₀ : ℂ)))
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_bounds i₀).1] at htri
            linarith
    have htop := hpeel s (by omega) le_rfl
    have hf1 : (Finset.univ.filter fun i : Fin s => i.1 < s) = Finset.univ := by ext i; simp
    have hf2 : (Finset.univ.filter fun i : Fin s => i_last.1 < i.1 ∧ i.1 < s) =
        Finset.univ.filter fun i : Fin s => i_last.1 < i.1 := by ext i; simp
    have hf3 : ∀ i : Fin s, (Finset.univ.filter fun r : Fin s => i.1 < r.1 ∧ r.1 < s) =
        Finset.univ.filter fun r : Fin s => i.1 < r.1 := fun i => by ext r; simp
    simpa only [hf1, hf2, hf3] using htop
  refine ⟨fejer_exp_quad_approx, vol_prod_ind_digits_le, vol_prod_ind_digit_Ioc_approx, moment_count_big_digits_le, peel_tuple_osc_bound⟩

theorem main : H1 → H2 → OMA.R_Erdos1002_erdos_1002_R1_H1_R2.H4 := fun h1 h2 => h2 h1

end OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1
