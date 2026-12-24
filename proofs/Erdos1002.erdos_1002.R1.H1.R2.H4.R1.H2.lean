import OMAReductions.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1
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

private lemma convQ_pos : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α), ∀ j : ℕ, 0 < convQ α j := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.ostrowski_bundle.2.2.2.2.2.2.2.2.2.1
private lemma recTerm_sub_main_abs_le : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) (n j : ℕ), |recTerm α n j -
      (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
        Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))| ≤ 4 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.reciprocity_bundle.2.2.2.2.1
private lemma isProb_gaussMeasure : IsProbabilityMeasure gaussMeasure := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.1
private lemma gaussDensity_pos : ∀ {x : ℝ} (hx : 0 ≤ x), 0 < gaussDensity x := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.1
private lemma gaussDensity_le : ∀ {x : ℝ} (hx : 0 ≤ x), gaussDensity x ≤ (Real.log 2)⁻¹ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.1
private lemma gaussMixRho_pos : 0 < gaussMixRho := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMixRho_lt_one : gaussMixRho < 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma gaussMixC_pos : 0 < gaussMixC := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.gauss_map_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private instance : IsProbabilityMeasure gaussMeasure := isProb_gaussMeasure
private lemma eChar_norm : ∀ (k : ℤ) (u : ℝ), ‖eChar k u‖ = 1 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.1
private lemma eChar_add : ∀ (k : ℤ) (u v : ℝ), eChar k (u + v) = eChar k u * eChar k v := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.1
private lemma eChar_continuous : ∀ (k : ℤ), Continuous (eChar k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.fourier_tools_bundle.2.2.2.2.1
private lemma ae_irrational_Ioo : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational α := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.1
private lemma eChar_sub_norm_le : ∀ (x y : ℝ), ‖eChar 1 x - eChar 1 y‖ ≤ 2 * Real.pi * |x - y| := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.1
private lemma measurable_cfDigit : ∀ (j : ℕ), Measurable (fun α : ℝ => cfDigit α j) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.1
private lemma measurable_convQ : ∀ (k : ℕ), Measurable (fun α : ℝ => convQ α k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.2.1
private lemma measurable_convTheta : ∀ k : ℕ, Measurable (fun α : ℝ => convTheta α k) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.2.2.1
private lemma measurable_recTerm : ∀ (n j : ℕ), Measurable (fun α : ℝ => recTerm α n j) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2.tail_helpers_bundle.2.2.2.2.2.2.1
private lemma convQ_mono_le : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α) {a b : ℕ} (hab : a ≤ b), convQ α a ≤ convQ α b := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_core_bundle.2.2.2.2.2.1
private lemma mid_count_bound : ∀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hirr : Irrational α)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (R : ℕ), (((Finset.range R).filter fun m => A < (convQ α m : ℝ) ^ 2 ∧ (convQ α m : ℝ) ^ 2 < B).card : ℝ) ≤
      2 * (Real.log (B / A) / Real.log 4) + 2 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_core_bundle.2.2.2.2.2.2.2.2.2.2.2.1
private lemma khinchin_levy_sharp_pow : ∀ (p : ℕ) (hp : 1 ≤ p), Tendsto (fun n : ℕ =>
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
          ((n : ℝ) / (Real.log (n : ℝ)) ^ p < (convQ α (rLow n) : ℝ) ∨
           (convQ α (rHigh n) : ℝ) < (n : ℝ) * (Real.log (n : ℝ)) ^ p)})
      atTop (𝓝 0) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_core_bundle.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma huge_digits_prob : ∀ {δ : ℝ} (hδ : 0 < δ), ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        (⋃ j ∈ Finset.range (rLow n + 1), {α | M * Real.log (n : ℝ) < (cfDigit α j : ℝ)}) < δ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_tail_bundle.2.2.2.2.2
private lemma ae_irrational_volume : ∀ᵐ α : ℝ ∂volume, Irrational α := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_peel_bundle.2.2.1

private lemma volume_digit_eq_le : ∀ (j d : ℕ) (hd : 1 ≤ d), (volume.restrict (Ioo (0 : ℝ) 1)).real {α | cfDigit α j = d} ≤
      Real.exp 2 / (Real.log 2 * (d : ℝ) ^ 2) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_small_bundle.1
private lemma prod_one_add_sub_trunc_le : ∀ (z : ℕ → ℂ) (hz : ∀ j, ‖1 + z j‖ ≤ 1), ∀ (r T : ℕ),
      ‖(∏ j ∈ Finset.range r, (1 + z j)) -
          ∑ S ∈ (Finset.range r).powerset.filter (fun S => S.card ≤ T), ∏ j ∈ S, z j‖ ≤
        ∑ S ∈ (Finset.range r).powersetCard (T + 1), ∏ j ∈ S, ‖z j‖ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1a_bundle.1
private lemma gaussMeasure_Ioo_inv_approx : ∀ {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b), |gaussMeasure.real (Ioo (1 / b) (1 / a)) - (1 / Real.log 2) * (1 / a - 1 / b)| ≤
      (1 / (Real.log 2 * a)) * (1 / a - 1 / b) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1a_bundle.2.2.1
private lemma norm_exp_sub_exp_le_of_re_nonpos : ∀ {w₁ w₂ : ℂ} (h1 : w₁.re ≤ 0) (h2 : w₂.re ≤ 0), ‖Complex.exp w₁ - Complex.exp w₂‖ ≤ ‖w₁ - w₂‖ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1a_bundle.2.2.2.1
private lemma norm_pow_sub_pow_le : ∀ {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1), ∀ m : ℕ, ‖u ^ m - v ^ m‖ ≤ (m : ℝ) * ‖u - v‖ := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1a_bundle.2.2.2.2.1
private lemma cauchy_exponent_trunc_err : ∀ {t ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) (hεM : ε < M), |(12 / Real.pi ^ 2) *
        (∫ v in Ioo (0 : ℝ) 1,
          ∫ y in Ioo ε M, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) -
        |t| / (2 * Real.pi)| ≤
      t ^ 2 * ε + 3 / M := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1a_bundle.2.2.2.2.2.2.1
private lemma large_digits_nonsep_prob : ∀ (r G_sep : ℕ) {L : ℝ} (hL : 1 ≤ L), (volume.restrict (Ioo (0 : ℝ) 1)).real
      (⋃ j₁ ∈ Finset.range r, ⋃ d ∈ Finset.Icc 1 G_sep,
        {α | L < (cfDigit α j₁ : ℝ) ∧ L < (cfDigit α (j₁ + d) : ℝ)}) ≤
      (r : ℝ) * (G_sep : ℝ) * (Real.exp 2 / (Real.log 2 * L)) ^ 2 := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1a_bundle.2.2.2.2.2.2.2
private lemma fejer_exp_quad_approx : ∀ {A η_f : ℝ} (hη : 0 < η_f) {K_f : ℕ}
    (hKf_ge : 2 / (η_f * (min (1 / 4) (η_f / (4 * Real.pi * (|A| + 1)))) ^ 2) ≤ (K_f : ℝ)),
    let S := Finset.Icc (-((K_f - 1 : ℕ) : ℤ)) ((K_f - 1 : ℕ) : ℤ)
    let g : ℝ → ℂ := fun v => eChar 1 (A * (Int.fract v * (1 - Int.fract v))) - 1
    ∃ c : ℤ → ℂ,
      c 0 = (∫ v in (0 : ℝ)..1, g v) ∧
      (∀ k ∈ S, ‖c k‖ ≤ 2) ∧
      (∀ v : ℝ, ‖g v - ∑ k ∈ S, c k * eChar k v‖ ≤ η_f) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1b_bundle.1
private lemma vol_prod_ind_digits_le : ∀ {L : ℝ} (hL : 1 ≤ L), ∀ (s : ℕ) (j : Fin s → ℕ), StrictMono j →
      (volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin s, L < (cfDigit α (j i) : ℝ)} ≤
        (Real.exp 2 / (Real.log 2 * L)) ^ s := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1b_bundle.2.1
private lemma vol_prod_ind_digit_Ioc_approx : ∀ {G₁ : ℕ} (hρ_lt : gaussMixC * gaussMixRho ^ G₁ < 1), ∀ (s : ℕ) (j lo hi : Fin s → ℕ),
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
          (1 + gaussMixC * gaussMixRho ^ G₁) ^ s * (∏ i : Fin s, μh i) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1b_bundle.2.2.1
private lemma moment_count_big_digits_le : ∀ (r m : ℕ) {L : ℝ} (hL : 1 ≤ L),
    let X : ℝ → ℝ := fun α => ∑ j ∈ Finset.range r, if L < (cfDigit α j : ℝ) then (1 : ℝ) else 0
    ∫ α in Ioo (0 : ℝ) 1, (X α) ^ m ≤
      (max 1 m : ℝ) ^ m * Real.exp ((r : ℝ) * Real.exp 2 / (Real.log 2 * L)) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1b_bundle.2.2.2.1
private lemma peel_tuple_osc_bound : ∀ {s T G₁ G_sep B_v n K_f : ℕ}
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
            (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μh i * (volume.restrict (Ioo (0 : ℝ) 1)).real (E_pre i)) := OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.poisson_large_p1b_bundle.2.2.2.2

set_option maxHeartbeats 1600000 in
private lemma exp_prod_poisson_approx (geom_approx_int_eval : OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.H1) {t ε ρ x : ℝ} {J r_e r_o : ℕ}
    (hε : 0 < ε) (hρ : 1 < ρ) (hJ : 1 ≤ J) (hx : 2 ≤ x) (hεx : 4 ≤ ε * x)
    (hM1 : 1 ≤ ε * ρ ^ J) (hεM : ε < ε * ρ ^ J)
    (hdiff_r : (r_e : ℝ) - (r_o : ℝ) = 0 ∨ (r_e : ℝ) - (r_o : ℝ) = 1 ∨ (r_e : ℝ) - (r_o : ℝ) = -1)
    (μ_r : Fin J → ℝ)
    (hμ_nn : ∀ r, 0 ≤ μ_r r)
    (hμ_sum : ∑ r : Fin J, μ_r r ≤ 1 / (Real.log 2 * (ε * x)))
    (hμ_app : ∀ r : Fin J,
      |μ_r r - (1 / Real.log 2) * (1 / (ε * ρ ^ r.1 * x) - 1 / (ε * ρ ^ (r.1 + 1) * x))| ≤
        (1 / (Real.log 2 * (ε * x))) * (1 / (ε * ρ ^ r.1 * x) - 1 / (ε * ρ ^ (r.1 + 1) * x)) +
          2 / (Real.log 2 * (ε * x) ^ 2)) :
    let u : ℕ → ℝ := fun r => ε * ρ ^ r
    let M_hi : ℝ := u J
    let fp : ℝ → ℝ → ℂ := fun sgn y =>
      ∫ v in (0 : ℝ)..1, (eChar 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v)) - 1)
    let a_e : ℂ := ∑ r : Fin J, (μ_r r : ℂ) * fp 1 (u r.1)
    let a_o : ℂ := ∑ r : Fin J, (μ_r r : ℂ) * fp (-1) (u r.1)
    ‖(1 + a_e) ^ r_e * (1 + a_o) ^ r_o - Complex.exp (-(|t| / (2 * Real.pi)))‖ ≤
      ((r_e : ℝ) + (r_o : ℝ)) * (2 / (Real.log 2 * ε * x)) ^ 2 +
        ((r_e : ℝ) + (r_o : ℝ)) / x *
          (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) +
            4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x) +
            (1 / Real.log 2) * (|t| * (ρ - 1) * Real.log (M_hi / ε))) +
        2 / (Real.log 2 * ε * x) +
        |((r_e : ℝ) + (r_o : ℝ)) / x - 12 * Real.log 2 / Real.pi ^ 2| * (2 / (Real.log 2 * ε)) +
        (t ^ 2 * ε + 3 / M_hi) := by
  intro u M_hi fp a_e a_o
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_pos : 0 < x := by linarith
  have hfp_bd : ∀ sgn y, |sgn| = 1 → ‖fp sgn y‖ ≤ 2 := fun sgn y _ => by
    simpa [fp] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 2)
      (f := fun v => eChar 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v)) - 1)
      fun v _ => (norm_sub_le _ _).trans (by rw [eChar_norm, norm_one]; norm_num)
  have hfp_re_nn : ∀ sgn y, (fp sgn y).re ≤ 0 := fun sgn y => by
    have hi : IntervalIntegrable (fun v : ℝ => eChar 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v)) - 1) volume 0 1 :=
      (((eChar_continuous 1).comp ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))).sub continuous_const).intervalIntegrable _ _
    have hre : (fp sgn y).re = ∫ v in (0 : ℝ)..1, (Real.cos (t * sgn * (1 / 2) * y * v * (1 - v)) - 1) := by
      dsimp only [fp]; rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi]
      refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [Complex.reCLM_apply, Complex.sub_re, Complex.one_re, eChar,
        show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v) : ℝ) : ℂ) =
          ((t * sgn * (1 / 2) * y * v * (1 - v) : ℝ) : ℂ) * Complex.I by
          push_cast; field_simp [Real.pi_ne_zero],
        Complex.exp_ofReal_mul_I_re]
    rw [hre, ← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg zero_le_one fun v _ => by linarith [Real.cos_le_one (t * sgn * (1 / 2) * y * v * (1 - v))]
  have hfp_sym : ∀ y : ℝ, fp (-1) y = starRingEnd ℂ (fp 1 y) := fun y => by
    have hi : IntervalIntegrable (fun v : ℝ => eChar 1 ((t / (2 * Real.pi)) * 1 * (1 / 2) * y * v * (1 - v)) - 1) volume 0 1 :=
      (((eChar_continuous 1).comp ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))).sub continuous_const).intervalIntegrable _ _
    have h1 : starRingEnd ℂ (fp 1 y) = ∫ v in (0 : ℝ)..1, starRingEnd ℂ (eChar 1 ((t / (2 * Real.pi)) * 1 * (1 / 2) * y * v * (1 - v)) - 1) := by
      dsimp only [fp]
      exact (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hi).symm
    rw [h1]; dsimp [fp]; refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [map_sub, map_one, eChar, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, map_ofNat]
    congr 2; push_cast; ring
  have hμ_sum_1 : ∑ r : Fin J, μ_r r ≤ 1 := hμ_sum.trans ((div_le_one (by positivity)).mpr (by
    have h1 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith))
  have h1a_le1 : ∀ sgn, |sgn| = 1 → ‖1 + ∑ r : Fin J, (μ_r r : ℂ) * fp sgn (u r.1)‖ ≤ 1 := fun sgn hsgn => by
    have hrew : 1 + ∑ r : Fin J, (μ_r r : ℂ) * fp sgn (u r.1) =
        ((1 - ∑ r : Fin J, μ_r r : ℝ) : ℂ) + ∑ r : Fin J, (μ_r r : ℂ) * (1 + fp sgn (u r.1)) := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← Complex.ofReal_sum]; push_cast; ring
    have h1fp : ∀ y : ℝ, ‖1 + fp sgn y‖ ≤ 1 := fun y => by
      have hi : (1 : ℂ) + fp sgn y = ∫ v in (0 : ℝ)..1, eChar 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v)) := by
        dsimp only [fp]
        have hce : IntervalIntegrable (fun v : ℝ => eChar 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v))) volume 0 1 :=
          ((eChar_continuous 1).comp ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hce intervalIntegrable_const]
        simp
      rw [hi]
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
        (f := fun v => eChar 1 ((t / (2 * Real.pi)) * sgn * (1 / 2) * y * v * (1 - v)))
        fun v _ => (eChar_norm _ _).le
    rw [hrew]
    calc ‖_‖ ≤ ‖((1 - ∑ r : Fin J, μ_r r : ℝ) : ℂ)‖ + ∑ r : Fin J, ‖(μ_r r : ℂ) * (1 + fp sgn (u r.1))‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ (1 - ∑ r : Fin J, μ_r r) + ∑ r : Fin J, μ_r r * 1 := by
          refine add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)])
            (Finset.sum_le_sum fun r _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_nn r)]
              exact mul_le_mul_of_nonneg_left (h1fp _) (hμ_nn r))
      _ = 1 := by simp
  have ha_bd : ∀ sgn, |sgn| = 1 → ‖∑ r : Fin J, (μ_r r : ℂ) * fp sgn (u r.1)‖ ≤ 2 / (Real.log 2 * ε * x) := fun sgn hsgn => by
    calc ‖_‖ ≤ ∑ r : Fin J, ‖(μ_r r : ℂ) * fp sgn (u r.1)‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin J, μ_r r * 2 := Finset.sum_le_sum fun r _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_nn r)]
          exact mul_le_mul_of_nonneg_left (hfp_bd sgn _ hsgn) (hμ_nn r)
      _ = (∑ r : Fin J, μ_r r) * 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (Real.log 2 * (ε * x))) * 2 := mul_le_mul_of_nonneg_right hμ_sum (by norm_num)
      _ = 2 / (Real.log 2 * ε * x) := by ring
  have h1a_exp : ∀ (a : ℂ) (m : ℕ), ‖1 + a‖ ≤ 1 → a.re ≤ 0 → ‖a‖ ≤ 1 →
      ‖(1 + a) ^ m - Complex.exp ((m : ℂ) * a)‖ ≤ (m : ℝ) * ‖a‖ ^ 2 := fun a m h1a hre ha1 => by
    have hexp_le1 : ‖Complex.exp a‖ ≤ 1 := by rw [Complex.norm_exp]; exact Real.exp_le_one_iff.mpr hre
    have hdiff : ‖(1 + a) - Complex.exp a‖ ≤ ‖a‖ ^ 2 := by
      rw [show (1 + a) - Complex.exp a = -(Complex.exp a - 1 - a) by ring, norm_neg]
      exact Complex.norm_exp_sub_one_sub_id_le ha1
    rw [show Complex.exp ((m : ℂ) * a) = (Complex.exp a) ^ m by rw [← Complex.exp_nat_mul]]
    exact (norm_pow_sub_pow_le h1a hexp_le1 m).trans (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg m))
  have ha_re_le : ∀ sgn, (∑ r : Fin J, (μ_r r : ℂ) * fp sgn (u r.1)).re ≤ 0 := fun sgn => by
    rw [Complex.re_sum]
    exact Finset.sum_nonpos fun r _ => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hμ_nn r) (hfp_re_nn sgn _)
  have ha_e1 : ‖a_e‖ ≤ 1 := (ha_bd 1 (by norm_num)).trans ((div_le_one (by positivity)).mpr (by
    have h1 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith))
  have ha_sym : a_o = starRingEnd ℂ a_e := by
    dsimp [a_e, a_o]; rw [map_sum]; refine Finset.sum_congr rfl fun r _ => by
      rw [map_mul, Complex.conj_ofReal, hfp_sym]
  have hstep1 : ‖(1 + a_e) ^ r_e * (1 + a_o) ^ r_o - Complex.exp ((r_e : ℂ) * a_e + (r_o : ℂ) * a_o)‖ ≤
      ((r_e : ℝ) + (r_o : ℝ)) * (2 / (Real.log 2 * ε * x)) ^ 2 := by
    rw [Complex.exp_add]
    have h1e := h1a_exp a_e r_e (h1a_le1 1 (by norm_num)) (ha_re_le 1) ha_e1
    have h1o := h1a_exp a_o r_o (h1a_le1 (-1) (by norm_num)) (ha_re_le (-1)) (by rw [ha_sym, Complex.norm_conj]; exact ha_e1)
    have hid : (1 + a_e) ^ r_e * (1 + a_o) ^ r_o - Complex.exp ((r_e : ℂ) * a_e) * Complex.exp ((r_o : ℂ) * a_o) =
        ((1 + a_e) ^ r_e - Complex.exp ((r_e : ℂ) * a_e)) * (1 + a_o) ^ r_o +
          Complex.exp ((r_e : ℂ) * a_e) * ((1 + a_o) ^ r_o - Complex.exp ((r_o : ℂ) * a_o)) := by ring
    rw [hid]
    have hb_e := ha_bd 1 (by norm_num)
    have hb_o := ha_bd (-1) (by norm_num)
    have hne1 : ‖(1 + a_o) ^ r_o‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h1a_le1 (-1) (by norm_num))
    have hne2 : ‖Complex.exp ((r_e : ℂ) * a_e)‖ ≤ 1 := by
      rw [Complex.norm_exp]; refine Real.exp_le_one_iff.mpr ?_
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (ha_re_le 1)
    calc ‖_‖ ≤ ‖(1 + a_e) ^ r_e - Complex.exp ((r_e : ℂ) * a_e)‖ * 1 + 1 * ‖(1 + a_o) ^ r_o - Complex.exp ((r_o : ℂ) * a_o)‖ :=
          (norm_add_le _ _).trans (add_le_add (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hne1 (norm_nonneg _))
            (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hne2 (norm_nonneg _)))
      _ ≤ (r_e : ℝ) * (2 / (Real.log 2 * ε * x)) ^ 2 + (r_o : ℝ) * (2 / (Real.log 2 * ε * x)) ^ 2 := by
          linarith [h1e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb_e 2) (Nat.cast_nonneg _)),
            h1o.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb_o 2) (Nat.cast_nonneg _))]
      _ = ((r_e : ℝ) + (r_o : ℝ)) * (2 / (Real.log 2 * ε * x)) ^ 2 := by ring
  let I_val : ℂ := ∫ y in Ioo ε M_hi, fp 1 y / ((y ^ 2 : ℝ) : ℂ)
  have hI_re_eq : I_val.re = -(∫ v in (0 : ℝ)..1, ∫ y in Ioo ε M_hi, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) := by
    have hfp1_cont : Continuous (fp 1) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |t|) fun y₁ y₂ => by
        have hi : ∀ y : ℝ, IntervalIntegrable (fun v : ℝ => eChar 1 ((t / (2 * Real.pi)) * 1 * (1 / 2) * y * v * (1 - v)) - 1) volume 0 1 :=
          fun y => (((eChar_continuous 1).comp ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))).sub continuous_const).intervalIntegrable _ _
        rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal |t| (abs_nonneg t)]
        dsimp only [fp]; rw [← intervalIntegral.integral_sub (hi y₁) (hi y₂)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := |t| * |y₁ - y₂|) fun v hv => ?_).trans_eq (by simp)
        rw [Set.uIoc_of_le zero_le_one] at hv; rw [sub_sub_sub_cancel_right]
        have h1 := eChar_sub_norm_le ((t / (2 * Real.pi)) * 1 * (1 / 2) * y₁ * v * (1 - v))
          ((t / (2 * Real.pi)) * 1 * (1 / 2) * y₂ * v * (1 - v))
        rw [show (t / (2 * Real.pi)) * 1 * (1 / 2) * y₁ * v * (1 - v) -
            (t / (2 * Real.pi)) * 1 * (1 / 2) * y₂ * v * (1 - v) =
            (t / (2 * Real.pi)) * (1 / 2) * (y₁ - y₂) * (v * (1 - v)) by ring,
          abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi),
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (mul_nonneg hv.1.le (by linarith [hv.2]))] at h1
        have hq : v * (1 - v) ≤ 1 := by nlinarith [hv.1, hv.2]
        exact (h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity))).trans (by
          rw [show 2 * Real.pi * (|t| / (2 * Real.pi) * (1 / 2) * |y₁ - y₂| * 1) = |t| / 2 * |y₁ - y₂| by field_simp [Real.pi_ne_zero]]
          nlinarith [abs_nonneg t, abs_nonneg (y₁ - y₂)])).continuous
    have hi_I : IntegrableOn (fun y : ℝ => fp 1 y / ((y ^ 2 : ℝ) : ℂ)) (Ioo ε M_hi) volume :=
      Integrable.of_bound (hfp1_cont.measurable.div (Complex.measurable_ofReal.comp (measurable_id.pow_const 2))).aestronglyMeasurable
        (2 / ε ^ 2) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos (hε.trans hy.1))]
          exact div_le_div₀ (by norm_num) (hfp_bd 1 y (by norm_num)) (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hy.1.le 2))
    have hre_y : ∀ y : ℝ, (fp 1 y).re = -(∫ v in Ioo (0 : ℝ) 1, (1 - Real.cos (t * v * (1 - v) * y / 2))) := fun y => by
      have hi : IntervalIntegrable (fun v : ℝ => eChar 1 ((t / (2 * Real.pi)) * 1 * (1 / 2) * y * v * (1 - v)) - 1) volume 0 1 :=
        (((eChar_continuous 1).comp ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))).sub continuous_const).intervalIntegrable _ _
      dsimp only [fp]; rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hi,
        intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
      simp only [Complex.reCLM_apply, Complex.sub_re, Complex.one_re, eChar,
        show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * (((t / (2 * Real.pi)) * 1 * (1 / 2) * y * v * (1 - v) : ℝ) : ℂ) =
          ((t * v * (1 - v) * y / 2 : ℝ) : ℂ) * Complex.I by push_cast; field_simp [Real.pi_ne_zero],
        Complex.exp_ofReal_mul_I_re]; ring
    have hprod : Integrable (fun p : ℝ × ℝ => (1 - Real.cos (t * p.2 * (1 - p.2) * p.1 / 2)) / p.1 ^ 2)
        ((volume.restrict (Ioo ε M_hi)).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      Integrable.of_bound
        (((continuous_const.sub (Real.continuous_cos.comp
          ((((continuous_const.mul continuous_snd).mul (continuous_const.sub continuous_snd)).mul continuous_fst).div_const 2))).measurable).div
          (measurable_fst.pow_const 2)).aestronglyMeasurable
        (2 / ε ^ 2) (by
          have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioo ε M_hi)).prod (volume.restrict (Ioo (0 : ℝ) 1))),
              p ∈ Ioo ε M_hi ×ˢ Ioo (0 : ℝ) 1 := by
            rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
          filter_upwards [hmem] with p hp
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [Real.cos_le_one (t * p.2 * (1 - p.2) * p.1 / 2)]) (sq_nonneg _))]
          exact div_le_div₀ (by norm_num) (by linarith [Real.neg_one_le_cos (t * p.2 * (1 - p.2) * p.1 / 2)])
            (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hp.1.1.le 2))
    dsimp only [I_val]; rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi_I]
    have hrew : (∫ y in Ioo ε M_hi, Complex.reCLM (fp 1 y / ((y ^ 2 : ℝ) : ℂ))) =
        -(∫ y in Ioo ε M_hi, ∫ v in Ioo (0 : ℝ) 1, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) := by
      rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
      rw [Complex.reCLM_apply, show fp 1 y / ((y ^ 2 : ℝ) : ℂ) = (((1 / y ^ 2 : ℝ) : ℂ) * fp 1 y) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_y y,
        show (∫ v in Ioo (0 : ℝ) 1, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) =
          (1 / y ^ 2) * ∫ v in Ioo (0 : ℝ) 1, (1 - Real.cos (t * v * (1 - v) * y / 2)) by
          rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring]
      ring
    rw [hrew, MeasureTheory.integral_integral_swap hprod, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hI_re_nonpos : I_val.re ≤ 0 := by
    rw [hI_re_eq]
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg zero_le_one fun v _ =>
      setIntegral_nonneg measurableSet_Ioo fun y _ => div_nonneg (by linarith [Real.cos_le_one (t * v * (1 - v) * y / 2)]) (sq_nonneg _))
  have hstep2 : ‖Complex.exp ((r_e : ℂ) * a_e + (r_o : ℂ) * a_o) - Complex.exp (-(|t| / (2 * Real.pi)))‖ ≤
      ‖((r_e : ℂ) * a_e + (r_o : ℂ) * a_o) - (-((|t| / (2 * Real.pi) : ℝ) : ℂ))‖ := by
    have hre_nat : ∀ (m : ℕ) (z : ℂ), ((m : ℂ) * z).re = (m : ℝ) * z.re := fun m z => by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    have hae_le : a_e.re ≤ 0 := ha_re_le 1
    have hao_le : a_o.re ≤ 0 := ha_re_le (-1)
    have hw1 : ((r_e : ℂ) * a_e + (r_o : ℂ) * a_o).re ≤ 0 := by
      rw [Complex.add_re, hre_nat, hre_nat]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r_e) hae_le)
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r_o) hao_le)
    have hw2 : (-((|t| / (2 * Real.pi) : ℝ) : ℂ)).re ≤ 0 := by
      rw [Complex.neg_re, Complex.ofReal_re]; exact neg_nonpos.mpr (by positivity)
    have h := norm_exp_sub_exp_le_of_re_nonpos hw1 hw2
    have hc : -((|t| / (2 * Real.pi) : ℝ) : ℂ) = -((((|t| : ℝ) : ℂ)) / (2 * (Real.pi : ℂ))) := by push_cast; rfl
    simpa only [hc] using h
  have ha_app : ‖a_e - (1 / (Real.log 2 * x) : ℂ) * I_val‖ ≤
      (1 / x) * (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) +
        4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x) +
        (1 / Real.log 2) * (|t| * (ρ - 1) * Real.log (M_hi / ε))) := by
    let b_e : ℂ := ((1 / (Real.log 2 * x) : ℝ) : ℂ) * ∑ r : Fin J, ((1 / u r.1 - 1 / u (r.1 + 1) : ℝ) : ℂ) * fp 1 (u r.1)
    have ht1 : ‖a_e - b_e‖ ≤ (1 / x) * (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) +
        4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x)) := by
      dsimp [a_e, b_e]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hterm : ∀ r : Fin J, ‖(μ_r r : ℂ) * fp 1 (u r.1) - ((1 / (Real.log 2 * x) : ℝ) : ℂ) * (((1 / u r.1 - 1 / u (r.1 + 1) : ℝ) : ℂ) * fp 1 (u r.1))‖ ≤
          2 * ((1 / (Real.log 2 * (ε * x))) * (1 / (u r.1 * x) - 1 / (u (r.1 + 1) * x)) + 2 / (Real.log 2 * (ε * x) ^ 2)) := fun r => by
        have hrew : (μ_r r : ℂ) * fp 1 (u r.1) - ((1 / (Real.log 2 * x) : ℝ) : ℂ) * (((1 / u r.1 - 1 / u (r.1 + 1) : ℝ) : ℂ) * fp 1 (u r.1)) =
            ((μ_r r - (1 / Real.log 2) * (1 / (u r.1 * x) - 1 / (u (r.1 + 1) * x)) : ℝ) : ℂ) * fp 1 (u r.1) := by
          push_cast
          have hu0 : u r.1 ≠ 0 := (mul_pos hε (pow_pos (by linarith : 0 < ρ) r.1)).ne'
          have hu1 : u (r.1 + 1) ≠ 0 := (mul_pos hε (pow_pos (by linarith : 0 < ρ) (r.1 + 1))).ne'
          have hlog_ne : Real.log 2 ≠ 0 := hlog2.ne'
          have hx_ne : x ≠ 0 := hx_pos.ne'
          have heq : (1 / (Real.log 2 * x)) * (1 / u r.1 - 1 / u (r.1 + 1)) =
              (1 / Real.log 2) * (1 / (u r.1 * x) - 1 / (u (r.1 + 1) * x)) := by
            field_simp [hlog_ne, hx_ne, hu0, hu1]
          have hlog_c : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog_ne
          have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_ne
          have hu0_c : (u r.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0
          have hu1_c : (u (r.1 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu1
          rw [← mul_assoc, ← Complex.ofReal_mul, ← sub_mul]
          congr 1; push_cast; field_simp [hlog_c, hx_c, hu0_c, hu1_c]
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (hμ_app r) (hfp_bd 1 _ (by norm_num)) (norm_nonneg _) (by
          have h1 : u r.1 ≤ u (r.1 + 1) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ.le (Nat.le_succ _)) hε.le
          have h2 : 1 / (u (r.1 + 1) * x) ≤ 1 / (u r.1 * x) :=
            one_div_le_one_div_of_le (mul_pos (mul_pos hε (pow_pos (by linarith) _)) hx_pos) (mul_le_mul_of_nonneg_right h1 hx_pos.le)
          have := sub_nonneg.mpr h2; positivity)).trans_eq (by ring)
      have htel : ∑ r : Fin J, (1 / (u r.1 * x) - 1 / (u (r.1 + 1) * x)) ≤ 1 / (ε * x) := by
        rw [Fin.sum_univ_eq_sum_range (fun r => 1 / (u r * x) - 1 / (u (r + 1) * x))]
        have ht : ∀ k : ℕ, ∑ r ∈ Finset.range k, (1 / (u r * x) - 1 / (u (r + 1) * x)) = 1 / (u 0 * x) - 1 / (u k * x) := fun k => by
          induction k with
          | zero => simp
          | succ k ihk => rw [Finset.sum_range_succ, ihk]; ring
        rw [ht J]; simp only [u, pow_zero, mul_one]
        linarith [div_pos zero_lt_one (mul_pos (mul_pos hε (pow_pos (by linarith : 0 < ρ) J)) hx_pos)]
      calc ‖_‖ ≤ ∑ r : Fin J, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ r : Fin J, 2 * ((1 / (Real.log 2 * (ε * x))) * (1 / (u r.1 * x) - 1 / (u (r.1 + 1) * x)) + 2 / (Real.log 2 * (ε * x) ^ 2)) :=
            Finset.sum_le_sum fun r _ => hterm r
        _ = 2 * (1 / (Real.log 2 * (ε * x))) * (∑ r : Fin J, (1 / (u r.1 * x) - 1 / (u (r.1 + 1) * x))) +
              (J : ℝ) * (4 / (Real.log 2 * (ε * x) ^ 2)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ 2 * (1 / (Real.log 2 * (ε * x))) * (1 / (ε * x)) + (J : ℝ) * (4 / (Real.log 2 * (ε * x) ^ 2)) := by gcongr
        _ ≤ _ := by
            have h1 : 1 / (ε * x) ≤ 1 / (Real.log 2 * ε * x) :=
              one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.log_two_lt_d9, mul_pos hε hx_pos])
            have h2 : (1 / x) * (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) +
                4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x)) =
                2 * (1 / (Real.log 2 * (ε * x))) * (1 / (Real.log 2 * ε * x)) +
                  (J : ℝ) * (4 / (Real.log 2 * (ε * x) ^ 2)) := by field_simp [hx_pos.ne', hlog2.ne', hε.ne']
            rw [h2]; gcongr
    have ht2 : ‖b_e - (1 / (Real.log 2 * x) : ℂ) * I_val‖ ≤ (1 / x) * ((1 / Real.log 2) * (|t| * (ρ - 1) * Real.log (M_hi / ε))) := by
      have hg := geom_approx_int_eval (t := t) hε hρ hJ 1 (by norm_num)
      dsimp [b_e, I_val]
      rw [show (1 / (Real.log 2 * x) : ℂ) = ((1 / (Real.log 2 * x) : ℝ) : ℂ) by push_cast; rfl,
        ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hg' : ‖∑ r ∈ Finset.range J, ((1 / u r - 1 / u (r + 1) : ℝ) : ℂ) * fp 1 (u r) -
          ∫ y in Ioo ε M_hi, fp 1 y / ((y ^ 2 : ℝ) : ℂ)‖ ≤ |t| * (ρ - 1) * Real.log (M_hi / ε) := hg
      have hsum_eq : (∑ r : Fin J, ((1 / u r.1 - 1 / u (r.1 + 1) : ℝ) : ℂ) * fp 1 (u r.1)) =
          ∑ r ∈ Finset.range J, ((1 / u r - 1 / u (r + 1) : ℝ) : ℂ) * fp 1 (u r) :=
        Fin.sum_univ_eq_sum_range (fun r => ((1 / u r - 1 / u (r + 1) : ℝ) : ℂ) * fp 1 (u r)) J
      rw [hsum_eq]
      calc (1 / (Real.log 2 * x)) * ‖∑ r ∈ Finset.range J, ((1 / u r - 1 / u (r + 1) : ℝ) : ℂ) * fp 1 (u r) -
              ∫ y in Ioo ε M_hi, fp 1 y / ((y ^ 2 : ℝ) : ℂ)‖
          ≤ (1 / (Real.log 2 * x)) * (|t| * (ρ - 1) * Real.log (M_hi / ε)) :=
            mul_le_mul_of_nonneg_left hg' (by positivity)
        _ = (1 / x) * ((1 / Real.log 2) * (|t| * (ρ - 1) * Real.log (M_hi / ε))) := by ring
    exact (norm_sub_le_norm_sub_add_norm_sub a_e b_e _).trans (by
      have := add_le_add ht1 ht2; linarith)
  have hcomb : ‖((r_e : ℂ) * a_e + (r_o : ℂ) * a_o) - (-((|t| / (2 * Real.pi) : ℝ) : ℂ))‖ ≤
      ((r_e : ℝ) + (r_o : ℝ)) / x *
        (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) +
          4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x) +
          (1 / Real.log 2) * (|t| * (ρ - 1) * Real.log (M_hi / ε))) +
      2 / (Real.log 2 * ε * x) +
      |((r_e : ℝ) + (r_o : ℝ)) / x - 12 * Real.log 2 / Real.pi ^ 2| * (2 / (Real.log 2 * ε)) +
      (t ^ 2 * ε + 3 / M_hi) := by
    have hre_im : (r_e : ℂ) * a_e + (r_o : ℂ) * a_o =
        (((r_e : ℝ) + (r_o : ℝ)) * a_e.re : ℂ) + (((r_e : ℝ) - (r_o : ℝ)) * a_e.im : ℂ) * Complex.I := by
      rw [ha_sym]; apply Complex.ext <;> simp <;> ring
    have hI_bd : |I_val.re| ≤ 2 / ε := by
      refine (Complex.abs_re_le_norm I_val).trans ?_
      dsimp [I_val]
      have h1 : ∫ y in Ioo ε M_hi, ‖fp 1 y / ((y ^ 2 : ℝ) : ℂ)‖ ≤ ∫ y in Ioi ε, (2 * y ^ (-2 : ℝ)) := by
        calc _ ≤ ∫ y in Ioo ε M_hi, (2 * y ^ (-2 : ℝ)) :=
                setIntegral_mono_on (Integrable.of_bound
                  (by
                    have hfp_lip1 : ∀ y₁ y₂ : ℝ, ‖fp 1 y₁ - fp 1 y₂‖ ≤ |t| * |y₁ - y₂| := fun y₁ y₂ => by
                      have hi : ∀ y : ℝ, IntervalIntegrable (fun v : ℝ => eChar 1 ((t / (2 * Real.pi)) * 1 * (1 / 2) * y * v * (1 - v)) - 1) volume 0 1 :=
                        fun y => (((eChar_continuous 1).comp ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))).sub continuous_const).intervalIntegrable _ _
                      dsimp only [fp]; rw [← intervalIntegral.integral_sub (hi y₁) (hi y₂)]
                      refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := |t| * |y₁ - y₂|) fun v hv => ?_).trans_eq (by simp)
                      rw [Set.uIoc_of_le zero_le_one] at hv; rw [sub_sub_sub_cancel_right]
                      have h1' := eChar_sub_norm_le ((t / (2 * Real.pi)) * 1 * (1 / 2) * y₁ * v * (1 - v))
                        ((t / (2 * Real.pi)) * 1 * (1 / 2) * y₂ * v * (1 - v))
                      rw [show (t / (2 * Real.pi)) * 1 * (1 / 2) * y₁ * v * (1 - v) -
                          (t / (2 * Real.pi)) * 1 * (1 / 2) * y₂ * v * (1 - v) =
                          (t / (2 * Real.pi)) * (1 / 2) * (y₁ - y₂) * (v * (1 - v)) by ring,
                        abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi),
                        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                        abs_of_nonneg (mul_nonneg hv.1.le (by linarith [hv.2]))] at h1'
                      have hq : v * (1 - v) ≤ 1 := by nlinarith [hv.1, hv.2]
                      exact (h1'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity))).trans (by
                        rw [show 2 * Real.pi * (|t| / (2 * Real.pi) * (1 / 2) * |y₁ - y₂| * 1) = |t| / 2 * |y₁ - y₂| by field_simp [Real.pi_ne_zero]]
                        nlinarith [abs_nonneg t, abs_nonneg (y₁ - y₂)])
                    have hc : Continuous (fp 1) :=
                      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |t|) fun y₁ y₂ => by
                        simpa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal |t| (abs_nonneg t)] using hfp_lip1 y₁ y₂).continuous
                    exact (hc.measurable.div (Complex.measurable_ofReal.comp (measurable_id.pow_const 2))).aestronglyMeasurable)
                  (2 / ε ^ 2) (by
                    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
                    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos (hε.trans hy.1))]
                    exact div_le_div₀ (by norm_num) (hfp_bd 1 y (by norm_num)) (sq_pos_of_pos hε) (pow_le_pow_left₀ hε.le hy.1.le 2))).norm
                  (IntegrableOn.mono_set ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε).const_mul 2) fun _ hy => hy.1)
                measurableSet_Ioo fun y hy => by
                  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos (hε.trans hy.1)),
                    show y ^ (-2 : ℝ) = (y ^ 2)⁻¹ by rw [Real.rpow_neg (hε.trans hy.1).le]; norm_cast]
                  exact (div_le_div_of_nonneg_right (hfp_bd 1 y (by norm_num)) (sq_nonneg _)).trans_eq (by ring)
          _ ≤ ∫ y in Ioi ε, (2 * y ^ (-2 : ℝ)) := setIntegral_mono_set
                ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε).const_mul 2)
                (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
                    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hε.trans hy.out).le _))
                (Eventually.of_forall fun _ hy => hy.1)
      have h2 : ∫ y in Ioi ε, (2 * y ^ (-2 : ℝ)) = 2 / ε := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hε]; norm_num; rw [Real.rpow_neg_one]; ring
      exact (norm_integral_le_integral_norm _).trans (h1.trans_eq h2)
    have hre_app : |a_e.re - (1 / (Real.log 2 * x)) * I_val.re| ≤
        (1 / x) * (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) +
          4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x) +
          (1 / Real.log 2) * (|t| * (ρ - 1) * Real.log (M_hi / ε))) := by
      have := (Complex.abs_re_le_norm (a_e - (1 / (Real.log 2 * x) : ℂ) * I_val)).trans ha_app
      rw [Complex.sub_re, show ((1 / (Real.log 2 * x) : ℂ) * I_val).re = (1 / (Real.log 2 * x)) * I_val.re by
        rw [show (1 / (Real.log 2 * x) : ℂ) = ((1 / (Real.log 2 * x) : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]] at this
      exact this
    have him_bd : |((r_e : ℝ) - (r_o : ℝ)) * a_e.im| ≤ 2 / (Real.log 2 * ε * x) := by
      have hro1 : |(r_e : ℝ) - (r_o : ℝ)| ≤ 1 := by rcases hdiff_r with h | h | h <;> rw [h] <;> norm_num
      rw [abs_mul]
      exact (mul_le_mul hro1 ((Complex.abs_im_le_norm a_e).trans (ha_bd 1 (by norm_num))) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hre_trunc : |(12 * Real.log 2 / Real.pi ^ 2) * ((1 / Real.log 2) * I_val.re) - (-(|t| / (2 * Real.pi)))| ≤
        t ^ 2 * ε + 3 / M_hi := by
      have hsimp : (12 * Real.log 2 / Real.pi ^ 2) * ((1 / Real.log 2) * I_val.re) - (-(|t| / (2 * Real.pi))) =
          -((12 / Real.pi ^ 2) * (∫ v in Ioo (0 : ℝ) 1, ∫ y in Ioo ε M_hi, (1 - Real.cos (t * v * (1 - v) * y / 2)) / y ^ 2) - |t| / (2 * Real.pi)) := by
        rw [hI_re_eq, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        field_simp [hlog2.ne']; ring
      rw [hsimp, abs_neg]
      exact cauchy_exponent_trunc_err hε hM1 hεM
    rw [hre_im]
    calc ‖(((r_e : ℝ) + (r_o : ℝ)) * a_e.re : ℂ) + (((r_e : ℝ) - (r_o : ℝ)) * a_e.im : ℂ) * Complex.I - (-((|t| / (2 * Real.pi) : ℝ) : ℂ))‖
        = ‖((((r_e : ℝ) + (r_o : ℝ)) * a_e.re + |t| / (2 * Real.pi) : ℝ) : ℂ) + (((r_e : ℝ) - (r_o : ℝ)) * a_e.im : ℂ) * Complex.I‖ := by
          congr 1; push_cast; ring
      _ ≤ |((r_e : ℝ) + (r_o : ℝ)) * a_e.re + |t| / (2 * Real.pi)| + |((r_e : ℝ) - (r_o : ℝ)) * a_e.im| := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [Complex.norm_real, Real.norm_eq_abs]
          · rw [norm_mul, Complex.norm_I, mul_one,
                show ((((r_e : ℝ) : ℂ) - ((r_o : ℝ) : ℂ)) * (a_e.im : ℂ)) = ((((r_e : ℝ) - (r_o : ℝ)) * a_e.im : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (((r_e : ℝ) + (r_o : ℝ)) * |a_e.re - (1 / (Real.log 2 * x)) * I_val.re| +
            |((r_e : ℝ) + (r_o : ℝ)) / x - 12 * Real.log 2 / Real.pi ^ 2| * |(1 / Real.log 2) * I_val.re| +
            |(12 * Real.log 2 / Real.pi ^ 2) * ((1 / Real.log 2) * I_val.re) - (-(|t| / (2 * Real.pi)))|) +
            |((r_e : ℝ) - (r_o : ℝ)) * a_e.im| := by
          refine add_le_add ?_ le_rfl
          have hsp : ((r_e : ℝ) + (r_o : ℝ)) * a_e.re + |t| / (2 * Real.pi) =
              ((r_e : ℝ) + (r_o : ℝ)) * (a_e.re - (1 / (Real.log 2 * x)) * I_val.re) +
              (((r_e : ℝ) + (r_o : ℝ)) / x - 12 * Real.log 2 / Real.pi ^ 2) * ((1 / Real.log 2) * I_val.re) +
              ((12 * Real.log 2 / Real.pi ^ 2) * ((1 / Real.log 2) * I_val.re) - (-(|t| / (2 * Real.pi)))) := by
            field_simp [hx_pos.ne', hlog2.ne']; ring
          rw [hsp]
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            (by rw [abs_mul, abs_of_nonneg (by positivity)]) (by rw [abs_mul]))) le_rfl)
      _ ≤ ((r_e : ℝ) + (r_o : ℝ)) / x *
            (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) +
              4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x) +
              (1 / Real.log 2) * (|t| * (ρ - 1) * Real.log (M_hi / ε))) +
          2 / (Real.log 2 * ε * x) +
          |((r_e : ℝ) + (r_o : ℝ)) / x - 12 * Real.log 2 / Real.pi ^ 2| * (2 / (Real.log 2 * ε)) +
          (t ^ 2 * ε + 3 / M_hi) := by
          have h1 := mul_le_mul_of_nonneg_left hre_app (by positivity : 0 ≤ (r_e : ℝ) + (r_o : ℝ))
          have h2 : |((r_e : ℝ) + (r_o : ℝ)) / x - 12 * Real.log 2 / Real.pi ^ 2| * |(1 / Real.log 2) * I_val.re| ≤
              |((r_e : ℝ) + (r_o : ℝ)) / x - 12 * Real.log 2 / Real.pi ^ 2| * (2 / (Real.log 2 * ε)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [abs_mul, abs_of_pos (by positivity)]
            exact (mul_le_mul_of_nonneg_left hI_bd (by positivity)).trans_eq (by ring)
          have hrew : ((r_e : ℝ) + (r_o : ℝ)) * ((1 / x) * (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) +
              4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x) +
              (1 / Real.log 2) * (|t| * (ρ - 1) * Real.log (M_hi / ε)))) =
              ((r_e : ℝ) + (r_o : ℝ)) / x * (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) +
                4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x) +
                (1 / Real.log 2) * (|t| * (ρ - 1) * Real.log (M_hi / ε))) := by ring
          linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp ((r_e : ℂ) * a_e + (r_o : ℂ) * a_o)) _).trans (by linarith)

private lemma sum_inv_Icc_le_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ d ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (d : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
  induction b with
  | zero => omega
  | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; simp
      · have hab' : a ≤ b := by omega
        have hsp : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have hstep : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ) := by
          rw [← Real.log_div (by positivity) hbp.ne']
          have h1 : 1 - (b : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
            have := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < (b + 1 : ℕ)) hbp)
            rwa [inv_div] at this
          have h2 : 1 - (b : ℝ) / ((b + 1 : ℕ) : ℝ) = 1 / ((b + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [(by positivity : (b : ℝ) + 1 ≠ 0)]; ring
          linarith
        have hap : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
        have hlog_eq : Real.log ((b : ℝ) / (a : ℝ)) + (Real.log ((b + 1 : ℕ) : ℝ) - Real.log (b : ℝ)) =
            Real.log (((b + 1 : ℕ) : ℝ) / (a : ℝ)) := by
          rw [Real.log_div hbp.ne' hap.ne', Real.log_div (by positivity) hap.ne']; ring
        linarith [ih hab']

private lemma choose_le_pow_div_factorial (r s : ℕ) :
    (r.choose s : ℝ) ≤ (r : ℝ) ^ s / (s.factorial : ℝ) := by
  have h1 : s.factorial * r.choose s ≤ r ^ s := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow r s
  have h2 : (s.factorial : ℝ) * (r.choose s : ℝ) ≤ (r : ℝ) ^ s := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma nonsep_card_le (r G_sep s : ℕ) (hs : 2 ≤ s) :
    (((Finset.range r).powersetCard s).filter
      (fun S => ¬∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b)).card ≤
      r * G_sep * r.choose (s - 2) := by
  let P := (Finset.range r) ×ˢ ((Finset.Icc 1 G_sep) ×ˢ ((Finset.range r).powersetCard (s - 2)))
  let f : ℕ × ℕ × Finset ℕ → Finset ℕ := fun p => insert p.1 (insert (p.1 + p.2.1) p.2.2)
  have hsub : ((Finset.range r).powersetCard s).filter
      (fun S => ¬∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b) ⊆ P.image f := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, not_forall, not_le] at hS
    obtain ⟨⟨hSsub, hScard⟩, a, haS, b, hbS, hab, hlt⟩ := hS
    have ha_r : a ∈ Finset.range r := hSsub haS
    have hd_mem : b - a ∈ Finset.Icc 1 G_sep := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let R := (S.erase a).erase b
    have hRsub : R ⊆ Finset.range r := fun x hx =>
      hSsub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
    have hRcard : R.card = s - 2 := by
      have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨by omega, hbS⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem haS, hScard]; omega
    refine Finset.mem_image.mpr ⟨(a, b - a, R),
      Finset.mem_product.mpr ⟨ha_r, Finset.mem_product.mpr ⟨hd_mem,
        Finset.mem_powersetCard.mpr ⟨hRsub, hRcard⟩⟩⟩, ?_⟩
    ext x
    simp only [f, Finset.mem_insert, show a + (b - a) = b by omega, R, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | ⟨_, _, hx⟩) <;> assumption
    · intro hx; by_cases h1 : x = a
      · exact Or.inl h1
      · by_cases h2 : x = b
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, hx⟩)
  calc _ ≤ (P.image f).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = r * G_sep * r.choose (s - 2) := by
        simp [P, Finset.card_product, Finset.card_powersetCard, Nat.card_Icc]; ring

private lemma mu_Ioc_approx {ε ρ x : ℝ} {J : ℕ}
    (hε : 0 < ε) (hρ : 1 < ρ) (hJ : 1 ≤ J) (hεx : 4 ≤ ε * x) :
    let lo_r : ℕ → ℕ := fun q => Nat.floor (ε * ρ ^ q * x)
    let hi_r : ℕ → ℕ := fun q => Nat.floor (ε * ρ ^ (q + 1) * x)
    let μ_r : Fin J → ℝ := fun q =>
      ∫ y, (Ioo (1 / ((hi_r q.1 : ℝ) + 1)) (1 / ((lo_r q.1 : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) y ∂gaussMeasure
    (∀ q : Fin J, 0 ≤ μ_r q) ∧
    (∑ q : Fin J, μ_r q ≤ 1 / (Real.log 2 * (ε * x))) ∧
    (∀ q : Fin J,
      |μ_r q - (1 / Real.log 2) * (1 / (ε * ρ ^ q.1 * x) - 1 / (ε * ρ ^ (q.1 + 1) * x))| ≤
        (1 / (Real.log 2 * (ε * x))) * (1 / (ε * ρ ^ q.1 * x) - 1 / (ε * ρ ^ (q.1 + 1) * x)) +
          2 / (Real.log 2 * (ε * x) ^ 2)) := by
  intro lo_r hi_r μ_r
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_pos : 0 < x := by nlinarith
  have hεx_pos : 0 < ε * x := by linarith
  have hlo_le_hi : ∀ q : ℕ, lo_r q ≤ hi_r q := fun q =>
    Nat.floor_mono (by
      have : ρ ^ q ≤ ρ ^ (q + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ ρ) q]
      nlinarith)
  have hμ_nn : ∀ q : Fin J, 0 ≤ μ_r q := fun q =>
    integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have hμ_ub : ∀ q : ℕ,
      ∫ y, (Ioo (1 / ((hi_r q : ℝ) + 1)) (1 / ((lo_r q : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) y ∂gaussMeasure ≤
        (1 / Real.log 2) * (1 / ((lo_r q : ℝ) + 1) - 1 / ((hi_r q : ℝ) + 1)) := fun q => by
    have ha : (1 : ℝ) ≤ (lo_r q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (lo_r q)]
    have hab : (lo_r q : ℝ) + 1 ≤ (hi_r q : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hlo_le_hi q) 1
    have hinv_le1 : 1 / ((lo_r q : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr ha
    have hinv_pos : 0 < 1 / ((hi_r q : ℝ) + 1) := by positivity
    have hset : Ioo (1 / ((hi_r q : ℝ) + 1)) (1 / ((lo_r q : ℝ) + 1)) ⊆ Ioo (0 : ℝ) 1 :=
      fun _ hy => ⟨hinv_pos.trans hy.1, hy.2.trans_le hinv_le1⟩
    have hm_gd0 : Measurable gaussDensity :=
      measurable_const.mul ((measurable_const.add measurable_id).inv)
    have hrew : ∫ y, (Ioo (1 / ((hi_r q : ℝ) + 1)) (1 / ((lo_r q : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) y ∂gaussMeasure =
        ∫ y in Ioo (1 / ((hi_r q : ℝ) + 1)) (1 / ((lo_r q : ℝ) + 1)), gaussDensity y := by
      have hm_gd : Measurable (fun x : ℝ => ENNReal.ofReal (gaussDensity x)) :=
        ENNReal.measurable_ofReal.comp hm_gd0
      dsimp only [gaussMeasure]; rw [integral_withDensity_eq_integral_toReal_smul hm_gd (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : ∀ y : ℝ, (ENNReal.ofReal (gaussDensity y)).toReal •
          (Ioo (1 / ((hi_r q : ℝ) + 1)) (1 / ((lo_r q : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) y =
          (Ioo (1 / ((hi_r q : ℝ) + 1)) (1 / ((lo_r q : ℝ) + 1))).indicator gaussDensity y := fun y => by
        by_cases hy : y ∈ Ioo (1 / ((hi_r q : ℝ) + 1)) (1 / ((lo_r q : ℝ) + 1))
        · have hy0 : 0 < y := hinv_pos.trans hy.1
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, smul_eq_mul, mul_one,
            ENNReal.toReal_ofReal (gaussDensity_pos hy0.le).le]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, smul_eq_mul, mul_zero]
      simp_rw [hcongr]
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr hset]
    rw [hrew]
    calc ∫ y in Ioo (1 / ((hi_r q : ℝ) + 1)) (1 / ((lo_r q : ℝ) + 1)), gaussDensity y
        ≤ ∫ _ in Ioo (1 / ((hi_r q : ℝ) + 1)) (1 / ((lo_r q : ℝ) + 1)), (1 / Real.log 2) :=
          setIntegral_mono_on
            (Integrable.of_bound hm_gd0.aestronglyMeasurable (1 / Real.log 2)
              (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
                  have hy0 : 0 < y := hinv_pos.trans hy.1
                  rw [Real.norm_eq_abs, abs_of_nonneg (gaussDensity_pos hy0.le).le, one_div]
                  exact gaussDensity_le hy0.le))
            (integrableOn_const (C := 1 / Real.log 2) (hs := by simp [Real.volume_Ioo]))
            measurableSet_Ioo fun y hy => by
              have hy0 : 0 < y := hinv_pos.trans hy.1
              rw [one_div]; exact gaussDensity_le hy0.le
      _ = (1 / Real.log 2) * (1 / ((lo_r q : ℝ) + 1) - 1 / ((hi_r q : ℝ) + 1)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hab)), mul_comm]
  have hμ_sum : ∑ q : Fin J, μ_r q ≤ 1 / (Real.log 2 * (ε * x)) := by
    have htel : ∀ k : ℕ,
        ∑ q ∈ Finset.range k, (1 / ((lo_r q : ℝ) + 1) - 1 / ((hi_r q : ℝ) + 1)) =
          1 / ((lo_r 0 : ℝ) + 1) - 1 / ((lo_r k : ℝ) + 1) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp [lo_r, hi_r]; ring
    calc ∑ q : Fin J, μ_r q
        ≤ ∑ q : Fin J, (1 / Real.log 2) * (1 / ((lo_r q.1 : ℝ) + 1) - 1 / ((hi_r q.1 : ℝ) + 1)) :=
          Finset.sum_le_sum fun q _ => hμ_ub q.1
      _ = (1 / Real.log 2) * ∑ q ∈ Finset.range J, (1 / ((lo_r q : ℝ) + 1) - 1 / ((hi_r q : ℝ) + 1)) := by
          rw [← Finset.mul_sum]; congr 1
          exact Fin.sum_univ_eq_sum_range (fun q => 1 / ((lo_r q : ℝ) + 1) - 1 / ((hi_r q : ℝ) + 1)) J
      _ = (1 / Real.log 2) * (1 / ((lo_r 0 : ℝ) + 1) - 1 / ((lo_r J : ℝ) + 1)) := by rw [htel]
      _ ≤ (1 / Real.log 2) * (1 / (ε * x)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : ε * x < (lo_r 0 : ℝ) + 1 := by simpa [lo_r] using Nat.lt_floor_add_one (ε * x)
          have h2 : 1 / ((lo_r 0 : ℝ) + 1) ≤ 1 / (ε * x) := one_div_le_one_div_of_le hεx_pos h1.le
          have h3 : (0 : ℝ) ≤ 1 / ((lo_r J : ℝ) + 1) := by positivity
          linarith
      _ = 1 / (Real.log 2 * (ε * x)) := by ring
  have hμ_app : ∀ q : Fin J,
      |μ_r q - (1 / Real.log 2) * (1 / (ε * ρ ^ q.1 * x) - 1 / (ε * ρ ^ (q.1 + 1) * x))| ≤
        (1 / (Real.log 2 * (ε * x))) * (1 / (ε * ρ ^ q.1 * x) - 1 / (ε * ρ ^ (q.1 + 1) * x)) +
          2 / (Real.log 2 * (ε * x) ^ 2) := fun q => by
    set A : ℝ := ε * ρ ^ q.1 * x
    set B : ℝ := ε * ρ ^ (q.1 + 1) * x
    have hA_ge : ε * x ≤ A := by
      have : 1 ≤ ρ ^ q.1 := one_le_pow₀ hρ.le
      nlinarith
    have hAB : A ≤ B := by
      have : ρ ^ q.1 ≤ ρ ^ (q.1 + 1) := by rw [pow_succ]; nlinarith [pow_nonneg (by linarith : 0 ≤ ρ) q.1]
      nlinarith
    have ha_gt : A < (lo_r q.1 : ℝ) + 1 := Nat.lt_floor_add_one A
    have ha_le : (lo_r q.1 : ℝ) + 1 ≤ A + 1 := by linarith [Nat.floor_le (by linarith : 0 ≤ A)]
    have hb_gt : B < (hi_r q.1 : ℝ) + 1 := Nat.lt_floor_add_one B
    have hb_le : (hi_r q.1 : ℝ) + 1 ≤ B + 1 := by linarith [Nat.floor_le (by linarith : 0 ≤ B)]
    have h1a : 1 ≤ (lo_r q.1 : ℝ) + 1 := by linarith
    have hab : (lo_r q.1 : ℝ) + 1 ≤ (hi_r q.1 : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right (hlo_le_hi q.1) 1
    have hg := gaussMeasure_Ioo_inv_approx h1a hab
    have hμ_eq : gaussMeasure.real (Ioo (1 / ((hi_r q.1 : ℝ) + 1)) (1 / ((lo_r q.1 : ℝ) + 1))) = μ_r q := by
      dsimp [μ_r]; rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one]
    rw [hμ_eq] at hg
    have hdA : 0 ≤ 1 / A - 1 / ((lo_r q.1 : ℝ) + 1) ∧ 1 / A - 1 / ((lo_r q.1 : ℝ) + 1) ≤ 1 / (ε * x) ^ 2 := by
      refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) ha_gt.le), ?_⟩
      rw [show 1 / A - 1 / ((lo_r q.1 : ℝ) + 1) = (((lo_r q.1 : ℝ) + 1) - A) / (A * ((lo_r q.1 : ℝ) + 1)) by
        field_simp [(by linarith : A ≠ 0), (by linarith : (lo_r q.1 : ℝ) + 1 ≠ 0)]]
      calc (((lo_r q.1 : ℝ) + 1) - A) / (A * ((lo_r q.1 : ℝ) + 1))
          ≤ 1 / (A * ((lo_r q.1 : ℝ) + 1)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 1 / (ε * x) ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hεx_pos) (by nlinarith)
    have hdB : 0 ≤ 1 / B - 1 / ((hi_r q.1 : ℝ) + 1) ∧ 1 / B - 1 / ((hi_r q.1 : ℝ) + 1) ≤ 1 / (ε * x) ^ 2 := by
      refine ⟨sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hb_gt.le), ?_⟩
      rw [show 1 / B - 1 / ((hi_r q.1 : ℝ) + 1) = (((hi_r q.1 : ℝ) + 1) - B) / (B * ((hi_r q.1 : ℝ) + 1)) by
        field_simp [(by linarith : B ≠ 0), (by linarith : (hi_r q.1 : ℝ) + 1 ≠ 0)]]
      calc (((hi_r q.1 : ℝ) + 1) - B) / (B * ((hi_r q.1 : ℝ) + 1))
          ≤ 1 / (B * ((hi_r q.1 : ℝ) + 1)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 1 / (ε * x) ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hεx_pos) (by nlinarith)
    have hdiff_ab : |(1 / ((lo_r q.1 : ℝ) + 1) - 1 / ((hi_r q.1 : ℝ) + 1)) - (1 / A - 1 / B)| ≤ 1 / (ε * x) ^ 2 := by
      rw [abs_le]; constructor <;> linarith [hdA.1, hdA.2, hdB.1, hdB.2]
    have hlen_ub : 1 / ((lo_r q.1 : ℝ) + 1) - 1 / ((hi_r q.1 : ℝ) + 1) ≤ (1 / A - 1 / B) + 1 / (ε * x) ^ 2 := by
      linarith [(abs_le.mp hdiff_ab).2]
    have hlen_nn : 0 ≤ 1 / ((lo_r q.1 : ℝ) + 1) - 1 / ((hi_r q.1 : ℝ) + 1) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) hab)
    have hfac_le : 1 / (Real.log 2 * ((lo_r q.1 : ℝ) + 1)) ≤ 1 / (Real.log 2 * (ε * x)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hlog2.le)
    calc |μ_r q - (1 / Real.log 2) * (1 / A - 1 / B)|
        ≤ |μ_r q - (1 / Real.log 2) * (1 / ((lo_r q.1 : ℝ) + 1) - 1 / ((hi_r q.1 : ℝ) + 1))| +
            (1 / Real.log 2) * |(1 / ((lo_r q.1 : ℝ) + 1) - 1 / ((hi_r q.1 : ℝ) + 1)) - (1 / A - 1 / B)| := by
          have : μ_r q - (1 / Real.log 2) * (1 / A - 1 / B) =
              (μ_r q - (1 / Real.log 2) * (1 / ((lo_r q.1 : ℝ) + 1) - 1 / ((hi_r q.1 : ℝ) + 1))) +
              (1 / Real.log 2) * ((1 / ((lo_r q.1 : ℝ) + 1) - 1 / ((hi_r q.1 : ℝ) + 1)) - (1 / A - 1 / B)) := by ring
          rw [this]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos (div_pos zero_lt_one hlog2)])
      _ ≤ (1 / (Real.log 2 * (ε * x))) * ((1 / A - 1 / B) + 1 / (ε * x) ^ 2) +
            (1 / Real.log 2) * (1 / (ε * x) ^ 2) := add_le_add
          (hg.trans (mul_le_mul hfac_le hlen_ub hlen_nn (by positivity)))
          (mul_le_mul_of_nonneg_left hdiff_ab (by positivity))
      _ = (1 / (Real.log 2 * (ε * x))) * (1 / A - 1 / B) +
            (1 / (ε * x) + 1) / (Real.log 2 * (ε * x) ^ 2) := by ring
      _ ≤ (1 / (Real.log 2 * (ε * x))) * (1 / A - 1 / B) + 2 / (Real.log 2 * (ε * x) ^ 2) := by
          refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
          have : 1 / (ε * x) ≤ 1 := (div_le_one hεx_pos).mpr (by linarith)
          linarith
  exact ⟨hμ_nn, hμ_sum, hμ_app⟩

private lemma integral_Ioc_digit_mul_le (j : ℕ) {L U : ℝ} (hL : 4 ≤ L) (hLU : L ≤ U) :
    ∫ α in Ioo (0 : ℝ) 1,
        (if L < (cfDigit α j : ℝ) ∧ (cfDigit α j : ℝ) ≤ U then (cfDigit α j : ℝ) else 0) ≤
      (Real.exp 2 / Real.log 2) * (Real.log (2 * U / L) + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLpos : 0 < L := by linarith
  let Dset := Finset.Icc (Nat.floor L + 1) (Nat.floor U)
  have hf_eq : ∀ α : ℝ,
      (if L < (cfDigit α j : ℝ) ∧ (cfDigit α j : ℝ) ≤ U then (cfDigit α j : ℝ) else 0) =
      ∑ d ∈ Dset, ({α : ℝ | cfDigit α j = d}).indicator (fun _ => (d : ℝ)) α := fun α => by
    by_cases hc : L < (cfDigit α j : ℝ) ∧ (cfDigit α j : ℝ) ≤ U
    · have hfl : Nat.floor L < cfDigit α j := Nat.floor_lt hLpos.le |>.mpr hc.1
      have hmem : cfDigit α j ∈ Dset := Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hc.2⟩
      rw [if_pos hc, Finset.sum_eq_single (cfDigit α j)
        (fun d _ hne => Set.indicator_of_notMem (by simp [Ne.symm hne]) _)
        (fun h => absurd hmem h), Set.indicator_of_mem (by simp)]
    · rw [if_neg hc]; symm
      refine Finset.sum_eq_zero fun d hd => Set.indicator_of_notMem (fun he => hc ?_) _
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hd
      rw [show cfDigit α j = d from he]
      refine ⟨(Nat.lt_floor_add_one L).trans_le (by exact_mod_cast h1),
        (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith))⟩
  have hsum_eq : ∫ α in Ioo (0 : ℝ) 1,
      (if L < (cfDigit α j : ℝ) ∧ (cfDigit α j : ℝ) ≤ U then (cfDigit α j : ℝ) else 0) =
      ∑ d ∈ Dset, (d : ℝ) * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | cfDigit α j = d} := by
    simp_rw [hf_eq]
    have hi_d : ∀ d ∈ Dset,
        IntegrableOn (({α : ℝ | cfDigit α j = d}).indicator fun _ => (d : ℝ)) (Ioo (0 : ℝ) 1) volume := fun d _ =>
      (integrableOn_const (C := (d : ℝ)) (hs := by simp)).indicator ((measurable_cfDigit j) (measurableSet_singleton d))
    rw [integral_finsetSum Dset hi_d]
    exact Finset.sum_congr rfl fun d _ => by
      have hm_d : MeasurableSet {α : ℝ | cfDigit α j = d} := (measurable_cfDigit j) (measurableSet_singleton d)
      rw [integral_indicator hm_d, setIntegral_const, smul_eq_mul, mul_comm]
  rw [hsum_eq]
  have hlog_nn : 0 ≤ Real.log (2 * U / L) := Real.log_nonneg ((one_le_div hLpos).mpr (by linarith))
  calc ∑ d ∈ Dset, (d : ℝ) * (volume.restrict (Ioo (0 : ℝ) 1)).real {α | cfDigit α j = d}
      ≤ ∑ d ∈ Dset, (d : ℝ) * (Real.exp 2 / (Real.log 2 * (d : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
          (volume_digit_eq_le j d (by have := (Finset.mem_Icc.mp hd).1; omega)) (Nat.cast_nonneg _)
    _ = (Real.exp 2 / Real.log 2) * ∑ d ∈ Dset, (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
        have hd_p : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hd).1; omega : 0 < d)
        field_simp [hd_p.ne', hlog2.ne']
    _ ≤ (Real.exp 2 / Real.log 2) * (Real.log (2 * U / L) + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha1 : 1 ≤ Nat.floor L := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := Nat.lt_floor_add_one L; rw [h0, Nat.cast_zero] at this; linarith)
        have hab : Nat.floor L ≤ Nat.floor U := Nat.floor_mono hLU
        calc ∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)
            ≤ Real.log ((Nat.floor U : ℝ) / (Nat.floor L : ℝ)) := sum_inv_Icc_le_log ha1 hab
          _ ≤ Real.log (2 * U / L) := by
              refine Real.log_le_log (div_pos (by exact_mod_cast ha1.trans hab) (by exact_mod_cast ha1)) ?_
              have hfl_ge : L / 2 ≤ (Nat.floor L : ℝ) := by linarith [Nat.lt_floor_add_one L]
              have hfu_le : (Nat.floor U : ℝ) ≤ U := Nat.floor_le (by linarith)
              calc (Nat.floor U : ℝ) / (Nat.floor L : ℝ) ≤ U / (L / 2) :=
                    div_le_div₀ (by linarith) hfu_le (by positivity) hfl_ge
                _ = 2 * U / L := by ring
          _ ≤ Real.log (2 * U / L) + 1 := by linarith

private lemma sum_pi_factor_ge {s J i : ℕ} (hi : i ≤ s) (μ : Fin J → ℝ)
    (g : ({r : Fin s // r.1 < i} → Fin J) → ℝ) :
    ∑ q : Fin s → Fin J,
        (∏ r ∈ Finset.univ.filter (fun r : Fin s => i ≤ r.1), μ (q r)) *
          g (fun r => q r.1) =
      (∑ q₁ : {r : Fin s // r.1 < i} → Fin J, g q₁) * (∑ a : Fin J, μ a) ^ (s - i) := by
  let e : ({r : Fin s // r.1 < i} → Fin J) × ({r : Fin s // i ≤ r.1} → Fin J) ≃ (Fin s → Fin J) :=
    { toFun := fun p r => if h : r.1 < i then p.1 ⟨r, h⟩ else p.2 ⟨r, Nat.le_of_not_lt h⟩
      invFun := fun q => (fun r => q r.1, fun r => q r.1)
      left_inv := fun p => by ext ⟨r, hr⟩ <;> simp [hr, not_lt.mpr]
      right_inv := fun q => by funext r; by_cases h : r.1 < i <;> simp [h] }
  rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type]
  have hcard : Fintype.card {r : Fin s // i ≤ r.1} = s - i := by
    have : (Finset.univ.filter fun r : Fin s => i ≤ r.1).card = s - i := by
      have himg : (Finset.univ.filter fun r : Fin s => i ≤ r.1).image Fin.val = Finset.Ico i s := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨r, hr, heq⟩ => ⟨heq ▸ hr, heq ▸ r.2⟩, fun ⟨h1, h2⟩ => ⟨⟨m, h2⟩, h1, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
    simpa [Fintype.card_subtype] using this
  have hrew : ∀ q₁ q₂,
      (∏ r ∈ Finset.univ.filter (fun r : Fin s => i ≤ r.1), μ (e (q₁, q₂) r)) *
        g (fun r => e (q₁, q₂) r.1) =
      g q₁ * ∏ r : {r : Fin s // i ≤ r.1}, μ (q₂ r) := fun q₁ q₂ => by
    rw [mul_comm]; congr 1
    · congr 1; funext ⟨r, hr⟩; simp [e, hr]
    · rw [← Finset.prod_coe_sort (Finset.univ.filter fun r : Fin s => i ≤ r.1)]
      exact Finset.prod_equiv (Equiv.subtypeEquivRight fun r => by simp) (fun _ => by simp)
        (fun ⟨r, hr⟩ _ => by
          have hr' : i ≤ r.1 := (Finset.mem_filter.mp hr).2
          change μ (if h : r.1 < i then q₁ ⟨r, h⟩ else q₂ ⟨r, Nat.le_of_not_lt h⟩) = μ (q₂ ⟨r, hr'⟩)
          rw [dif_neg (Nat.not_lt.mpr hr')])
  simp_rw [hrew, ← Finset.mul_sum]
  rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, hcard, ← Finset.sum_mul]

set_option maxHeartbeats 800000 in
private lemma tuple_osc_sum_bound {s T G₁ G_sep B_v n K_f J r : ℕ}
    (hs : 1 ≤ s) (hsT : s ≤ T) (hG₁_pos : 1 ≤ G₁) (hBv : 1 ≤ B_v) (hn : 1 ≤ n) (hKf : 1 ≤ K_f) (hr1 : 1 ≤ r)
    (hG_sep : G₁ + 1 ≤ G_sep) (hG_pow : 2 * T * K_f ≤ 2 ^ ((G_sep - 1) / 2))
    (hG₁_le1 : gaussMixC * gaussMixRho ^ G₁ ≤ 1)
    {L Q η_p A_scale : ℝ} (hL : 1 ≤ L) (hQ : 1 ≤ Q) (hηp : 0 < η_p) (hηp1 : η_p ≤ 1) (hA : 0 < A_scale)
    (hAB : A_scale ≤ 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) / η_p)
    (lo_r hi_r : Fin J → ℕ)
    (hlohi : ∀ q, lo_r q ≤ hi_r q)
    (hlo_ge : ∀ q, L < (lo_r q : ℝ) + 1)
    (hdisj : Pairwise fun a b : Fin J => hi_r a ≤ lo_r b ∨ hi_r b ≤ lo_r a)
    (μ_r : Fin J → ℝ)
    (hμ_def : ∀ q, μ_r q = ∫ y, (Ioo (1 / ((hi_r q : ℝ) + 1)) (1 / ((lo_r q : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) y ∂gaussMeasure)
    (hμ_nn : ∀ q, 0 ≤ μ_r q)
    (hμ_sum : ∑ q : Fin J, μ_r q ≤ 1 / (Real.log 2 * L))
    (S_f : Finset ℤ) (hSf_card : S_f.card ≤ 2 * K_f) (hSf_bd : ∀ k ∈ S_f, |k| ≤ K_f)
    (c_val : ℕ → Fin J → ℤ → ℂ) (hc_bd : ∀ j q k, k ∈ S_f → ‖c_val j q k‖ ≤ 2) :
    let Sep_s := ((Finset.Ico G_sep r).powersetCard s).filter (fun S => ∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b)
    let K_nz := (Fintype.piFinset fun _ : Fin s => S_f).filter (fun k => ∃ i : Fin s, k i ≠ 0)
    let jOf : (S : Finset ℕ) → S.card = s → Fin s → ℕ := fun S hS i => (S.orderEmbOfFin hS) i
    let iLast : (k : Fin s → ℤ) → (∃ i : Fin s, k i ≠ 0) → Fin s := fun k hk =>
      (Finset.univ.filter fun i : Fin s => k i ≠ 0).max' (by
        obtain ⟨i, hi⟩ := hk; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    let C_b : ℝ := (r : ℝ) * Real.exp 2 / (Real.log 2 * L)
    let err_pt : ℝ := 128 * Q / (n : ℝ) + 16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
      (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))
    let M_log : ℝ := 2 * (Real.log (2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) / (η_p * A_scale)) / Real.log 4) + 2
    ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, ∑ k ∈ K_nz.attach,
      ‖∫ α in Ioo (0 : ℝ) 1,
        (if (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
            (iLast k.1 (Finset.mem_filter.mp k.2).2)) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        (∏ i : Fin s,
          c_val (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i) (q i) (k.1 i) *
          (if lo_r (q i) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i) ∧
              cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i) ≤ hi_r (q i)
            then (1 : ℝ) else 0 : ℂ) *
          eChar (k.1 i) ((n : ℝ) * convTheta α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i)))‖ ≤
      (4 * (K_f : ℝ)) ^ s * (T : ℝ) ^ 2 *
        ((J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * (r : ℝ) ^ s * err_pt +
          (1 + Real.exp 2) * (C_b + 1) ^ s * (1 / (Real.log 2 * L)) * M_log +
          (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * (C_b + 1) ^ s) := by
  intro Sep_s K_nz jOf iLast C_b err_pt M_log
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hLpos : 0 < L := by linarith
  have hMlog_nn : 0 ≤ M_log := by
    have hge1 : 1 ≤ 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) / (η_p * A_scale) := by
      rw [one_le_div (by positivity)]
      have := (le_div_iff₀ hηp).mp hAB; linarith
    dsimp [M_log]; have := Real.log_nonneg hge1; positivity
  have herr_nn : 0 ≤ err_pt := by dsimp [err_pt]; positivity
  have hCb_nn : 0 ≤ C_b := by dsimp [C_b]; positivity
  have hρ_nn : 0 ≤ gaussMixC * gaussMixRho ^ G₁ := by have := gaussMixC_pos; have := gaussMixRho_pos; positivity
  have hsum_μ_nn : 0 ≤ ∑ a : Fin J, μ_r a := Finset.sum_nonneg fun a _ => hμ_nn a
  have hsum_μ_le_exp : ∑ a : Fin J, μ_r a ≤ Real.exp 2 / (Real.log 2 * L) :=
    hμ_sum.trans (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (by positivity))
  have hpt : ∀ (S : {x // x ∈ Sep_s}) (q : Fin s → Fin J) (k : {x // x ∈ K_nz}),
      let hS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
      let j := jOf S.1 hS
      let il := iLast k.1 (Finset.mem_filter.mp k.2).2
      let E_pre : Fin s → Set ℝ := fun i =>
        {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 → lo_r (q t) < cfDigit α (j t) ∧ cfDigit α (j t) ≤ hi_r (q t)}
      ‖∫ α in Ioo (0 : ℝ) 1,
        (if (convQ α (j il) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        (∏ i : Fin s, c_val (j i) (q i) (k.1 i) *
          (if lo_r (q i) < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i) then (1 : ℝ) else 0 : ℂ) *
          eChar (k.1 i) ((n : ℝ) * convTheta α (j i)))‖ ≤
      (2 : ℝ) ^ s *
        ((∏ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1), μ_r (q i)) * (128 * Q / (n : ℝ)) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1),
            (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
            (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
              (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
              (1 + Real.exp 2) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
                (E_pre i ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                  A_scale * (convQ α (j il) : ℝ) < (convQ α (j i - G₁) : ℝ) ^ 2 ∧
                  (convQ α (j i - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α (j il) : ℝ) / η_p}) +
              (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real (E_pre i))) := by
    intro S q k hS j il E_pre
    have hSsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).1
    have hSsep := (Finset.mem_filter.mp S.2).2
    have hpull : (fun α => (if (convQ α (j il) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
        ∏ i : Fin s, c_val (j i) (q i) (k.1 i) *
          (if lo_r (q i) < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i) then (1 : ℝ) else 0 : ℂ) *
          eChar (k.1 i) ((n : ℝ) * convTheta α (j i))) =
      fun α => (∏ i : Fin s, c_val (j i) (q i) (k.1 i)) *
        ((if (convQ α (j il) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
          ∏ i : Fin s, (if lo_r (q i) < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i) then (1 : ℝ) else 0 : ℂ) *
            eChar (k.1 i) ((n : ℝ) * convTheta α (j i))) := by
      funext α; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
    rw [hpull, integral_const_mul, norm_mul]
    have hc_prod : ‖∏ i : Fin s, c_val (j i) (q i) (k.1 i)‖ ≤ (2 : ℝ) ^ s := by
      rw [norm_prod]
      calc _ ≤ ∏ _ : Fin s, (2 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
              hc_bd (j i) (q i) (k.1 i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp k.2).1 i)
        _ = (2 : ℝ) ^ s := by simp
    have hj0 : G_sep ≤ j ⟨0, hs⟩ := (Finset.mem_Ico.mp (hSsub (Finset.orderEmbOfFin_mem S.1 hS ⟨0, hs⟩))).1
    have hgap : ∀ i : ℕ, (hi' : i + 1 < s) → j ⟨i, by omega⟩ + G_sep ≤ j ⟨i + 1, hi'⟩ := fun i hi' =>
      hSsep _ (Finset.orderEmbOfFin_mem S.1 hS ⟨i, by omega⟩) _ (Finset.orderEmbOfFin_mem S.1 hS ⟨i + 1, hi'⟩)
        ((S.1.orderEmbOfFin hS).strictMono (by show i < i + 1; omega))
    have hk_bd : ∀ i : Fin s, |k.1 i| ≤ (K_f : ℤ) := fun i =>
      hSf_bd (k.1 i) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp k.2).1 i)
    have hk_last : k.1 il ≠ 0 := by
      have hne : (Finset.univ.filter fun t : Fin s => k.1 t ≠ 0).Nonempty := by
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp k.2).2; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hk_after : ∀ i : Fin s, il.1 < i.1 → k.1 i = 0 := fun i hi => by
      by_contra hne
      have := Finset.le_max' (Finset.univ.filter fun t : Fin s => k.1 t ≠ 0) i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact not_lt_of_ge this hi
    have hp := peel_tuple_osc_bound hs hsT hG₁_pos hBv hn hKf hG_sep hG_pow hG₁_le1
      j (fun i => lo_r (q i)) (fun i => hi_r (q i)) k.1 hj0 hgap (fun i => hlohi (q i)) hk_bd
      il hk_last hk_after hQ hηp hηp1 hA
    simp_rw [← hμ_def] at hp
    exact mul_le_mul hc_prod hp (norm_nonneg _) (by positivity)
  have hK_card : (K_nz.card : ℝ) ≤ (2 * (K_f : ℝ)) ^ s := by
    calc (K_nz.card : ℝ) ≤ ((Fintype.piFinset fun _ : Fin s => S_f).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = (S_f.card : ℝ) ^ s := by simp [Fintype.card_piFinset]
      _ ≤ (2 * (K_f : ℝ)) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSf_card) s
  let term_il (S : {x // x ∈ Sep_s}) (q : Fin s → Fin J) (il : Fin s) : ℝ :=
    let hS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
    let j := jOf S.1 hS
    let E_pre : Fin s → Set ℝ := fun i =>
      {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 → lo_r (q t) < cfDigit α (j t) ∧ cfDigit α (j t) ≤ hi_r (q t)}
    (∏ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1), μ_r (q i)) * (128 * Q / (n : ℝ)) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1),
        (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
        (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
          (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
          (1 + Real.exp 2) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
            (E_pre i ∩ {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
              A_scale * (convQ α (j il) : ℝ) < (convQ α (j i - G₁) : ℝ) ^ 2 ∧
              (convQ α (j i - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α (j il) : ℝ) / η_p}) +
          (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real (E_pre i))
  have hterm_nn : ∀ S q il, 0 ≤ term_il S q il := fun S q il => by
    dsimp only [term_il]
    refine add_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => hμ_nn (q i)) (by positivity))
      (Finset.sum_nonneg fun i _ => mul_nonneg (Finset.prod_nonneg fun r' _ => hμ_nn (q r')) ?_)
    exact add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) (hμ_nn (q i))) measureReal_nonneg))
      (mul_nonneg (mul_nonneg (by positivity) (hμ_nn (q i))) measureReal_nonneg)
  have hstep1 : ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, ∑ k ∈ K_nz.attach,
        ‖∫ α in Ioo (0 : ℝ) 1,
          (if (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
              (iLast k.1 (Finset.mem_filter.mp k.2).2)) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
          (∏ i : Fin s,
            c_val (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i) (q i) (k.1 i) *
            (if lo_r (q i) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i) ∧
                cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i) ≤ hi_r (q i)
              then (1 : ℝ) else 0 : ℂ) *
            eChar (k.1 i) ((n : ℝ) * convTheta α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i)))‖ ≤
      (4 * (K_f : ℝ)) ^ s * ∑ il : Fin s, ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, term_il S q il := by
    calc _ ≤ ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, ∑ k ∈ K_nz.attach, (2 : ℝ) ^ s * term_il S q (iLast k.1 (Finset.mem_filter.mp k.2).2) :=
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun k _ => hpt S q k
      _ ≤ ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, ∑ _ ∈ K_nz.attach, (2 : ℝ) ^ s * ∑ il : Fin s, term_il S q il :=
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun il _ => hterm_nn S q il) (Finset.mem_univ _)) (by positivity)
      _ = (K_nz.card : ℝ) * (2 : ℝ) ^ s * ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, ∑ il : Fin s, term_il S q il := by
          simp_rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ (4 * (K_f : ℝ)) ^ s * ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, ∑ il : Fin s, term_il S q il := by
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun il _ => hterm_nn S q il)
          calc (K_nz.card : ℝ) * (2 : ℝ) ^ s ≤ (2 * (K_f : ℝ)) ^ s * (2 : ℝ) ^ s :=
                mul_le_mul_of_nonneg_right hK_card (by positivity)
            _ = (4 * (K_f : ℝ)) ^ s := by rw [← mul_pow]; ring
      _ = (4 * (K_f : ℝ)) ^ s * ∑ il : Fin s, ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, term_il S q il := by
          congr 1
          calc ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, ∑ il : Fin s, term_il S q il
              = ∑ S ∈ Sep_s.attach, ∑ il : Fin s, ∑ q : Fin s → Fin J, term_il S q il :=
                Finset.sum_congr rfl fun S _ => Finset.sum_comm
            _ = ∑ il : Fin s, ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, term_il S q il := Finset.sum_comm
  have hq_tail : ∀ i : Fin s,
      ∑ q : Fin s → Fin J, ∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r') ≤
        (J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s := fun i => by
    have h1 := sum_pi_factor_ge (s := s) (J := J) (i := i.1 + 1) (by omega) μ_r (fun _ => (1 : ℝ))
    have hf_eq : (Finset.univ.filter fun r' : Fin s => i.1 < r'.1) =
        (Finset.univ.filter fun r' : Fin s => i.1 + 1 ≤ r'.1) := by ext r'; simp [Nat.succ_le_iff]
    simp_rw [hf_eq, mul_one] at h1 ⊢
    rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard_lt : Fintype.card {r' : Fin s // r'.1 < i.1 + 1} = i.1 + 1 := by
      have himg : (Finset.univ.filter fun r' : Fin s => r'.1 < i.1 + 1).image Fin.val = Finset.range (i.1 + 1) := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        exact ⟨fun ⟨r', hr', heq⟩ => heq ▸ hr', fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
      calc Fintype.card {r' : Fin s // r'.1 < i.1 + 1}
          = (Finset.univ.filter fun r' : Fin s => r'.1 < i.1 + 1).card := Fintype.card_subtype _
        _ = ((Finset.univ.filter fun r' : Fin s => r'.1 < i.1 + 1).image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ = i.1 + 1 := by rw [himg, Finset.card_range]
    rw [Fintype.card_fun, Fintype.card_fin, hcard_lt, Nat.cast_pow]
    by_cases hJ0 : J = 0
    · subst hJ0
      have hpos_s : 0 < s := hs
      simp [zero_pow hpos_s.ne']
    · have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hJ0
      have hJpow : (J : ℝ) ^ (i.1 + 1) ≤ (J : ℝ) ^ s := pow_le_pow_right₀ hJ1 (by omega)
      have hμ_le1 : (∑ a : Fin J, μ_r a) ≤ max 1 ((r : ℝ) / (Real.log 2 * L)) := by
        calc _ ≤ 1 / (Real.log 2 * L) := hμ_sum
          _ ≤ (r : ℝ) / (Real.log 2 * L) := div_le_div_of_nonneg_right (by exact_mod_cast hr1) (by positivity)
          _ ≤ max 1 ((r : ℝ) / (Real.log 2 * L)) := le_max_right _ _
      have hμ_pow : (∑ a : Fin J, μ_r a) ^ (s - (i.1 + 1)) ≤ (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s := by
        calc _ ≤ (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ (s - (i.1 + 1)) :=
              pow_le_pow_left₀ hsum_μ_nn hμ_le1 _
          _ ≤ (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s := pow_le_pow_right₀ (le_max_left _ _) (by omega)
      exact mul_le_mul hJpow hμ_pow (pow_nonneg hsum_μ_nn _) (by positivity)
  have hE_disj : ∀ (S : {x // x ∈ Sep_s}) (i : Fin s),
      let hS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
      let j := jOf S.1 hS
      let E₁ : ({t : Fin s // t.1 < i.1} → Fin J) → Set ℝ := fun q₁ =>
        {α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)}
      (∀ q₁, MeasurableSet (E₁ q₁)) ∧
      (Pairwise fun q₁ q₂ => Disjoint (E₁ q₁) (E₁ q₂)) ∧
      (∀ q₁, E₁ q₁ ⊆ {α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, L < (cfDigit α (j t.1) : ℝ)}) := by
    intro S i hS j E₁
    refine ⟨fun q₁ => by
        refine measurableSet_Ioo.inter ?_
        change MeasurableSet {α : ℝ | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)}
        have heq : {α : ℝ | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)} =
            ⋂ t : {t : Fin s // t.1 < i.1}, {α : ℝ | lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)} := by
          ext α; simp
        rw [heq]; exact MeasurableSet.iInter fun t =>
          (measurableSet_lt measurable_const (measurable_cfDigit (j t.1))).inter
            (measurableSet_le (measurable_cfDigit (j t.1)) measurable_const),
      fun q₁ q₂ hne => by
        dsimp only; rw [Set.disjoint_left]; intro α h1 h2; apply hne; funext t
        by_contra ht
        rcases hdisj ht with hle | hle
        · have := (h1.2 t).2; have := (h2.2 t).1; omega
        · have := (h2.2 t).2; have := (h1.2 t).1; omega,
      fun q₁ α hα => ⟨hα.1, fun t => by
        have h1 : (lo_r (q₁ t) : ℝ) + 1 ≤ (cfDigit α (j t.1) : ℝ) := by exact_mod_cast (hα.2 t).1
        exact (hlo_ge (q₁ t)).trans_le h1⟩⟩
  have hmix_sum : ∀ (il i : Fin s),
      ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J,
        (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
        μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
            lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
            cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ≤
      (C_b + 1) ^ s := fun il i => by
    have hper_S : ∀ S ∈ Sep_s.attach,
        ∑ q : Fin s → Fin J,
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
          μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
              lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
              cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ≤
        (Real.exp 2 / (Real.log 2 * L)) ^ s := fun S _ => by
      set hS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
      set j := jOf S.1 hS
      have hfac : ∀ q : Fin s → Fin J,
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) * μ_r (q i) =
          ∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 ≤ r'.1), μ_r (q r') := fun q => by
        have hsp : (Finset.univ.filter fun r' : Fin s => i.1 ≤ r'.1) =
            insert i (Finset.univ.filter fun r' : Fin s => i.1 < r'.1) := by
          ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h => eq_or_lt_of_le h |>.elim (fun he => Or.inl (Fin.ext he.symm)) Or.inr,
            fun h => h.elim (fun he => he ▸ le_rfl) le_of_lt⟩
        rw [hsp, Finset.prod_insert (by simp), mul_comm]
      have hsum_rew1 : ∑ q : Fin s → Fin J,
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
          μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 → lo_r (q t) < cfDigit α (j t) ∧ cfDigit α (j t) ≤ hi_r (q t)} =
          ∑ q : Fin s → Fin J,
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 ≤ r'.1), μ_r (q r')) *
          (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q t.1) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q t.1)} :=
        Finset.sum_congr rfl fun q _ => by
          rw [hfac q]; congr 2; ext α; simp
      rw [hsum_rew1]
      rw [sum_pi_factor_ge (s := s) (J := J) (i := i.1) (le_of_lt i.2) μ_r (fun q₁ =>
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          {α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)})]
      obtain ⟨hmeas, hpw, hsub⟩ := hE_disj S i
      have hsum_vol : ∑ q₁ : {t : Fin s // t.1 < i.1} → Fin J,
            (volume.restrict (Ioo (0 : ℝ) 1)).real
              {α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)} ≤
          (Real.exp 2 / (Real.log 2 * L)) ^ i.1 := by
        have hu : ∑ q₁ : {t : Fin s // t.1 < i.1} → Fin J,
              (volume.restrict (Ioo (0 : ℝ) 1)).real
                {α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)} =
            (volume.restrict (Ioo (0 : ℝ) 1)).real
              (⋃ q₁ : {t : Fin s // t.1 < i.1} → Fin J,
                {α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)}) := by
          symm; exact measureReal_iUnion_fintype hpw hmeas
        rw [hu]
        have hsub_u := Set.iUnion_subset hsub
        have hbd := vol_prod_ind_digits_le hL i.1 (fun t => j ⟨t.1, by omega⟩)
          (fun a b hab => (S.1.orderEmbOfFin hS).strictMono (by show a.1 < b.1; exact hab))
        refine (measureReal_mono hsub_u (measure_ne_top _ _)).trans ?_
        have hset_eq : {α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, L < (cfDigit α (j t.1) : ℝ)} ⊆
            {α | ∀ t : Fin i.1, L < (cfDigit α (j ⟨t.1, by omega⟩) : ℝ)} := fun α hα t => hα.2 ⟨⟨t.1, by omega⟩, t.2⟩
        exact (measureReal_mono hset_eq (measure_ne_top _ _)).trans hbd
      calc _ ≤ (Real.exp 2 / (Real.log 2 * L)) ^ i.1 * (Real.exp 2 / (Real.log 2 * L)) ^ (s - i.1) :=
            mul_le_mul hsum_vol (pow_le_pow_left₀ hsum_μ_nn hsum_μ_le_exp _) (pow_nonneg hsum_μ_nn _) (by positivity)
        _ = (Real.exp 2 / (Real.log 2 * L)) ^ s := by rw [← pow_add, show i.1 + (s - i.1) = s by omega]
    have hcard_sep : (Sep_s.card : ℝ) ≤ (r : ℝ) ^ s := by
      calc (Sep_s.card : ℝ) ≤ (((Finset.Ico G_sep r).powersetCard s).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = ((Finset.Ico G_sep r).card.choose s : ℝ) := by simp [Finset.card_powersetCard]
        _ ≤ (r.choose s : ℝ) := by exact_mod_cast Nat.choose_le_choose s (by simp [Nat.card_Ico])
        _ ≤ (r : ℝ) ^ s := (choose_le_pow_div_factorial r s).trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos s))
    calc _ ≤ ∑ _ ∈ Sep_s.attach, (Real.exp 2 / (Real.log 2 * L)) ^ s := Finset.sum_le_sum hper_S
      _ = (Sep_s.card : ℝ) * (Real.exp 2 / (Real.log 2 * L)) ^ s := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ ≤ (r : ℝ) ^ s * (Real.exp 2 / (Real.log 2 * L)) ^ s := mul_le_mul_of_nonneg_right hcard_sep (by positivity)
      _ = C_b ^ s := by dsimp [C_b]; rw [← mul_pow]; congr 1; ring
      _ ≤ (C_b + 1) ^ s := pow_le_pow_left₀ hCb_nn (by linarith) s
  have hmid_sum : ∀ (il i : Fin s), il.1 < i.1 →
      ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J,
        (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
        μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
          ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
              lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
              cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ∩
            {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
              A_scale * (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) <
                (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 ∧
              (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 <
                2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) *
                  (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) / η_p}) ≤
      (C_b + 1) ^ s * (1 / (Real.log 2 * L)) * M_log := fun il i hlt => by
    let P_pre := ((Finset.Ico G_sep r).powersetCard i.1).filter (fun A => ∀ a ∈ A, ∀ b ∈ A, a < b → a + G_sep ≤ b)
    let P_post := (Finset.Ico G_sep r).powersetCard (s - 1 - i.1)
    let fS : {x // x ∈ Sep_s} → Finset ℕ × ℕ × Finset ℕ := fun S =>
      let hS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
      let ji := jOf S.1 hS i
      (S.1.filter (· < ji), ji, S.1.filter (ji < ·))
    let gTriple : Finset ℕ × ℕ × Finset ℕ → ℝ := fun p =>
      if hA_card : p.1.card = i.1 then
        let jl := (p.1.orderEmbOfFin hA_card) ⟨il.1, hlt⟩
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          ({α ∈ Ioo (0 : ℝ) 1 | ∀ m ∈ p.1, L < (cfDigit α m : ℝ)} ∩
            {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
              A_scale * (convQ α jl : ℝ) < (convQ α (p.2.1 - G₁) : ℝ) ^ 2 ∧
              (convQ α (p.2.1 - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α jl : ℝ) / η_p})
      else 0
    have hper_S : ∀ S ∈ Sep_s.attach,
        ∑ q : Fin s → Fin J,
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
          μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
            ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ∩
              {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                A_scale * (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) <
                  (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 ∧
                (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 <
                  2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) *
                    (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) / η_p}) ≤
        (1 / (Real.log 2 * L)) ^ (s - i.1) * gTriple (fS S) := fun S _ => by
      set hS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
      set j := jOf S.1 hS
      have hfac : ∀ q : Fin s → Fin J,
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) * μ_r (q i) =
          ∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 ≤ r'.1), μ_r (q r') := fun q => by
        have hsp : (Finset.univ.filter fun r' : Fin s => i.1 ≤ r'.1) =
            insert i (Finset.univ.filter fun r' : Fin s => i.1 < r'.1) := by
          ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h => eq_or_lt_of_le h |>.elim (fun he => Or.inl (Fin.ext he.symm)) Or.inr,
            fun h => h.elim (fun he => he ▸ le_rfl) le_of_lt⟩
        rw [hsp, Finset.prod_insert (by simp), mul_comm]
      let midSet : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
        A_scale * (convQ α (j il) : ℝ) < (convQ α (j i - G₁) : ℝ) ^ 2 ∧
        (convQ α (j i - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α (j il) : ℝ) / η_p}
      have hsum_rew2 : ∑ q : Fin s → Fin J,
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
          μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
            ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 → lo_r (q t) < cfDigit α (j t) ∧ cfDigit α (j t) ≤ hi_r (q t)} ∩ midSet) =
          ∑ q : Fin s → Fin J,
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 ≤ r'.1), μ_r (q r')) *
          (volume.restrict (Ioo (0 : ℝ) 1)).real
            ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q t.1) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q t.1)} ∩ midSet) :=
        Finset.sum_congr rfl fun q _ => by
          rw [hfac q]; congr 3; ext α; simp
      rw [hsum_rew2]
      rw [sum_pi_factor_ge (s := s) (J := J) (i := i.1) (le_of_lt i.2) μ_r (fun q₁ =>
        (volume.restrict (Ioo (0 : ℝ) 1)).real
          ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)} ∩ midSet))]
      obtain ⟨hmeas, hpw, hsub⟩ := hE_disj S i
      have hm_mid : MeasurableSet midSet :=
        measurableSet_Ioo.inter (((Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.compl).inter
          ((measurableSet_lt (measurable_const.mul ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ (j il))))
              (((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ (j i - G₁))).pow_const 2)).inter
            (measurableSet_lt (((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ (j i - G₁))).pow_const 2)
              ((measurable_const.mul ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ (j il)))).div_const η_p))))
      have hpre_eq : ∀ t : {t : Fin s // t.1 < i.1}, j t.1 ∈ S.1.filter (· < j i) := fun t =>
        Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S.1 hS t.1, (S.1.orderEmbOfFin hS).strictMono t.2⟩
      have hpre_card : (S.1.filter (· < j i)).card = i.1 := by
        have himg : (Finset.univ.filter fun t : Fin s => t.1 < i.1).image j = S.1.filter (· < j i) := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨Finset.orderEmbOfFin_mem S.1 hS t, (S.1.orderEmbOfFin hS).strictMono ht⟩
          · rintro ⟨hm, hmlt⟩
            have hmem : m ∈ Set.range (S.1.orderEmbOfFin hS) := by simpa [Finset.range_orderEmbOfFin] using hm
            obtain ⟨t, rfl⟩ := hmem
            exact ⟨t, (S.1.orderEmbOfFin hS).strictMono.lt_iff_lt.mp hmlt, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ (S.1.orderEmbOfFin hS).injective]
        have himg2 : (Finset.univ.filter fun t : Fin s => t.1 < i.1).image Fin.val = Finset.range i.1 := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          exact ⟨fun ⟨t, ht, heq⟩ => heq ▸ ht, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg2, Finset.card_range]
      have hjl_eq : ((S.1.filter (· < j i)).orderEmbOfFin hpre_card) ⟨il.1, hlt⟩ = j il := by
        have h1 : ∀ t : Fin i.1, ((S.1.filter (· < j i)).orderEmbOfFin hpre_card) t = j ⟨t.1, by omega⟩ := by
          let f' : Fin i.1 ↪o ℕ :=
            OrderEmbedding.ofStrictMono (fun t => j ⟨t.1, by omega⟩) (fun a b hab =>
              (S.1.orderEmbOfFin hS).strictMono (by show a.1 < b.1; exact hab))
          have hrng : Set.range f' = (S.1.filter (· < j i) : Set ℕ) := by
            ext m; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_filter]
            constructor
            · rintro ⟨t, rfl⟩; exact ⟨Finset.orderEmbOfFin_mem S.1 hS ⟨t.1, by omega⟩,
                (S.1.orderEmbOfFin hS).strictMono (show (⟨t.1, by omega⟩ : Fin s) < i from t.2)⟩
            · rintro ⟨hm, hmlt⟩
              obtain ⟨t, rfl⟩ : m ∈ Set.range (S.1.orderEmbOfFin hS) := by simpa [Finset.range_orderEmbOfFin] using hm
              have hti : t.1 < i.1 := (S.1.orderEmbOfFin hS).strictMono.lt_iff_lt.mp hmlt
              exact ⟨⟨t.1, hti⟩, rfl⟩
          have heq := Finset.orderEmbOfFin_unique hpre_card
            (fun t => Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S.1 hS ⟨t.1, by omega⟩,
              (S.1.orderEmbOfFin hS).strictMono (show (⟨t.1, by omega⟩ : Fin s) < i from t.2)⟩) f'.strictMono
          exact fun t => by simpa [f'] using (congrFun heq t).symm
        exact h1 ⟨il.1, hlt⟩
      have hu : (∑ q₁ : {t : Fin s // t.1 < i.1} → Fin J,
            (volume.restrict (Ioo (0 : ℝ) 1)).real
              ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)} ∩ midSet)) =
          (volume.restrict (Ioo (0 : ℝ) 1)).real
            (⋃ q₁ : {t : Fin s // t.1 < i.1} → Fin J,
              {α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)} ∩ midSet) :=
        (measureReal_iUnion_fintype (μ := volume.restrict (Ioo (0 : ℝ) 1))
          (fun q₁ q₂ hne => (hpw hne).mono Set.inter_subset_left Set.inter_subset_left)
          fun q₁ => (hmeas q₁).inter hm_mid).symm
      have hsub_u : (⋃ q₁ : {t : Fin s // t.1 < i.1} → Fin J, {α ∈ Ioo (0 : ℝ) 1 | ∀ t : {t : Fin s // t.1 < i.1}, lo_r (q₁ t) < cfDigit α (j t.1) ∧ cfDigit α (j t.1) ≤ hi_r (q₁ t)} ∩ midSet) ⊆
          {α ∈ Ioo (0 : ℝ) 1 | ∀ m ∈ S.1.filter (· < j i), L < (cfDigit α m : ℝ)} ∩ midSet := by
        refine Set.iUnion_subset fun q₁ α hα => ⟨⟨hα.1.1, fun m hm => ?_⟩, hα.2⟩
        obtain ⟨t, rfl⟩ : m ∈ Set.range (S.1.orderEmbOfFin hS) := by simpa [Finset.range_orderEmbOfFin] using (Finset.mem_filter.mp hm).1
        have hti : t.1 < i.1 := (S.1.orderEmbOfFin hS).strictMono.lt_iff_lt.mp (Finset.mem_filter.mp hm).2
        exact (hsub q₁ hα.1).2 ⟨t, hti⟩
      have hg_eq : gTriple (fS S) = (volume.restrict (Ioo (0 : ℝ) 1)).real
          ({α ∈ Ioo (0 : ℝ) 1 | ∀ m ∈ S.1.filter (· < j i), L < (cfDigit α m : ℝ)} ∩ midSet) := by
        dsimp [gTriple, fS]; rw [dif_pos hpre_card]; congr 1; ext α
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_filter, midSet]
        rw [hjl_eq]
      rw [mul_comm, hg_eq]
      exact mul_le_mul (pow_le_pow_left₀ hsum_μ_nn hμ_sum _)
        (hu.trans_le (measureReal_mono hsub_u (measure_ne_top _ _)))
        (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (by positivity)
    have hmap_inj : Set.InjOn fS (Sep_s.attach : Set {x // x ∈ Sep_s}) := fun S₁ _ S₂ _ heq => by
      dsimp [fS] at heq
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have h3 := (Prod.mk.inj (Prod.mk.inj heq).2).2
      apply Subtype.ext; ext x
      constructor
      · intro hx; rcases lt_trichotomy x (jOf S₁.1 _ i) with hlt' | heq_x | hgt'
        · exact (Finset.mem_filter.mp (h1 ▸ Finset.mem_filter.mpr ⟨hx, hlt'⟩)).1
        · rw [heq_x, h2]; exact Finset.orderEmbOfFin_mem S₂.1 _ i
        · exact (Finset.mem_filter.mp (h3 ▸ Finset.mem_filter.mpr ⟨hx, hgt'⟩)).1
      · intro hx; rcases lt_trichotomy x (jOf S₂.1 _ i) with hlt' | heq_x | hgt'
        · exact (Finset.mem_filter.mp (h1.symm ▸ Finset.mem_filter.mpr ⟨hx, hlt'⟩)).1
        · rw [heq_x, ← h2]; exact Finset.orderEmbOfFin_mem S₁.1 _ i
        · exact (Finset.mem_filter.mp (h3.symm ▸ Finset.mem_filter.mpr ⟨hx, hgt'⟩)).1
    have hmap_mem : ∀ S ∈ Sep_s.attach, fS S ∈ P_pre ×ˢ (Finset.Ico G_sep r ×ˢ P_post) := fun S _ => by
      set hS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
      set hSsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).1
      set hSsep := (Finset.mem_filter.mp S.2).2
      set j := jOf S.1 hS
      have hpre_card : (S.1.filter (· < j i)).card = i.1 := by
        have himg : (Finset.univ.filter fun t : Fin s => t.1 < i.1).image j = S.1.filter (· < j i) := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ⟨Finset.orderEmbOfFin_mem S.1 hS t, (S.1.orderEmbOfFin hS).strictMono ht⟩
          · rintro ⟨hm, hmlt⟩
            obtain ⟨t, rfl⟩ : m ∈ Set.range (S.1.orderEmbOfFin hS) := by simpa [Finset.range_orderEmbOfFin] using hm
            exact ⟨t, (S.1.orderEmbOfFin hS).strictMono.lt_iff_lt.mp hmlt, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ (S.1.orderEmbOfFin hS).injective]
        have himg2 : (Finset.univ.filter fun t : Fin s => t.1 < i.1).image Fin.val = Finset.range i.1 := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          exact ⟨fun ⟨t, ht, heq⟩ => heq ▸ ht, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg2, Finset.card_range]
      have hpost_card : (S.1.filter (j i < ·)).card = s - 1 - i.1 := by
        have hdisj_p : Disjoint (S.1.filter (· < j i)) (S.1.filter (j i < ·)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hun : insert (j i) (S.1.filter (· < j i) ∪ S.1.filter (j i < ·)) = S.1 := by
          ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
            · exact Finset.orderEmbOfFin_mem S.1 hS i
            · exact hx
            · exact hx
          · intro hx; rcases lt_trichotomy x (j i) with h | h | h
            · exact Or.inr (Or.inl ⟨hx, h⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨hx, h⟩)
        have hnm : j i ∉ S.1.filter (· < j i) ∪ S.1.filter (j i < ·) := by simp
        have hcs : S.1.card = 1 + (S.1.filter (· < j i)).card + (S.1.filter (j i < ·)).card := by
          conv_lhs => rw [← hun]
          rw [Finset.card_insert_of_notMem hnm, Finset.card_union_of_disjoint hdisj_p]; omega
        omega
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨fun x hx => hSsub (Finset.mem_filter.mp hx).1, hpre_card⟩,
          fun a ha b hb hab => hSsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab⟩,
        Finset.mem_product.mpr ⟨hSsub (Finset.orderEmbOfFin_mem S.1 hS i),
          Finset.mem_powersetCard.mpr ⟨fun x hx => hSsub (Finset.mem_filter.mp hx).1, hpost_card⟩⟩⟩
    have hsum_mid : ∑ A ∈ P_pre, ∑ ji ∈ Finset.Ico G_sep r, gTriple (A, ji, ∅) ≤
        (r : ℝ) ^ i.1 * (Real.exp 2 / (Real.log 2 * L)) ^ i.1 * M_log := by
      have hper_A : ∀ A ∈ P_pre, ∑ ji ∈ Finset.Ico G_sep r, gTriple (A, ji, ∅) ≤
          (Real.exp 2 / (Real.log 2 * L)) ^ i.1 * M_log := fun A hAP => by
        have hAsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAP).1).1
        have hAcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAP).1).2
        have hAsep := (Finset.mem_filter.mp hAP).2
        set jl := (A.orderEmbOfFin hAcard) ⟨il.1, hlt⟩
        let E_A : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | ∀ m ∈ A, L < (cfDigit α m : ℝ)}
        have hm_EA : MeasurableSet E_A :=
          measurableSet_Ioo.inter (by
            change MeasurableSet {α : ℝ | ∀ m ∈ A, L < (cfDigit α m : ℝ)}
            have : {α : ℝ | ∀ m ∈ A, L < (cfDigit α m : ℝ)} = ⋂ m ∈ A, {α : ℝ | L < (cfDigit α m : ℝ)} := by ext α; simp
            rw [this]; exact MeasurableSet.biInter A.countable_toSet fun m _ =>
              measurableSet_lt measurable_const ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_cfDigit m)))
        let M_set : ℕ → Set ℝ := fun ji =>
          {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
            A_scale * (convQ α jl : ℝ) < (convQ α (ji - G₁) : ℝ) ^ 2 ∧
            (convQ α (ji - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α jl : ℝ) / η_p}
        have hm_M : ∀ ji, MeasurableSet (M_set ji) := fun ji =>
          measurableSet_Ioo.inter ((MeasurableSet.compl (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet).inter
            ((measurableSet_lt (measurable_const.mul ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ jl)))
                (((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ (ji - G₁))).pow_const 2)).inter
              (measurableSet_lt (((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ (ji - G₁))).pow_const 2)
                ((measurable_const.mul ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ jl))).div_const η_p))))
        have hrew : ∑ ji ∈ Finset.Ico G_sep r, gTriple (A, ji, ∅) =
            ∫ α in E_A, ∑ ji ∈ Finset.Ico G_sep r, (M_set ji).indicator (fun _ => (1 : ℝ)) α := by
          have h1 : ∀ ji ∈ Finset.Ico G_sep r, gTriple (A, ji, ∅) =
              ∫ α in E_A, (M_set ji).indicator (fun _ => (1 : ℝ)) α := fun ji _ => by
            dsimp [gTriple]; rw [dif_pos hAcard]
            rw [integral_indicator (hm_M ji), Measure.restrict_restrict (hm_M ji),
              setIntegral_const, smul_eq_mul, mul_one]
            have hsub_em : E_A ∩ M_set ji ⊆ Ioo (0 : ℝ) 1 := fun _ hx => hx.1.1
            simp only [Measure.real]
            rw [Measure.restrict_apply (hm_EA.inter (hm_M ji)), Set.inter_eq_left.mpr hsub_em, Set.inter_comm]
          rw [Finset.sum_congr rfl h1, ← integral_finsetSum _ fun ji _ =>
            (integrableOn_const (C := (1 : ℝ)) (hs := by
              exact (measure_mono (fun α hα => hα.1)).trans_lt (by simp [Real.volume_Ioo]) |>.ne)).indicator (hm_M ji)]
        rw [hrew]
        have hpt_cnt : ∀ α ∈ E_A, Irrational α →
            ∑ ji ∈ Finset.Ico G_sep r, (M_set ji).indicator (fun _ => (1 : ℝ)) α ≤ M_log := fun α hα hαi => by
          classical
          have hq_pos : (0 : ℝ) < (convQ α jl : ℝ) := by
            have := convQ_pos hα.1.1 hα.1.2 hαi jl; exact_mod_cast this
          have hA_pos : 0 < A_scale * (convQ α jl : ℝ) := mul_pos hA hq_pos
          have hAB' : A_scale * (convQ α jl : ℝ) ≤ 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α jl : ℝ) / η_p := by
            rw [show 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α jl : ℝ) / η_p =
              (2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) / η_p) * (convQ α jl : ℝ) by ring]
            exact mul_le_mul_of_nonneg_right hAB hq_pos.le
          let F_ji := (Finset.Ico G_sep r).filter fun ji =>
            A_scale * (convQ α jl : ℝ) < (convQ α (ji - G₁) : ℝ) ^ 2 ∧
            (convQ α (ji - G₁) : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α jl : ℝ) / η_p
          have hsum_eq : ∑ ji ∈ Finset.Ico G_sep r, (M_set ji).indicator (fun _ => (1 : ℝ)) α = (F_ji.card : ℝ) := by
            have hfe : (Finset.Ico G_sep r).filter (fun ji => α ∈ M_set ji) = F_ji := by
              ext ji; simp only [Finset.mem_filter, Set.mem_ofPred_eq, M_set, F_ji, hα.1, hαi, true_and]
            rw [show ∑ ji ∈ Finset.Ico G_sep r, (M_set ji).indicator (fun _ => (1 : ℝ)) α =
                ∑ ji ∈ (Finset.Ico G_sep r).filter (fun ji => α ∈ M_set ji), (1 : ℝ) by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun ji _ => by by_cases hm : α ∈ M_set ji <;> simp [hm]]
            rw [hfe, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hsum_eq]
          have hinj : Set.InjOn (fun ji => ji - G₁) (F_ji : Set ℕ) := fun a ha b hb heq => by
            have ha1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).1
            have hb1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).1
            dsimp only at heq; omega
          have hsub_r : F_ji.image (fun ji => ji - G₁) ⊆
              (Finset.range r).filter fun m =>
                A_scale * (convQ α jl : ℝ) < (convQ α m : ℝ) ^ 2 ∧
                (convQ α m : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α jl : ℝ) / η_p := by
            intro m hm; obtain ⟨ji, hji, rfl⟩ := Finset.mem_image.mp hm
            obtain ⟨hji_ico, hji_b⟩ := Finset.mem_filter.mp hji
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hji_ico).2; omega), hji_b⟩
          have hcard_le : (F_ji.card : ℝ) ≤
              (((Finset.range r).filter fun m =>
                A_scale * (convQ α jl : ℝ) < (convQ α m : ℝ) ^ 2 ∧
                (convQ α m : ℝ) ^ 2 < 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) * (convQ α jl : ℝ) / η_p).card : ℝ) := by
            rw [← Finset.card_image_of_injOn hinj]; exact_mod_cast Finset.card_le_card hsub_r
          refine hcard_le.trans ((mid_count_bound hα.1.1 hα.1.2 hαi hA_pos hAB' r).trans_eq ?_)
          dsimp [M_log]; congr 3; field_simp [hq_pos.ne', hA.ne', hηp.ne']
        have hvol_EA : (volume.restrict (Ioo (0 : ℝ) 1)).real E_A ≤ (Real.exp 2 / (Real.log 2 * L)) ^ i.1 := by
          have hbd := vol_prod_ind_digits_le hL i.1 (fun t => A.orderEmbOfFin hAcard t)
            (fun a b hab => (A.orderEmbOfFin hAcard).strictMono hab)
          refine (measureReal_mono (fun α hα t => hα.2 _ (Finset.orderEmbOfFin_mem A hAcard t)) (measure_ne_top _ _)).trans hbd
        haveI : IsFiniteMeasure (volume.restrict E_A) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono fun (_ : ℝ) (h : _ ∈ E_A) => h.1).trans_lt (by simp [Real.volume_Ioo])⟩
        calc ∫ α in E_A, ∑ ji ∈ Finset.Ico G_sep r, (M_set ji).indicator (fun _ => (1 : ℝ)) α
            ≤ ∫ _ in E_A, M_log := setIntegral_mono_ae_restrict
              (Integrable.of_bound (Finset.measurable_sum _ fun ji _ => measurable_const.indicator (hm_M ji)).aestronglyMeasurable
                ((Finset.Ico G_sep r).card : ℝ) (Eventually.of_forall fun α => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun ji _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
                  exact (Finset.sum_le_sum fun ji _ => by
                    show (M_set ji).indicator (fun _ => (1 : ℝ)) α ≤ 1
                    by_cases hmi : α ∈ M_set ji
                    · rw [Set.indicator_of_mem hmi]
                    · rw [Set.indicator_of_notMem hmi]; norm_num).trans_eq (by simp)))
              (integrableOn_const (C := M_log) (hs := (measure_mono (fun (_ : ℝ) (hα : _ ∈ E_A) => hα.1)).trans_lt (by simp [Real.volume_Ioo]) |>.ne))
              (by
                filter_upwards [ae_restrict_mem hm_EA, ae_restrict_of_ae_restrict_of_subset (fun (_ : ℝ) (hα : _ ∈ E_A) => hα.1) ae_irrational_Ioo] with α hα hαi
                exact hpt_cnt α hα hαi)
          _ = M_log * volume.real E_A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ = M_log * (volume.restrict (Ioo (0 : ℝ) 1)).real E_A := by
              congr 1; simp only [Measure.real]; rw [Measure.restrict_apply hm_EA, Set.inter_eq_left.mpr (fun (_ : ℝ) (hα : _ ∈ E_A) => hα.1)]
          _ ≤ (Real.exp 2 / (Real.log 2 * L)) ^ i.1 * M_log := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hvol_EA hMlog_nn
      have hcard_Ppre : (P_pre.card : ℝ) ≤ (r : ℝ) ^ i.1 := by
        calc (P_pre.card : ℝ) ≤ (((Finset.Ico G_sep r).powersetCard i.1).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          _ = ((Finset.Ico G_sep r).card.choose i.1 : ℝ) := by simp [Finset.card_powersetCard]
          _ ≤ (r.choose i.1 : ℝ) := by exact_mod_cast Nat.choose_le_choose i.1 (by simp [Nat.card_Ico])
          _ ≤ (r : ℝ) ^ i.1 := (choose_le_pow_div_factorial r i.1).trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _))
      calc _ ≤ ∑ _ ∈ P_pre, (Real.exp 2 / (Real.log 2 * L)) ^ i.1 * M_log := Finset.sum_le_sum hper_A
        _ = (P_pre.card : ℝ) * ((Real.exp 2 / (Real.log 2 * L)) ^ i.1 * M_log) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (r : ℝ) ^ i.1 * (Real.exp 2 / (Real.log 2 * L)) ^ i.1 * M_log := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard_Ppre (by positivity)
    have hcard_Ppost : (P_post.card : ℝ) ≤ (r : ℝ) ^ (s - 1 - i.1) := by
      calc (P_post.card : ℝ) = ((Finset.Ico G_sep r).card.choose (s - 1 - i.1) : ℝ) := by simp [P_post, Finset.card_powersetCard]
        _ ≤ (r.choose (s - 1 - i.1) : ℝ) := by exact_mod_cast Nat.choose_le_choose _ (by simp [Nat.card_Ico])
        _ ≤ (r : ℝ) ^ (s - 1 - i.1) := (choose_le_pow_div_factorial r _).trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _))
    have hg_indep : ∀ A ji B, gTriple (A, ji, B) = gTriple (A, ji, ∅) := fun _ _ _ => rfl
    calc _ ≤ (1 / (Real.log 2 * L)) ^ (s - i.1) * ∑ S ∈ Sep_s.attach, gTriple (fS S) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hper_S
      _ = (1 / (Real.log 2 * L)) ^ (s - i.1) * ∑ p ∈ Sep_s.attach.image fS, gTriple p := by
          rw [Finset.sum_image hmap_inj]
      _ ≤ (1 / (Real.log 2 * L)) ^ (s - i.1) * ∑ p ∈ P_pre ×ˢ (Finset.Ico G_sep r ×ˢ P_post), gTriple p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
            obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hp; exact hmap_mem S hS)
            fun p _ _ => by
              dsimp [gTriple]; split_ifs
              · exact measureReal_nonneg
              · exact le_rfl) (by positivity)
      _ = (1 / (Real.log 2 * L)) ^ (s - i.1) * (P_post.card : ℝ) *
            ∑ A ∈ P_pre, ∑ ji ∈ Finset.Ico G_sep r, gTriple (A, ji, ∅) := by
          rw [Finset.sum_product]; simp_rw [Finset.sum_product, hg_indep, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ (1 / (Real.log 2 * L)) ^ (s - i.1) * (r : ℝ) ^ (s - 1 - i.1) *
            ((r : ℝ) ^ i.1 * (Real.exp 2 / (Real.log 2 * L)) ^ i.1 * M_log) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcard_Ppost (by positivity)) hsum_mid
            (Finset.sum_nonneg fun A _ => Finset.sum_nonneg fun ji _ => by
              dsimp [gTriple]; split_ifs
              · exact measureReal_nonneg
              · exact le_rfl)
            (by positivity)
      _ ≤ C_b ^ (s - 1) * (1 / (Real.log 2 * L)) * M_log := by
          have hexp1 : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have h1 : (1 / (Real.log 2 * L)) ^ (s - i.1) =
              (1 / (Real.log 2 * L)) ^ (s - 1 - i.1) * (1 / (Real.log 2 * L)) := by
            rw [← pow_succ]; congr 1; omega
          rw [h1]
          calc _ = ((r : ℝ) * (1 / (Real.log 2 * L))) ^ (s - 1 - i.1) *
                  ((r : ℝ) * (Real.exp 2 / (Real.log 2 * L))) ^ i.1 * (1 / (Real.log 2 * L)) * M_log := by
                rw [mul_pow, mul_pow]; ring
            _ ≤ C_b ^ (s - 1 - i.1) * C_b ^ i.1 * (1 / (Real.log 2 * L)) * M_log := by
                have ha : (r : ℝ) * (1 / (Real.log 2 * L)) ≤ C_b := by
                  dsimp [C_b]; rw [show (r : ℝ) * (1 / (Real.log 2 * L)) = (r : ℝ) * 1 / (Real.log 2 * L) by ring]
                  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg _)) (by positivity)
                have hb : (r : ℝ) * (Real.exp 2 / (Real.log 2 * L)) = C_b := by dsimp [C_b]; ring
                rw [hb]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha _) (by positivity)) (by positivity)) hMlog_nn
            _ = C_b ^ (s - 1) * (1 / (Real.log 2 * L)) * M_log := by
                rw [← pow_add, show s - 1 - i.1 + i.1 = s - 1 by omega]
      _ ≤ (C_b + 1) ^ s * (1 / (Real.log 2 * L)) * M_log := by
          have hpow : C_b ^ (s - 1) ≤ (C_b + 1) ^ s :=
            (pow_le_pow_left₀ hCb_nn (by linarith) (s - 1)).trans (pow_le_pow_right₀ (by linarith) (by omega))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) hMlog_nn
  have hper_il : ∀ il : Fin s,
      ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, term_il S q il ≤
        (T : ℝ) * ((J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * (r : ℝ) ^ s * err_pt +
          (1 + Real.exp 2) * (C_b + 1) ^ s * (1 / (Real.log 2 * L)) * M_log +
          (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * (C_b + 1) ^ s) := fun il => by
    have hcard_sep : (Sep_s.card : ℝ) ≤ (r : ℝ) ^ s := by
      calc (Sep_s.card : ℝ) ≤ (((Finset.Ico G_sep r).powersetCard s).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = ((Finset.Ico G_sep r).card.choose s : ℝ) := by simp [Finset.card_powersetCard]
        _ ≤ (r.choose s : ℝ) := by exact_mod_cast Nat.choose_le_choose s (by simp [Nat.card_Ico])
        _ ≤ (r : ℝ) ^ s := (choose_le_pow_div_factorial r s).trans (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _))
    have hcard_gt : ((Finset.univ.filter fun i : Fin s => il.1 < i.1).card : ℝ) + 1 ≤ (T : ℝ) := by
      have h1 : (Finset.univ.filter fun i : Fin s => il.1 < i.1).card + 1 ≤ s := by
        have hss : insert il (Finset.univ.filter fun i : Fin s => il.1 < i.1) ⊆ Finset.univ := Finset.subset_univ _
        have hnm : il ∉ Finset.univ.filter fun i : Fin s => il.1 < i.1 := by simp
        have := Finset.card_le_card hss; rw [Finset.card_insert_of_notMem hnm, Finset.card_univ, Fintype.card_fin] at this
        omega
      exact_mod_cast h1.trans hsT
    have htail_il : ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J,
        (∏ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1), μ_r (q i)) * (128 * Q / (n : ℝ)) ≤
        (J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * (r : ℝ) ^ s * (128 * Q / (n : ℝ)) := by
      calc _ = ∑ _ ∈ Sep_s.attach, (∑ q : Fin s → Fin J, ∏ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1), μ_r (q i)) * (128 * Q / (n : ℝ)) := by
            refine Finset.sum_congr rfl fun S _ => (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ _ ∈ Sep_s.attach, (J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * (128 * Q / (n : ℝ)) :=
            Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hq_tail il) (by positivity)
        _ = (Sep_s.card : ℝ) * ((J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * (128 * Q / (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
        _ ≤ (r : ℝ) ^ s * ((J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * (128 * Q / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_sep (by positivity)
        _ = _ := by ring
    have hper_i : ∀ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1),
        ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J,
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
          (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
            (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
            (1 + Real.exp 2) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
              ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                  lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                  cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ∩
                {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                  A_scale * (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) <
                    (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 ∧
                  (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 <
                    2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) *
                      (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) / η_p}) +
            (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
              {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)}) ≤
        (J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * (r : ℝ) ^ s *
            (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) +
          (1 + Real.exp 2) * (C_b + 1) ^ s * (1 / (Real.log 2 * L)) * M_log +
          (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * (C_b + 1) ^ s := fun i hi => by
      have hsp_sum : ∀ (S : {x // x ∈ Sep_s}) (q : Fin s → Fin J),
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
            (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
              (1 + Real.exp 2) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
                ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                    lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                    cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ∩
                  {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                    A_scale * (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) <
                      (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 ∧
                    (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 <
                      2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) *
                        (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) / η_p}) +
              (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
                {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                  lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                  cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)}) =
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
            (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) +
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
            ((1 + Real.exp 2) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
              ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                  lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                  cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ∩
                {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                  A_scale * (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) <
                    (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 ∧
                  (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 <
                    2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) *
                      (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) / η_p})) +
          (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
            ((6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
              {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)}) :=
        fun _ _ => by ring
      simp_rw [hsp_sum, Finset.sum_add_distrib]
      have ha_bd : ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J,
            (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
            (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) ≤
          (J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * (r : ℝ) ^ s *
            (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) := by
        calc _ = ∑ _ ∈ Sep_s.attach, (∑ q : Fin s → Fin J, ∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) * _ :=
              Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ _ ∈ Sep_s.attach, (J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * _ :=
              Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (hq_tail i) (by positivity)
          _ = (Sep_s.card : ℝ) * ((J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * _) := by
              rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          _ ≤ (r : ℝ) ^ s * ((J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * _) :=
              mul_le_mul_of_nonneg_right hcard_sep (by positivity)
          _ = _ := by ring
      have hb_bd : ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J,
            (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
            ((1 + Real.exp 2) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
              ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                  lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                  cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ∩
                {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                  A_scale * (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) <
                    (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 ∧
                  (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 <
                    2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) *
                      (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) / η_p})) ≤
          (1 + Real.exp 2) * (C_b + 1) ^ s * (1 / (Real.log 2 * L)) * M_log := by
        have hrew : ∀ (S : {x // x ∈ Sep_s}) (q : Fin s → Fin J),
            (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) * ((1 + Real.exp 2) * μ_r (q i) *
              (volume.restrict (Ioo (0 : ℝ) 1)).real
                ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                    lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                    cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ∩
                  {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                    A_scale * (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) <
                      (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 ∧
                    (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 <
                      2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) *
                        (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) / η_p})) =
            (1 + Real.exp 2) * ((∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) * μ_r (q i) *
              (volume.restrict (Ioo (0 : ℝ) 1)).real
                ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                    lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                    cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ∩
                  {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                    A_scale * (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) <
                      (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 ∧
                    (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 <
                      2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) *
                        (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) / η_p})) :=
          fun _ _ => by ring
        simp_rw [hrew, ← Finset.mul_sum]
        calc _ ≤ (1 + Real.exp 2) * ((C_b + 1) ^ s * (1 / (Real.log 2 * L)) * M_log) :=
              mul_le_mul_of_nonneg_left (hmid_sum il i (Finset.mem_filter.mp hi).2) (by positivity)
          _ = _ := by ring
      have hc_bd' : ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J,
            (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
            ((6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
              {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)}) ≤
          (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * (C_b + 1) ^ s := by
        have hrew : ∀ (S : {x // x ∈ Sep_s}) (q : Fin s → Fin J),
            (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
              ((6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μ_r (q i) *
                (volume.restrict (Ioo (0 : ℝ) 1)).real
                  {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                    lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                    cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)}) =
            (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) *
              ((∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) * μ_r (q i) *
                (volume.restrict (Ioo (0 : ℝ) 1)).real
                  {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                    lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                    cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)}) :=
          fun _ _ => by ring
        simp_rw [hrew, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hmix_sum il i) (by positivity)
      exact add_le_add (add_le_add ha_bd hb_bd) hc_bd'
    dsimp [term_il]
    simp_rw [Finset.sum_add_distrib]
    let f_sw : {x // x ∈ Sep_s} → (Fin s → Fin J) → Fin s → ℝ := fun S q i =>
      (∏ r' ∈ Finset.univ.filter (fun r' : Fin s => i.1 < r'.1), μ_r (q r')) *
        (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
          (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)) +
          (1 + Real.exp 2) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
            ({α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
                lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
                cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)} ∩
              {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
                A_scale * (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) <
                  (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 ∧
                (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 i - G₁) : ℝ) ^ 2 <
                  2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) *
                    (convQ α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 il) : ℝ) / η_p}) +
          (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * μ_r (q i) * (volume.restrict (Ioo (0 : ℝ) 1)).real
            {α ∈ Ioo (0 : ℝ) 1 | ∀ t : Fin s, t.1 < i.1 →
              lo_r (q t) < cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ∧
              cfDigit α (jOf S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 t) ≤ hi_r (q t)})
    have hsw : ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, ∑ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1), f_sw S q i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1), ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, f_sw S q i := by
      calc _ = ∑ S ∈ Sep_s.attach, ∑ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1), ∑ q : Fin s → Fin J, f_sw S q i :=
            Finset.sum_congr rfl fun S _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    change ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, (∏ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1), μ_r (q i)) * (128 * Q / (n : ℝ)) +
        ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, ∑ i ∈ Finset.univ.filter (fun i : Fin s => il.1 < i.1), f_sw S q i ≤ _
    rw [hsw]
    have hsum_i := (Finset.sum_le_sum hper_i).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    set B_q := (J : ℝ) ^ s * (max 1 ((r : ℝ) / (Real.log 2 * L))) ^ s * (r : ℝ) ^ s
    set B_m := (1 + Real.exp 2) * (C_b + 1) ^ s * (1 / (Real.log 2 * L)) * M_log +
      (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * (C_b + 1) ^ s
    have hBm_nn : 0 ≤ B_m := by positivity
    have hBq_nn : 0 ≤ B_q := by positivity
    have h1 : B_q * (128 * Q / (n : ℝ)) +
        ((Finset.univ.filter fun i : Fin s => il.1 < i.1).card : ℝ) *
          (B_q * (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) + B_m) ≤
        (1 + ((Finset.univ.filter fun i : Fin s => il.1 < i.1).card : ℝ)) * (B_q * err_pt + B_m) := by
      dsimp [err_pt]; have hcn : (0 : ℝ) ≤ ((Finset.univ.filter fun i : Fin s => il.1 < i.1).card : ℝ) := Nat.cast_nonneg _
      nlinarith [show 0 ≤ B_q * (128 * Q / (n : ℝ)) by positivity,
        show 0 ≤ B_q * (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) by positivity]
    calc _ ≤ (1 + ((Finset.univ.filter fun i : Fin s => il.1 < i.1).card : ℝ)) * (B_q * err_pt + B_m) := by
            linarith only [htail_il, hsum_i, h1]
      _ ≤ (T : ℝ) * (B_q * err_pt + B_m) := mul_le_mul_of_nonneg_right (by linarith only [hcard_gt]) (by positivity)
      _ = _ := by dsimp [B_q, B_m]; ring
  calc _ ≤ (4 * (K_f : ℝ)) ^ s * ∑ il : Fin s, ∑ S ∈ Sep_s.attach, ∑ q : Fin s → Fin J, term_il S q il := hstep1
    _ ≤ (4 * (K_f : ℝ)) ^ s * ∑ _ : Fin s, (T : ℝ) * _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun il _ => hper_il il) (by positivity)
    _ = (4 * (K_f : ℝ)) ^ s * ((s : ℝ) * ((T : ℝ) * _)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (4 * (K_f : ℝ)) ^ s * ((T : ℝ) * ((T : ℝ) * _)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hsT) (by positivity)) (by positivity)
    _ = _ := by ring

private lemma factorial_mul_elem_sym_le_pow (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∀ (r s : ℕ), (s.factorial : ℝ) * ∑ S ∈ (Finset.range r).powersetCard s, ∏ j ∈ S, w j ≤
      (∑ j ∈ Finset.range r, w j) ^ s
  | _, 0 => by simp
  | r, s + 1 => by
      have ih := factorial_mul_elem_sym_le_pow w hw r s
      have h1 : ((s + 1 : ℕ) : ℝ) * ∑ S ∈ (Finset.range r).powersetCard (s + 1), ∏ i ∈ S, w i =
          ∑ j ∈ Finset.range r, w j * ∑ T ∈ ((Finset.range r).erase j).powersetCard s, ∏ i ∈ T, w i := by
        have hLHS : ((s + 1 : ℕ) : ℝ) * ∑ S ∈ (Finset.range r).powersetCard (s + 1), ∏ i ∈ S, w i =
            ∑ S ∈ (Finset.range r).powersetCard (s + 1), ∑ j ∈ S, w j * ∏ i ∈ S.erase j, w i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
          have hcard : S.card = s + 1 := (Finset.mem_powersetCard.mp hS).2
          have hterm : ∀ j ∈ S, w j * ∏ i ∈ S.erase j, w i = ∏ i ∈ S, w i := fun j hj =>
            Finset.mul_prod_erase S w hj
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
        rw [hLHS]
        have hbij : ∑ S ∈ (Finset.range r).powersetCard (s + 1), ∑ j ∈ S, w j * ∏ i ∈ S.erase j, w i =
            ∑ p ∈ ((Finset.range r).powersetCard (s + 1)).sigma (fun S => S), w p.2 * ∏ i ∈ p.1.erase p.2, w i :=
          (Finset.sum_sigma ((Finset.range r).powersetCard (s + 1)) (fun S => S) (fun p => w p.2 * ∏ i ∈ p.1.erase p.2, w i)).symm
        have hbij2 : ∑ j ∈ Finset.range r, w j * ∑ T ∈ ((Finset.range r).erase j).powersetCard s, ∏ i ∈ T, w i =
            ∑ q ∈ (Finset.range r).sigma (fun j => ((Finset.range r).erase j).powersetCard s), w q.1 * ∏ i ∈ q.2, w i := by
          rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        rw [hbij, hbij2]
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1.erase p.2⟩)
          (fun p hp => by
            obtain ⟨hS, hj⟩ := Finset.mem_sigma.mp hp
            obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
            refine Finset.mem_sigma.mpr ⟨hsub hj, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
            · intro i hi; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, hsub (Finset.mem_erase.mp hi).2⟩
            · rw [Finset.card_erase_of_mem hj, hcard]; omega)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            obtain ⟨_, hj₁⟩ := Finset.mem_sigma.mp hp₁
            obtain ⟨_, hj₂⟩ := Finset.mem_sigma.mp hp₂
            have hfst : p₁.2 = p₂.2 := congrArg Sigma.fst heq
            have hsnd : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := by simpa using congrArg Sigma.snd heq
            have hS : p₁.1 = p₂.1 := by
              rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, hsnd, hfst]
            cases p₁; cases p₂; simp only at hfst hS; subst hfst; subst hS; rfl)
          (fun q hq => by
            obtain ⟨hj, hT⟩ := Finset.mem_sigma.mp hq
            obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
            have hnm : q.1 ∉ q.2 := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
            refine ⟨⟨insert q.1 q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self _ _⟩, ?_⟩
            · intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'
              · exact hj
              · exact (Finset.mem_erase.mp (hsub hi')).2
            · rw [Finset.card_insert_of_notMem hnm, hcard]
            · simp [Finset.erase_insert hnm])
          (fun _ _ => rfl)
      have hsub_le : ∀ j ∈ Finset.range r,
          ∑ T ∈ ((Finset.range r).erase j).powersetCard s, ∏ i ∈ T, w i ≤
          ∑ T ∈ (Finset.range r).powersetCard s, ∏ i ∈ T, w i := fun j _ =>
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.powersetCard_mono (Finset.erase_subset j (Finset.range r)))
          fun _ _ _ => Finset.prod_nonneg fun i _ => hw i
      calc ((s + 1).factorial : ℝ) * ∑ S ∈ (Finset.range r).powersetCard (s + 1), ∏ i ∈ S, w i
          = (s.factorial : ℝ) * (((s + 1 : ℕ) : ℝ) * ∑ S ∈ (Finset.range r).powersetCard (s + 1), ∏ i ∈ S, w i) := by
              rw [Nat.factorial_succ, Nat.cast_mul]; ring
        _ = (s.factorial : ℝ) * ∑ j ∈ Finset.range r, w j * ∑ T ∈ ((Finset.range r).erase j).powersetCard s, ∏ i ∈ T, w i := by
              rw [h1]
        _ ≤ (s.factorial : ℝ) * ∑ j ∈ Finset.range r, w j * ∑ T ∈ (Finset.range r).powersetCard s, ∏ i ∈ T, w i :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hsub_le j hj) (hw j)) (Nat.cast_nonneg _)
        _ = ((s.factorial : ℝ) * ∑ T ∈ (Finset.range r).powersetCard s, ∏ i ∈ T, w i) * ∑ j ∈ Finset.range r, w j := by
              rw [← Finset.sum_mul]; ring
        _ ≤ (∑ j ∈ Finset.range r, w j) ^ s * ∑ j ∈ Finset.range r, w j :=
              mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun j _ => hw j)
        _ = (∑ j ∈ Finset.range r, w j) ^ (s + 1) := by rw [pow_succ]

set_option maxHeartbeats 8000000 in
private lemma large_digits_charfun (geom_approx_int_eval : OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.H1) {t ε δ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ‖(∫ α in Ioo (0 : ℝ) 1,
          eChar 1 ((t / (2 * Real.pi * Real.log (n : ℝ))) *
            ∑ j ∈ Finset.range (rLow n),
              (-1 : ℝ) ^ j * (if ε * Real.log (n : ℝ) < (cfDigit α j : ℝ) then recTerm α n j else 0))) -
        Complex.exp (-(|t| / (2 * Real.pi)))‖ <
      t ^ 2 * ε + δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c_hi : ℝ := 12 * Real.log 2 / Real.pi ^ 2
  have hc_hi : 0 < c_hi := by positivity
  set C_d : ℝ := Real.exp 2 / Real.log 2
  have hCd : 0 < C_d := by positivity
  set C_big : ℝ := c_hi * Real.exp 2 / (Real.log 2 * ε)
  have hCbig : 0 < C_big := by positivity
  obtain ⟨M₀, hM₀1, hhuge⟩ := huge_digits_prob (show 0 < δ / 64 by positivity)
  set M_hi : ℝ := max M₀ (96 / δ)
  have hM_hi1 : 1 ≤ M_hi := hM₀1.trans (le_max_left _ _)
  have hM_tail : 3 / M_hi ≤ δ / 32 := by
    have h1 : 96 / δ ≤ M_hi := le_max_right _ _
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have := (div_le_iff₀ hδ).mp h1; linarith
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    ((Real.summable_pow_div_factorial (2 * C_big)).tendsto_atTop_zero.eventually (gt_mem_nhds (by positivity : 0 < δ / 64)))
  set T : ℕ := max 1 T0
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT_bd : (2 * C_big) ^ (T + 1) / ((T + 1).factorial : ℝ) < δ / 64 := hT0 (T + 1) (by omega)
  have hT_bd1 : C_big ^ (T + 1) / ((T + 1).factorial : ℝ) < δ / 64 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hCbig.le (by linarith : C_big ≤ 2 * C_big) _) (by positivity)).trans_lt hT_bd
  set L_log : ℝ := Real.log (4 * M_hi / ε) + 2
  have hL_log_pos : 0 < L_log := by
    have : 1 ≤ 4 * M_hi / ε := (one_le_div hε).mpr (by linarith)
    linarith [Real.log_nonneg this]
  set η_g : ℝ := min (1 / 2) (δ / (128 * (|t| + 1) * (c_hi * C_d + c_hi / Real.log 2 + 1) * L_log))
  have hηg_pos : 0 < η_g := lt_min (by norm_num) (by positivity)
  have hηg_half : η_g ≤ 1 / 2 := min_le_left _ _
  set ρ : ℝ := 1 + η_g
  have hρ_gt1 : 1 < ρ := by linarith
  have hρ_le2 : ρ ≤ 2 := by linarith
  have hexJ : ∃ k : ℕ, M_hi ≤ ε * ρ ^ k := by
    have htop := (tendsto_pow_atTop_atTop_of_one_lt hρ_gt1).eventually_ge_atTop (M_hi / ε)
    obtain ⟨k, hk⟩ := htop.exists
    exact ⟨k, by have := (div_le_iff₀ hε).mp hk; linarith⟩
  classical
  set J : ℕ := Nat.find hexJ
  have hJ_spec : M_hi ≤ ε * ρ ^ J := Nat.find_spec hexJ
  have hJ1 : 1 ≤ J := by
    by_contra h0; push_neg at h0; have : J = 0 := by omega
    rw [this, pow_zero, mul_one] at hJ_spec; linarith
  have hJ_ub : ε * ρ ^ J ≤ 2 * M_hi := by
    have hprev : ε * ρ ^ (J - 1) < M_hi := lt_of_not_ge (Nat.find_min hexJ (by omega))
    have : ε * ρ ^ J = ρ * (ε * ρ ^ (J - 1)) := by
      have hJeq : J = (J - 1) + 1 := by omega
      conv_lhs => rw [hJeq, pow_succ]
      ring
    rw [this]; nlinarith
  set M_hi' : ℝ := ε * ρ ^ J
  have hM_hi'_ge : M_hi ≤ M_hi' := hJ_spec
  have hM_hi'_1 : 1 ≤ M_hi' := hM_hi1.trans hM_hi'_ge
  have hM_hi'_lt : ε < M_hi' := by linarith
  have hηg_e5 : |t| * η_g * c_hi * C_d * L_log < δ / 64 := by
    have h1 : η_g ≤ δ / (128 * (|t| + 1) * (c_hi * C_d + c_hi / Real.log 2 + 1) * L_log) := min_le_right _ _
    have hden_pos : 0 < 128 * (|t| + 1) * (c_hi * C_d + c_hi / Real.log 2 + 1) * L_log := by positivity
    have hmul : η_g * (128 * (|t| + 1) * (c_hi * C_d + c_hi / Real.log 2 + 1) * L_log) ≤ δ :=
      (le_div_iff₀ hden_pos).mp h1
    have h2 : |t| * (c_hi * C_d) < (|t| + 1) * (c_hi * C_d + c_hi / Real.log 2 + 1) := by
      nlinarith [abs_nonneg t, mul_pos hc_hi hCd, div_pos hc_hi hlog2]
    nlinarith [mul_pos hηg_pos hL_log_pos]
  have hηg_riem : c_hi * (1 / Real.log 2) * (|t| * η_g * Real.log (M_hi' / ε)) < δ / 64 := by
    have hlog_le : Real.log (M_hi' / ε) ≤ L_log := by
      have : M_hi' / ε ≤ 4 * M_hi / ε := div_le_div_of_nonneg_right (by linarith) hε.le
      exact (Real.log_le_log (div_pos (by linarith) hε) this).trans (by dsimp [L_log]; linarith)
    have h1 : η_g ≤ δ / (128 * (|t| + 1) * (c_hi * C_d + c_hi / Real.log 2 + 1) * L_log) := min_le_right _ _
    have hden_pos : 0 < 128 * (|t| + 1) * (c_hi * C_d + c_hi / Real.log 2 + 1) * L_log := by positivity
    have hmul : η_g * (128 * (|t| + 1) * (c_hi * C_d + c_hi / Real.log 2 + 1) * L_log) ≤ δ :=
      (le_div_iff₀ hden_pos).mp h1
    have h2 : |t| * (c_hi / Real.log 2) < (|t| + 1) * (c_hi * C_d + c_hi / Real.log 2 + 1) := by
      nlinarith [abs_nonneg t, mul_pos hc_hi hCd, div_pos hc_hi hlog2]
    have hlog_nn : 0 ≤ Real.log (M_hi' / ε) := Real.log_nonneg ((one_le_div hε).mpr hM_hi'_lt.le)
    calc c_hi * (1 / Real.log 2) * (|t| * η_g * Real.log (M_hi' / ε))
        ≤ (|t| * (c_hi / Real.log 2)) * η_g * L_log := by
          have : c_hi * (1 / Real.log 2) * (|t| * η_g * Real.log (M_hi' / ε)) = (|t| * (c_hi / Real.log 2)) * η_g * Real.log (M_hi' / ε) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ < ((|t| + 1) * (c_hi * C_d + c_hi / Real.log 2 + 1)) * η_g * L_log :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h2 hηg_pos) hL_log_pos
      _ ≤ δ / 128 := by linarith
      _ < δ / 64 := by linarith
  set η_f : ℝ := min 1 (δ / (128 * (T : ℝ) * Real.exp (3 * C_big) + 1))
  have hηf_pos : 0 < η_f := lt_min zero_lt_one (by positivity)
  set η_u : ℝ := min (1 / 4) (η_f / (4 * Real.pi * (|t| * M_hi' + 1)))
  have hηu_pos : 0 < η_u := lt_min (by norm_num) (by positivity)
  set K_f : ℕ := Nat.ceil (2 / (η_f * η_u ^ 2)) + 1
  have hKf1 : 1 ≤ K_f := by omega
  set S_f : Finset ℤ := Finset.Icc (-((K_f - 1 : ℕ) : ℤ)) ((K_f - 1 : ℕ) : ℤ)
  have hSf_card : S_f.card ≤ 2 * K_f := by simp [S_f, Int.card_Icc]; omega
  let u_pt : ℕ → ℝ := fun q => ε * ρ ^ q
  let sgnOf : Bool → ℝ := fun p => if p then -1 else 1
  have hc_ex : ∀ (q : Fin J) (p : Bool), ∃ c : ℤ → ℂ,
      c 0 = (∫ v in (0 : ℝ)..1, (eChar 1 ((t / (2 * Real.pi)) * sgnOf p * (1 / 2) * u_pt q.1 * v * (1 - v)) - 1)) ∧
      (∀ k ∈ S_f, ‖c k‖ ≤ 2) ∧
      (∀ v : ℝ, ‖(eChar 1 ((t / (2 * Real.pi)) * sgnOf p * (1 / 2) * u_pt q.1 * Int.fract v * (1 - Int.fract v)) - 1) -
        ∑ k ∈ S_f, c k * eChar k v‖ ≤ η_f) := fun q p => by
    set A : ℝ := (t / (2 * Real.pi)) * sgnOf p * (1 / 2) * u_pt q.1
    have hA_le : |A| ≤ |t| * M_hi' := by
      have hs : |sgnOf p| = 1 := by cases p <;> simp [sgnOf]
      have hu0 : 0 ≤ u_pt q.1 := mul_nonneg hε.le (pow_nonneg (by linarith) _)
      have hu_le : u_pt q.1 ≤ M_hi' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ_gt1.le q.2.le) hε.le
      dsimp [A]; rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), hs,
        mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hu0]
      have h1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc |t| / (2 * Real.pi) * (1 / 2) * u_pt q.1 ≤ |t| * 1 * M_hi' := by
            refine mul_le_mul ?_ hu_le hu0 (by positivity)
            calc |t| / (2 * Real.pi) * (1 / 2) ≤ |t| * (1 / 2) :=
                  mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg t) h1) (by norm_num)
              _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg t)
        _ = |t| * M_hi' := by ring
    have hηu_le : η_u ≤ min (1 / 4) (η_f / (4 * Real.pi * (|A| + 1))) :=
      min_le_min_left _ (div_le_div_of_nonneg_left hηf_pos.le (by positivity) (by nlinarith [Real.pi_pos]))
    have hKf_ge : 2 / (η_f * (min (1 / 4) (η_f / (4 * Real.pi * (|A| + 1)))) ^ 2) ≤ (K_f : ℝ) :=
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hηf_pos (sq_pos_of_pos hηu_pos))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hηu_pos.le hηu_le 2) hηf_pos.le)).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    obtain ⟨c, hc0, hcb, hce⟩ := fejer_exp_quad_approx hηf_pos hKf_ge
    refine ⟨c, ?_, hcb, fun v => ?_⟩
    · rw [hc0]; refine intervalIntegral.integral_congr_ae (by
        filter_upwards with v hv
        rw [Set.uIoc_of_le zero_le_one] at hv
        by_cases h1 : v = 1
        · subst h1; simp [A]
        · rw [Int.fract_eq_self.mpr ⟨hv.1.le, lt_of_le_of_ne hv.2 h1⟩]; dsimp [A]; ring_nf)
    · simpa [A, mul_assoc] using hce v
  choose c_fejer hc_zero hc_bd hc_err using hc_ex
  set C_all : ℝ := Real.exp (2 * C_big) + ((T : ℝ) ^ 2 + 1) * (4 * (J : ℝ) * (K_f : ℝ) * (C_big + 1) + 1) ^ T
  have hCall : 1 ≤ C_all := by
    have h1 : 1 ≤ Real.exp (2 * C_big) := by linarith [Real.add_one_le_exp (2 * C_big)]
    have h2 : 0 ≤ ((T : ℝ) ^ 2 + 1) * (4 * (J : ℝ) * (K_f : ℝ) * (C_big + 1) + 1) ^ T := by positivity
    linarith
  have hρ_tend : Tendsto (fun g : ℕ => gaussMixC * gaussMixRho ^ g) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one gaussMixRho_pos.le gaussMixRho_lt_one).const_mul gaussMixC
  obtain ⟨G0, hG0⟩ := eventually_atTop.mp (hρ_tend.eventually (gt_mem_nhds
    (lt_min (show 0 < 1 / (4 * (T : ℝ)) by positivity) (show 0 < δ / (1024 * (T : ℝ) * C_all) by positivity))))
  set G₁ : ℕ := max 1 G0
  have hG₁_pos : 1 ≤ G₁ := le_max_left _ _
  have hG₁_bd : gaussMixC * gaussMixRho ^ G₁ < min (1 / (4 * (T : ℝ))) (δ / (1024 * (T : ℝ) * C_all)) := hG0 G₁ (le_max_right _ _)
  have hG₁_le1 : gaussMixC * gaussMixRho ^ G₁ ≤ 1 :=
    (hG₁_bd.le.trans (min_le_left _ _)).trans ((div_le_one (by positivity)).mpr (by linarith [show (1 : ℝ) ≤ T by exact_mod_cast hT1]))
  have hG₁_lt1 : gaussMixC * gaussMixRho ^ G₁ < 1 :=
    hG₁_bd.trans_le ((min_le_left _ _).trans ((div_le_one (by positivity)).mpr (by linarith [show (1 : ℝ) ≤ T by exact_mod_cast hT1])))
  set G_sep : ℕ := max (G₁ + 1) (2 * (2 * T * K_f) + 5)
  have hG_sep : G₁ + 1 ≤ G_sep := le_max_left _ _
  have hG_pow : 2 * T * K_f ≤ 2 ^ ((G_sep - 1) / 2) := by
    have h1 : 2 * T * K_f ≤ (G_sep - 1) / 2 := by have := le_max_right (G₁ + 1) (2 * (2 * T * K_f) + 5); omega
    exact h1.trans (Nat.lt_two_pow_self.le)
  set η_p : ℝ := min 1 (δ / (1024 * 6 * Real.pi * C_all))
  have hηp_pos : 0 < η_p := lt_min zero_lt_one (by positivity)
  have hηp_le1 : η_p ≤ 1 := min_le_left _ _
  have hCall_mix : C_all * (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) < δ / 512 := by
    have h1 : η_p ≤ δ / (1024 * 6 * Real.pi * C_all) := min_le_right _ _
    have h2 : C_all * (6 * Real.pi * η_p) ≤ δ / 1024 := by
      have hm := (le_div_iff₀ (by positivity : 0 < 1024 * 6 * Real.pi * C_all)).mp h1; linarith
    have h3 : C_all * (gaussMixC * gaussMixRho ^ G₁) < δ / 1024 := by
      have hm := lt_of_lt_of_le hG₁_bd (min_le_right _ _)
      have hm' := (lt_div_iff₀ (by positivity : 0 < 1024 * (T : ℝ) * C_all)).mp hm
      have hT1r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
      have hρ0 : 0 ≤ gaussMixC * gaussMixRho ^ G₁ := by have := gaussMixC_pos; have := gaussMixRho_pos; positivity
      nlinarith
    linarith
  have hCall_ρ : C_all * ((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) < δ / 256 := by
    set ρg := gaussMixC * gaussMixRho ^ G₁
    have hρg0 : 0 ≤ ρg := by have := gaussMixC_pos; have := gaussMixRho_pos; positivity
    have hTρ : (T : ℝ) * ρg ≤ 1 / 4 := by
      have := hG₁_bd.le.trans (min_le_left _ _)
      have := (le_div_iff₀ (by positivity : 0 < 4 * (T : ℝ))).mp this; linarith
    have hpow_le : (1 + ρg) ^ T - 1 ≤ 2 * (T : ℝ) * ρg := by
      have h1 : 1 + ρg ≤ Real.exp ρg := by linarith [Real.add_one_le_exp ρg]
      have h2 : (1 + ρg) ^ T ≤ Real.exp ((T : ℝ) * ρg) := by
        calc (1 + ρg) ^ T ≤ (Real.exp ρg) ^ T := pow_le_pow_left₀ (by linarith) h1 T
          _ = Real.exp ((T : ℝ) * ρg) := by rw [← Real.exp_nat_mul]
      have h3 : Real.exp ((T : ℝ) * ρg) ≤ 1 + 2 * ((T : ℝ) * ρg) :=
        Real.exp_bound (show |(T : ℝ) * ρg| ≤ 1 by rw [abs_of_nonneg (by positivity)]; linarith) (by norm_num : 0 < 1) |> fun hb => by
          simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one,
            Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_one, mul_one] at hb
          have := (abs_le.mp hb).2; rw [abs_of_nonneg (by positivity : 0 ≤ (T : ℝ) * ρg)] at this; norm_num at this; linarith
      linarith
    have hCρ : (T : ℝ) * C_all * ρg < δ / 1024 := by
      have hm := (lt_div_iff₀ (by positivity : 0 < 1024 * (T : ℝ) * C_all)).mp (hG₁_bd.trans_le (min_le_right _ _))
      linarith
    calc C_all * ((1 + ρg) ^ T - 1) ≤ C_all * (2 * (T : ℝ) * ρg) := mul_le_mul_of_nonneg_left hpow_le (by linarith)
      _ = 2 * ((T : ℝ) * C_all * ρg) := by ring
      _ < 2 * (δ / 1024) := by linarith
      _ < δ / 256 := by linarith
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_x : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  have hlog_x : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      simpa [Real.rpow_one] using h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0)).comp hlog_top
  have hkl_ev := khinchin_levy_sharp_pow (T + 3) (by omega)
  have hQ_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ (T + 3) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ (T + 3) / x) atTop (𝓝 0) := by
      have ht := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((T + 3 : ℕ) : ℝ))).tendsto_div_nhds_zero
      refine (by simpa using ht.pow (T + 3) : Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / ((T + 3 : ℕ) : ℝ))) ^ (T + 3)) atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ _) (T + 3), ← Real.rpow_mul hx.le,
        one_div_mul_cancel (by positivity), Real.rpow_one]
    have hinf : Tendsto (fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ (T + 3)) atTop atTop :=
      Tendsto.congr' (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n _; dsimp [Function.comp]; rw [inv_div])
        (Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h1.comp tendsto_natCast_atTop_atTop)
          (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
              have h1n : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
              exact Set.mem_Ioi.mpr (div_pos (pow_pos (Real.log_pos h1n) _) (by linarith)))))
    exact hinf.eventually_ge_atTop 1
  set C_mom : ℝ := (max 1 (2 * T) : ℝ) ^ (2 * T) * Real.exp C_big
  have hCmom_pos : 0 < C_mom := by positivity
  have hkl_Q : ∀ᶠ n : ℕ in atTop,
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (n : ℝ) / (Real.log (n : ℝ)) ^ (T + 3) < (convQ α (rLow n) : ℝ)} <
      min (δ / 128) ((δ / (128 * (C_all + 1) * (Real.sqrt C_mom + 1))) ^ 2 / 2) := by
    refine (Tendsto.squeeze' tendsto_const_nhds hkl_ev (Eventually.of_forall fun _ => measureReal_nonneg)
      (Eventually.of_forall fun n => measureReal_mono (fun α h => ⟨h.1, h.2.1, Or.inl h.2.2⟩) (measure_ne_top _ _))).eventually
      (gt_mem_nhds (lt_min (by positivity) (by positivity)))
  have hMmid_tend : Tendsto (fun n : ℕ =>
      C_all * (1 + Real.exp 2) * (1 / (Real.log 2 * ε * Real.log (n : ℝ))) *
        (2 * ((Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p) + ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ))) / Real.log 4) + 2))
      atTop (𝓝 0) := by
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    set K_c : ℝ := Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p)
    set K_l : ℝ := ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ)
    have hrew : (fun n : ℕ =>
        C_all * (1 + Real.exp 2) * (1 / (Real.log 2 * ε * Real.log (n : ℝ))) *
          (2 * ((K_c + K_l * Real.log (Real.log (n : ℝ))) / Real.log 4) + 2)) =
        fun n : ℕ => (C_all * (1 + Real.exp 2) / (Real.log 2 * ε)) *
          ((2 * K_c / Real.log 4 + 2) * (Real.log (n : ℝ))⁻¹ +
            (2 * K_l / Real.log 4) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) := by
      funext n; ring
    rw [hrew]
    simpa using ((hinv_x.const_mul (2 * K_c / Real.log 4 + 2)).add
      (hlog_x.const_mul (2 * K_l / Real.log 4))).const_mul (C_all * (1 + Real.exp 2) / (Real.log 2 * ε))
  have hlog_inv_ev : ∀ᶠ n : ℕ in atTop,
      let x := Real.log (n : ℝ)
      (4 * |t| * c_hi * C_d / (ε * x) < δ / 64) ∧
      (2 * (G_sep : ℝ) * C_d / (ε * x) < δ / 64) ∧
      (Real.exp (2 * C_big) * c_hi * (G_sep : ℝ) * (2 / (Real.log 2 * ε)) ^ 2 / x < δ / 512) ∧
      (2 * |t| * c_hi * C_d / (ε * x) < δ / 128) ∧
      (C_all * ((16 * ((2 : ℝ) ^ G₁ + 1) / x ^ 4) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) + 128 / x ^ 3) < δ / 128) ∧
      (C_all * (1 + Real.exp 2) * (1 / (Real.log 2 * ε * x)) *
        (2 * ((Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p) + ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ) * Real.log x) / Real.log 4) + 2) < δ / 128) ∧
      (2 * c_hi * (2 / (Real.log 2 * ε * x)) * (2 / (Real.log 2 * ε)) +
        2 * c_hi * (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) + 4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x)) +
        2 / (Real.log 2 * ε * x) +
        (c_hi * x ^ (-(1 / 4 : ℝ)) + ((G_sep : ℝ) + 1) / x) * (2 / (Real.log 2 * ε)) < δ / 64) ∧
      ((G_sep : ℝ) + 2 ≤ c_hi * (x - x ^ (3 / 4 : ℝ))) := by
    have ht1 : Tendsto (fun n : ℕ => 4 * |t| * c_hi * C_d / (ε * Real.log (n : ℝ))) atTop (𝓝 0) :=
      ((hinv_x.const_mul (4 * |t| * c_hi * C_d / ε)).congr fun n => by ring).trans_eq (by rw [mul_zero])
    have ht2 : Tendsto (fun n : ℕ => 2 * (G_sep : ℝ) * C_d / (ε * Real.log (n : ℝ))) atTop (𝓝 0) :=
      ((hinv_x.const_mul (2 * (G_sep : ℝ) * C_d / ε)).congr fun n => by ring).trans_eq (by rw [mul_zero])
    have ht3 : Tendsto (fun n : ℕ => Real.exp (2 * C_big) * c_hi * (G_sep : ℝ) * (2 / (Real.log 2 * ε)) ^ 2 / Real.log (n : ℝ)) atTop (𝓝 0) :=
      ((hinv_x.const_mul (Real.exp (2 * C_big) * c_hi * (G_sep : ℝ) * (2 / (Real.log 2 * ε)) ^ 2)).congr fun n => by ring).trans_eq (by rw [mul_zero])
    have ht4 : Tendsto (fun n : ℕ => 2 * |t| * c_hi * C_d / (ε * Real.log (n : ℝ))) atTop (𝓝 0) :=
      ((hinv_x.const_mul (2 * |t| * c_hi * C_d / ε)).congr fun n => by ring).trans_eq (by rw [mul_zero])
    have ht5 : Tendsto (fun n : ℕ => C_all * ((16 * ((2 : ℝ) ^ G₁ + 1) / (Real.log (n : ℝ)) ^ 4) +
        (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (Real.log (n : ℝ)) ^ 2) + 128 / (Real.log (n : ℝ)) ^ 3)) atTop (𝓝 0) := by
      have hp : ∀ k : ℕ, 1 ≤ k → Tendsto (fun n : ℕ => ((Real.log (n : ℝ)) ^ k)⁻¹) atTop (𝓝 0) := fun k hk => by
        simpa [inv_pow, zero_pow (by omega : k ≠ 0)] using hinv_x.pow k
      have hsum := ((((hp 4 (by norm_num)).const_mul (16 * ((2 : ℝ) ^ G₁ + 1))).add
        ((hp 2 (by norm_num)).const_mul ((G₁ : ℝ) * Real.exp 2 / Real.log 2))).add
        ((hp 3 (by norm_num)).const_mul 128)).const_mul C_all
      exact (hsum.congr fun n => by ring).trans_eq (by simp)
    have hxq : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog_top
    have ht7 : Tendsto (fun n : ℕ =>
        2 * c_hi * (2 / (Real.log 2 * ε * Real.log (n : ℝ))) * (2 / (Real.log 2 * ε)) +
          2 * c_hi * (2 * (1 / (Real.log 2 * ε * Real.log (n : ℝ))) * (1 / (Real.log 2 * ε)) + 4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * Real.log (n : ℝ))) +
          2 / (Real.log 2 * ε * Real.log (n : ℝ)) +
          (c_hi * (Real.log (n : ℝ)) ^ (-(1 / 4 : ℝ)) + ((G_sep : ℝ) + 1) / Real.log (n : ℝ)) * (2 / (Real.log 2 * ε))) atTop (𝓝 0) := by
      set K7 : ℝ := 8 * c_hi / (Real.log 2 * ε) ^ 2 + 4 * c_hi / (Real.log 2 * ε) ^ 2 +
        8 * c_hi * (J : ℝ) / (Real.log 2 * ε ^ 2) + 2 / (Real.log 2 * ε) +
        ((G_sep : ℝ) + 1) * (2 / (Real.log 2 * ε))
      refine ((hinv_x.const_mul K7).add (hxq.const_mul (c_hi * (2 / (Real.log 2 * ε))))).congr' (by
        filter_upwards [hlog_top.eventually_ge_atTop (1 : ℝ)] with n hn
        have hx0 : Real.log (n : ℝ) ≠ 0 := by linarith
        dsimp [K7]; field_simp [hx0, hlog2.ne', hε.ne']; ring)
      |> fun h => by simpa using h
    have ht8 : ∀ᶠ n : ℕ in atTop, (G_sep : ℝ) + 2 ≤ c_hi * (Real.log (n : ℝ) - (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) := by
      filter_upwards [hxq.eventually (gt_mem_nhds (show 0 < (1 / 2 : ℝ) by norm_num)),
        hlog_top.eventually_ge_atTop (2 * ((G_sep : ℝ) + 2) / c_hi)] with n hx4 hx_big
      set x := Real.log (n : ℝ)
      have hx_pos : 0 < x := by
        have h1 : 0 < 2 * ((G_sep : ℝ) + 2) / c_hi := by positivity
        linarith
      have hpow : x ^ (3 / 4 : ℝ) = x * x ^ (-(1 / 4 : ℝ)) := by
        conv_rhs => lhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx_pos]; norm_num
      have hhalf : x / 2 ≤ x - x ^ (3 / 4 : ℝ) := by rw [hpow]; nlinarith
      have := (div_le_iff₀ hc_hi).mp hx_big; nlinarith
    filter_upwards [ht1.eventually (gt_mem_nhds (by positivity : 0 < δ / 64)),
      ht2.eventually (gt_mem_nhds (by positivity : 0 < δ / 64)),
      ht3.eventually (gt_mem_nhds (by positivity : 0 < δ / 512)),
      ht4.eventually (gt_mem_nhds (by positivity : 0 < δ / 128)),
      ht5.eventually (gt_mem_nhds (by positivity : 0 < δ / 128)),
      hMmid_tend.eventually (gt_mem_nhds (by positivity : 0 < δ / 128)),
      ht7.eventually (gt_mem_nhds (by positivity : 0 < δ / 64)), ht8] with n h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hnonsep_ev : ∀ᶠ n : ℕ in atTop,
      (volume.restrict (Ioo (0 : ℝ) 1)).real
        (⋃ j₁ ∈ Finset.range (rLow n), ⋃ d ∈ Finset.Icc 1 G_sep,
          {α | ε * Real.log (n : ℝ) < (cfDigit α j₁ : ℝ) ∧ ε * Real.log (n : ℝ) < (cfDigit α (j₁ + d) : ℝ)}) <
      min (δ / 256) ((δ / (128 * (C_all + 1) * (Real.sqrt C_mom + 1))) ^ 2 / 2) := by
    have ht : Tendsto (fun n : ℕ => c_hi * (G_sep : ℝ) * (C_d / ε) ^ 2 / Real.log (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv_x.const_mul (c_hi * (G_sep : ℝ) * (C_d / ε) ^ 2)
    filter_upwards [hlog_top.eventually_ge_atTop (max 2 (max (4 / ε) (Real.pi ^ 2 / (12 * Real.log 2)))),
      ht.eventually (gt_mem_nhds (lt_min (by positivity : 0 < δ / 256)
        (by positivity : 0 < (δ / (128 * (C_all + 1) * (Real.sqrt C_mom + 1))) ^ 2 / 2)))] with n hx hn
    set x := Real.log (n : ℝ)
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hεx : 4 ≤ ε * x := by
      have := (le_max_left (4 / ε) _).trans ((le_max_right _ _).trans hx)
      have := (div_le_iff₀ hε).mp this; linarith
    have hrL_le : (rLow n : ℝ) ≤ c_hi * x := by
      unfold rLow; refine (Nat.floor_le ?_).trans (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg (by linarith : 0 ≤ x) (3 / 4 : ℝ)]) hc_hi.le)
      have : x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at this; exact mul_nonneg hc_hi.le (by linarith)
    refine (large_digits_nonsep_prob (rLow n) G_sep (by linarith : 1 ≤ ε * x)).trans_lt ?_
    calc (rLow n : ℝ) * (G_sep : ℝ) * (Real.exp 2 / (Real.log 2 * (ε * x))) ^ 2
        ≤ (c_hi * x) * (G_sep : ℝ) * (C_d / (ε * x)) ^ 2 := by
          have : Real.exp 2 / (Real.log 2 * (ε * x)) = C_d / (ε * x) := by dsimp [C_d]; ring
          rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrL_le (Nat.cast_nonneg _)) (sq_nonneg _)
      _ = c_hi * (G_sep : ℝ) * (C_d / ε) ^ 2 / x := by field_simp [(by linarith : x ≠ 0), hε.ne']
      _ < _ := hn
  filter_upwards [hhuge, hQ_ge1, hkl_Q, hnonsep_ev, hlog_inv_ev,
    hlog_top.eventually_ge_atTop (max (max 2 (4 / ε)) (max (2 * Real.pi ^ 2 / Real.log 2) ((G_sep : ℝ) * Real.pi ^ 2 / (6 * Real.log 2) + 2))),
    eventually_ge_atTop (3 : ℕ)] with n hhuge_n hQ1 hkl_n hns_n hli_n hx_ge hn3
  set x := Real.log (n : ℝ)
  have hx2 : 2 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx_ge)
  have hx_pos : 0 < x := by linarith
  have hεx4 : 4 ≤ ε * x := by
    have := (le_max_right 2 (4 / ε)).trans ((le_max_left _ _).trans hx_ge)
    have := (div_le_iff₀ hε).mp this; linarith
  have hrL_le : (rLow n : ℝ) ≤ c_hi * x := by
    unfold rLow; refine (Nat.floor_le ?_).trans (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hx_pos.le (3 / 4 : ℝ)]) hc_hi.le)
    have : x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at this; exact mul_nonneg hc_hi.le (by linarith)
  have hrL_lo : c_hi * (x - x ^ (3 / 4 : ℝ)) - 1 ≤ (rLow n : ℝ) :=
    (Nat.sub_one_lt_floor (c_hi * (x - x ^ (3 / 4 : ℝ)))).le
  have hrL_ge_Gsep : G_sep ≤ rLow n := by
    have : (G_sep : ℝ) ≤ (rLow n : ℝ) := by linarith [hli_n.2.2.2.2.2.2.2]
    exact_mod_cast this
  have hrL_pos : 1 ≤ rLow n := (by omega : 1 ≤ G_sep).trans hrL_ge_Gsep
  have hc_hi_le1 : c_hi ≤ 1 := by
    dsimp [c_hi]; rw [div_le_one (by positivity)]
    have : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    nlinarith [Real.pi_gt_three]
  let lo_r : ℕ → ℕ := fun q => Nat.floor (ε * ρ ^ q * x)
  let hi_r : ℕ → ℕ := fun q => Nat.floor (ε * ρ ^ (q + 1) * x)
  let μ_r : Fin J → ℝ := fun q =>
    ∫ y, (Ioo (1 / ((hi_r q.1 : ℝ) + 1)) (1 / ((lo_r q.1 : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) y ∂gaussMeasure
  obtain ⟨hμ_nn, hμ_sum, hμ_app⟩ := mu_Ioc_approx hε hρ_gt1 hJ1 hεx4
  have hlo_le_hi : ∀ q : Fin J, lo_r q.1 ≤ hi_r q.1 := fun q => Nat.floor_mono (by
    have h1 : ρ ^ q.1 ≤ ρ ^ (q.1 + 1) := pow_le_pow_right₀ hρ_gt1.le (Nat.le_succ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hε.le) hx_pos.le)
  have hlo_gt : ∀ q : Fin J, ε * x < (lo_r q.1 : ℝ) + 1 := fun q =>
    (by
      have h1 : 1 ≤ ρ ^ q.1 := one_le_pow₀ hρ_gt1.le
      have h2 : ε ≤ ε * ρ ^ q.1 := le_mul_of_one_le_right hε.le h1
      exact mul_le_mul_of_nonneg_right h2 hx_pos.le : ε * x ≤ ε * ρ ^ q.1 * x).trans_lt
      (Nat.lt_floor_add_one _)
  have hdisj_r : Pairwise fun a b : Fin J => hi_r a.1 ≤ lo_r b.1 ∨ hi_r b.1 ≤ lo_r a.1 := fun a b hne => by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · left; exact Nat.floor_mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ_gt1.le (by omega)) hε.le) hx_pos.le)
    · right; exact Nat.floor_mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ_gt1.le (by omega)) hε.le) hx_pos.le)
  have hbin_part : ∀ a : ℕ, (ε * x < (a : ℝ) ∧ (a : ℝ) ≤ M_hi' * x) ↔
      ∃ q : Fin J, lo_r q.1 < a ∧ a ≤ hi_r q.1 := fun a => by
    constructor
    · rintro ⟨h1, h2⟩
      have hfl_lt : Nat.floor (ε * x) < a := (Nat.floor_lt (by linarith)).mpr h1
      have hfl_le : a ≤ Nat.floor (M_hi' * x) := Nat.le_floor h2
      have hfind : ∃ k : ℕ, a ≤ hi_r k := ⟨J - 1, by
        dsimp [hi_r]; rw [show J - 1 + 1 = J by omega]; exact hfl_le⟩
      classical
      let q := Nat.find hfind
      have hq_spec : a ≤ hi_r q := Nat.find_spec hfind
      have hq_lt : q < J := by
        have := Nat.find_min' hfind (show a ≤ hi_r (J - 1) by dsimp [hi_r]; rw [show J - 1 + 1 = J by omega]; exact hfl_le)
        omega
      refine ⟨⟨q, hq_lt⟩, ?_, hq_spec⟩
      by_cases h0 : q = 0
      · dsimp only; rw [h0]; dsimp only [lo_r]; rw [pow_zero, mul_one]; exact hfl_lt
      · have hprev : ¬(a ≤ hi_r (q - 1)) := Nat.find_min hfind (by omega)
        dsimp [lo_r, hi_r] at hprev ⊢; rw [show q - 1 + 1 = q by omega] at hprev; omega
    · rintro ⟨q, h1, h2⟩
      refine ⟨(Nat.lt_floor_add_one (ε * x)).trans_le (by
          have : lo_r 0 ≤ lo_r q.1 := Nat.floor_mono (mul_le_mul_of_nonneg_right
            (by rw [pow_zero, mul_one]; exact le_mul_of_one_le_right hε.le (one_le_pow₀ hρ_gt1.le (n := q.1))) hx_pos.le)
          have hlt_a : Nat.floor (ε * x) < a := by
            have h0eq : lo_r 0 = Nat.floor (ε * x) := by dsimp [lo_r]; rw [pow_zero, mul_one]
            omega
          exact_mod_cast hlt_a), ?_⟩
      calc (a : ℝ) ≤ (hi_r q.1 : ℝ) := by exact_mod_cast h2
        _ ≤ ε * ρ ^ (q.1 + 1) * x := Nat.floor_le (by positivity)
        _ ≤ M_hi' * x := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ_gt1.le (by omega)) hε.le) hx_pos.le
  have hbin_uniq : ∀ (a : ℕ) (q₁ q₂ : Fin J),
      (lo_r q₁.1 < a ∧ a ≤ hi_r q₁.1) → (lo_r q₂.1 < a ∧ a ≤ hi_r q₂.1) → q₁ = q₂ := fun a q₁ q₂ h1 h2 => by
    by_contra hne; rcases hdisj_r hne with h | h <;> omega
  let indL : ℕ → ℝ → Prop := fun j α => ε * x < (cfDigit α j : ℝ) ∧ (cfDigit α j : ℝ) ≤ M_hi' * x
  let I_r := Finset.Ico G_sep (rLow n)
  let F0 : ℝ → ℂ := fun α =>
    eChar 1 ((t / (2 * Real.pi * x)) * ∑ j ∈ Finset.range (rLow n),
      (-1 : ℝ) ^ j * (if ε * x < (cfDigit α j : ℝ) then recTerm α n j else 0))
  let F1 : ℝ → ℂ := fun α =>
    eChar 1 ((t / (2 * Real.pi * x)) * ∑ j ∈ Finset.range (rLow n),
      (-1 : ℝ) ^ j * (if indL j α then recTerm α n j else 0))
  let F2 : ℝ → ℂ := fun α =>
    eChar 1 ((t / (2 * Real.pi * x)) * ∑ j ∈ Finset.range (rLow n),
      (-1 : ℝ) ^ j * (if indL j α then (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
        Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j)) else 0))
  let F3 : ℝ → ℂ := fun α =>
    eChar 1 ((t / (2 * Real.pi * x)) * ∑ j ∈ I_r,
      (-1 : ℝ) ^ j * (if indL j α then (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
        Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j)) else 0))
  let z1 : ℕ → ℝ → ℂ := fun j α =>
    ∑ q : Fin J, (if lo_r q.1 < cfDigit α j ∧ cfDigit α j ≤ hi_r q.1 then (1 : ℝ) else 0 : ℂ) *
      (eChar 1 ((t / (2 * Real.pi)) * sgnOf (decide (Odd j)) * (1 / 2) * u_pt q.1 *
        Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))) - 1)
  let z2 : ℕ → ℝ → ℂ := fun j α =>
    ∑ q : Fin J, (if lo_r q.1 < cfDigit α j ∧ cfDigit α j ≤ hi_r q.1 then (1 : ℝ) else 0 : ℂ) *
      ∑ k ∈ S_f, c_fejer q (decide (Odd j)) k * eChar k ((n : ℝ) * convTheta α j)
  let F5 : ℝ → ℂ := fun α => ∏ j ∈ I_r, (1 + z1 j α)
  let P_trunc := I_r.powerset.filter (fun S => S.card ≤ T)
  let F6 : ℝ → ℂ := fun α => ∑ S ∈ P_trunc, ∏ j ∈ S, z1 j α
  let F7 : ℝ → ℂ := fun α => ∑ S ∈ P_trunc, ∏ j ∈ S, z2 j α
  set Q : ℝ := (n : ℝ) / x ^ (T + 3)
  set B_v : ℕ := Nat.ceil (x ^ (T + 2))
  set A_scale : ℝ := (n : ℝ) / x ^ (G₁ * (T + 2) + T + 4)
  have hBv1 : 1 ≤ B_v := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have h1 := Nat.le_ceil (x ^ (T + 2))
    rw [show Nat.ceil (x ^ (T + 2)) = 0 from h0, Nat.cast_zero] at h1
    linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ x) (n := T + 2)])
  have hA_pos : 0 < A_scale := by positivity
  have hAB : A_scale ≤ 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) / η_p := by
    have hx_ge1 : (1 : ℝ) ≤ x ^ (G₁ * (T + 2) + T + 4) := one_le_pow₀ (by linarith)
    have h1 : A_scale ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) hx_ge1
    have hTKf1 : (1 : ℝ) ≤ ((T * K_f : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos hT1 hKf1)
    have h2 : (n : ℝ) ≤ 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) / η_p := by
      rw [le_div_iff₀ hηp_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact h1.trans h2
  let G_Q : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ (convQ α (rLow n) : ℝ) ≤ Q}
  let G_sep_set : Set ℝ := {α ∈ Ioo (0 : ℝ) 1 | ∀ j₁ ∈ Finset.range (rLow n), ∀ d ∈ Finset.Icc 1 G_sep,
    ¬(ε * x < (cfDigit α j₁ : ℝ) ∧ ε * x < (cfDigit α (j₁ + d) : ℝ))}
  let G_all : Set ℝ := G_Q ∩ G_sep_set
  have hm_GQ : MeasurableSet G_Q :=
    measurableSet_Ioo.inter ((Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.compl.inter
      (measurableSet_le ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ (rLow n))) measurable_const))
  have hm_Gsep : MeasurableSet G_sep_set := by
    refine measurableSet_Ioo.inter ?_
    change MeasurableSet {α : ℝ | ∀ j₁ ∈ Finset.range (rLow n), ∀ d ∈ Finset.Icc 1 G_sep,
      ¬(ε * x < (cfDigit α j₁ : ℝ) ∧ ε * x < (cfDigit α (j₁ + d) : ℝ))}
    have heq : {α : ℝ | ∀ j₁ ∈ Finset.range (rLow n), ∀ d ∈ Finset.Icc 1 G_sep,
        ¬(ε * x < (cfDigit α j₁ : ℝ) ∧ ε * x < (cfDigit α (j₁ + d) : ℝ))} =
      ⋂ j₁ ∈ Finset.range (rLow n), ⋂ d ∈ Finset.Icc 1 G_sep,
        ({α : ℝ | ε * x < (cfDigit α j₁ : ℝ)} ∩ {α : ℝ | ε * x < (cfDigit α (j₁ + d) : ℝ)})ᶜ := by
      ext α; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff]
    rw [heq]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun j₁ _ =>
      MeasurableSet.biInter (Finset.countable_toSet _) fun d _ =>
        ((measurableSet_lt measurable_const ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_cfDigit j₁))).inter
          (measurableSet_lt measurable_const ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_cfDigit (j₁ + d))))).compl
  have hm_Gall : MeasurableSet G_all := hm_GQ.inter hm_Gsep
  have hGall_compl : (volume.restrict (Ioo (0 : ℝ) 1)).real G_allᶜ <
      min (δ / 64) ((δ / (128 * (C_all + 1) * (Real.sqrt C_mom + 1))) ^ 2) := by
    have hsub : G_allᶜ ∩ Ioo (0 : ℝ) 1 ⊆
        {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)} ∪
        (⋃ j₁ ∈ Finset.range (rLow n), ⋃ d ∈ Finset.Icc 1 G_sep,
          {α | ε * x < (cfDigit α j₁ : ℝ) ∧ ε * x < (cfDigit α (j₁ + d) : ℝ)}) ∪
        {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} := by
      rintro α ⟨hnot, hα⟩
      by_cases hi : Irrational α
      · by_cases hq : Q < (convQ α (rLow n) : ℝ)
        · exact Or.inl (Or.inl ⟨hα, hi, hq⟩)
        · left; right; push Not at hq
          have : α ∉ G_sep_set := fun hs => hnot ⟨⟨hα, hi, hq⟩, hs⟩
          simp only [G_sep_set, Set.mem_setOf_eq, not_and, not_forall, not_not] at this
          obtain ⟨j₁, hj₁, d, hd, hpair1, hpair2⟩ := this hα
          exact Set.mem_biUnion hj₁ (Set.mem_biUnion hd ⟨hpair1, hpair2⟩)
      · exact Or.inr ⟨hα, hi⟩
    have hnull_rat : (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} = 0 := by
      have h0 : (volume.restrict (Ioo (0 : ℝ) 1)) {α ∈ Ioo (0 : ℝ) 1 | ¬Irrational α} = 0 :=
        measure_mono_null (fun _ hx => hx.2) (ae_iff.mp ae_irrational_Ioo)
      rw [Measure.real, h0, ENNReal.toReal_zero]
    have h1 : (volume.restrict (Ioo (0 : ℝ) 1)).real G_allᶜ =
        (volume.restrict (Ioo (0 : ℝ) 1)).real (G_allᶜ ∩ Ioo (0 : ℝ) 1) :=
      measureReal_congr (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα; exact propext ⟨fun h => ⟨h, hα⟩, fun h => h.1⟩)
    rw [h1]
    have hm1 := (measureReal_mono (μ := volume.restrict (Ioo (0 : ℝ) 1)) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    have hm2 := measureReal_union_le (μ := volume.restrict (Ioo (0 : ℝ) 1))
      {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)}
      (⋃ j₁ ∈ Finset.range (rLow n), ⋃ d ∈ Finset.Icc 1 G_sep,
        {α | ε * x < (cfDigit α j₁ : ℝ) ∧ ε * x < (cfDigit α (j₁ + d) : ℝ)})
    rw [hnull_rat, add_zero] at hm1
    have hle_sum : (volume.restrict (Ioo (0 : ℝ) 1)).real G_allᶜ ≤
        (volume.restrict (Ioo (0 : ℝ) 1)).real {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧ Q < (convQ α (rLow n) : ℝ)} +
        (volume.restrict (Ioo (0 : ℝ) 1)).real (⋃ j₁ ∈ Finset.range (rLow n), ⋃ d ∈ Finset.Icc 1 G_sep,
          {α | ε * x < (cfDigit α j₁ : ℝ) ∧ ε * x < (cfDigit α (j₁ + d) : ℝ)}) := by linarith
    rw [h1] at hle_sum
    exact hle_sum.trans_lt (lt_min
      (by linarith [hkl_n.trans_le (min_le_left _ _), hns_n.trans_le (min_le_left _ _)])
      (by linarith [hkl_n.trans_le (min_le_right _ _), hns_n.trans_le (min_le_right _ _)]))
  have hm_d : ∀ j, Measurable (fun α : ℝ => (cfDigit α j : ℝ)) := fun j =>
    (measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_cfDigit j)
  have hm_indL : ∀ j, MeasurableSet {α : ℝ | indL j α} := fun j =>
    (measurableSet_lt measurable_const (hm_d j)).inter (measurableSet_le (hm_d j) measurable_const)
  have hm_F0 : Measurable F0 := (eChar_continuous 1).measurable.comp
    ((Finset.measurable_sum _ fun j _ =>
      (Measurable.ite (measurableSet_lt measurable_const (hm_d j)) (measurable_recTerm n j) measurable_const).const_mul _).const_mul _)
  have hm_F1 : Measurable F1 := (eChar_continuous 1).measurable.comp
    ((Finset.measurable_sum _ fun j _ =>
      (Measurable.ite (hm_indL j) (measurable_recTerm n j) measurable_const).const_mul _).const_mul _)
  have hm_main : ∀ j, Measurable (fun α : ℝ => (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
      Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))) := fun j =>
    (((hm_d j).const_mul (1 / 2 : ℝ)).mul (measurable_fract.comp ((measurable_convTheta j).const_mul (n : ℝ)))).mul
      (measurable_const.sub (measurable_fract.comp ((measurable_convTheta j).const_mul (n : ℝ))))
  have hm_F2 : Measurable F2 := (eChar_continuous 1).measurable.comp
    ((Finset.measurable_sum _ fun j _ =>
      (Measurable.ite (hm_indL j) (hm_main j) measurable_const).const_mul _).const_mul _)
  have hm_F3 : Measurable F3 := (eChar_continuous 1).measurable.comp
    ((Finset.measurable_sum _ fun j _ =>
      (Measurable.ite (hm_indL j) (hm_main j) measurable_const).const_mul _).const_mul _)
  have hm_z1 : ∀ j, Measurable (z1 j) := fun j =>
    Finset.measurable_sum _ fun q _ =>
      (Measurable.ite ((measurableSet_lt measurable_const (measurable_cfDigit j)).inter
          (measurableSet_le (measurable_cfDigit j) measurable_const)) measurable_const measurable_const).mul
        (((eChar_continuous 1).measurable.comp
          (((measurable_fract.comp ((measurable_convTheta j).const_mul (n : ℝ))).const_mul _).mul
            (measurable_const.sub (measurable_fract.comp ((measurable_convTheta j).const_mul (n : ℝ)))))).sub measurable_const)
  have hm_z2 : ∀ j, Measurable (z2 j) := fun j =>
    Finset.measurable_sum _ fun q _ =>
      (Measurable.ite ((measurableSet_lt measurable_const (measurable_cfDigit j)).inter
          (measurableSet_le (measurable_cfDigit j) measurable_const)) measurable_const measurable_const).mul
        (Finset.measurable_sum _ fun k _ =>
          ((eChar_continuous k).measurable.comp ((measurable_convTheta j).const_mul (n : ℝ))).const_mul _)
  have hm_F5 : Measurable F5 := Finset.measurable_prod _ fun j _ => measurable_const.add (hm_z1 j)
  have hm_F6 : Measurable F6 := Finset.measurable_sum _ fun S _ => Finset.measurable_prod _ fun j _ => hm_z1 j
  have hm_F7 : Measurable F7 := Finset.measurable_sum _ fun S _ => Finset.measurable_prod _ fun j _ => hm_z2 j
  have h1z1_norm : ∀ j α, ‖1 + z1 j α‖ = 1 := fun j α => by
    by_cases h : indL j α
    · obtain ⟨q₀, hq₀⟩ := (hbin_part (cfDigit α j)).mp h
      have hz : z1 j α = eChar 1 ((t / (2 * Real.pi)) * sgnOf (decide (Odd j)) * (1 / 2) * u_pt q₀.1 *
          Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))) - 1 := by
        dsimp [z1]; rw [Finset.sum_eq_single q₀
          (fun q _ hne => by rw [if_neg (fun hq => hne (hbin_uniq _ q q₀ hq hq₀)), zero_mul])
          (fun hm => absurd (Finset.mem_univ _) hm), if_pos hq₀, one_mul]
      rw [hz, add_sub_cancel, eChar_norm]
    · have hz : z1 j α = 0 := Finset.sum_eq_zero fun q _ => by
        rw [if_neg (fun hq => h ((hbin_part _).mpr ⟨q, hq⟩)), zero_mul]
      rw [hz, add_zero, norm_one]
  have hz1_bd : ∀ j α, ‖z1 j α‖ ≤ 2 * (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) := fun j α => by
    by_cases h : indL j α
    · obtain ⟨q₀, hq₀⟩ := (hbin_part (cfDigit α j)).mp h
      have hz : z1 j α = eChar 1 ((t / (2 * Real.pi)) * sgnOf (decide (Odd j)) * (1 / 2) * u_pt q₀.1 *
          Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))) - 1 := by
        dsimp [z1]; rw [Finset.sum_eq_single q₀
          (fun q _ hne => by rw [if_neg (fun hq => hne (hbin_uniq _ q q₀ hq hq₀)), zero_mul])
          (fun hm => absurd (Finset.mem_univ _) hm), if_pos hq₀, one_mul]
      rw [hz, if_pos h.1, mul_one]; exact (norm_sub_le _ _).trans (by rw [eChar_norm, norm_one]; norm_num)
    · have hz : z1 j α = 0 := Finset.sum_eq_zero fun q _ => by
        rw [if_neg (fun hq => h ((hbin_part _).mpr ⟨q, hq⟩)), zero_mul]
      rw [hz, norm_zero]; split_ifs <;> norm_num
  have hz1_sub_z2 : ∀ j α, ‖z1 j α - z2 j α‖ ≤ η_f * (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) := fun j α => by
    by_cases h : indL j α
    · obtain ⟨q₀, hq₀⟩ := (hbin_part (cfDigit α j)).mp h
      have h1 : z1 j α = eChar 1 ((t / (2 * Real.pi)) * sgnOf (decide (Odd j)) * (1 / 2) * u_pt q₀.1 *
          Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))) - 1 := by
        dsimp [z1]; rw [Finset.sum_eq_single q₀
          (fun q _ hne => by rw [if_neg (fun hq => hne (hbin_uniq _ q q₀ hq hq₀)), zero_mul])
          (fun hm => absurd (Finset.mem_univ _) hm), if_pos hq₀, one_mul]
      have h2 : z2 j α = ∑ k ∈ S_f, c_fejer q₀ (decide (Odd j)) k * eChar k ((n : ℝ) * convTheta α j) := by
        dsimp [z2]; rw [Finset.sum_eq_single q₀
          (fun q _ hne => by rw [if_neg (fun hq => hne (hbin_uniq _ q q₀ hq hq₀)), zero_mul])
          (fun hm => absurd (Finset.mem_univ _) hm), if_pos hq₀, one_mul]
      rw [h1, h2, if_pos h.1, mul_one]; exact hc_err q₀ (decide (Odd j)) ((n : ℝ) * convTheta α j)
    · have h1 : z1 j α = 0 := Finset.sum_eq_zero fun q _ => by
        rw [if_neg (fun hq => h ((hbin_part _).mpr ⟨q, hq⟩)), zero_mul]
      have h2 : z2 j α = 0 := Finset.sum_eq_zero fun q _ => by
        rw [if_neg (fun hq => h ((hbin_part _).mpr ⟨q, hq⟩)), zero_mul]
      rw [h1, h2, sub_self, norm_zero]; split_ifs <;> positivity
  have hz2_bd : ∀ j α, ‖z2 j α‖ ≤ 3 * (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) := fun j α => by
    have hηf1 : η_f ≤ 1 := min_le_left _ _
    calc ‖z2 j α‖ = ‖z1 j α - (z1 j α - z2 j α)‖ := by ring_nf
      _ ≤ ‖z1 j α‖ + ‖z1 j α - z2 j α‖ := norm_sub_le _ _
      _ ≤ 2 * (if ε * x < (cfDigit α j : ℝ) then 1 else 0) + η_f * (if ε * x < (cfDigit α j : ℝ) then 1 else 0) :=
          add_le_add (hz1_bd j α) (hz1_sub_z2 j α)
      _ ≤ 3 * (if ε * x < (cfDigit α j : ℝ) then 1 else 0) := by split_ifs <;> linarith
  have hi_of_norm : ∀ {f : ℝ → ℂ} {C : ℝ}, Measurable f → (∀ α, ‖f α‖ ≤ C) → IntegrableOn f (Ioo (0 : ℝ) 1) volume :=
    fun hm hb => Integrable.of_bound hm.aestronglyMeasurable _ (Eventually.of_forall hb)
  have hi_F0 := hi_of_norm hm_F0 (fun α => (eChar_norm _ _).le)
  have hi_F1 := hi_of_norm hm_F1 (fun α => (eChar_norm _ _).le)
  have hi_F2 := hi_of_norm hm_F2 (fun α => (eChar_norm _ _).le)
  have hi_F3 := hi_of_norm hm_F3 (fun α => (eChar_norm _ _).le)
  have hi_F5 := hi_of_norm (C := 1) hm_F5 (fun α => by rw [norm_prod]; exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => (h1z1_norm j α).le).trans_eq (by simp))
  have hi_F6 := hi_of_norm (C := ∑ S ∈ P_trunc, (2 : ℝ) ^ S.card) hm_F6 fun α =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => by
      rw [norm_prod]
      calc ∏ j ∈ S, ‖z1 j α‖ ≤ ∏ _j ∈ S, (2 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ =>
            (hz1_bd j α).trans (by split_ifs <;> norm_num)
        _ = (2 : ℝ) ^ S.card := by simp)
  have hi_F7 := hi_of_norm (C := ∑ S ∈ P_trunc, (3 : ℝ) ^ S.card) hm_F7 fun α =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => by
      rw [norm_prod]
      calc ∏ j ∈ S, ‖z2 j α‖ ≤ ∏ _j ∈ S, (3 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ =>
            (hz2_bd j α).trans (by split_ifs <;> norm_num)
        _ = (3 : ℝ) ^ S.card := by simp)
  have hsep_prod_bd : ∀ S : Finset ℕ, (∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b) →
      ∫ α in G_all, (∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) ≤
        (Real.exp 2 / (Real.log 2 * (ε * x))) ^ S.card := fun S hSsep => by
    have hm_p : Measurable (fun α : ℝ => ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) :=
      Finset.measurable_prod S fun j _ => Measurable.ite (measurableSet_lt measurable_const (hm_d j)) measurable_const measurable_const
    have hset_eq : (fun α : ℝ => ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) =
        {α : ℝ | ∀ j ∈ S, ε * x < (cfDigit α j : ℝ)}.indicator (fun _ => (1 : ℝ)) := by
      funext α; by_cases h : ∀ j ∈ S, ε * x < (cfDigit α j : ℝ)
      · rw [Set.indicator_of_mem (s := {α : ℝ | ∀ j ∈ S, ε * x < (cfDigit α j : ℝ)}) h]
        exact Finset.prod_eq_one fun j hj => if_pos (h j hj)
      · rw [Set.indicator_of_notMem (s := {α : ℝ | ∀ j ∈ S, ε * x < (cfDigit α j : ℝ)}) h]
        push Not at h; obtain ⟨j, hj, hnj⟩ := h
        exact Finset.prod_eq_zero hj (if_neg (not_lt.mpr hnj))
    have hm_s : MeasurableSet {α : ℝ | ∀ j ∈ S, ε * x < (cfDigit α j : ℝ)} := by
      have : {α : ℝ | ∀ j ∈ S, ε * x < (cfDigit α j : ℝ)} = ⋂ j ∈ S, {α : ℝ | ε * x < (cfDigit α j : ℝ)} := by ext; simp
      rw [this]; exact MeasurableSet.biInter S.countable_toSet fun j _ => measurableSet_lt measurable_const (hm_d j)
    calc ∫ α in G_all, (∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0)
        ≤ ∫ α in Ioo (0 : ℝ) 1, (∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) :=
          setIntegral_mono_set (Integrable.of_bound hm_p.aestronglyMeasurable 1 (Eventually.of_forall fun α => by
            rw [congrFun hset_eq α, Real.norm_eq_abs]; by_cases h : α ∈ {α : ℝ | ∀ j ∈ S, ε * x < (cfDigit α j : ℝ)} <;> simp [h]))
            (Eventually.of_forall fun α => Finset.prod_nonneg fun j _ => by split_ifs <;> norm_num)
            (Eventually.of_forall fun α hα => hα.1.1)
      _ = (volume.restrict (Ioo (0 : ℝ) 1)).real {α : ℝ | ∀ j ∈ S, ε * x < (cfDigit α j : ℝ)} := by
          rw [hset_eq, integral_indicator hm_s, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ (Real.exp 2 / (Real.log 2 * (ε * x))) ^ S.card := by
          have hbd := vol_prod_ind_digits_le (by linarith : 1 ≤ ε * x) S.card (fun i => (S.orderEmbOfFin rfl) i)
            (S.orderEmbOfFin rfl).strictMono
          exact (measureReal_mono (fun α (hα : ∀ j ∈ S, ε * x < (cfDigit α j : ℝ)) i => hα _ (Finset.orderEmbOfFin_mem S rfl i)) (measure_ne_top _ _)).trans hbd
  have hE1 : ‖(∫ α in Ioo (0 : ℝ) 1, F0 α) - (∫ α in Ioo (0 : ℝ) 1, F1 α)‖ < δ / 32 := by
    rw [← integral_sub hi_F0 hi_F1]
    set H := ⋃ j ∈ Finset.range (rLow n + 1), {α : ℝ | M₀ * x < (cfDigit α j : ℝ)}
    have hm_H : MeasurableSet H := MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ =>
      measurableSet_lt measurable_const (hm_d j)
    calc ‖∫ α in Ioo (0 : ℝ) 1, (F0 α - F1 α)‖
        ≤ ∫ α in Ioo (0 : ℝ) 1, ‖F0 α - F1 α‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ α in Ioo (0 : ℝ) 1, H.indicator (fun _ => (2 : ℝ)) α :=
          setIntegral_mono_on (hi_F0.sub hi_F1).norm ((integrableOn_const (C := (2 : ℝ)) (hs := by simp)).indicator hm_H)
            measurableSet_Ioo fun α _ => by
              by_cases h : α ∈ H
              · rw [Set.indicator_of_mem h]; exact (norm_sub_le _ _).trans (by rw [eChar_norm, eChar_norm]; norm_num)
              · rw [Set.indicator_of_notMem h]
                have heq : F0 α = F1 α := by
                  dsimp [F0, F1]; congr 2; refine Finset.sum_congr rfl fun j hj => ?_
                  have hle : (cfDigit α j : ℝ) ≤ M_hi' * x := by
                    by_contra hgt; push Not at hgt; apply h
                    refine Set.mem_biUnion (x := j) (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) ?_
                    change M₀ * x < (cfDigit α j : ℝ)
                    have : M₀ ≤ M_hi' := (le_max_left _ _).trans hM_hi'_ge
                    nlinarith
                  dsimp [indL]; by_cases h1 : ε * x < (cfDigit α j : ℝ) <;> simp [h1, hle]
                rw [heq, sub_self, norm_zero]
      _ = 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real H := by
          rw [integral_indicator hm_H, setIntegral_const, smul_eq_mul, mul_comm]
      _ < 2 * (δ / 64) := by linarith [hhuge_n]
      _ = δ / 32 := by ring
  have hE2 : ‖(∫ α in Ioo (0 : ℝ) 1, F1 α) - (∫ α in Ioo (0 : ℝ) 1, F2 α)‖ < δ / 64 := by
    rw [← integral_sub hi_F1 hi_F2]
    have hpt : ∀ α ∈ Ioo (0 : ℝ) 1, Irrational α →
        ‖F1 α - F2 α‖ ≤ (4 * |t| / x) * ∑ j ∈ Finset.range (rLow n), if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := fun α hα hαi => by
      refine (eChar_sub_norm_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * x), ← Finset.sum_sub_distrib]
      calc 2 * Real.pi * (|t| / (2 * Real.pi * x) * |∑ j ∈ Finset.range (rLow n), _|)
          = (|t| / x) * |∑ j ∈ Finset.range (rLow n), _| := by field_simp [Real.pi_pos.ne', hx_pos.ne']
        _ ≤ (|t| / x) * ∑ j ∈ Finset.range (rLow n),
              |(-1 : ℝ) ^ j * (if indL j α then recTerm α n j else 0) -
                (-1 : ℝ) ^ j * (if indL j α then (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
                  Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j)) else 0)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (|t| / x) * ∑ j ∈ Finset.range (rLow n), 4 * (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
              rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              by_cases h : indL j α
              · rw [if_pos h, if_pos h, if_pos h.1, mul_one]
                exact recTerm_sub_main_abs_le hα.1 hα.2 hαi n j
              · rw [if_neg h, if_neg h, sub_self, abs_zero]; split_ifs <;> norm_num) (by positivity)
        _ = (4 * |t| / x) * ∑ j ∈ Finset.range (rLow n), if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := by
            rw [← Finset.mul_sum]; ring
    have hi_ind : ∀ j, IntegrableOn (fun α : ℝ => if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) (Ioo (0 : ℝ) 1) volume := fun j =>
      Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const (hm_d j)) measurable_const measurable_const).aestronglyMeasurable 1
        (Eventually.of_forall fun α => by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)
    have hvol_dig : ∀ j, ∫ α in Ioo (0 : ℝ) 1, (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) ≤ C_d / (ε * x) := fun j => by
      have hbd := vol_prod_ind_digits_le (by linarith : 1 ≤ ε * x) 1 (fun _ => j) (fun a ha => by omega)
      have heq : (fun α : ℝ => if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) =
          {α : ℝ | ∀ _ : Fin 1, ε * x < (cfDigit α j : ℝ)}.indicator (fun _ => (1 : ℝ)) := by
        funext α; by_cases h : ε * x < (cfDigit α j : ℝ) <;> simp [h]
      have hm_one : MeasurableSet {α : ℝ | ∀ _ : Fin 1, ε * x < (cfDigit α j : ℝ)} := by
        have h1 : {α : ℝ | ∀ _ : Fin 1, ε * x < (cfDigit α j : ℝ)} = {α : ℝ | ε * x < (cfDigit α j : ℝ)} := by ext; simp
        rw [h1]; exact measurableSet_lt measurable_const (hm_d j)
      rw [heq, integral_indicator hm_one, setIntegral_const, smul_eq_mul, mul_one]
      simpa [C_d, div_div] using hbd
    calc ‖∫ α in Ioo (0 : ℝ) 1, (F1 α - F2 α)‖
        ≤ ∫ α in Ioo (0 : ℝ) 1, ‖F1 α - F2 α‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ α in Ioo (0 : ℝ) 1, (4 * |t| / x) * ∑ j ∈ Finset.range (rLow n), if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 :=
          setIntegral_mono_ae_restrict (hi_F1.sub hi_F2).norm
            ((integrable_finsetSum _ fun j _ => hi_ind j).const_mul _)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi; exact hpt α hα hαi)
      _ = (4 * |t| / x) * ∑ j ∈ Finset.range (rLow n), ∫ α in Ioo (0 : ℝ) 1, (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => hi_ind j]
      _ ≤ (4 * |t| / x) * ((rLow n : ℝ) * (C_d / (ε * x))) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => hvol_dig j).trans_eq
            (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])) (by positivity)
      _ ≤ (4 * |t| / x) * ((c_hi * x) * (C_d / (ε * x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrL_le (by positivity)) (by positivity)
      _ = 4 * |t| * c_hi * C_d / (ε * x) := by field_simp [hx_pos.ne', hε.ne']
      _ < δ / 64 := hli_n.1
  have hE3 : ‖(∫ α in Ioo (0 : ℝ) 1, F2 α) - (∫ α in Ioo (0 : ℝ) 1, F3 α)‖ < δ / 64 := by
    rw [← integral_sub hi_F2 hi_F3]
    set B0 := ⋃ j ∈ Finset.range G_sep, {α : ℝ | ε * x < (cfDigit α j : ℝ)}
    have hm_B0 : MeasurableSet B0 := MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ =>
      measurableSet_lt measurable_const (hm_d j)
    have hvol_B0 : (volume.restrict (Ioo (0 : ℝ) 1)).real B0 ≤ (G_sep : ℝ) * (C_d / (ε * x)) := by
      calc (volume.restrict (Ioo (0 : ℝ) 1)).real B0
          ≤ ∑ j ∈ Finset.range G_sep, (volume.restrict (Ioo (0 : ℝ) 1)).real {α : ℝ | ε * x < (cfDigit α j : ℝ)} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ Finset.range G_sep, C_d / (ε * x) := Finset.sum_le_sum fun j _ => by
            have hbd := vol_prod_ind_digits_le (by linarith : 1 ≤ ε * x) 1 (fun _ => j) (fun a ha => by omega)
            have heq : {α : ℝ | ε * x < (cfDigit α j : ℝ)} = {α : ℝ | ∀ _ : Fin 1, ε * x < (cfDigit α j : ℝ)} := by ext; simp
            rw [heq]; simpa [C_d, div_div] using hbd
        _ = (G_sep : ℝ) * (C_d / (ε * x)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ‖∫ α in Ioo (0 : ℝ) 1, (F2 α - F3 α)‖
        ≤ ∫ α in Ioo (0 : ℝ) 1, ‖F2 α - F3 α‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ α in Ioo (0 : ℝ) 1, B0.indicator (fun _ => (2 : ℝ)) α :=
          setIntegral_mono_on (hi_F2.sub hi_F3).norm ((integrableOn_const (C := (2 : ℝ)) (hs := by simp)).indicator hm_B0)
            measurableSet_Ioo fun α _ => by
              by_cases h : α ∈ B0
              · rw [Set.indicator_of_mem h]; exact (norm_sub_le _ _).trans (by rw [eChar_norm, eChar_norm]; norm_num)
              · rw [Set.indicator_of_notMem h]
                have heq : F2 α = F3 α := by
                  dsimp [F2, F3]; congr 2
                  have hsp : Finset.range (rLow n) = Finset.range G_sep ∪ I_r := by
                    ext j; simp only [I_r, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
                  rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 => by
                    have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega)]
                  have hz : ∑ j ∈ Finset.range G_sep,
                      (-1 : ℝ) ^ j * (if indL j α then (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
                        Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j)) else 0) = 0 :=
                    Finset.sum_eq_zero fun j hj => by
                      have hnj : ¬(ε * x < (cfDigit α j : ℝ)) := fun hlt => h (Set.mem_biUnion hj hlt)
                      rw [if_neg (fun hi => hnj hi.1), mul_zero]
                  rw [hz, zero_add]
                rw [heq, sub_self, norm_zero]
      _ = 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real B0 := by
          rw [integral_indicator hm_B0, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (G_sep : ℝ) * C_d / (ε * x) := by
          calc 2 * (volume.restrict (Ioo (0 : ℝ) 1)).real B0
              ≤ 2 * ((G_sep : ℝ) * (C_d / (ε * x))) := by linarith [hvol_B0]
            _ = 2 * (G_sep : ℝ) * C_d / (ε * x) := by ring
      _ < δ / 64 := hli_n.2.1
  have hE5 : ‖(∫ α in Ioo (0 : ℝ) 1, F3 α) - (∫ α in Ioo (0 : ℝ) 1, F5 α)‖ < δ / 64 := by
    rw [← integral_sub hi_F3 hi_F5]
    have htel : ∀ (s : Finset ℕ) (u v : ℕ → ℂ), (∀ j ∈ s, ‖u j‖ ≤ 1) → (∀ j ∈ s, ‖v j‖ ≤ 1) →
        ‖(∏ j ∈ s, u j) - (∏ j ∈ s, v j)‖ ≤ ∑ j ∈ s, ‖u j - v j‖ := fun s u v hu hv => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
          have h1 : u a * ∏ j ∈ s, u j - v a * ∏ j ∈ s, v j =
              (u a - v a) * (∏ j ∈ s, u j) + v a * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j) := by ring
          rw [h1]
          calc _ ≤ ‖u a - v a‖ * ‖∏ j ∈ s, u j‖ + ‖v a‖ * ‖(∏ j ∈ s, u j) - ∏ j ∈ s, v j‖ := by
                exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
            _ ≤ ‖u a - v a‖ * 1 + 1 * ∑ j ∈ s, ‖u j - v j‖ := add_le_add
                (mul_le_mul_of_nonneg_left (by rw [norm_prod]; exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => hu j (Finset.mem_insert_of_mem hj)).trans_eq (by simp)) (norm_nonneg _))
                (mul_le_mul (hv a (Finset.mem_insert_self _ _)) (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)) (fun j hj => hv j (Finset.mem_insert_of_mem hj))) (norm_nonneg _) zero_le_one)
            _ = _ := by ring
    have hF3_prod : ∀ α, F3 α = ∏ j ∈ I_r,
        eChar 1 ((t / (2 * Real.pi * x)) * (-1 : ℝ) ^ j * (if indL j α then (1 / 2 : ℝ) * (cfDigit α j : ℝ) *
          Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j)) else 0)) := fun α => by
      dsimp [F3]
      have : ∀ (s : Finset ℕ) (g : ℕ → ℝ), eChar 1 (∑ j ∈ s, g j) = ∏ j ∈ s, eChar 1 (g j) := fun s g => by
        classical
        induction s using Finset.induction_on with
        | empty => simp [eChar]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eChar_add, ih]
      rw [Finset.mul_sum, this]; refine Finset.prod_congr rfl fun j _ => by congr 1; ring
    have hpt : ∀ α, ‖F3 α - F5 α‖ ≤ (|t| * η_g / x) * ∑ j ∈ I_r,
        if indL j α then (cfDigit α j : ℝ) else 0 := fun α => by
      rw [hF3_prod α]
      refine (htel I_r _ _ (fun j _ => (eChar_norm _ _).le) (fun j _ => (h1z1_norm j α).le)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : indL j α
      · obtain ⟨q₀, hq₀⟩ := (hbin_part (cfDigit α j)).mp h
        have hz : 1 + z1 j α = eChar 1 ((t / (2 * Real.pi)) * sgnOf (decide (Odd j)) * (1 / 2) * u_pt q₀.1 *
            Int.fract ((n : ℝ) * convTheta α j) * (1 - Int.fract ((n : ℝ) * convTheta α j))) := by
          dsimp [z1]; rw [Finset.sum_eq_single q₀
            (fun q _ hne => by rw [if_neg (fun hq => hne (hbin_uniq _ q q₀ hq hq₀)), zero_mul])
            (fun hm => absurd (Finset.mem_univ _) hm), if_pos hq₀, one_mul, add_sub_cancel]
        have hsgn_eq : sgnOf (decide (Odd j)) = (-1 : ℝ) ^ j := by
          by_cases ho : Odd j
          · simp [sgnOf, ho, Odd.neg_one_pow ho]
          · simp [sgnOf, ho, Even.neg_one_pow (Nat.not_odd_iff_even.mp ho)]
        rw [if_pos h, if_pos h, hz, hsgn_eq]
        refine (eChar_sub_norm_le _ _).trans ?_
        set v : ℝ := Int.fract ((n : ℝ) * convTheta α j)
        have hf01 : |v * (1 - v)| ≤ 1 := by
          have hf0 : 0 ≤ v := Int.fract_nonneg _
          have hf1 : v < 1 := Int.fract_lt_one _
          rw [abs_of_nonneg (mul_nonneg hf0 (sub_nonneg.mpr hf1.le))]
          exact (mul_le_mul hf1.le (sub_le_self 1 hf0) (sub_nonneg.mpr hf1.le) zero_le_one).trans_eq (one_mul 1)
        have hdiff_a : |(cfDigit α j : ℝ) / x - u_pt q₀.1| ≤ η_g * ((cfDigit α j : ℝ) / x) := by
          have hlo' : u_pt q₀.1 < (cfDigit α j : ℝ) / x := by
            have := (Nat.lt_floor_add_one (ε * ρ ^ q₀.1 * x)).trans_le (by exact_mod_cast hq₀.1 : (lo_r q₀.1 : ℝ) + 1 ≤ cfDigit α j)
            rw [lt_div_iff₀ hx_pos]; exact this
          have hhi' : (cfDigit α j : ℝ) / x ≤ ρ * u_pt q₀.1 := by
            have h1 : (cfDigit α j : ℝ) ≤ hi_r q₀.1 := by exact_mod_cast hq₀.2
            have h2 : (hi_r q₀.1 : ℝ) ≤ ε * ρ ^ (q₀.1 + 1) * x := Nat.floor_le (by positivity)
            have h3 : ε * ρ ^ (q₀.1 + 1) * x = ρ * u_pt q₀.1 * x := by
              change ε * ρ ^ (q₀.1 + 1) * x = ρ * (ε * ρ ^ q₀.1) * x; rw [pow_succ]; ring
            rw [div_le_iff₀ hx_pos]; exact (h1.trans h2).trans_eq h3
          rw [abs_of_nonneg (sub_nonneg.mpr hlo'.le)]
          have hρ_eq : ρ = 1 + η_g := rfl
          rw [hρ_eq] at hhi'
          have : (cfDigit α j : ℝ) / x - u_pt q₀.1 ≤ η_g * u_pt q₀.1 := by linarith only [hhi']
          exact this.trans (mul_le_mul_of_nonneg_left hlo'.le hηg_pos.le)
        have hfac_eq : (t / (2 * Real.pi * x)) * (-1 : ℝ) ^ j * ((1 / 2) * (cfDigit α j : ℝ) * v * (1 - v)) -
            (t / (2 * Real.pi)) * (-1 : ℝ) ^ j * (1 / 2) * u_pt q₀.1 * v * (1 - v) =
            (t / (2 * Real.pi)) * (-1 : ℝ) ^ j * (1 / 2) * ((cfDigit α j : ℝ) / x - u_pt q₀.1) * (v * (1 - v)) := by
          have hx_ne : x ≠ 0 := hx_pos.ne'
          field_simp [Real.pi_ne_zero, hx_ne]
        rw [hfac_eq, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi),
          abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        calc 2 * Real.pi * (|t| / (2 * Real.pi) * (1 / 2) * |(cfDigit α j : ℝ) / x - u_pt q₀.1| * |v * (1 - v)|)
            ≤ |t| * (η_g * ((cfDigit α j : ℝ) / x)) * 1 := by
              rw [show 2 * Real.pi * (|t| / (2 * Real.pi) * (1 / 2) * |(cfDigit α j : ℝ) / x - u_pt q₀.1| * |v * (1 - v)|) =
                (|t| / 2) * |(cfDigit α j : ℝ) / x - u_pt q₀.1| * |v * (1 - v)| by field_simp [Real.pi_ne_zero]]
              exact mul_le_mul (mul_le_mul (by linarith only [abs_nonneg t]) hdiff_a (abs_nonneg _) (abs_nonneg t)) hf01 (abs_nonneg _) (by positivity)
          _ = |t| * η_g / x * (cfDigit α j : ℝ) := by ring
      · have hz : z1 j α = 0 := Finset.sum_eq_zero fun q _ => by
          rw [if_neg (fun hq => h ((hbin_part _).mpr ⟨q, hq⟩)), zero_mul]
        rw [if_neg h, hz, mul_zero, add_zero, show eChar 1 _ = 1 by simp [eChar], sub_self, norm_zero]; positivity
    have hi_a : ∀ j, IntegrableOn (fun α : ℝ => if indL j α then (cfDigit α j : ℝ) else 0) (Ioo (0 : ℝ) 1) volume := fun j =>
      Integrable.of_bound (Measurable.ite (hm_indL j) (hm_d j) measurable_const).aestronglyMeasurable (M_hi' * x)
        (Eventually.of_forall fun α => by
          rw [Real.norm_eq_abs]; by_cases h : indL j α
          · rw [if_pos h, abs_of_nonneg (Nat.cast_nonneg _)]; exact h.2
          · rw [if_neg h, abs_zero]; positivity)
    calc ‖∫ α in Ioo (0 : ℝ) 1, (F3 α - F5 α)‖
        ≤ ∫ α in Ioo (0 : ℝ) 1, ‖F3 α - F5 α‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ α in Ioo (0 : ℝ) 1, (|t| * η_g / x) * ∑ j ∈ I_r, if indL j α then (cfDigit α j : ℝ) else 0 :=
          setIntegral_mono_on (hi_F3.sub hi_F5).norm ((integrable_finsetSum _ fun j _ => hi_a j).const_mul _)
            measurableSet_Ioo fun α _ => hpt α
      _ = (|t| * η_g / x) * ∑ j ∈ I_r, ∫ α in Ioo (0 : ℝ) 1, (if indL j α then (cfDigit α j : ℝ) else 0) := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ => hi_a j]
      _ ≤ (|t| * η_g / x) * ((I_r.card : ℝ) * (C_d * L_log)) := by
          refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun j _ => ?_).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])) (by positivity)
          have hbd := integral_Ioc_digit_mul_le j hεx4 (mul_le_mul_of_nonneg_right hM_hi'_lt.le hx_pos.le)
          refine hbd.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have hlog_le : Real.log (2 * (M_hi' * x) / (ε * x)) ≤ Real.log (4 * M_hi / ε) := by
            refine Real.log_le_log (by positivity) ?_
            rw [show 2 * (M_hi' * x) / (ε * x) = 2 * M_hi' / ε by field_simp [hx_pos.ne']]
            exact div_le_div_of_nonneg_right (by linarith [hJ_ub]) hε.le
          dsimp [L_log]; linarith
      _ ≤ (|t| * η_g / x) * ((c_hi * x) * (C_d * L_log)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr (by simp [I_r, Nat.card_Ico] : I_r.card ≤ rLow n)).trans hrL_le)
            (by positivity)) (by positivity)
      _ = |t| * η_g * c_hi * C_d * L_log := by field_simp [hx_pos.ne']
      _ < δ / 64 := hηg_e5
  have hE4 : ‖(∫ α in Ioo (0 : ℝ) 1, F5 α) - (∫ α in G_all, F5 α)‖ < δ / 64 := by
    have hsplit : ∫ α in Ioo (0 : ℝ) 1, F5 α = (∫ α in G_all, F5 α) + (∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, F5 α) := by
      have h1 : (Ioo (0 : ℝ) 1 : Set ℝ) = G_all ∪ (G_allᶜ ∩ Ioo (0 : ℝ) 1) := by
        ext α; constructor
        · intro h; by_cases hg : α ∈ G_all; exact Or.inl hg; exact Or.inr ⟨hg, h⟩
        · rintro (hg | ⟨_, h⟩); exact hg.1.1; exact h
      conv_lhs => rw [h1]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1) (hm_Gall.compl.inter measurableSet_Ioo)
        (hi_F5.mono_set (fun _ h => h.1.1)) (hi_F5.mono_set Set.inter_subset_right)
    rw [hsplit, add_sub_cancel_left]
    calc ‖∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, F5 α‖
        ≤ ∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, (1 : ℝ) := (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on (hi_F5.mono_set Set.inter_subset_right).norm
            (integrableOn_const (C := (1 : ℝ)) (hs := (measure_mono Set.inter_subset_right).trans_lt (by simp [Real.volume_Ioo]) |>.ne))
            (hm_Gall.compl.inter measurableSet_Ioo) fun α _ => by rw [show F5 α = _ from rfl, norm_prod]; exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => (h1z1_norm j α).le).trans_eq (by simp))
      _ = (volume.restrict (Ioo (0 : ℝ) 1)).real G_allᶜ := by
          rw [setIntegral_const, smul_eq_mul, mul_one]; simp [Measure.real, Measure.restrict_apply hm_Gall.compl]
      _ < δ / 64 := hGall_compl.trans_le (min_le_left _ _)
  have hE6 : ‖(∫ α in G_all, F5 α) - (∫ α in G_all, F6 α)‖ < δ / 64 := by
    rw [← integral_sub (hi_F5.mono_set (fun _ h => h.1.1)) (hi_F6.mono_set (fun _ h => h.1.1))]
    have hpt : ∀ α, ‖F5 α - F6 α‖ ≤ ∑ S ∈ I_r.powersetCard (T + 1),
        (2 : ℝ) ^ (T + 1) * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := fun α => by
      let rI := I_r.card
      let eI : ℕ → ℕ := fun k => G_sep + k
      have hprod_eq : F5 α = ∏ k ∈ Finset.range rI, (1 + z1 (eI k) α) := by
        dsimp [F5]; refine Finset.prod_bij (fun j hj => j - G_sep)
          (fun j hj => by have := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by dsimp [rI, I_r]; simp [Nat.card_Ico]; omega))
          (fun a ha b hb heq => by have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega)
          (fun k hk => ⟨G_sep + k, Finset.mem_Ico.mpr ⟨by omega, by dsimp [rI, I_r] at hk; simp [Nat.card_Ico] at hk; omega⟩, by omega⟩)
          (fun j hj => by have := (Finset.mem_Ico.mp hj).1; dsimp [eI]; congr 2; omega)
      have htr_eq : F6 α = ∑ S ∈ (Finset.range rI).powerset.filter (fun S => S.card ≤ T), ∏ k ∈ S, z1 (eI k) α := by
        dsimp [F6, P_trunc]; symm
        refine Finset.sum_bij (fun S _ => S.image eI)
          (fun S hS => by
            obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hS
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun j hj => ?_,
              (Finset.card_image_of_injective _ (fun _ _ h => by dsimp [eI] at h; omega)).le.trans hcard⟩
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            have hkr : k < rLow n - G_sep := by
              have := Finset.mem_range.mp (Finset.mem_powerset.mp hsub hk)
              simpa [rI, I_r, Nat.card_Ico] using this
            dsimp only [eI]; exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
          (fun S₁ _ S₂ _ heq => by ext k; simpa [eI] using Finset.ext_iff.mp heq (G_sep + k))
          (fun S hS => by
            obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hS
            refine ⟨S.image (· - G_sep), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun k hk => ?_,
              (Finset.card_image_le).trans hcard⟩, by
                ext j; simp only [Finset.mem_image]; constructor
                · rintro ⟨k, ⟨m, hm, rfl⟩, rfl⟩; have := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hsub hm)).1; dsimp [eI]; rwa [show G_sep + (m - G_sep) = m by omega]
                · intro hj; have := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hsub hj)).1; exact ⟨j - G_sep, ⟨j, hj, rfl⟩, by dsimp [eI]; omega⟩⟩
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
            have := Finset.mem_Ico.mp (Finset.mem_powerset.mp hsub hj)
            exact Finset.mem_range.mpr (by dsimp [rI, I_r]; simp [Nat.card_Ico]; omega))
          (fun S _ => by rw [Finset.prod_image (fun _ _ _ _ h => by dsimp [eI] at h; omega)])
      rw [hprod_eq, htr_eq]
      refine (prod_one_add_sub_trunc_le (fun k => z1 (eI k) α) (fun k => (h1z1_norm _ α).le) rI T).trans ?_
      have hcard_eq : ∑ S ∈ (Finset.range rI).powersetCard (T + 1), ∏ k ∈ S, ‖z1 (eI k) α‖ =
          ∑ S ∈ I_r.powersetCard (T + 1), ∏ j ∈ S, ‖z1 j α‖ :=
        Finset.sum_bij (fun S _ => S.image eI)
          (fun S hS => by
            obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
            refine Finset.mem_powersetCard.mpr ⟨fun j hj => ?_,
              (Finset.card_image_of_injective _ (fun _ _ h => by dsimp [eI] at h; omega)).trans hcard⟩
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            have hkr : k < rLow n - G_sep := by
              have := Finset.mem_range.mp (hsub hk)
              simpa [rI, I_r, Nat.card_Ico] using this
            dsimp only [eI]; exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
          (fun S₁ _ S₂ _ heq => by ext k; simpa [eI] using Finset.ext_iff.mp heq (G_sep + k))
          (fun S hS => by
            obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
            refine ⟨S.image (· - G_sep), Finset.mem_powersetCard.mpr ⟨fun k hk => ?_,
              (Finset.card_image_of_injOn fun a ha b hb h => by
                have := (Finset.mem_Ico.mp (hsub ha)).1; have := (Finset.mem_Ico.mp (hsub hb)).1; omega).trans hcard⟩, by
              ext j; simp only [Finset.mem_image]; constructor
              · rintro ⟨k, ⟨m, hm, rfl⟩, rfl⟩; have := (Finset.mem_Ico.mp (hsub hm)).1; dsimp [eI]; rwa [show G_sep + (m - G_sep) = m by omega]
              · intro hj; have := (Finset.mem_Ico.mp (hsub hj)).1; exact ⟨j - G_sep, ⟨j, hj, rfl⟩, by dsimp [eI]; omega⟩⟩
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
            have := Finset.mem_Ico.mp (hsub hj); exact Finset.mem_range.mpr (by dsimp [rI, I_r]; simp [Nat.card_Ico]; omega))
          (fun S _ => by rw [Finset.prod_image (fun _ _ _ _ h => by dsimp [eI] at h; omega)])
      rw [hcard_eq]; refine Finset.sum_le_sum fun S hS => ?_
      calc ∏ j ∈ S, ‖z1 j α‖ ≤ ∏ j ∈ S, (2 * (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0)) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => hz1_bd j α
        _ = (2 : ℝ) ^ (T + 1) * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    have hi_S : ∀ S : Finset ℕ, IntegrableOn (fun α : ℝ => (2 : ℝ) ^ (T + 1) * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) G_all volume := fun S => by
      have hi_on : IntegrableOn (fun α : ℝ => (2 : ℝ) ^ (T + 1) * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) (Ioo (0 : ℝ) 1) volume :=
        Integrable.of_bound
          ((Finset.measurable_prod S fun j _ => Measurable.ite (measurableSet_lt measurable_const (hm_d j)) measurable_const measurable_const).const_mul _).aestronglyMeasurable
          ((2 : ℝ) ^ (T + 1)) (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num))]
            have hp1 : ∏ j ∈ S, (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) ≤ 1 := by
              calc ∏ j ∈ S, (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0)
                  ≤ ∏ _j ∈ S, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => by split_ifs <;> norm_num) fun _ _ => by split_ifs <;> norm_num
                _ = 1 := by simp
            exact mul_le_of_le_one_right (by positivity) hp1)
      exact hi_on.mono_set fun _ h => h.1.1
    calc ‖∫ α in G_all, (F5 α - F6 α)‖
        ≤ ∫ α in G_all, ∑ S ∈ I_r.powersetCard (T + 1), (2 : ℝ) ^ (T + 1) * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 :=
          (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ((hi_F5.sub hi_F6).mono_set (fun _ h => h.1.1)).norm
            (integrable_finsetSum _ fun S _ => hi_S S) hm_Gall fun α _ => hpt α)
      _ = ∑ S ∈ I_r.powersetCard (T + 1), (2 : ℝ) ^ (T + 1) * ∫ α in G_all, (∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) := by
          rw [integral_finsetSum _ fun S _ => hi_S S]; exact Finset.sum_congr rfl fun S _ => integral_const_mul _ _
      _ ≤ ∑ _ ∈ I_r.powersetCard (T + 1), (2 : ℝ) ^ (T + 1) * (Real.exp 2 / (Real.log 2 * (ε * x))) ^ (T + 1) := by
          refine Finset.sum_le_sum fun S hS => ?_
          by_cases hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b
          · rw [← (Finset.mem_powersetCard.mp hS).2]
            exact mul_le_mul_of_nonneg_left (hsep_prod_bd S hsep) (by positivity)
          · push Not at hsep; obtain ⟨a, haS, b, hbS, hab, hlt⟩ := hsep
            have hz : ∫ α in G_all, (∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) = 0 :=
              setIntegral_eq_zero_of_forall_eq_zero fun α hα => by
                have hna : ¬(ε * x < (cfDigit α a : ℝ) ∧ ε * x < (cfDigit α b : ℝ)) := by
                  have h1 := hα.2.2 a (Finset.mem_range.mpr (Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hS).1 haS)).2)
                    (b - a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                  rwa [show a + (b - a) = b by omega] at h1
                by_cases ha' : ε * x < (cfDigit α a : ℝ)
                · exact Finset.prod_eq_zero hbS (if_neg (fun hb' => hna ⟨ha', hb'⟩))
                · exact Finset.prod_eq_zero haS (if_neg ha')
            rw [hz, mul_zero]; positivity
      _ = ((I_r.card.choose (T + 1) : ℝ)) * (2 * Real.exp 2 / (Real.log 2 * (ε * x))) ^ (T + 1) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← mul_pow]; ring
      _ ≤ ((rLow n : ℝ) ^ (T + 1) / ((T + 1).factorial : ℝ)) * (2 * Real.exp 2 / (Real.log 2 * (ε * x))) ^ (T + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (Nat.cast_le.mpr (Nat.choose_le_choose _ (by simp [I_r, Nat.card_Ico]))).trans (choose_le_pow_div_factorial _ _)
      _ ≤ ((c_hi * x) ^ (T + 1) / ((T + 1).factorial : ℝ)) * (2 * Real.exp 2 / (Real.log 2 * (ε * x))) ^ (T + 1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hrL_le _) (by positivity)) (by positivity)
      _ = (2 * C_big) ^ (T + 1) / ((T + 1).factorial : ℝ) := by
          dsimp [C_big]; rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; field_simp [hx_pos.ne', hlog2.ne', hε.ne']
      _ < δ / 64 := hT_bd
  have hE7 : ‖(∫ α in G_all, F6 α) - (∫ α in G_all, F7 α)‖ < δ / 64 := by
    rw [← integral_sub (hi_F6.mono_set (fun _ h => h.1.1)) (hi_F7.mono_set (fun _ h => h.1.1))]
    have hprod_diff : ∀ (S : Finset ℕ) (u v : ℕ → ℂ) (w : ℕ → ℝ),
        (∀ j ∈ S, ‖u j‖ ≤ 3 * w j) → (∀ j ∈ S, ‖v j‖ ≤ 3 * w j) → (∀ j ∈ S, ‖u j - v j‖ ≤ η_f * w j) →
        ‖(∏ j ∈ S, u j) - (∏ j ∈ S, v j)‖ ≤ (S.card : ℝ) * η_f * (3 : ℝ) ^ S.card * ∏ j ∈ S, w j := by
      intro S u v w hu hv hdiff
      classical induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          have hw_nn : ∀ j ∈ s, 0 ≤ w j := fun j hj => by linarith [norm_nonneg (u j), hu j (Finset.mem_insert_of_mem hj)]
          have hwa_nn : 0 ≤ w a := by linarith [norm_nonneg (u a), hu a (Finset.mem_insert_self _ _)]
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hrew : u a * ∏ j ∈ s, u j - v a * ∏ j ∈ s, v j =
              (u a - v a) * (∏ j ∈ s, u j) + v a * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j) := by ring
          rw [hrew]
          have hpu : ‖∏ j ∈ s, u j‖ ≤ (3 : ℝ) ^ s.card * ∏ j ∈ s, w j := by
            rw [norm_prod]
            exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => hu j (Finset.mem_insert_of_mem hj)).trans_eq
              (by rw [Finset.prod_mul_distrib, Finset.prod_const])
          have ht1 : ‖(u a - v a) * ∏ j ∈ s, u j‖ ≤ η_f * (3 : ℝ) ^ (s.card + 1) * (w a * ∏ j ∈ s, w j) := by
            rw [norm_mul]
            calc _ ≤ (η_f * w a) * ((3 : ℝ) ^ s.card * ∏ j ∈ s, w j) :=
                  mul_le_mul (hdiff a (Finset.mem_insert_self _ _)) hpu (norm_nonneg _) (mul_nonneg hηf_pos.le hwa_nn)
              _ = η_f * (3 : ℝ) ^ s.card * (w a * ∏ j ∈ s, w j) := by ring
              _ ≤ η_f * (3 : ℝ) ^ (s.card + 1) * (w a * ∏ j ∈ s, w j) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hηf_pos.le)
                    (mul_nonneg hwa_nn (Finset.prod_nonneg hw_nn))
          have ht2 : ‖v a * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j)‖ ≤ (s.card : ℝ) * η_f * (3 : ℝ) ^ (s.card + 1) * (w a * ∏ j ∈ s, w j) := by
            rw [norm_mul]
            calc _ ≤ (3 * w a) * ((s.card : ℝ) * η_f * (3 : ℝ) ^ s.card * ∏ j ∈ s, w j) :=
                  mul_le_mul (hv a (Finset.mem_insert_self _ _))
                    (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)) (fun j hj => hv j (Finset.mem_insert_of_mem hj))
                      (fun j hj => hdiff j (Finset.mem_insert_of_mem hj))) (norm_nonneg _) (by positivity)
              _ = (s.card : ℝ) * η_f * (3 : ℝ) ^ (s.card + 1) * (w a * ∏ j ∈ s, w j) := by rw [pow_succ]; ring
          calc _ ≤ ‖(u a - v a) * ∏ j ∈ s, u j‖ + ‖v a * ((∏ j ∈ s, u j) - ∏ j ∈ s, v j)‖ := norm_add_le _ _
            _ ≤ _ := by push_cast; linarith
    have hpt : ∀ α, ‖F6 α - F7 α‖ ≤ ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ I_r.powersetCard s,
        (T : ℝ) * η_f * (3 : ℝ) ^ s * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := fun α => by
      dsimp [F6, F7]; rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hsp : P_trunc = insert ∅ (Finset.biUnion (Finset.Icc 1 T) fun s => I_r.powersetCard s) := by
        ext S; simp only [P_trunc, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
          Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hsub, hcard⟩
          by_cases h0 : S = ∅; · exact Or.inl h0
          · exact Or.inr ⟨S.card, ⟨Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h0)), hcard⟩, hsub, rfl⟩
        · rintro (rfl | ⟨s, ⟨_, hsT⟩, hsub, rfl⟩)
          · exact ⟨Finset.empty_subset _, Nat.zero_le _⟩
          · exact ⟨hsub, hsT⟩
      rw [hsp, Finset.sum_insert (by simp), Finset.prod_empty, Finset.prod_empty, sub_self, norm_zero, zero_add]
      rw [Finset.sum_biUnion (fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr fun S h1 h2 =>
        hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
      refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun S hS => ?_
      have hSc := (Finset.mem_powersetCard.mp hS).2
      have h1 := hprod_diff S (fun j => z1 j α) (fun j => z2 j α) (fun j => if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0)
        (fun j _ => (hz1_bd j α).trans (by split_ifs <;> norm_num))
        (fun j _ => hz2_bd j α) (fun j _ => hz1_sub_z2 j α)
      rw [hSc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.mem_Icc.mp hs).2) hηf_pos.le) (by positivity)) (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num))
    have hi_S : ∀ (s : ℕ) (S : Finset ℕ),
        IntegrableOn (fun α : ℝ => (T : ℝ) * η_f * (3 : ℝ) ^ s * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) G_all volume :=
      fun s S => by
        have hi_on : IntegrableOn (fun α : ℝ => (T : ℝ) * η_f * (3 : ℝ) ^ s * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) (Ioo (0 : ℝ) 1) volume :=
          Integrable.of_bound
            ((Finset.measurable_prod S fun j _ => Measurable.ite (measurableSet_lt measurable_const (hm_d j)) measurable_const measurable_const).const_mul _).aestronglyMeasurable
            ((T : ℝ) * η_f * (3 : ℝ) ^ s) (Eventually.of_forall fun α => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num))]
              have hp1 : ∏ j ∈ S, (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) ≤ 1 := by
                calc ∏ j ∈ S, (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0)
                    ≤ ∏ _j ∈ S, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => by split_ifs <;> norm_num) fun _ _ => by split_ifs <;> norm_num
                  _ = 1 := by simp
              exact mul_le_of_le_one_right (by positivity) hp1)
        exact hi_on.mono_set fun _ h => h.1.1
    calc ‖∫ α in G_all, (F6 α - F7 α)‖
        ≤ ∫ α in G_all, ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ I_r.powersetCard s,
            (T : ℝ) * η_f * (3 : ℝ) ^ s * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 :=
          (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ((hi_F6.sub hi_F7).mono_set (fun _ h => h.1.1)).norm
            (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun S _ => hi_S s S) hm_Gall fun α _ => hpt α)
      _ = ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ I_r.powersetCard s,
            (T : ℝ) * η_f * (3 : ℝ) ^ s * ∫ α in G_all, (∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) := by
          rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun S _ => hi_S s S]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [integral_finsetSum _ fun S _ => hi_S s S]
          exact Finset.sum_congr rfl fun S _ => integral_const_mul _ _
      _ ≤ ∑ s ∈ Finset.Icc 1 T, (T : ℝ) * η_f * ((3 * C_big) ^ s / (s.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          calc _ ≤ ∑ _ ∈ I_r.powersetCard s, (T : ℝ) * η_f * (3 : ℝ) ^ s * (Real.exp 2 / (Real.log 2 * (ε * x))) ^ s :=
                Finset.sum_le_sum fun S hS => by
                  by_cases hsep : ∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b
                  · rw [← (Finset.mem_powersetCard.mp hS).2]; exact mul_le_mul_of_nonneg_left (hsep_prod_bd S hsep) (by positivity)
                  · push Not at hsep; obtain ⟨a, haS, b, hbS, hab, hlt⟩ := hsep
                    have hz : ∫ α in G_all, (∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) = 0 :=
                      setIntegral_eq_zero_of_forall_eq_zero fun α hα => by
                        have hna : ¬(ε * x < (cfDigit α a : ℝ) ∧ ε * x < (cfDigit α b : ℝ)) := by
                          have h1 := hα.2.2 a (Finset.mem_range.mpr (Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp hS).1 haS)).2)
                            (b - a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                          rwa [show a + (b - a) = b by omega] at h1
                        by_cases ha' : ε * x < (cfDigit α a : ℝ)
                        · exact Finset.prod_eq_zero hbS (if_neg (fun hb' => hna ⟨ha', hb'⟩))
                        · exact Finset.prod_eq_zero haS (if_neg ha')
                    rw [hz, mul_zero]; positivity
            _ = (T : ℝ) * η_f * ((I_r.card.choose s : ℝ) * (3 * Real.exp 2 / (Real.log 2 * (ε * x))) ^ s) := by
                rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
                  show (3 * Real.exp 2 / (Real.log 2 * (ε * x))) ^ s = (3 : ℝ) ^ s * (Real.exp 2 / (Real.log 2 * (ε * x))) ^ s by
                    rw [← mul_pow]; congr 1; ring]; ring
            _ ≤ (T : ℝ) * η_f * (((c_hi * x) ^ s / (s.factorial : ℝ)) * (3 * Real.exp 2 / (Real.log 2 * (ε * x))) ^ s) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
                exact (Nat.cast_le.mpr (Nat.choose_le_choose _ (by simp [I_r, Nat.card_Ico]))).trans
                  ((choose_le_pow_div_factorial _ _).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hrL_le _) (by positivity)))
            _ = (T : ℝ) * η_f * ((3 * C_big) ^ s / (s.factorial : ℝ)) := by
                congr 1; dsimp [C_big]; rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; field_simp [hx_pos.ne', hlog2.ne', hε.ne']
      _ ≤ (T : ℝ) * η_f * Real.exp (3 * C_big) := by
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : Finset.Icc 1 T ⊆ Finset.range (T + 1) := fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega)
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
            (Real.sum_le_exp_of_nonneg (by positivity) (T + 1))
      _ < δ / 64 := by
          have h1 : η_f ≤ δ / (128 * (T : ℝ) * Real.exp (3 * C_big) + 1) := min_le_right _ _
          have hden : 0 < 128 * (T : ℝ) * Real.exp (3 * C_big) + 1 := by positivity
          have hm := (le_div_iff₀ hden).mp h1
          have hpos : 0 < (T : ℝ) * Real.exp (3 * C_big) := by positivity
          nlinarith
  let a_e : ℂ := ∑ q : Fin J, (μ_r q : ℂ) * c_fejer q false 0
  let a_o : ℂ := ∑ q : Fin J, (μ_r q : ℂ) * c_fejer q true 0
  let a_j : ℕ → ℂ := fun j => if Odd j then a_o else a_e
  let M_trunc : ℂ := ∑ S ∈ P_trunc, ∏ j ∈ S, a_j j
  have ha_norm : ∀ p : Bool, ‖∑ q : Fin J, (μ_r q : ℂ) * c_fejer q p 0‖ ≤ 2 / (Real.log 2 * (ε * x)) := fun p => by
    calc _ ≤ ∑ q : Fin J, ‖(μ_r q : ℂ) * c_fejer q p 0‖ := norm_sum_le _ _
      _ ≤ ∑ q : Fin J, μ_r q * 2 := Finset.sum_le_sum fun q _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_nn q)]
          exact mul_le_mul_of_nonneg_left (hc_bd q p 0 (by simp [S_f])) (hμ_nn q)
      _ = (∑ q : Fin J, μ_r q) * 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 / (Real.log 2 * (ε * x)) :=
          (mul_le_mul_of_nonneg_right hμ_sum (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have ha_j_norm : ∀ j, ‖a_j j‖ ≤ 2 / (Real.log 2 * (ε * x)) := fun j => by
    dsimp [a_j]; split_ifs <;> exact ha_norm _
  have h1a_norm : ∀ p : Bool, ‖1 + ∑ q : Fin J, (μ_r q : ℂ) * c_fejer q p 0‖ ≤ 1 := fun p => by
    have heq : 1 + ∑ q : Fin J, (μ_r q : ℂ) * c_fejer q p 0 =
        ((1 - ∑ q : Fin J, μ_r q : ℝ) : ℂ) + ∑ q : Fin J, (μ_r q : ℂ) *
          (∫ v in (0 : ℝ)..1, eChar 1 ((t / (2 * Real.pi)) * sgnOf p * (1 / 2) * u_pt q.1 * v * (1 - v))) := by
      have hterm : ∀ q : Fin J, (μ_r q : ℂ) * c_fejer q p 0 =
          (μ_r q : ℂ) * (∫ v in (0 : ℝ)..1, eChar 1 ((t / (2 * Real.pi)) * sgnOf p * (1 / 2) * u_pt q.1 * v * (1 - v))) -
            (μ_r q : ℂ) := fun q => by
        rw [hc_zero q p]
        have hi_e : IntervalIntegrable (fun v : ℝ => eChar 1 ((t / (2 * Real.pi)) * sgnOf p * (1 / 2) * u_pt q.1 * v * (1 - v))) volume 0 1 :=
          ((eChar_continuous 1).comp ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
        have hsub : (∫ v in (0 : ℝ)..1, (eChar 1 ((t / (2 * Real.pi)) * sgnOf p * (1 / 2) * u_pt q.1 * v * (1 - v)) - 1)) =
            (∫ v in (0 : ℝ)..1, eChar 1 ((t / (2 * Real.pi)) * sgnOf p * (1 / 2) * u_pt q.1 * v * (1 - v))) - 1 := by
          rw [intervalIntegral.integral_sub hi_e intervalIntegrable_const, intervalIntegral.integral_const]; simp
        rw [hsub]; ring
      simp_rw [hterm, Finset.sum_sub_distrib]; push_cast; ring
    have hsum_le1 : ∑ q : Fin J, μ_r q ≤ 1 := hμ_sum.trans ((div_le_one (by positivity)).mpr (by
      have := Real.log_two_gt_d9; nlinarith))
    rw [heq]
    calc _ ≤ ‖((1 - ∑ q : Fin J, μ_r q : ℝ) : ℂ)‖ + ∑ q : Fin J, ‖(μ_r q : ℂ) *
            (∫ v in (0 : ℝ)..1, eChar 1 ((t / (2 * Real.pi)) * sgnOf p * (1 / 2) * u_pt q.1 * v * (1 - v)))‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ (1 - ∑ q : Fin J, μ_r q) + ∑ q : Fin J, μ_r q * 1 := by
          refine add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)])
            (Finset.sum_le_sum fun q _ => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_nn q)]
              have h1' : ‖∫ v in (0 : ℝ)..1, eChar 1 ((t / (2 * Real.pi)) * sgnOf p * (1 / 2) * u_pt q.1 * v * (1 - v))‖ ≤ 1 := by
                simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
                  fun v _ => (eChar_norm _ _).le
              exact mul_le_mul_of_nonneg_left h1' (hμ_nn q))
      _ = 1 := by simp
  have h1aj_norm : ∀ j, ‖1 + a_j j‖ ≤ 1 := fun j => by dsimp [a_j]; split_ifs <;> exact h1a_norm _
  let N_big : ℝ → ℝ := fun α => ∑ j ∈ Finset.range (rLow n), if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0
  have hCS_swap : ∀ {B_set : Set ℝ} {C_cs : ℝ}, MeasurableSet B_set → 0 ≤ C_cs →
      (volume.restrict (Ioo (0 : ℝ) 1)).real B_set < (δ / (128 * (C_all + 1) * (Real.sqrt C_mom + 1))) ^ 2 →
      C_cs ≤ C_all →
      ∫ α in B_set ∩ Ioo (0 : ℝ) 1, C_cs * (max 1 (N_big α)) ^ T ≤ δ / 128 := by
    intro B_set C_cs hm_B hC0 hB_lt hC_le
    have hN_nn : ∀ α, 0 ≤ N_big α := fun α => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hN_le : ∀ α, N_big α ≤ (rLow n : ℝ) := fun α =>
      calc N_big α ≤ ∑ _j ∈ Finset.range (rLow n), (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = (rLow n : ℝ) := by simp
    have hm_N : Measurable N_big := Finset.measurable_sum _ fun j _ =>
      Measurable.ite (measurableSet_lt measurable_const (hm_d j)) measurable_const measurable_const
    have hsq_le : ∀ α, (max 1 (N_big α)) ^ (2 * T) ≤ 1 + (N_big α) ^ (2 * T) := fun α => by
      rcases le_or_gt (N_big α) 1 with h | h
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (hN_nn α) (2 * T)]
      · rw [max_eq_right h.le]; linarith
    have hmom : ∫ α in Ioo (0 : ℝ) 1, (N_big α) ^ (2 * T) ≤ C_mom := by
      have hbd := moment_count_big_digits_le (rLow n) (2 * T) (by linarith : 1 ≤ ε * x)
      refine hbd.trans ?_
      dsimp [C_mom]; refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by
        exact max_le (le_max_left 1 (2 * (T : ℝ))) (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact le_max_right 1 (2 * (T : ℝ)))) _) (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
      calc (rLow n : ℝ) * Real.exp 2 / (Real.log 2 * (ε * x))
          ≤ (c_hi * x) * Real.exp 2 / (Real.log 2 * (ε * x)) := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrL_le (Real.exp_pos 2).le) (by positivity)
        _ = C_big := by dsimp [C_big]; field_simp [hx_pos.ne', hlog2.ne', hε.ne']
    have hL2_m : ∫ α in Ioo (0 : ℝ) 1, ((max 1 (N_big α)) ^ T) ^ 2 ≤ (Real.sqrt C_mom + 1) ^ 2 := by
      have hi1 : IntegrableOn (fun α => ((max 1 (N_big α)) ^ T) ^ 2) (Ioo (0 : ℝ) 1) volume :=
        Integrable.of_bound (((measurable_const.max hm_N).pow_const T).pow_const 2).aestronglyMeasurable
          ((max 1 (rLow n : ℝ)) ^ (2 * T)) (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul, show T * 2 = 2 * T by ring]
            exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (hN_le α)) _)
      have hi2 : IntegrableOn (fun α => 1 + (N_big α) ^ (2 * T)) (Ioo (0 : ℝ) 1) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).add
          (Integrable.of_bound (hm_N.pow_const (2 * T)).aestronglyMeasurable ((rLow n : ℝ) ^ (2 * T))
            (Eventually.of_forall fun α => by
              rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hN_nn α) _)]
              exact pow_le_pow_left₀ (hN_nn α) (hN_le α) _))
      calc _ ≤ ∫ α in Ioo (0 : ℝ) 1, (1 + (N_big α) ^ (2 * T)) :=
            setIntegral_mono_on hi1 hi2 measurableSet_Ioo fun α _ => by
              rw [← pow_mul, show T * 2 = 2 * T by ring]; exact hsq_le α
        _ = 1 + ∫ α in Ioo (0 : ℝ) 1, (N_big α) ^ (2 * T) := by
            rw [integral_add (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
              (Integrable.of_bound (hm_N.pow_const (2 * T)).aestronglyMeasurable ((rLow n : ℝ) ^ (2 * T))
                (Eventually.of_forall fun α => by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hN_nn α) _)]; exact pow_le_pow_left₀ (hN_nn α) (hN_le α) _)),
              setIntegral_const, smul_eq_mul, mul_one]; simp [Measure.real, Real.volume_Ioo]
        _ ≤ 1 + C_mom := by linarith
        _ ≤ (Real.sqrt C_mom + 1) ^ 2 := by nlinarith [Real.sq_sqrt hCmom_pos.le, Real.sqrt_nonneg C_mom]
    have hcs_int : ∫ α in B_set ∩ Ioo (0 : ℝ) 1, (max 1 (N_big α)) ^ T ≤
        Real.sqrt ((volume.restrict (Ioo (0 : ℝ) 1)).real B_set) * (Real.sqrt C_mom + 1) := by
      have hrew : ∫ α in B_set ∩ Ioo (0 : ℝ) 1, (max 1 (N_big α)) ^ T =
          ∫ α in Ioo (0 : ℝ) 1, (B_set.indicator (fun _ => (1 : ℝ)) α) * (max 1 (N_big α)) ^ T := by
        rw [show (fun α => B_set.indicator (fun _ => (1 : ℝ)) α * (max 1 (N_big α)) ^ T) =
            B_set.indicator (fun α => (max 1 (N_big α)) ^ T) by funext α; by_cases h : α ∈ B_set <;> simp [h],
          integral_indicator hm_B, Measure.restrict_restrict hm_B]
      rw [hrew]
      have hf1 : IntegrableOn (fun α => (B_set.indicator (fun _ => (1 : ℝ)) α) ^ 2) (Ioo (0 : ℝ) 1) volume :=
        Integrable.of_bound ((measurable_const.indicator hm_B).pow_const 2).aestronglyMeasurable 1
          (Eventually.of_forall fun α => by by_cases h : α ∈ B_set <;> simp [h])
      have hf2 : IntegrableOn (fun α => ((max 1 (N_big α)) ^ T) ^ 2) (Ioo (0 : ℝ) 1) volume :=
        Integrable.of_bound (((measurable_const.max hm_N).pow_const T).pow_const 2).aestronglyMeasurable
          ((max 1 (rLow n : ℝ)) ^ (2 * T)) (Eventually.of_forall fun α => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul, show T * 2 = 2 * T by ring]
            exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (hN_le α)) _)
      have hcs : ∀ lam : ℝ, 0 < lam →
          ∫ α in Ioo (0 : ℝ) 1, (B_set.indicator (fun _ => (1 : ℝ)) α) * (max 1 (N_big α)) ^ T ≤
            (lam / 2) * (volume.restrict (Ioo (0 : ℝ) 1)).real B_set +
            (1 / (2 * lam)) * (Real.sqrt C_mom + 1) ^ 2 := fun lam hlam => by
        have hpt : ∀ α, (B_set.indicator (fun _ => (1 : ℝ)) α) * (max 1 (N_big α)) ^ T ≤
            (lam / 2) * (B_set.indicator (fun _ => (1 : ℝ)) α) ^ 2 +
            (1 / (2 * lam)) * ((max 1 (N_big α)) ^ T) ^ 2 := fun α => by
          set a := B_set.indicator (fun _ => (1 : ℝ)) α
          set b := (max 1 (N_big α)) ^ T
          have hsq : 0 ≤ (Real.sqrt lam * a - (1 / Real.sqrt lam) * b) ^ 2 := sq_nonneg _
          have h1 : Real.sqrt lam * (1 / Real.sqrt lam) = 1 := mul_one_div_cancel (Real.sqrt_pos.mpr hlam).ne'
          have h2 : (1 / Real.sqrt lam) ^ 2 = 1 / lam := by rw [div_pow, one_pow, Real.sq_sqrt hlam.le]
          have hexp : (Real.sqrt lam * a - (1 / Real.sqrt lam) * b) ^ 2 =
              lam * a ^ 2 - 2 * (a * b) + (1 / lam) * b ^ 2 := by
            rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hlam.le, h2]
            have hmid : 2 * (Real.sqrt lam * a) * (1 / Real.sqrt lam * b) = 2 * (a * b) := by
              calc 2 * (Real.sqrt lam * a) * (1 / Real.sqrt lam * b)
                  = 2 * (Real.sqrt lam * (1 / Real.sqrt lam)) * (a * b) := by ring
                _ = 2 * (a * b) := by rw [h1, mul_one]
            linarith only [hmid]
          rw [hexp] at hsq
          have hrhs : (lam / 2) * a ^ 2 + (1 / (2 * lam)) * b ^ 2 =
              (lam * a ^ 2 + (1 / lam) * b ^ 2) / 2 := by field_simp [hlam.ne']
          linarith only [hsq, hrhs]
        have h1 : ∫ α in Ioo (0 : ℝ) 1, (B_set.indicator (fun _ => (1 : ℝ)) α) ^ 2 =
            (volume.restrict (Ioo (0 : ℝ) 1)).real B_set := by
          rw [show (fun α => (B_set.indicator (fun _ => (1 : ℝ)) α) ^ 2) = B_set.indicator (fun _ => (1 : ℝ)) by
            funext α; by_cases h : α ∈ B_set <;> simp [h], integral_indicator hm_B, setIntegral_const, smul_eq_mul, mul_one]
        have hi_lhs : IntegrableOn (fun α => (B_set.indicator (fun _ => (1 : ℝ)) α) * (max 1 (N_big α)) ^ T) (Ioo (0 : ℝ) 1) volume :=
          Integrable.of_bound ((measurable_const.indicator hm_B).mul ((measurable_const.max hm_N).pow_const T)).aestronglyMeasurable
            ((max 1 (rLow n : ℝ)) ^ T) (Eventually.of_forall fun α => by
              rw [Real.norm_eq_abs]; by_cases h : α ∈ B_set
              · rw [Set.indicator_of_mem h, one_mul, abs_of_nonneg (pow_nonneg (by positivity) T)]
                exact pow_le_pow_left₀ (by positivity) (max_le_max_left 1 (hN_le α)) T
              · rw [Set.indicator_of_notMem h, zero_mul, abs_zero]; positivity)
        have hi_rhs : IntegrableOn (fun α => (lam / 2) * (B_set.indicator (fun _ => (1 : ℝ)) α) ^ 2 +
            (1 / (2 * lam)) * ((max 1 (N_big α)) ^ T) ^ 2) (Ioo (0 : ℝ) 1) volume :=
          (hf1.const_mul (lam / 2)).add (hf2.const_mul (1 / (2 * lam)))
        calc _ ≤ ∫ α in Ioo (0 : ℝ) 1, ((lam / 2) * (B_set.indicator (fun _ => (1 : ℝ)) α) ^ 2 +
                (1 / (2 * lam)) * ((max 1 (N_big α)) ^ T) ^ 2) :=
              setIntegral_mono_on hi_lhs hi_rhs
                measurableSet_Ioo fun α _ => hpt α
          _ = (lam / 2) * (volume.restrict (Ioo (0 : ℝ) 1)).real B_set +
                (1 / (2 * lam)) * ∫ α in Ioo (0 : ℝ) 1, ((max 1 (N_big α)) ^ T) ^ 2 := by
              rw [integral_add (hf1.const_mul _) (hf2.const_mul _), integral_const_mul, integral_const_mul, h1]
          _ ≤ _ := by gcongr
      by_cases h0 : (volume.restrict (Ioo (0 : ℝ) 1)).real B_set = 0
      · rw [h0, Real.sqrt_zero, zero_mul]
        by_contra hpos; push Not at hpos
        have := hcs ((Real.sqrt C_mom + 1) ^ 2 / (∫ α in Ioo (0 : ℝ) 1, (B_set.indicator (fun _ => (1 : ℝ)) α) * (max 1 (N_big α)) ^ T)) (by positivity)
        rw [h0, mul_zero, zero_add] at this
        have hcalc : (1 / (2 * ((Real.sqrt C_mom + 1) ^ 2 / (∫ α in Ioo (0 : ℝ) 1, (B_set.indicator (fun _ => (1 : ℝ)) α) * (max 1 (N_big α)) ^ T)))) *
            (Real.sqrt C_mom + 1) ^ 2 = (∫ α in Ioo (0 : ℝ) 1, (B_set.indicator (fun _ => (1 : ℝ)) α) * (max 1 (N_big α)) ^ T) / 2 := by
          field_simp [hpos.ne', (by positivity : (Real.sqrt C_mom + 1) ^ 2 ≠ 0)]
        linarith
      · have hpos : 0 < (volume.restrict (Ioo (0 : ℝ) 1)).real B_set := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
        have h1 := hcs ((Real.sqrt C_mom + 1) / Real.sqrt ((volume.restrict (Ioo (0 : ℝ) 1)).real B_set)) (by positivity)
        refine h1.trans_eq ?_
        have hsB : Real.sqrt ((volume.restrict (Ioo (0 : ℝ) 1)).real B_set) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hsqB := Real.sq_sqrt hpos.le
        field_simp [hsB, (by positivity : Real.sqrt C_mom + 1 ≠ 0)]
        rw [hsqB]; ring
    rw [integral_const_mul]
    calc C_cs * ∫ α in B_set ∩ Ioo (0 : ℝ) 1, (max 1 (N_big α)) ^ T
        ≤ C_all * (Real.sqrt ((volume.restrict (Ioo (0 : ℝ) 1)).real B_set) * (Real.sqrt C_mom + 1)) :=
          mul_le_mul hC_le hcs_int (setIntegral_nonneg (hm_B.inter measurableSet_Ioo) fun α _ => by positivity) (by linarith)
      _ ≤ (C_all + 1) * ((δ / (128 * (C_all + 1) * (Real.sqrt C_mom + 1))) * (Real.sqrt C_mom + 1)) := by
          have hsr : Real.sqrt ((volume.restrict (Ioo (0 : ℝ) 1)).real B_set) ≤ δ / (128 * (C_all + 1) * (Real.sqrt C_mom + 1)) :=
            (Real.sqrt_le_sqrt hB_lt.le).trans_eq (Real.sqrt_sq (by positivity))
          exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hsr (by positivity)) (by positivity) (by linarith)
      _ = δ / 128 := by field_simp [(by linarith : C_all + 1 ≠ 0), (by positivity : Real.sqrt C_mom + 1 ≠ 0)]
  have hE8 : ‖(∫ α in G_all, F7 α) - M_trunc‖ < δ / 64 + δ / 512 + δ / 128 + δ / 256 + δ / 128 + δ / 128 + δ / 128 + δ / 512 := by
    let isSep : Finset ℕ → Prop := fun S => ∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b
    haveI : DecidablePred isSep := Classical.decPred _
    let P_sep := P_trunc.filter (fun S => 1 ≤ S.card ∧ isSep S)
    let P_nsep := P_trunc.filter (fun S => 1 ≤ S.card ∧ ¬isSep S)
    have hsplit_P : ∀ f : Finset ℕ → ℂ, ∑ S ∈ P_trunc, f S = f ∅ + (∑ S ∈ P_sep, f S) + (∑ S ∈ P_nsep, f S) := fun f => by
      have h1 : P_trunc = insert ∅ (P_sep ∪ P_nsep) := by
        ext S; simp only [P_trunc, P_sep, P_nsep, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hsub, hcard⟩
          by_cases h0 : S = ∅; · exact Or.inl h0
          · have hc1 : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h0))
            by_cases hs : isSep S; · exact Or.inr (Or.inl ⟨⟨hsub, hcard⟩, hc1, hs⟩)
            · exact Or.inr (Or.inr ⟨⟨hsub, hcard⟩, hc1, hs⟩)
        · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩)
          · exact ⟨Finset.empty_subset _, Nat.zero_le _⟩
          · exact h
          · exact h
      have hnm : (∅ : Finset ℕ) ∉ P_sep ∪ P_nsep := by simp [P_sep, P_nsep]
      have hd : Disjoint P_sep P_nsep := Finset.disjoint_left.mpr fun S h1 h2 =>
        (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      rw [h1, Finset.sum_insert hnm, Finset.sum_union hd]; ring
    have hF7_nsep : ∀ α ∈ G_all, ∀ S ∈ P_nsep, (∏ j ∈ S, z2 j α) = 0 := fun α hα S hS => by
      have hns := (Finset.mem_filter.mp hS).2.2
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1
      dsimp [isSep] at hns; push Not at hns; obtain ⟨a, haS, b, hbS, hab, hlt⟩ := hns
      have hna : ¬(ε * x < (cfDigit α a : ℝ) ∧ ε * x < (cfDigit α b : ℝ)) := by
        have h1 := hα.2.2 a (Finset.mem_range.mpr (Finset.mem_Ico.mp (hsub haS)).2) (b - a) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rwa [show a + (b - a) = b by omega] at h1
      by_cases ha' : ε * x < (cfDigit α a : ℝ)
      · exact Finset.prod_eq_zero hbS (Finset.sum_eq_zero fun q _ => by
          rw [if_neg (fun hq => hna ⟨ha', ((hbin_part _).mpr ⟨q, hq⟩).1⟩), zero_mul])
      · exact Finset.prod_eq_zero haS (Finset.sum_eq_zero fun q _ => by
          rw [if_neg (fun hq => ha' ((hbin_part _).mpr ⟨q, hq⟩).1), zero_mul])
    let g_k0 : Finset ℕ → ℝ → ℂ := fun S α =>
      ∏ j ∈ S, ∑ q : Fin J, (if lo_r q.1 < cfDigit α j ∧ cfDigit α j ≤ hi_r q.1 then (1 : ℝ) else 0 : ℂ) * c_fejer q (decide (Odd j)) 0
    let g_knz : Finset ℕ → ℝ → ℂ := fun S α => (∏ j ∈ S, z2 j α) - g_k0 S α
    have hm_gk0 : ∀ S, Measurable (g_k0 S) := fun S => Finset.measurable_prod S fun j _ =>
      Finset.measurable_sum _ fun q _ =>
        (Measurable.ite ((measurableSet_lt measurable_const (measurable_cfDigit j)).inter
          (measurableSet_le (measurable_cfDigit j) measurable_const)) measurable_const measurable_const).mul measurable_const
    have hgk0_bd : ∀ S α, ‖g_k0 S α‖ ≤ (2 : ℝ) ^ S.card * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := fun S α => by
      rw [norm_prod]
      calc _ ≤ ∏ j ∈ S, (2 * (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0)) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => by
            by_cases h : indL j α
            · obtain ⟨q₀, hq₀⟩ := (hbin_part (cfDigit α j)).mp h
              rw [Finset.sum_eq_single q₀ (fun q _ hne => by rw [if_neg (fun hq => hne (hbin_uniq _ q q₀ hq hq₀)), zero_mul])
                (fun hm => absurd (Finset.mem_univ _) hm), if_pos hq₀, Complex.ofReal_one, one_mul, if_pos h.1, mul_one]
              exact hc_bd q₀ (decide (Odd j)) 0 (by simp [S_f])
            · rw [Finset.sum_eq_zero fun q _ => by rw [if_neg (fun hq => h ((hbin_part _).mpr ⟨q, hq⟩)), zero_mul], norm_zero]
              split_ifs <;> norm_num
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hS0 : ‖(∫ _ in G_all, (1 : ℂ)) - 1‖ < δ / 64 := by
      have h1 : (∫ _ in G_all, (1 : ℂ)) - 1 = -(((volume.restrict (Ioo (0 : ℝ) 1)).real G_allᶜ : ℝ) : ℂ) := by
        rw [setIntegral_const]; simp only [Complex.real_smul, mul_one]
        have hsum : (volume.restrict (Ioo (0 : ℝ) 1)).real G_all + (volume.restrict (Ioo (0 : ℝ) 1)).real G_allᶜ = 1 := by
          rw [measureReal_add_measureReal_compl hm_Gall]; simp [Measure.real, Real.volume_Ioo]
        have heq : volume.real G_all = (volume.restrict (Ioo (0 : ℝ) 1)).real G_all := by
          simp [Measure.real, Measure.restrict_apply hm_Gall, Set.inter_eq_left.mpr (fun α (hα : α ∈ G_all) => hα.1.1)]
        change (volume.real G_all : ℂ) - 1 = _
        rw [heq]; push_cast; have : ((volume.restrict (Ioo (0 : ℝ) 1)).real G_all : ℝ) = 1 - (volume.restrict (Ioo (0 : ℝ) 1)).real G_allᶜ := by linarith
        rw [this]; push_cast; ring
      rw [h1, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact hGall_compl.trans_le (min_le_left _ _)
    have hnsep_bd : ‖∑ S ∈ P_nsep, ∏ j ∈ S, a_j j‖ < δ / 512 := by
      calc ‖∑ S ∈ P_nsep, ∏ j ∈ S, a_j j‖
          ≤ ∑ s ∈ Finset.Icc 2 T, ∑ S ∈ P_nsep.filter (fun S => S.card = s), (2 / (Real.log 2 * (ε * x))) ^ s := by
            refine (norm_sum_le _ _).trans ?_
            have hpart : P_nsep = (Finset.Icc 2 T).biUnion (fun s => P_nsep.filter fun S => S.card = s) := by
              ext S; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
              constructor
              · intro hS
                obtain ⟨hSt, _, hns⟩ := Finset.mem_filter.mp hS
                obtain ⟨_, hcard⟩ := Finset.mem_filter.mp hSt
                have hc2 : 2 ≤ S.card := by
                  dsimp [isSep] at hns; push Not at hns; obtain ⟨a, ha, b, hb, hab, _⟩ := hns
                  have := Finset.one_lt_card.mpr ⟨a, ha, b, hb, by omega⟩; omega
                exact ⟨S.card, ⟨hc2, hcard⟩, hS, rfl⟩
              · rintro ⟨_, _, hS, _⟩; exact hS
            conv_lhs => rw [hpart]
            rw [Finset.sum_biUnion (fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr fun S h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
            refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun S hS => ?_
            rw [norm_prod]
            exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ha_j_norm j).trans_eq
              (by rw [Finset.prod_const, (Finset.mem_filter.mp hS).2])
        _ ≤ ∑ s ∈ Finset.Icc 2 T,
              (rLow n : ℝ) * (G_sep : ℝ) * ((rLow n : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ)) *
                (2 / (Real.log 2 * (ε * x))) ^ s := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub_ns : P_nsep.filter (fun S => S.card = s) ⊆
                ((Finset.range (rLow n)).powersetCard s).filter (fun S => ¬∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b) :=
              fun S hS => by
                obtain ⟨hSn, hSc⟩ := Finset.mem_filter.mp hS
                obtain ⟨hSt, _, hns⟩ := Finset.mem_filter.mp hSn
                exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                  ⟨fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hSt).1 hj)).2, hSc⟩, hns⟩
            have hc : (P_nsep.filter fun S => S.card = s).card ≤ rLow n * G_sep * (rLow n).choose (s - 2) := by
              have hc2 := nonsep_card_le (rLow n) G_sep s (Finset.mem_Icc.mp hs).1
              have hcard_le := Finset.card_le_card (s := P_nsep.filter (fun S => S.card = s))
                (t := ((Finset.range (rLow n)).powersetCard s).filter (fun S => ¬∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b))
                fun S hS => by
                  obtain ⟨hSn, hSc⟩ := Finset.mem_filter.mp hS
                  obtain ⟨hSt, _, hns⟩ := Finset.mem_filter.mp hSn
                  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                    ⟨fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hSt).1 hj)).2, hSc⟩, hns⟩
              have heq_card : (((Finset.range (rLow n)).powersetCard s).filter (fun S => ¬∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b)).card =
                  ∑ S ∈ (Finset.range (rLow n)).powersetCard s, if ¬∀ a ∈ S, ∀ b ∈ S, a < b → a + G_sep ≤ b then 1 else 0 := Finset.card_filter _ _
              rw [Finset.card_filter] at hc2
              refine hcard_le.trans ?_
              rw [heq_card]
              exact (Finset.sum_congr rfl fun S _ => by congr 1).le.trans hc2
            calc ((P_nsep.filter fun S => S.card = s).card : ℝ)
                ≤ (rLow n : ℝ) * (G_sep : ℝ) * ((rLow n).choose (s - 2) : ℝ) := by exact_mod_cast hc
              _ ≤ (rLow n : ℝ) * (G_sep : ℝ) * ((rLow n : ℝ) ^ (s - 2) / ((s - 2).factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left (choose_le_pow_div_factorial _ _) (by positivity)
        _ ≤ (c_hi * (G_sep : ℝ) * (2 / (Real.log 2 * ε)) ^ 2 / x) *
              ∑ s ∈ Finset.Icc 2 T, (2 * C_big) ^ (s - 2) / ((s - 2).factorial : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs => ?_
            have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
            have hpow_r : (rLow n : ℝ) ^ (s - 2) ≤ (c_hi * x) ^ (s - 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) hrL_le _
            have hpow2 : (2 / (Real.log 2 * (ε * x))) ^ s = (2 / (Real.log 2 * (ε * x))) ^ 2 * (2 / (Real.log 2 * (ε * x))) ^ (s - 2) := by
              rw [← pow_add, show 2 + (s - 2) = s by omega]
            rw [hpow2]
            calc _ ≤ (c_hi * x) * (G_sep : ℝ) * ((c_hi * x) ^ (s - 2) / ((s - 2).factorial : ℝ)) *
                    ((2 / (Real.log 2 * (ε * x))) ^ 2 * (2 / (Real.log 2 * (ε * x))) ^ (s - 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hrL_le (Nat.cast_nonneg _))
                    (div_le_div_of_nonneg_right hpow_r (by positivity)) (by positivity) (by positivity)) (by positivity)
              _ = (c_hi * (G_sep : ℝ) * (2 / (Real.log 2 * ε)) ^ 2 / x) *
                    ((2 * c_hi / (Real.log 2 * ε)) ^ (s - 2) / ((s - 2).factorial : ℝ)) := by
                  have h1 : (c_hi * x) ^ (s - 2) * (2 / (Real.log 2 * (ε * x))) ^ (s - 2) = (2 * c_hi / (Real.log 2 * ε)) ^ (s - 2) := by
                    rw [← mul_pow]; congr 1; field_simp [hx_pos.ne', hlog2.ne', hε.ne']
                  have h2 : (c_hi * x) * (G_sep : ℝ) * (2 / (Real.log 2 * (ε * x))) ^ 2 = c_hi * (G_sep : ℝ) * (2 / (Real.log 2 * ε)) ^ 2 / x := by
                    field_simp [hx_pos.ne', hlog2.ne', hε.ne']
                  calc _ = ((c_hi * x) * (G_sep : ℝ) * (2 / (Real.log 2 * (ε * x))) ^ 2) *
                        (((c_hi * x) ^ (s - 2) * (2 / (Real.log 2 * (ε * x))) ^ (s - 2)) / ((s - 2).factorial : ℝ)) := by ring
                    _ = _ := by rw [h1, h2]
              _ ≤ (c_hi * (G_sep : ℝ) * (2 / (Real.log 2 * ε)) ^ 2 / x) *
                    ((2 * C_big) ^ (s - 2) / ((s - 2).factorial : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)) (by positivity)
                  dsimp [C_big]; have : (1 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
                  calc 2 * c_hi / (Real.log 2 * ε) = 2 * c_hi * 1 / (Real.log 2 * ε) := by ring
                    _ ≤ 2 * (c_hi * Real.exp 2 / (Real.log 2 * ε)) := by
                        rw [show 2 * (c_hi * Real.exp 2 / (Real.log 2 * ε)) = 2 * c_hi * Real.exp 2 / (Real.log 2 * ε) by ring]
                        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) (by positivity)
        _ ≤ Real.exp (2 * C_big) * c_hi * (G_sep : ℝ) * (2 / (Real.log 2 * ε)) ^ 2 / x := by
            have hsum_e : ∑ s ∈ Finset.Icc 2 T, (2 * C_big) ^ (s - 2) / ((s - 2).factorial : ℝ) ≤ Real.exp (2 * C_big) := by
              have hrew : ∑ s ∈ Finset.Icc 2 T, (2 * C_big) ^ (s - 2) / ((s - 2).factorial : ℝ) =
                  ∑ k ∈ (Finset.Icc 2 T).image (· - 2), (2 * C_big) ^ k / (k.factorial : ℝ) := by
                symm; exact Finset.sum_image fun a ha b hb h => by
                  have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
              rw [hrew]
              have hsub : (Finset.Icc 2 T).image (· - 2) ⊆ Finset.range (T + 1) := fun k hk => by
                obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk; have := Finset.mem_Icc.mp hs; exact Finset.mem_range.mpr (by omega)
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
                (Real.sum_le_exp_of_nonneg (by positivity) (T + 1))
            calc _ ≤ (c_hi * (G_sep : ℝ) * (2 / (Real.log 2 * ε)) ^ 2 / x) * Real.exp (2 * C_big) :=
                  mul_le_mul_of_nonneg_left hsum_e (by positivity)
              _ = _ := by ring
        _ < δ / 512 := hli_n.2.2.1
    have hi_gk0 : ∀ S ∈ P_sep, IntegrableOn (g_k0 S) (Ioo (0 : ℝ) 1) volume := fun S _ =>
      hi_of_norm (hm_gk0 S) fun α => by
        have hp1 : ∏ j ∈ S, (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) ≤ 1 := by
          calc ∏ j ∈ S, (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0)
              ≤ ∏ _j ∈ S, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => by split_ifs <;> norm_num) fun _ _ => by split_ifs <;> norm_num
            _ = 1 := by simp
        exact (hgk0_bd S α).trans (mul_le_of_le_one_right (by positivity) hp1)
    have hk0_swap : ‖(∫ α in G_all, ∑ S ∈ P_sep, g_k0 S α) - (∫ α in Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α)‖ ≤ δ / 128 := by
      have hi_sum := integrable_finsetSum P_sep hi_gk0
      have hsp : ∫ α in Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α =
          (∫ α in G_all, ∑ S ∈ P_sep, g_k0 S α) + (∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α) := by
        have h1 : (Ioo (0 : ℝ) 1 : Set ℝ) = G_all ∪ (G_allᶜ ∩ Ioo (0 : ℝ) 1) := by
          ext α; constructor
          · intro h; by_cases hg : α ∈ G_all; exact Or.inl hg; exact Or.inr ⟨hg, h⟩
          · rintro (hg | ⟨_, h⟩); exact hg.1.1; exact h
        conv_lhs => rw [h1]
        exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1) (hm_Gall.compl.inter measurableSet_Ioo)
          (IntegrableOn.mono_set hi_sum (fun _ h => h.1.1)) (IntegrableOn.mono_set hi_sum Set.inter_subset_right)
      rw [hsp, show (∫ α in G_all, ∑ S ∈ P_sep, g_k0 S α) -
          ((∫ α in G_all, ∑ S ∈ P_sep, g_k0 S α) + ∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α) =
          -(∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α) by ring, norm_neg]
      have hpt : ∀ α, ‖∑ S ∈ P_sep, g_k0 S α‖ ≤ Real.exp 2 * (max 1 (N_big α)) ^ T := fun α => by
        calc ‖∑ S ∈ P_sep, g_k0 S α‖
            ≤ ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Finset.range (rLow n)).powersetCard s,
                (2 : ℝ) ^ s * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := by
              refine (norm_sum_le _ _).trans ?_
              have hsub : P_sep ⊆ (Finset.Icc 1 T).biUnion fun s => (Finset.range (rLow n)).powersetCard s := fun S hS => by
                obtain ⟨hSt, hc1, _⟩ := Finset.mem_filter.mp hS
                obtain ⟨hSsub, hcT⟩ := Finset.mem_filter.mp hSt
                exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hc1, hcT⟩,
                  Finset.mem_powersetCard.mpr ⟨fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_powerset.mp hSsub hj)).2, rfl⟩⟩
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans ?_
              rw [Finset.sum_biUnion (fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr fun S h1 h2 =>
                hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
              exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun S hS => by
                rw [← (Finset.mem_powersetCard.mp hS).2]; exact hgk0_bd S α
          _ ≤ ∑ s ∈ Finset.Icc 1 T, ((2 : ℝ) ^ s / (s.factorial : ℝ)) * (N_big α) ^ s := by
              refine Finset.sum_le_sum fun s _ => ?_
              have hpow : (s.factorial : ℝ) * ∑ S ∈ (Finset.range (rLow n)).powersetCard s,
                  ∏ j ∈ S, (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) ≤ (N_big α) ^ s :=
                factorial_mul_elem_sym_le_pow (fun j => if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0)
                  (fun _ => by split_ifs <;> norm_num) (rLow n) s
              rw [← Finset.mul_sum, show (2 : ℝ) ^ s / (s.factorial : ℝ) * (N_big α) ^ s =
                (2 : ℝ) ^ s * ((N_big α) ^ s / (s.factorial : ℝ)) by ring]
              refine mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr ?_) (by positivity)
              linarith only [hpow]
          _ ≤ (∑ s ∈ Finset.Icc 1 T, (2 : ℝ) ^ s / (s.factorial : ℝ)) * (max 1 (N_big α)) ^ T := by
              rw [Finset.sum_mul]; refine Finset.sum_le_sum fun s hs =>
                mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (le_max_right 1 _) s).trans
                  (pow_le_pow_right₀ (le_max_left 1 _) (Finset.mem_Icc.mp hs).2)) (by positivity)
          _ ≤ Real.exp 2 * (max 1 (N_big α)) ^ T := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hsub : Finset.Icc 1 T ⊆ Finset.range (T + 1) := fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega)
              exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
                (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) (T + 1))
      have he2_le : Real.exp 2 ≤ C_all := by
        have h1 : Real.exp 2 ≤ Real.exp (2 * C_big) + ((T : ℝ) ^ 2 + 1) * (4 * (J : ℝ) * (K_f : ℝ) * (C_big + 1) + 1) ^ T := by
          have he2 : Real.exp 2 ≤ 8 := by
            have he1 : Real.exp 1 < 2.8 := Real.exp_one_lt_d9.trans (by norm_num)
            have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
            have h2eq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            rw [h2eq]; exact (mul_le_mul he1.le he1.le he_pos.le (by norm_num)).trans (by norm_num)
          have hKf32 : 32 ≤ K_f := by
            have hηu1 : η_u ≤ 1 / 4 := min_le_left _ _
            have hηf1 : η_f ≤ 1 := min_le_left _ _
            have hprod : η_f * η_u ^ 2 ≤ 1 / 16 :=
              (mul_le_mul hηf1 (pow_le_pow_left₀ hηu_pos.le hηu1 2) (sq_nonneg _) zero_le_one).trans_eq (by norm_num)
            have h32 : (32 : ℝ) ≤ 2 / (η_f * η_u ^ 2) := by
              rw [le_div_iff₀ (mul_pos hηf_pos (sq_pos_of_pos hηu_pos))]
              linarith only [hprod]
            have hceil : (32 : ℝ) ≤ (⌈2 / (η_f * η_u ^ 2)⌉₊ : ℝ) := h32.trans (Nat.le_ceil _)
            have hceil_nat : 32 ≤ ⌈2 / (η_f * η_u ^ 2)⌉₊ := by exact_mod_cast hceil
            exact hceil_nat.trans (Nat.le_succ _)
          have hT1r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
          have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
          have hKf32r : (32 : ℝ) ≤ (K_f : ℝ) := by exact_mod_cast hKf32
          have hbase : (129 : ℝ) ≤ 4 * (J : ℝ) * (K_f : ℝ) * (C_big + 1) + 1 := by
            have h1 : (32 : ℝ) ≤ (J : ℝ) * (K_f : ℝ) := by nlinarith only [hJ1r, hKf32r]
            have h2 : (1 : ℝ) ≤ C_big + 1 := by linarith only [hCbig]
            have h3 : (32 : ℝ) ≤ (J : ℝ) * (K_f : ℝ) * (C_big + 1) := by nlinarith only [h1, h2]
            linarith only [h3]
          have hpow : (129 : ℝ) ≤ (4 * (J : ℝ) * (K_f : ℝ) * (C_big + 1) + 1) ^ T :=
            hbase.trans (le_self_pow₀ (by linarith only [hbase]) (by omega))
          have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 + 1 := by linarith only [sq_nonneg (T : ℝ)]
          have hexp_nn : 0 ≤ Real.exp (2 * C_big) := (Real.exp_pos _).le
          have hprod_ge : (129 : ℝ) ≤ ((T : ℝ) ^ 2 + 1) * (4 * (J : ℝ) * (K_f : ℝ) * (C_big + 1) + 1) ^ T := by
            nlinarith only [hT2, hpow]
          linarith only [he2, hexp_nn, hprod_ge]
        exact h1
      have hi_rhs_cs : IntegrableOn (fun α : ℝ => Real.exp 2 * (max 1 (N_big α)) ^ T) (G_allᶜ ∩ Ioo (0 : ℝ) 1) volume := by
        have hi_on : IntegrableOn (fun α : ℝ => Real.exp 2 * (max 1 (N_big α)) ^ T) (Ioo (0 : ℝ) 1) volume :=
          Integrable.of_bound
            (((measurable_const.max (Finset.measurable_sum _ fun j _ =>
              Measurable.ite (measurableSet_lt measurable_const (hm_d j)) measurable_const measurable_const)).pow_const T).const_mul _).aestronglyMeasurable
            (Real.exp 2 * (max 1 (rLow n : ℝ)) ^ T) (Eventually.of_forall fun α => by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have hsum_le : N_big α ≤ (rLow n : ℝ) := by
                calc N_big α ≤ ∑ _j ∈ Finset.range (rLow n), (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
                  _ = (rLow n : ℝ) := by simp
              have hpow_le : (max 1 (N_big α)) ^ T ≤ (max 1 (rLow n : ℝ)) ^ T :=
                pow_le_pow_left₀ (by linarith only [le_max_left 1 (N_big α)]) (max_le_max_left 1 hsum_le) T
              exact mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos 2).le)
        exact hi_on.mono_set Set.inter_subset_right
      calc ‖∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α‖
          ≤ ∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, Real.exp 2 * (max 1 (N_big α)) ^ T :=
            (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (IntegrableOn.mono_set hi_sum Set.inter_subset_right).norm
              hi_rhs_cs (hm_Gall.compl.inter measurableSet_Ioo) fun α _ => hpt α)
        _ ≤ δ / 128 := hCS_swap hm_Gall.compl (Real.exp_pos 2).le (hGall_compl.trans_le (min_le_right _ _)) he2_le
    have hk0_mix : ‖(∫ α in Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α) - ∑ S ∈ P_sep, ∏ j ∈ S, a_j j‖ < δ / 256 := by
      rw [integral_finsetSum P_sep hi_gk0, ← Finset.sum_sub_distrib]
      have hper_S : ∀ S ∈ P_sep,
          ‖(∫ α in Ioo (0 : ℝ) 1, g_k0 S α) - ∏ j ∈ S, a_j j‖ ≤
            ((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) * (2 / (Real.log 2 * (ε * x))) ^ S.card := fun S hS => by
        obtain ⟨hSt, hc1, hSsep⟩ := Finset.mem_filter.mp hS
        obtain ⟨hSsub, hcT⟩ := Finset.mem_filter.mp hSt
        set s := S.card
        set j := fun i : Fin s => (S.orderEmbOfFin rfl) i
        have hrew_g : ∀ α, g_k0 S α = ∑ q : Fin s → Fin J,
            (∏ i : Fin s, c_fejer (q i) (decide (Odd (j i))) 0) *
            (∏ i : Fin s, ((if lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 : ℝ) : ℂ)) := fun α => by
          have hp_eq : g_k0 S α =
              ∏ i : Fin s, ∑ q : Fin J, ((if lo_r q.1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r q.1 then (1 : ℝ) else 0 : ℝ) : ℂ) * c_fejer q (decide (Odd (j i))) 0 := by
            dsimp only [g_k0]; rw [← Finset.prod_coe_sort S]
            symm
            refine Finset.prod_bij (fun (i : Fin s) _ => (⟨j i, Finset.orderEmbOfFin_mem S rfl i⟩ : {m // m ∈ S}))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => (S.orderEmbOfFin rfl).injective (congrArg Subtype.val h))
              (fun ⟨m, hm⟩ _ => by
                obtain ⟨i, hi⟩ : m ∈ Set.range (S.orderEmbOfFin rfl) := by simpa [Finset.range_orderEmbOfFin] using hm
                exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩)
              (fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp)
          rw [hp_eq, Fintype.prod_sum]
          exact Finset.sum_congr rfl fun q _ => by rw [Finset.prod_mul_distrib, mul_comm]
        have hrew_a : ∏ m ∈ S, a_j m = ∑ q : Fin s → Fin J,
            (∏ i : Fin s, c_fejer (q i) (decide (Odd (j i))) 0) * (∏ i : Fin s, (μ_r (q i) : ℂ)) := by
          have ha_eq : ∀ m, a_j m = ∑ q : Fin J, (μ_r q : ℂ) * c_fejer q (decide (Odd m)) 0 := fun m => by
            dsimp [a_j, a_e, a_o]; by_cases ho : Odd m <;> simp [ho]
          simp_rw [ha_eq]
          have hp_eq : (∏ m ∈ S, ∑ q : Fin J, (μ_r q : ℂ) * c_fejer q (decide (Odd m)) 0) =
              ∏ i : Fin s, ∑ q : Fin J, (μ_r q : ℂ) * c_fejer q (decide (Odd (j i))) 0 := by
            rw [← Finset.prod_coe_sort S]
            symm
            refine Finset.prod_bij (fun (i : Fin s) _ => (⟨j i, Finset.orderEmbOfFin_mem S rfl i⟩ : {m // m ∈ S}))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => (S.orderEmbOfFin rfl).injective (congrArg Subtype.val h))
              (fun ⟨m, hm⟩ _ => by
                obtain ⟨i, hi⟩ : m ∈ Set.range (S.orderEmbOfFin rfl) := by simpa [Finset.range_orderEmbOfFin] using hm
                exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩)
              (fun _ _ => rfl)
          rw [hp_eq, Fintype.prod_sum]
          exact Finset.sum_congr rfl fun q _ => by rw [Finset.prod_mul_distrib, mul_comm]
        have hi_q : ∀ q : Fin s → Fin J, IntegrableOn (fun α : ℝ =>
            (∏ i : Fin s, c_fejer (q i) (decide (Odd (j i))) 0) *
            (∏ i : Fin s, ((if lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 : ℝ) : ℂ)))
            (Ioo (0 : ℝ) 1) volume := fun q =>
          Integrable.of_bound ((Finset.measurable_prod _ fun i _ => Complex.measurable_ofReal.comp (Measurable.ite
            ((measurableSet_lt measurable_const (measurable_cfDigit (j i))).inter (measurableSet_le (measurable_cfDigit (j i)) measurable_const))
            measurable_const measurable_const)).const_mul _).aestronglyMeasurable ((2 : ℝ) ^ s) (Eventually.of_forall fun α => by
              rw [norm_mul, norm_prod, norm_prod]
              have h1 : ∏ i : Fin s, ‖c_fejer (q i) (decide (Odd (j i))) 0‖ ≤ (2 : ℝ) ^ s := by
                calc ∏ i : Fin s, ‖c_fejer (q i) (decide (Odd (j i))) 0‖
                    ≤ ∏ _i : Fin s, (2 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hc_bd (q i) _ 0 (by simp [S_f])
                  _ = (2 : ℝ) ^ s := by simp
              have h2 : ∏ i : Fin s, ‖((if lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 : ℝ) : ℂ)‖ ≤ 1 := by
                calc ∏ i : Fin s, ‖((if lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 : ℝ) : ℂ)‖
                    ≤ ∏ _i : Fin s, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => by split_ifs <;> norm_num
                  _ = 1 := by simp
              exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (mul_one _))
        have hrew_int : ∫ α in Ioo (0 : ℝ) 1, g_k0 S α = ∑ q : Fin s → Fin J, ∫ α in Ioo (0 : ℝ) 1,
            (∏ i : Fin s, c_fejer (q i) (decide (Odd (j i))) 0) *
            (∏ i : Fin s, ((if lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
          rw [integral_congr_ae (Eventually.of_forall hrew_g), integral_finsetSum Finset.univ fun q _ => hi_q q]
        rw [hrew_int, hrew_a, ← Finset.sum_sub_distrib]
        calc _ ≤ ∑ q : Fin s → Fin J, ‖(∏ i : Fin s, c_fejer (q i) (decide (Odd (j i))) 0)‖ *
                |(volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin s, lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1} -
                  ∏ i : Fin s, μ_r (q i)| :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => by
                rw [integral_const_mul, ← mul_sub, norm_mul]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                have heq_i : ∫ α in Ioo (0 : ℝ) 1, (∏ i : Fin s, ((if lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 : ℝ) : ℂ)) =
                    (((volume.restrict (Ioo (0 : ℝ) 1)).real {α | ∀ i : Fin s, lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1} : ℝ) : ℂ) := by
                  have hset : (fun α : ℝ => ∏ i : Fin s, ((if lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 : ℝ) : ℂ)) =
                      {α : ℝ | ∀ i : Fin s, lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1}.indicator (fun _ => (1 : ℂ)) := by
                    funext α; by_cases h : ∀ i : Fin s, lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1
                    · rw [Set.indicator_of_mem (s := {α : ℝ | ∀ i : Fin s, lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1}) h]
                      exact Finset.prod_eq_one fun i _ => by rw [if_pos (h i), Complex.ofReal_one]
                    · rw [Set.indicator_of_notMem (s := {α : ℝ | ∀ i : Fin s, lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1}) h]
                      push Not at h; obtain ⟨i, hi⟩ := h
                      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg (fun h' => not_le_of_gt (hi h'.1) h'.2), Complex.ofReal_zero])
                  have hm_s : MeasurableSet {α : ℝ | ∀ i : Fin s, lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1} := by
                    have : {α : ℝ | ∀ i : Fin s, lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1} =
                        ⋂ i : Fin s, {α : ℝ | lo_r (q i).1 < cfDigit α (j i) ∧ cfDigit α (j i) ≤ hi_r (q i).1} := by ext; simp
                    rw [this]; exact MeasurableSet.iInter fun i =>
                      (measurableSet_lt measurable_const (measurable_cfDigit (j i))).inter (measurableSet_le (measurable_cfDigit (j i)) measurable_const)
                  rw [hset, integral_indicator hm_s, setIntegral_const, Complex.real_smul, mul_one]
                rw [heq_i, show (∏ i : Fin s, (μ_r (q i) : ℂ)) = ((∏ i : Fin s, μ_r (q i) : ℝ) : ℂ) by push_cast; rfl,
                  ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])
          _ ≤ ∑ q : Fin s → Fin J, (2 : ℝ) ^ s * (((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) * ∏ i : Fin s, μ_r (q i)) := by
              refine Finset.sum_le_sum fun q _ => mul_le_mul (by
                rw [norm_prod]
                calc ∏ i : Fin s, ‖c_fejer (q i) (decide (Odd (j i))) 0‖
                    ≤ ∏ _i : Fin s, (2 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hc_bd (q i) _ 0 (by simp [S_f])
                  _ = (2 : ℝ) ^ s := by simp) ?_
                (abs_nonneg _) (by positivity)
              have hρ_nn : 0 ≤ gaussMixC * gaussMixRho ^ G₁ := mul_nonneg gaussMixC_pos.le (pow_nonneg gaussMixRho_pos.le G₁)
              have hv := vol_prod_ind_digit_Ioc_approx hG₁_lt1 s j (fun i => lo_r (q i).1) (fun i => hi_r (q i).1)
                (fun h0 => (by omega : G₁ ≤ G_sep).trans (Finset.mem_Ico.mp (Finset.mem_powerset.mp hSsub (Finset.orderEmbOfFin_mem S rfl ⟨0, h0⟩))).1)
                (fun i => hlo_le_hi (q i))
                (fun i hi' => by
                  have hlt_i : i < S.card := Nat.lt_of_succ_lt hi'
                  have hgap := hSsep _ (Finset.orderEmbOfFin_mem S rfl ⟨i, hlt_i⟩) _ (Finset.orderEmbOfFin_mem S rfl ⟨i + 1, hi'⟩)
                    ((S.orderEmbOfFin rfl).strictMono (by show i < i + 1; omega))
                  dsimp only [j] at hgap ⊢; omega)
              have hber : 1 - ((1 + gaussMixC * gaussMixRho ^ G₁) ^ s - 1) ≤ (1 - gaussMixC * gaussMixRho ^ G₁) ^ s := by
                have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(gaussMixC * gaussMixRho ^ G₁) by linarith only [hG₁_lt1]) s
                have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ gaussMixC * gaussMixRho ^ G₁ by linarith only [hρ_nn]) s
                rw [show 1 + (s : ℝ) * -(gaussMixC * gaussMixRho ^ G₁) = 1 - (s : ℝ) * (gaussMixC * gaussMixRho ^ G₁) by ring,
                  show 1 + -(gaussMixC * gaussMixRho ^ G₁) = 1 - gaussMixC * gaussMixRho ^ G₁ by ring] at h1
                linarith only [h1, h2]
              have hpm := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) => hμ_nn (q i)
              have hpow_m : (1 + gaussMixC * gaussMixRho ^ G₁) ^ s ≤ (1 + gaussMixC * gaussMixRho ^ G₁) ^ T :=
                pow_le_pow_right₀ (by linarith only [hρ_nn]) hcT
              rw [abs_le]; constructor <;> nlinarith only [hv.1, hv.2, hber, hpm, hpow_m]
          _ = ((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) * (2 * ∑ q : Fin J, μ_r q) ^ s := by
              rw [show ∑ q : Fin s → Fin J, (2 : ℝ) ^ s * (((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) * ∏ i : Fin s, μ_r (q i)) =
                ((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) * (2 : ℝ) ^ s * ∑ q : Fin s → Fin J, ∏ i : Fin s, μ_r (q i) by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
                ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc, ← mul_pow]
          _ ≤ ((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) * (2 / (Real.log 2 * (ε * x))) ^ s :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ => hμ_nn q))
                ((mul_le_mul_of_nonneg_left hμ_sum (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)) s)
                (sub_nonneg.mpr (one_le_pow₀ (by linarith only [mul_pos gaussMixC_pos (pow_pos gaussMixRho_pos G₁)])))
      calc _ ≤ ∑ S ∈ P_sep, ‖(∫ α in Ioo (0 : ℝ) 1, g_k0 S α) - ∏ j ∈ S, a_j j‖ := norm_sum_le _ _
        _ ≤ ∑ S ∈ P_sep, ((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) * (2 / (Real.log 2 * (ε * x))) ^ S.card :=
            Finset.sum_le_sum hper_S
        _ = ((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) * ∑ S ∈ P_sep, (2 / (Real.log 2 * (ε * x))) ^ S.card :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) * Real.exp (2 * C_big) := by
            refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (one_le_pow₀ (by linarith only [mul_pos gaussMixC_pos (pow_pos gaussMixRho_pos G₁)])))
            have hsub : P_sep ⊆ (Finset.Icc 1 T).biUnion fun s => (Finset.range (rLow n)).powersetCard s := fun S hS => by
              obtain ⟨hSt, hc1, _⟩ := Finset.mem_filter.mp hS
              obtain ⟨hSsub, hcT⟩ := Finset.mem_filter.mp hSt
              exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hc1, hcT⟩,
                Finset.mem_powersetCard.mpr ⟨fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_powerset.mp hSsub hj)).2, rfl⟩⟩
            calc ∑ S ∈ P_sep, (2 / (Real.log 2 * (ε * x))) ^ S.card
                ≤ ∑ s ∈ Finset.Icc 1 T, ∑ _ ∈ (Finset.range (rLow n)).powersetCard s, (2 / (Real.log 2 * (ε * x))) ^ s := by
                  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
                  rw [Finset.sum_biUnion (fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr fun S h1 h2 =>
                    hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
                  exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
              _ = ∑ s ∈ Finset.Icc 1 T, ((rLow n).choose s : ℝ) * (2 / (Real.log 2 * (ε * x))) ^ s := by
                  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
              _ ≤ ∑ s ∈ Finset.Icc 1 T, (2 * C_big) ^ s / (s.factorial : ℝ) := Finset.sum_le_sum fun s _ => by
                  calc _ ≤ ((c_hi * x) ^ s / (s.factorial : ℝ)) * (2 / (Real.log 2 * (ε * x))) ^ s :=
                        mul_le_mul_of_nonneg_right ((choose_le_pow_div_factorial _ _).trans
                          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hrL_le _) (by positivity))) (by positivity)
                    _ ≤ (2 * C_big) ^ s / (s.factorial : ℝ) := by
                        rw [div_mul_eq_mul_div, ← mul_pow]; refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
                        dsimp [C_big]; have h1 : 1 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
                        calc c_hi * x * (2 / (Real.log 2 * (ε * x))) = 2 * c_hi * 1 / (Real.log 2 * ε) := by field_simp [hx_pos.ne', hlog2.ne', hε.ne']
                          _ ≤ 2 * (c_hi * Real.exp 2 / (Real.log 2 * ε)) := by
                              rw [show 2 * (c_hi * Real.exp 2 / (Real.log 2 * ε)) = 2 * c_hi * Real.exp 2 / (Real.log 2 * ε) by ring]
                              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
              _ ≤ Real.exp (2 * C_big) := (Finset.sum_le_sum_of_subset_of_nonneg
                  (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega)) fun _ _ _ => by positivity).trans
                  (Real.sum_le_exp_of_nonneg (by positivity) (T + 1))
        _ ≤ C_all * ((1 + gaussMixC * gaussMixRho ^ G₁) ^ T - 1) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by dsimp [C_all]; linarith [show 0 ≤ ((T : ℝ) ^ 2 + 1) * (4 * (J : ℝ) * (K_f : ℝ) * (C_big + 1) + 1) ^ T by positivity])
              (sub_nonneg.mpr (one_le_pow₀ (by linarith only [mul_pos gaussMixC_pos (pow_pos gaussMixRho_pos G₁)])))
        _ < δ / 256 := hCall_ρ
    have hknz_bd : ‖∫ α in G_all, ∑ S ∈ P_sep, g_knz S α‖ ≤ δ / 128 + δ / 128 + δ / 128 + δ / 512 := by
      let jOf_s : (s : ℕ) → (S : Finset ℕ) → S.card = s → Fin s → ℕ := fun _ S hS i => (S.orderEmbOfFin hS) i
      let iLast_s : (s : ℕ) → (k : Fin s → ℤ) → (∃ i : Fin s, k i ≠ 0) → Fin s := fun s k hk =>
        (Finset.univ.filter fun i : Fin s => k i ≠ 0).max' (by
          obtain ⟨i, hi⟩ := hk; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      let term_knz : (s : ℕ) → (S : Finset ℕ) → (hS : S.card = s) → (q : Fin s → Fin J) → (k : Fin s → ℤ) → ℝ → ℂ :=
        fun s S hS q k α => ∏ i : Fin s, c_fejer (q i) (decide (Odd (jOf_s s S hS i))) (k i) *
          (if lo_r (q i).1 < cfDigit α (jOf_s s S hS i) ∧ cfDigit α (jOf_s s S hS i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 : ℂ) *
          eChar (k i) ((n : ℝ) * convTheta α (jOf_s s S hS i))
      have hknz_exp : ∀ (s : ℕ) (S : Finset ℕ) (hS : S.card = s) (α : ℝ),
          g_knz S α = ∑ q : Fin s → Fin J,
            ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
              term_knz s S hS q k.1 α := fun s S hS α => by
        let K_all := Fintype.piFinset fun _ : Fin s => S_f
        let K_nz := K_all.filter fun k => ∃ i : Fin s, k i ≠ 0
        have h1 : ∏ m ∈ S, z2 m α = ∑ q : Fin s → Fin J, ∑ k ∈ K_all, term_knz s S hS q k α := by
          have hp_eq : ∏ m ∈ S, z2 m α =
              ∏ i : Fin s, ∑ q : Fin J, ∑ k ∈ S_f, c_fejer q (decide (Odd (jOf_s s S hS i))) k *
                (if lo_r q.1 < cfDigit α (jOf_s s S hS i) ∧ cfDigit α (jOf_s s S hS i) ≤ hi_r q.1 then (1 : ℝ) else 0 : ℂ) *
                eChar k ((n : ℝ) * convTheta α (jOf_s s S hS i)) := by
            rw [← Finset.prod_coe_sort S]
            symm
            refine Finset.prod_bij (fun (i : Fin s) _ => (⟨jOf_s s S hS i, Finset.orderEmbOfFin_mem S hS i⟩ : {m // m ∈ S}))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => (S.orderEmbOfFin hS).injective (congrArg Subtype.val h))
              (fun ⟨m, hm⟩ _ => by
                obtain ⟨i, hi⟩ : m ∈ Set.range (S.orderEmbOfFin hS) := by simpa [Finset.range_orderEmbOfFin] using hm
                exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩)
              (fun i _ => by
                dsimp only [z2]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring)
          rw [hp_eq, Fintype.prod_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hps : ∀ (g : Fin s → ℤ → ℂ),
              (∏ i : Fin s, ∑ k ∈ S_f, g i k) = ∑ k ∈ K_all, ∏ i : Fin s, g i (k i) := fun g => by
            have h1 := Fintype.prod_sum (fun (i : Fin s) (k : {x // x ∈ S_f}) => g i k.1)
            calc ∏ i : Fin s, ∑ k ∈ S_f, g i k
                = ∏ i : Fin s, ∑ k : {x // x ∈ S_f}, g i k.1 :=
                  Finset.prod_congr rfl fun i _ => (Finset.sum_coe_sort S_f (g i)).symm
              _ = ∑ k : Fin s → {x // x ∈ S_f}, ∏ i : Fin s, g i (k i).1 := h1
              _ = ∑ k ∈ K_all, ∏ i : Fin s, g i (k i) :=
                  Finset.sum_bij (fun k _ i => (k i).1)
                    (fun k _ => Fintype.mem_piFinset.mpr fun i => (k i).2)
                    (fun k₁ _ k₂ _ heq => funext fun i => Subtype.ext (congrFun heq i))
                    (fun k hk => ⟨fun i => ⟨k i, Fintype.mem_piFinset.mp hk i⟩, Finset.mem_univ _, rfl⟩)
                    (fun _ _ => rfl)
          exact hps _
        have h2 : g_k0 S α = ∑ q : Fin s → Fin J, term_knz s S hS q (fun _ => 0) α := by
          have hp_eq : g_k0 S α =
              ∏ i : Fin s, ∑ q : Fin J, c_fejer q (decide (Odd (jOf_s s S hS i))) 0 *
                (if lo_r q.1 < cfDigit α (jOf_s s S hS i) ∧ cfDigit α (jOf_s s S hS i) ≤ hi_r q.1 then (1 : ℝ) else 0 : ℂ) *
                eChar 0 ((n : ℝ) * convTheta α (jOf_s s S hS i)) := by
            dsimp only [g_k0]; rw [← Finset.prod_coe_sort S]
            symm
            refine Finset.prod_bij (fun (i : Fin s) _ => (⟨jOf_s s S hS i, Finset.orderEmbOfFin_mem S hS i⟩ : {m // m ∈ S}))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => (S.orderEmbOfFin hS).injective (congrArg Subtype.val h))
              (fun ⟨m, hm⟩ _ => by
                obtain ⟨i, hi⟩ : m ∈ Set.range (S.orderEmbOfFin hS) := by simpa [Finset.range_orderEmbOfFin] using hm
                exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩)
              (fun i _ => Finset.sum_congr rfl fun q _ => by simp [eChar])
          rw [hp_eq, Fintype.prod_sum]
        dsimp [g_knz]; rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        have h0_mem : (fun _ : Fin s => (0 : ℤ)) ∈ K_all := Fintype.mem_piFinset.mpr fun _ => by simp [S_f]
        rw [← Finset.sum_erase_add _ _ h0_mem, add_sub_cancel_right]
        have heq_f : K_all.erase (fun _ => 0) = K_nz := by
          ext k; simp only [Finset.mem_erase, K_nz, Finset.mem_filter]
          exact ⟨fun ⟨hne, hk⟩ => ⟨hk, by by_contra h; push Not at h; exact hne (funext h)⟩,
            fun ⟨hk, i, hi⟩ => ⟨fun h => hi (congrFun h i), hk⟩⟩
        rw [heq_f, ← Finset.sum_attach K_nz]
      have hterm_bd : ∀ (s : ℕ) (S : Finset ℕ) (hS : S.card = s) (α : ℝ),
          ∑ q : Fin s → Fin J, ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
            ‖term_knz s S hS q k.1 α‖ ≤ (4 * (K_f : ℝ)) ^ s * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := fun s S hS α => by
        calc _ ≤ ∑ q : Fin s → Fin J, ∑ _ ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                (2 : ℝ) ^ s * ∏ i : Fin s, if lo_r (q i).1 < cfDigit α (jOf_s s S hS i) ∧ cfDigit α (jOf_s s S hS i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun k _ => by
                dsimp [term_knz]; rw [norm_prod]
                calc _ ≤ ∏ i : Fin s, (2 * if lo_r (q i).1 < cfDigit α (jOf_s s S hS i) ∧ cfDigit α (jOf_s s S hS i) ≤ hi_r (q i).1 then (1 : ℝ) else 0) :=
                      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
                        rw [norm_mul, norm_mul, eChar_norm, mul_one]
                        exact mul_le_mul (hc_bd (q i) _ _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp k.2).1 i))
                          (by split_ifs <;> norm_num) (norm_nonneg _) (by norm_num)
                  _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ (2 * (K_f : ℝ)) ^ s * (2 : ℝ) ^ s * ∑ q : Fin s → Fin J,
                ∏ i : Fin s, if lo_r (q i).1 < cfDigit α (jOf_s s S hS i) ∧ cfDigit α (jOf_s s S hS i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 := by
              have heq_s : (∑ q : Fin s → Fin J, ∑ _ ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                  (2 : ℝ) ^ s * ∏ i : Fin s, if lo_r (q i).1 < cfDigit α (jOf_s s S hS i) ∧ cfDigit α (jOf_s s S hS i) ≤ hi_r (q i).1 then (1 : ℝ) else 0) =
                  (((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).card : ℝ) * (2 : ℝ) ^ s *
                    ∑ q : Fin s → Fin J, ∏ i : Fin s, if lo_r (q i).1 < cfDigit α (jOf_s s S hS i) ∧ cfDigit α (jOf_s s S hS i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 := by
                simp_rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, ← Finset.mul_sum]; ring
              rw [heq_s]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
                (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num)
              exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
                (by simp [Fintype.card_piFinset]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSf_card) s)
          _ ≤ (4 * (K_f : ℝ)) ^ s * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0 := by
              rw [← mul_pow, show 2 * (K_f : ℝ) * 2 = 4 * (K_f : ℝ) by ring]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← Fintype.prod_sum (fun (i : Fin s) (q : Fin J) => if lo_r q.1 < cfDigit α (jOf_s s S hS i) ∧ cfDigit α (jOf_s s S hS i) ≤ hi_r q.1 then (1 : ℝ) else 0),
                show (∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) =
                  ∏ i : Fin s, if ε * x < (cfDigit α (jOf_s s S hS i) : ℝ) then (1 : ℝ) else 0 by
                rw [← Finset.prod_coe_sort S]
                symm
                refine Finset.prod_bij (fun (i : Fin s) _ => (⟨jOf_s s S hS i, Finset.orderEmbOfFin_mem S hS i⟩ : {m // m ∈ S}))
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => (S.orderEmbOfFin hS).injective (congrArg Subtype.val h))
                  (fun ⟨m, hm⟩ _ => by
                    obtain ⟨i, hi⟩ : m ∈ Set.range (S.orderEmbOfFin hS) := by simpa [Finset.range_orderEmbOfFin] using hm
                    exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩)
                  (fun _ _ => rfl)]
              refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) fun i _ => ?_
              by_cases h : indL (jOf_s s S hS i) α
              · obtain ⟨q₀, hq₀⟩ := (hbin_part _).mp h
                rw [Finset.sum_eq_single q₀ (fun q _ hne => if_neg (fun hq => hne (hbin_uniq _ q q₀ hq hq₀))) (fun hm => absurd (Finset.mem_univ _) hm), if_pos hq₀, if_pos h.1]
              · rw [Finset.sum_eq_zero fun q _ => if_neg (fun hq => h ((hbin_part _).mpr ⟨q, hq⟩))]; split_ifs <;> norm_num
      let Sep_of : ℕ → Finset (Finset ℕ) := fun s => (I_r.powersetCard s).filter isSep
      have hPsep_part : P_sep = (Finset.Icc 1 T).biUnion Sep_of := by
        ext S; simp only [P_sep, P_trunc, Sep_of, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.mem_powerset]
        exact ⟨fun ⟨⟨hsub, hT⟩, h1, hsep⟩ => ⟨S.card, ⟨h1, hT⟩, ⟨hsub, rfl⟩, hsep⟩,
          fun ⟨s, ⟨h1, hT⟩, ⟨hsub, hSc⟩, hsep⟩ => ⟨⟨hsub, hSc ▸ hT⟩, hSc ▸ h1, hsep⟩⟩
      let modInt : ℝ := ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
        ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
          ‖∫ α in Ioo (0 : ℝ) 1,
            (if (convQ α (jOf_s s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
                (iLast_s s k.1 (Finset.mem_filter.mp k.2).2)) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
            term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖
      have hswap_knz : ‖∫ α in G_all, ∑ S ∈ P_sep, g_knz S α‖ ≤ (δ / 128) + modInt := by
        have hbi : ∀ α, ∑ S ∈ P_sep, g_knz S α = ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ Sep_of s, g_knz S α := fun α => by
          rw [hPsep_part]
          exact Finset.sum_biUnion fun s₁ _ s₂ _ hne => Finset.disjoint_left.mpr fun S h1 h2 =>
            hne ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2.symm.trans (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2)
        simp_rw [hbi]
        have hi_t : ∀ (s : ℕ) (S : Finset ℕ) (hS : S.card = s) (q : Fin s → Fin J) (k : Fin s → ℤ),
            IntegrableOn (term_knz s S hS q k) (Ioo (0 : ℝ) 1) volume := fun s S hS q k =>
          hi_of_norm (C := ∏ i : Fin s, ‖c_fejer (q i) (decide (Odd (jOf_s s S hS i))) (k i)‖)
            (Finset.measurable_prod _ fun i _ =>
              (Measurable.ite ((measurableSet_lt measurable_const (measurable_cfDigit _)).inter (measurableSet_le (measurable_cfDigit _) measurable_const))
                measurable_const measurable_const |>.const_mul _).mul ((eChar_continuous _).measurable.comp ((measurable_convTheta _).const_mul _)))
            fun α => by
              rw [norm_prod]; refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
              rw [norm_mul, norm_mul, eChar_norm, mul_one]
              exact (mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (norm_nonneg _)).trans_eq (mul_one _)
        have hrew_G : ∫ α in G_all, ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ Sep_of s, g_knz S α =
            ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
              ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                ∫ α in G_all, term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α := by
          have h1 : ∀ α, (∑ s ∈ Finset.Icc 1 T, ∑ S ∈ Sep_of s, g_knz S α) =
              ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
                ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                  term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α := fun α =>
            Finset.sum_congr rfl fun s _ => by
              rw [← Finset.sum_attach (Sep_of s)]
              exact Finset.sum_congr rfl fun S _ => hknz_exp s S.1 _ α
          simp_rw [h1]
          have hi_k : ∀ s (S : {x // x ∈ Sep_of s}) q (k : {x // x ∈ (Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0}),
              IntegrableOn (term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1) G_all volume := fun s S q k =>
            (hi_t s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1).mono_set (fun _ h => h.1.1)
          rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun S _ => integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun k _ => hi_k s S q k]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [integral_finsetSum _ fun S _ => integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun k _ => hi_k s S q k]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun k _ => hi_k s S q k]
          exact Finset.sum_congr rfl fun q _ => integral_finsetSum _ fun k _ => hi_k s S q k
        rw [hrew_G]
        have hdiff_each : ∀ s (S : {x // x ∈ Sep_of s}) q (k : {x // x ∈ (Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0}),
            let hS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
            let j_il := jOf_s s S.1 hS (iLast_s s k.1 (Finset.mem_filter.mp (show k.1 ∈ (Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0 from k.2)).2)
            ‖∫ α in G_all, term_knz s S.1 hS q k.1 α‖ ≤
              (∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ‖term_knz s S.1 hS q k.1 α‖) +
              ‖∫ α in Ioo (0 : ℝ) 1, (if (convQ α j_il : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * term_knz s S.1 hS q k.1 α‖ := by
          intro s S q k hS j_il
          have hsub_GQ : ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), α ∈ G_all → (convQ α j_il : ℝ) ≤ Q := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_irrational_Ioo] with α hα hαi hG
            have hj_le : j_il ≤ rLow n := (Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).1 (Finset.orderEmbOfFin_mem S.1 hS _))).2.le
            exact (by exact_mod_cast convQ_mono_le hα.1 hα.2 hαi hj_le : (convQ α j_il : ℝ) ≤ convQ α (rLow n)).trans hG.1.2.2
          have hi_full : IntegrableOn (fun α => (if (convQ α j_il : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * term_knz s S.1 hS q k.1 α) (Ioo (0 : ℝ) 1) volume :=
            hi_of_norm (C := (2 : ℝ) ^ s) ((Measurable.ite (measurableSet_le ((measurable_of_countable (fun r' : ℕ => (r' : ℝ))).comp (measurable_convQ j_il)) measurable_const)
                measurable_const measurable_const).mul
              (Finset.measurable_prod _ fun i _ =>
                ((Measurable.ite ((measurableSet_lt measurable_const (measurable_cfDigit _)).inter (measurableSet_le (measurable_cfDigit _) measurable_const))
                  measurable_const measurable_const).const_mul _).mul ((eChar_continuous _).measurable.comp ((measurable_convTheta _).const_mul _))))
              fun α => by
                rw [norm_mul, norm_prod]
                have h1 : ‖(if (convQ α j_il : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by split_ifs <;> norm_num
                have h2 : ∏ i : Fin s, ‖c_fejer (q i) (decide (Odd (jOf_s s S.1 hS i))) (k.1 i) *
                    (if lo_r (q i).1 < cfDigit α (jOf_s s S.1 hS i) ∧ cfDigit α (jOf_s s S.1 hS i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 : ℂ) *
                    eChar (k.1 i) ((n : ℝ) * convTheta α (jOf_s s S.1 hS i))‖ ≤ (2 : ℝ) ^ s := by
                  calc _ ≤ ∏ _i : Fin s, (2 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
                        rw [norm_mul, norm_mul, eChar_norm, mul_one]
                        have hci : ‖c_fejer (q i) (decide (Odd (jOf_s s S.1 hS i))) (k.1 i)‖ ≤ 2 :=
                          hc_bd _ _ _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp k.2).1 i)
                        have hdi : ‖(if lo_r (q i).1 < cfDigit α (jOf_s s S.1 hS i) ∧ cfDigit α (jOf_s s S.1 hS i) ≤ hi_r (q i).1 then (1 : ℝ) else 0 : ℂ)‖ ≤ 1 := by
                          split_ifs <;> norm_num
                        exact (mul_le_mul hci hdi (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
                    _ = (2 : ℝ) ^ s := by simp
                exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul _)
          have h1 : ∫ α in G_all, term_knz s S.1 hS q k.1 α =
              ∫ α in G_all, (if (convQ α j_il : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * term_knz s S.1 hS q k.1 α := by
            refine setIntegral_congr_ae hm_Gall ?_
            filter_upwards [ae_irrational_volume] with α hαi hG
            have hα : α ∈ Ioo (0 : ℝ) 1 := hG.1.1
            have hj_le : j_il ≤ rLow n := (Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).1 (Finset.orderEmbOfFin_mem S.1 hS _))).2.le
            have hq : (convQ α j_il : ℝ) ≤ Q := (by exact_mod_cast convQ_mono_le hα.1 hα.2 hαi hj_le : (convQ α j_il : ℝ) ≤ convQ α (rLow n)).trans hG.1.2.2
            rw [if_pos hq, Complex.ofReal_one, one_mul]
          have hsp : ∫ α in Ioo (0 : ℝ) 1, (if (convQ α j_il : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * term_knz s S.1 hS q k.1 α =
              (∫ α in G_all, (if (convQ α j_il : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * term_knz s S.1 hS q k.1 α) +
              (∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, (if (convQ α j_il : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) * term_knz s S.1 hS q k.1 α) := by
            have hu : (Ioo (0 : ℝ) 1 : Set ℝ) = G_all ∪ (G_allᶜ ∩ Ioo (0 : ℝ) 1) := by
              ext α; constructor
              · intro h; by_cases hg : α ∈ G_all; exact Or.inl hg; exact Or.inr ⟨hg, h⟩
              · rintro (hg | ⟨_, h⟩); exact hg.1.1; exact h
            conv_lhs => rw [hu]
            exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1) (hm_Gall.compl.inter measurableSet_Ioo)
              (hi_full.mono_set (fun _ h => h.1.1)) (hi_full.mono_set Set.inter_subset_right)
          rw [h1, eq_sub_of_add_eq hsp.symm]
          calc _ ≤ ‖∫ α in Ioo (0 : ℝ) 1, _‖ + ‖∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, _‖ := norm_sub_le _ _
            _ ≤ ‖∫ α in Ioo (0 : ℝ) 1, _‖ + ∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ‖term_knz s S.1 hS q k.1 α‖ :=
                add_le_add le_rfl ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on
                  (IntegrableOn.mono_set (hi_full.norm) Set.inter_subset_right)
                  (IntegrableOn.mono_set ((hi_t s S.1 hS q k.1).norm) Set.inter_subset_right)
                  (hm_Gall.compl.inter measurableSet_Ioo) fun α _ => by
                    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (by split_ifs <;> norm_num)))
            _ = _ := add_comm _ _
        have hrem_bd : ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
            ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
              ∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ‖term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖ ≤
            δ / 128 := by
          have hi_one : ∀ s (S : {x // x ∈ Sep_of s}) q (k : {x // x ∈ (Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0}),
              IntegrableOn (fun α => ‖term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖) (G_allᶜ ∩ Ioo (0 : ℝ) 1) volume :=
            fun s S q k => IntegrableOn.mono_set ((hi_t s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1).norm) Set.inter_subset_right
          have hpull_i : ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
              ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                ∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ‖term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖ =
              ∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
                ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                  ‖term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖ := by
            rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun S _ => integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun k _ => hi_one s S q k]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [integral_finsetSum _ fun S _ => integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun k _ => hi_one s S q k]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [integral_finsetSum Finset.univ fun q _ => integrable_finsetSum _ fun k _ => hi_one s S q k]
            exact Finset.sum_congr rfl fun q _ => (integral_finsetSum _ fun k _ => hi_one s S q k).symm
          rw [hpull_i]
          have hC_le : ∑ s ∈ Finset.Icc 1 T, (4 * (K_f : ℝ)) ^ s ≤ C_all := by
            calc _ ≤ ∑ s ∈ Finset.range (T + 1), (T.choose s : ℝ) * (4 * (K_f : ℝ)) ^ s :=
                  (Finset.sum_le_sum fun s hs => by
                    have h1 : (1 : ℝ) ≤ (T.choose s : ℝ) := by exact_mod_cast Nat.choose_pos (Finset.mem_Icc.mp hs).2
                    exact le_mul_of_one_le_left (by positivity) h1).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega)) fun _ _ _ => by positivity)
              _ = (4 * (K_f : ℝ) + 1) ^ T := by
                  rw [add_pow (4 * (K_f : ℝ)) 1 T]; exact Finset.sum_congr rfl fun _ _ => by ring
              _ ≤ (4 * (J : ℝ) * (K_f : ℝ) * (C_big + 1) + 1) ^ T := pow_le_pow_left₀ (by positivity) (by
                  have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
                  have hKfr : (0 : ℝ) ≤ (K_f : ℝ) := Nat.cast_nonneg K_f
                  have h1 : (K_f : ℝ) ≤ (J : ℝ) * (K_f : ℝ) := le_mul_of_one_le_left hKfr hJ1r
                  have h2 : (J : ℝ) * (K_f : ℝ) ≤ (J : ℝ) * (K_f : ℝ) * (C_big + 1) :=
                    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg J) hKfr) (by linarith only [hCbig])
                  linarith only [h1, h2]) T
              _ ≤ C_all := by
                  dsimp [C_all]
                  have hexp_nn : 0 ≤ Real.exp (2 * C_big) := (Real.exp_pos _).le
                  have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 + 1 := by linarith only [sq_nonneg (T : ℝ)]
                  have hpow_nn : 0 ≤ (4 * (J : ℝ) * (K_f : ℝ) * (C_big + 1) + 1) ^ T := by positivity
                  nlinarith only [hexp_nn, hT2, hpow_nn]
          have hpt_all : ∀ α, (∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
                ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                  ‖term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖) ≤
              (∑ s ∈ Finset.Icc 1 T, (4 * (K_f : ℝ)) ^ s) * (max 1 (N_big α)) ^ T := fun α => by
            rw [Finset.sum_mul]; refine Finset.sum_le_sum fun s hs => ?_
            have h1 := Finset.sum_le_sum fun S (_ : S ∈ (Sep_of s).attach) => hterm_bd s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 α
            refine h1.trans ?_
            rw [Finset.sum_attach (Sep_of s) (fun S => (4 * (K_f : ℝ)) ^ s * ∏ j ∈ S, if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0),
              ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsub : Sep_of s ⊆ (Finset.range (rLow n)).powersetCard s := fun S hS =>
              Finset.mem_powersetCard.mpr ⟨fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1 hj)).2,
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2⟩
            have hsum_le_pow : ∑ S ∈ (Finset.range (rLow n)).powersetCard s,
                ∏ j ∈ S, (if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0) ≤ (N_big α) ^ s := by
              have hfac : (1 : ℝ) ≤ (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
              have heq := factorial_mul_elem_sym_le_pow (fun j => if ε * x < (cfDigit α j : ℝ) then (1 : ℝ) else 0)
                (fun _ => by split_ifs <;> norm_num) (rLow n) s
              exact (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num) hfac).trans heq
            exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num).trans hsum_le_pow).trans
              ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (le_max_right 1 _) s).trans
                (pow_le_pow_right₀ (le_max_left 1 _) (Finset.mem_Icc.mp hs).2))
          have hi_rhs_all : IntegrableOn (fun α : ℝ => (∑ s ∈ Finset.Icc 1 T, (4 * (K_f : ℝ)) ^ s) * (max 1 (N_big α)) ^ T) (G_allᶜ ∩ Ioo (0 : ℝ) 1) volume := by
            have hi_on : IntegrableOn (fun α : ℝ => (∑ s ∈ Finset.Icc 1 T, (4 * (K_f : ℝ)) ^ s) * (max 1 (N_big α)) ^ T) (Ioo (0 : ℝ) 1) volume :=
              Integrable.of_bound
                (((measurable_const.max (Finset.measurable_sum _ fun j _ =>
                  Measurable.ite (measurableSet_lt measurable_const (hm_d j)) measurable_const measurable_const)).pow_const T).const_mul _).aestronglyMeasurable
                ((∑ s ∈ Finset.Icc 1 T, (4 * (K_f : ℝ)) ^ s) * (max 1 (rLow n : ℝ)) ^ T) (Eventually.of_forall fun α => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (pow_nonneg (by linarith only [le_max_left 1 (N_big α)]) T))]
                  have hsum_le : N_big α ≤ (rLow n : ℝ) := by
                    calc N_big α ≤ ∑ _j ∈ Finset.range (rLow n), (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
                      _ = (rLow n : ℝ) := by simp
                  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [le_max_left 1 (N_big α)]) (max_le_max_left 1 hsum_le) T)
                    (Finset.sum_nonneg fun _ _ => by positivity))
            exact hi_on.mono_set Set.inter_subset_right
          calc _ ≤ ∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, (∑ s ∈ Finset.Icc 1 T, (4 * (K_f : ℝ)) ^ s) * (max 1 (N_big α)) ^ T :=
                setIntegral_mono_on (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun S _ => integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun k _ => hi_one s S q k)
                  hi_rhs_all (hm_Gall.compl.inter measurableSet_Ioo) fun α _ => hpt_all α
            _ ≤ δ / 128 := hCS_swap hm_Gall.compl (Finset.sum_nonneg fun _ _ => by positivity) (hGall_compl.trans_le (min_le_right _ _)) hC_le
        calc _ ≤ ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
                ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                  ‖∫ α in G_all, term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => (norm_sum_le _ _).trans
                (Finset.sum_le_sum fun S _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => norm_sum_le _ _)))
          _ ≤ ∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
                ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                  ((∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ‖term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖) +
                    ‖∫ α in Ioo (0 : ℝ) 1, (if (convQ α (jOf_s s S.1 _ (iLast_s s k.1 (Finset.mem_filter.mp k.2).2)) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                      term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖) :=
              Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun k _ => hdiff_each s S q k
          _ = (∑ s ∈ Finset.Icc 1 T, ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
                ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                  ∫ α in G_allᶜ ∩ Ioo (0 : ℝ) 1, ‖term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖) + modInt := by
              simp_rw [Finset.sum_add_distrib]; rfl
          _ ≤ δ / 128 + modInt := add_le_add hrem_bd le_rfl
      have hmod_bd : modInt ≤ δ / 128 + δ / 128 + δ / 512 := by
        have hper_s : ∀ s ∈ Finset.Icc 1 T,
            (∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
              ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                ‖∫ α in Ioo (0 : ℝ) 1,
                  (if (convQ α (jOf_s s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
                      (iLast_s s k.1 (Finset.mem_filter.mp k.2).2)) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                  term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖) ≤
            (4 * (K_f : ℝ)) ^ s * (T : ℝ) ^ 2 * (J : ℝ) ^ s * (C_big + 1) ^ s *
              ((16 * ((2 : ℝ) ^ G₁ + 1) / x ^ 4) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) + 128 / x ^ 3 +
                (1 + Real.exp 2) * (1 / (Real.log 2 * ε * x)) *
                  (2 * ((Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p) + ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ) * Real.log x) / Real.log 4) + 2) +
                (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁)) := fun s hs => by
          have ⟨hs1, hsT⟩ := Finset.mem_Icc.mp hs
          have htb := tuple_osc_sum_bound (s := s) (T := T) (G₁ := G₁) (G_sep := G_sep) (B_v := B_v) (n := n) (K_f := K_f) (J := J) (r := rLow n)
            hs1 hsT hG₁_pos hBv1 (by omega) hKf1 hrL_pos hG_sep hG_pow hG₁_le1
            (by linarith : 1 ≤ ε * x) hQ1 hηp_pos hηp_le1 hA_pos hAB
            (fun q => lo_r q.1) (fun q => hi_r q.1) hlo_le_hi hlo_gt hdisj_r
            μ_r (fun _ => rfl) hμ_nn hμ_sum S_f hSf_card
            (fun k hk => by simp [S_f] at hk; rw [abs_le]; omega)
            (fun j q k => c_fejer q (decide (Odd j)) k) (fun _ q k hk => hc_bd q _ k hk)
          have htb_le : ∑ S ∈ (Sep_of s).attach, ∑ q : Fin s → Fin J,
                ∑ k ∈ ((Fintype.piFinset fun _ : Fin s => S_f).filter fun k => ∃ i : Fin s, k i ≠ 0).attach,
                  ‖∫ α in Ioo (0 : ℝ) 1,
                    (if (convQ α (jOf_s s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2
                        (iLast_s s k.1 (Finset.mem_filter.mp k.2).2)) : ℝ) ≤ Q then (1 : ℝ) else 0 : ℂ) *
                    term_knz s S.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp S.2).1).2 q k.1 α‖ ≤
              (4 * (K_f : ℝ)) ^ s * (T : ℝ) ^ 2 *
                ((J : ℝ) ^ s * (max 1 ((rLow n : ℝ) / (Real.log 2 * (ε * x)))) ^ s * (rLow n : ℝ) ^ s *
                  (128 * Q / (n : ℝ) + 16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) +
                  (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * (ε * x)) + 1) ^ s * (1 / (Real.log 2 * (ε * x))) *
                    (2 * (Real.log (2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) / (η_p * A_scale)) / Real.log 4) + 2) +
                  (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * (ε * x)) + 1) ^ s) := by
            have htb' := htb
            dsimp only at htb'
            refine le_trans (le_of_eq ?_) htb'
            refine Finset.sum_bij (fun S _ => ⟨S.1, by have h := S.2; simp only [Sep_of, isSep, I_r, Finset.mem_filter, Finset.mem_powersetCard] at h ⊢; exact h⟩)
              (fun _ _ => Finset.mem_attach _ _)
              (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
              (fun S _ => ⟨⟨S.1, by have h := S.2; simp only [Sep_of, isSep, I_r, Finset.mem_filter, Finset.mem_powersetCard] at h ⊢; exact h⟩, Finset.mem_attach _ _, rfl⟩)
              (fun S _ => Finset.sum_congr rfl fun q _ =>
                Finset.sum_bij (fun k _ => ⟨k.1, by have h := k.2; simp only [Finset.mem_filter] at h ⊢; exact h⟩)
                  (fun _ _ => Finset.mem_attach _ _)
                  (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
                  (fun k _ => ⟨⟨k.1, by have h := k.2; simp only [Finset.mem_filter] at h ⊢; exact h⟩, Finset.mem_attach _ _, rfl⟩)
                  (fun _ _ => by congr 1))
          refine htb_le.trans ?_
          have hCb_le : (rLow n : ℝ) * Real.exp 2 / (Real.log 2 * (ε * x)) ≤ C_big := by
            rw [show C_big = c_hi * x * Real.exp 2 / (Real.log 2 * (ε * x)) by
              dsimp [C_big]; field_simp [hx_pos.ne', hlog2.ne', hε.ne']]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrL_le (Real.exp_pos 2).le) (by positivity)
          have hmax_le : max 1 ((rLow n : ℝ) / (Real.log 2 * (ε * x))) ≤ C_big + 1 :=
            max_le (by linarith only [hCbig]) ((div_le_div_of_nonneg_right (by
              have he1 : (1 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
              nlinarith only [hrL_le, mul_pos hc_hi hx_pos, he1] :
              (rLow n : ℝ) ≤ c_hi * x * Real.exp 2) (by positivity)).trans (by
                rw [show c_hi * x * Real.exp 2 / (Real.log 2 * (ε * x)) = C_big by
                  dsimp [C_big]; field_simp [hx_pos.ne', hlog2.ne', hε.ne']]
                linarith only []))
          have herr_bd : (rLow n : ℝ) ^ s * (128 * Q / (n : ℝ) + 16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
              (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) ≤
              (16 * ((2 : ℝ) ^ G₁ + 1) / x ^ 4) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) + 128 / x ^ 3 := by
            have hr_pow : (rLow n : ℝ) ^ s ≤ x ^ T :=
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (hrL_le.trans (mul_le_of_le_one_left hx_pos.le hc_hi_le1)) s).trans
                (pow_le_pow_right₀ (by linarith) hsT)
            have hBv_ge : x ^ (T + 2) ≤ (B_v : ℝ) := Nat.le_ceil _
            have hBv_le : (B_v : ℝ) ≤ 2 * x ^ (T + 2) := (Nat.ceil_lt_add_one (by positivity)).le.trans (by
              have : 1 ≤ x ^ (T + 2) := one_le_pow₀ (by linarith); linarith)
            have h1 : x ^ T * (128 * Q / (n : ℝ)) = 128 / x ^ 3 := by
              dsimp [Q]; field_simp [hx_pos.ne', (by positivity : (n : ℝ) ≠ 0)]; ring
            have h2 : x ^ T * (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ)) ≤ 16 * ((2 : ℝ) ^ G₁ + 1) / x ^ 4 := by
              have hBp : (B_v : ℝ) ^ G₁ + 1 ≤ ((2 : ℝ) ^ G₁ + 1) * x ^ (G₁ * (T + 2)) := by
                have hbg : (B_v : ℝ) ^ G₁ ≤ (2 : ℝ) ^ G₁ * x ^ (G₁ * (T + 2)) := by
                  calc (B_v : ℝ) ^ G₁ ≤ (2 * x ^ (T + 2)) ^ G₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) hBv_le G₁
                    _ = (2 : ℝ) ^ G₁ * x ^ (G₁ * (T + 2)) := by rw [mul_pow, ← pow_mul, mul_comm (T + 2) G₁]
                linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ x) (n := G₁ * (T + 2))]
              calc x ^ T * (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ))
                  ≤ x ^ T * (16 * (((2 : ℝ) ^ G₁ + 1) * x ^ (G₁ * (T + 2))) * A_scale / (n : ℝ)) := by gcongr
                _ = 16 * ((2 : ℝ) ^ G₁ + 1) / x ^ 4 := by
                    dsimp [A_scale]; field_simp [hx_pos.ne', (by positivity : (n : ℝ) ≠ 0)]; rw [← pow_add, ← pow_add]
                    congr 2; ring
            have h3 : x ^ T * ((G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) ≤ (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) := by
              calc _ ≤ x ^ T * ((G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ (T + 2))) := by gcongr
                _ = _ := by field_simp [hx_pos.ne', hlog2.ne']; ring
            calc _ ≤ x ^ T * (128 * Q / (n : ℝ) + 16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) +
                    (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) :=
                  mul_le_mul_of_nonneg_right hr_pow (by positivity)
              _ = x ^ T * (128 * Q / (n : ℝ)) + x ^ T * (16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ)) +
                    x ^ T * ((G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ))) := by ring
              _ ≤ _ := by linarith
          have hMlog_eq : 2 * (Real.log (2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) / (η_p * A_scale)) / Real.log 4) + 2 =
              2 * ((Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p) + ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ) * Real.log x) / Real.log 4) + 2 := by
            congr 3; rw [show 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) / (η_p * A_scale) =
                (2 * ((T * K_f : ℕ) : ℝ) / η_p) * x ^ (G₁ * (T + 2) + T + 4) by
                  dsimp [A_scale]; field_simp [hx_pos.ne', hηp_pos.ne', (by positivity : (n : ℝ) ≠ 0)],
              Real.log_mul (by positivity) (by positivity), Real.log_pow]
          have hJ1r : (1 : ℝ) ≤ (J : ℝ) ^ s := one_le_pow₀ (by exact_mod_cast hJ1)
          have hCb1 : ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * (ε * x)) + 1) ^ s ≤ (C_big + 1) ^ s :=
            pow_le_pow_left₀ (by positivity) (by linarith) s
          have hmx1 : (max 1 ((rLow n : ℝ) / (Real.log 2 * (ε * x)))) ^ s ≤ (C_big + 1) ^ s :=
            pow_le_pow_left₀ (by positivity) hmax_le s
          have hMlog_nn : 0 ≤ 2 * ((Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p) + ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ) * Real.log x) / Real.log 4) + 2 := by
            rw [← hMlog_eq]
            have h1 : 1 ≤ 2 * ((T * K_f : ℕ) : ℝ) * (n : ℝ) / (η_p * A_scale) := by
              rw [one_le_div (by positivity)]; have := (le_div_iff₀ hηp_pos).mp hAB; linarith
            have := Real.log_nonneg h1; have := Real.log_pos (by norm_num : (1 : ℝ) < 4); positivity
          rw [hMlog_eq]
          have hfac_eq : (4 * (K_f : ℝ)) ^ s * (T : ℝ) ^ 2 * (J : ℝ) ^ s * (C_big + 1) ^ s =
              (4 * (K_f : ℝ)) ^ s * (T : ℝ) ^ 2 * ((J : ℝ) ^ s * (C_big + 1) ^ s) := by ring
          rw [hfac_eq, mul_assoc ((4 * (K_f : ℝ)) ^ s * (T : ℝ) ^ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hp1 : (J : ℝ) ^ s * (max 1 ((rLow n : ℝ) / (Real.log 2 * (ε * x)))) ^ s *
              ((rLow n : ℝ) ^ s * (128 * Q / (n : ℝ) + 16 * ((B_v : ℝ) ^ G₁ + 1) * A_scale / (n : ℝ) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * (B_v : ℝ)))) ≤
              (J : ℝ) ^ s * (C_big + 1) ^ s *
                ((16 * ((2 : ℝ) ^ G₁ + 1) / x ^ 4) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) + 128 / x ^ 3) := by
            rw [mul_assoc ((J : ℝ) ^ s), mul_assoc ((J : ℝ) ^ s)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hmx1 herr_bd (by positivity) (by positivity)) (by positivity : 0 ≤ (J : ℝ) ^ s)
          have hp2 : (1 + Real.exp 2) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * (ε * x)) + 1) ^ s *
              (1 / (Real.log 2 * (ε * x))) * (2 * ((Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p) + ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ) * Real.log x) / Real.log 4) + 2) ≤
              (J : ℝ) ^ s * (C_big + 1) ^ s *
                ((1 + Real.exp 2) * (1 / (Real.log 2 * ε * x)) *
                  (2 * ((Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p) + ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ) * Real.log x) / Real.log 4) + 2)) := by
            rw [show 1 / (Real.log 2 * (ε * x)) = 1 / (Real.log 2 * ε * x) by ring]
            have hle : ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * (ε * x)) + 1) ^ s ≤ (J : ℝ) ^ s * (C_big + 1) ^ s :=
              hCb1.trans (le_mul_of_one_le_left (by positivity) hJ1r)
            have := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (1 + Real.exp 2) * (1 / (Real.log 2 * ε * x)) *
              (2 * ((Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p) + ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ) * Real.log x) / Real.log 4) + 2))
            linarith
          have hp3 : (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) * ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * (ε * x)) + 1) ^ s ≤
              (J : ℝ) ^ s * (C_big + 1) ^ s * (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁) := by
            have hle : ((rLow n : ℝ) * Real.exp 2 / (Real.log 2 * (ε * x)) + 1) ^ s ≤ (J : ℝ) ^ s * (C_big + 1) ^ s :=
              hCb1.trans (le_mul_of_one_le_left (by positivity) hJ1r)
            have hnn : 0 ≤ 6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁ := by have := gaussMixC_pos; have := gaussMixRho_pos; positivity
            nlinarith
          linarith
        have hsum_coef : ∑ s ∈ Finset.Icc 1 T, (4 * (K_f : ℝ)) ^ s * (T : ℝ) ^ 2 * (J : ℝ) ^ s * (C_big + 1) ^ s ≤ C_all := by
          set a_c := 4 * (J : ℝ) * (K_f : ℝ) * (C_big + 1)
          have hrew : ∑ s ∈ Finset.Icc 1 T, (4 * (K_f : ℝ)) ^ s * (T : ℝ) ^ 2 * (J : ℝ) ^ s * (C_big + 1) ^ s =
              (T : ℝ) ^ 2 * ∑ s ∈ Finset.Icc 1 T, a_c ^ s := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
            dsimp [a_c]; rw [mul_pow, mul_pow, mul_pow]; ring
          rw [hrew]
          have hbin : ∑ s ∈ Finset.Icc 1 T, a_c ^ s ≤ (a_c + 1) ^ T := by
            calc _ ≤ ∑ s ∈ Finset.range (T + 1), (T.choose s : ℝ) * a_c ^ s :=
                  (Finset.sum_le_sum fun s hs => le_mul_of_one_le_left (by positivity)
                    (by exact_mod_cast Nat.choose_pos (Finset.mem_Icc.mp hs).2)).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega)) fun _ _ _ => by positivity)
              _ = (a_c + 1) ^ T := by rw [add_pow a_c 1 T]; exact Finset.sum_congr rfl fun _ _ => by ring
          dsimp [C_all]
          have := Real.exp_pos (2 * C_big)
          nlinarith [sq_nonneg (T : ℝ), pow_nonneg (by positivity : 0 ≤ a_c + 1) T]
        set E_tot := (16 * ((2 : ℝ) ^ G₁ + 1) / x ^ 4) + (G₁ : ℝ) * Real.exp 2 / (Real.log 2 * x ^ 2) + 128 / x ^ 3 +
          (1 + Real.exp 2) * (1 / (Real.log 2 * ε * x)) *
            (2 * ((Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p) + ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ) * Real.log x) / Real.log 4) + 2) +
          (6 * Real.pi * η_p + gaussMixC * gaussMixRho ^ G₁)
        have hEtot_nn : 0 ≤ E_tot := by
          have h1 : 0 ≤ 2 * ((Real.log (2 * ((T * K_f : ℕ) : ℝ) / η_p) + ((G₁ * (T + 2) + T + 4 : ℕ) : ℝ) * Real.log x) / Real.log 4) + 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
            have h2 : 1 ≤ 2 * ((T * K_f : ℕ) : ℝ) / η_p := by
              rw [one_le_div hηp_pos]
              have hTK1 : (1 : ℝ) ≤ ((T * K_f : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hT1 hKf1
              linarith only [hTK1, hηp_le1]
            have := Real.log_nonneg h2; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x); positivity
          have := gaussMixC_pos; have := gaussMixRho_pos; dsimp [E_tot]; positivity
        calc modInt ≤ (∑ s ∈ Finset.Icc 1 T, (4 * (K_f : ℝ)) ^ s * (T : ℝ) ^ 2 * (J : ℝ) ^ s * (C_big + 1) ^ s) * E_tot := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum hper_s
          _ ≤ C_all * E_tot := mul_le_mul_of_nonneg_right hsum_coef hEtot_nn
          _ ≤ δ / 128 + δ / 128 + δ / 512 := by
              dsimp [E_tot]; linarith [hli_n.2.2.2.2.1, hli_n.2.2.2.2.2.1, hCall_mix]
      linarith only [hswap_knz, hmod_bd]
    have hF7_eq : ∫ α in G_all, F7 α = (∫ _ in G_all, (1 : ℂ)) + (∫ α in G_all, ∑ S ∈ P_sep, g_k0 S α) + (∫ α in G_all, ∑ S ∈ P_sep, g_knz S α) := by
      have hi1 : IntegrableOn (fun _ : ℝ => (1 : ℂ)) G_all volume :=
        integrableOn_const (C := (1 : ℂ)) (hs := (measure_mono (fun _ h => h.1.1)).trans_lt (by simp [Real.volume_Ioo]) |>.ne)
      have hi2 : IntegrableOn (fun α => ∑ S ∈ P_sep, g_k0 S α) G_all volume :=
        IntegrableOn.mono_set (integrable_finsetSum P_sep hi_gk0) (fun _ h => h.1.1)
      have hi3 : IntegrableOn (fun α => ∑ S ∈ P_sep, g_knz S α) G_all volume :=
        integrable_finsetSum P_sep fun S hS =>
          (hi_of_norm (Finset.measurable_prod S fun j _ => hm_z2 j) (fun α => by
            rw [norm_prod]
            calc ∏ j ∈ S, ‖z2 j α‖ ≤ ∏ _j ∈ S, (3 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ =>
                  (hz2_bd j α).trans (by split_ifs <;> norm_num)
              _ = (3 : ℝ) ^ S.card := by simp)).mono_set (fun _ h => h.1.1) |>.sub (IntegrableOn.mono_set (hi_gk0 S hS) (fun _ h => h.1.1))
      have hcongr : ∫ α in G_all, F7 α = ∫ α in G_all, ((1 : ℂ) + (∑ S ∈ P_sep, g_k0 S α) + (∑ S ∈ P_sep, g_knz S α)) :=
        setIntegral_congr_fun hm_Gall fun α hα => by
          dsimp [F7]; rw [hsplit_P, Finset.prod_empty, Finset.sum_eq_zero (fun S hS => hF7_nsep α hα S hS), add_zero]
          have : ∑ S ∈ P_sep, ∏ j ∈ S, z2 j α = (∑ S ∈ P_sep, g_k0 S α) + (∑ S ∈ P_sep, g_knz S α) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun S _ => by dsimp [g_knz]; ring
          rw [this]; ring
      have hi12 : IntegrableOn (fun α : ℝ => (1 : ℂ) + ∑ S ∈ P_sep, g_k0 S α) G_all volume := hi1.add hi2
      rw [hcongr, integral_add hi12 hi3, integral_add hi1 hi2]
    have hM_eq : M_trunc = 1 + (∑ S ∈ P_sep, ∏ j ∈ S, a_j j) + (∑ S ∈ P_nsep, ∏ j ∈ S, a_j j) := by
      dsimp [M_trunc]; rw [hsplit_P, Finset.prod_empty]
    rw [hF7_eq, hM_eq, show ((∫ _ in G_all, (1 : ℂ)) + (∫ α in G_all, ∑ S ∈ P_sep, g_k0 S α) + (∫ α in G_all, ∑ S ∈ P_sep, g_knz S α)) -
        (1 + (∑ S ∈ P_sep, ∏ j ∈ S, a_j j) + (∑ S ∈ P_nsep, ∏ j ∈ S, a_j j)) =
      ((∫ _ in G_all, (1 : ℂ)) - 1) - (∑ S ∈ P_nsep, ∏ j ∈ S, a_j j) +
      ((∫ α in G_all, ∑ S ∈ P_sep, g_k0 S α) - (∫ α in Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α)) +
      ((∫ α in Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α) - (∑ S ∈ P_sep, ∏ j ∈ S, a_j j)) +
      (∫ α in G_all, ∑ S ∈ P_sep, g_knz S α) by ring]
    have hn1 := norm_add_le
      (((∫ _ in G_all, (1 : ℂ)) - 1) - (∑ S ∈ P_nsep, ∏ j ∈ S, a_j j) +
        ((∫ α in G_all, ∑ S ∈ P_sep, g_k0 S α) - (∫ α in Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α)) +
        ((∫ α in Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α) - (∑ S ∈ P_sep, ∏ j ∈ S, a_j j)))
      (∫ α in G_all, ∑ S ∈ P_sep, g_knz S α)
    have hn2 := norm_add_le
      (((∫ _ in G_all, (1 : ℂ)) - 1) - (∑ S ∈ P_nsep, ∏ j ∈ S, a_j j) +
        ((∫ α in G_all, ∑ S ∈ P_sep, g_k0 S α) - (∫ α in Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α)))
      ((∫ α in Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α) - (∑ S ∈ P_sep, ∏ j ∈ S, a_j j))
    have hn3 := norm_add_le
      (((∫ _ in G_all, (1 : ℂ)) - 1) - (∑ S ∈ P_nsep, ∏ j ∈ S, a_j j))
      ((∫ α in G_all, ∑ S ∈ P_sep, g_k0 S α) - (∫ α in Ioo (0 : ℝ) 1, ∑ S ∈ P_sep, g_k0 S α))
    have hn4 := norm_sub_le (∫ _ in G_all, (1 : ℂ) |> fun z => z - 1) (∑ S ∈ P_nsep, ∏ j ∈ S, a_j j)
    linarith [hS0, hnsep_bd, hk0_swap, hk0_mix, hknz_bd]
  set r_e : ℕ := (I_r.filter Even).card
  set r_o : ℕ := (I_r.filter Odd).card
  have hre_ro_sum : r_e + r_o = I_r.card := by
    have := Finset.card_filter_add_card_filter_not (s := I_r) (p := Even)
    have heq : I_r.filter (fun j => ¬Even j) = I_r.filter Odd := by ext j; simp [Nat.not_even_iff_odd]
    rw [heq] at this; exact this
  have hre_ro_diff : (r_e : ℝ) - (r_o : ℝ) = 0 ∨ (r_e : ℝ) - (r_o : ℝ) = 1 ∨ (r_e : ℝ) - (r_o : ℝ) = -1 := by
    have hdiff : ∀ a k : ℕ,
        (((Finset.Ico a (a + k)).filter Even).card = ((Finset.Ico a (a + k)).filter Odd).card) ∨
        (Even a ∧ ((Finset.Ico a (a + k)).filter Even).card = ((Finset.Ico a (a + k)).filter Odd).card + 1) ∨
        (Odd a ∧ ((Finset.Ico a (a + k)).filter Odd).card = ((Finset.Ico a (a + k)).filter Even).card + 1) := fun a k => by
      induction k with
      | zero => left; simp
      | succ k ih =>
          have hsp : Finset.Ico a (a + (k + 1)) = insert (a + k) (Finset.Ico a (a + k)) := by
            ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsp]
          by_cases hbk : Even (a + k)
          · have hbk' : ¬Odd (a + k) := Nat.not_odd_iff_even.mpr hbk
            rw [Finset.filter_insert, Finset.filter_insert, if_pos hbk, if_neg hbk',
              Finset.card_insert_of_notMem (by simp)]
            rcases ih with h | ⟨ha, h⟩ | ⟨ha, h⟩
            · have ha' : Even a := by
                rcases Nat.even_or_odd a with ha' | ha'
                · exact ha'
                · exfalso
                  have hlen : ((Finset.Ico a (a + k)).filter Even).card + ((Finset.Ico a (a + k)).filter Odd).card = k := by
                    have := Finset.card_filter_add_card_filter_not (s := Finset.Ico a (a + k)) (p := Even)
                    rw [show (Finset.Ico a (a + k)).filter (fun j => ¬Even j) = (Finset.Ico a (a + k)).filter Odd by
                      ext j; simp [Nat.not_even_iff_odd]] at this
                    simpa [Nat.card_Ico] using this
                  have := Nat.even_iff.mp hbk; have := Nat.odd_iff.mp ha'; omega
              exact Or.inr (Or.inl ⟨ha', by omega⟩)
            · exfalso
              have hlen : ((Finset.Ico a (a + k)).filter Even).card + ((Finset.Ico a (a + k)).filter Odd).card = k := by
                have := Finset.card_filter_add_card_filter_not (s := Finset.Ico a (a + k)) (p := Even)
                rw [show (Finset.Ico a (a + k)).filter (fun j => ¬Even j) = (Finset.Ico a (a + k)).filter Odd by
                  ext j; simp [Nat.not_even_iff_odd]] at this
                simpa [Nat.card_Ico] using this
              have := Nat.even_iff.mp hbk; have := Nat.even_iff.mp ha; omega
            · exact Or.inl (by omega)
          · have hbk' : Odd (a + k) := Nat.not_even_iff_odd.mp hbk
            rw [Finset.filter_insert, Finset.filter_insert, if_neg hbk, if_pos hbk',
              Finset.card_insert_of_notMem (by simp)]
            rcases ih with h | ⟨ha, h⟩ | ⟨ha, h⟩
            · have ha' : Odd a := by
                rcases Nat.even_or_odd a with ha' | ha'
                · exfalso; have := Nat.even_iff.mp ha'; have := Nat.odd_iff.mp hbk'
                  have hlen : ((Finset.Ico a (a + k)).filter Even).card + ((Finset.Ico a (a + k)).filter Odd).card = k := by
                    have := Finset.card_filter_add_card_filter_not (s := Finset.Ico a (a + k)) (p := Even)
                    rw [show (Finset.Ico a (a + k)).filter (fun j => ¬Even j) = (Finset.Ico a (a + k)).filter Odd by
                      ext j; simp [Nat.not_even_iff_odd]] at this
                    simpa [Nat.card_Ico] using this
                  omega
                · exact ha'
              exact Or.inr (Or.inr ⟨ha', by omega⟩)
            · exact Or.inl (by omega)
            · have hlen : ((Finset.Ico a (a + k)).filter Even).card + ((Finset.Ico a (a + k)).filter Odd).card = k := by
                have := Finset.card_filter_add_card_filter_not (s := Finset.Ico a (a + k)) (p := Even)
                rw [show (Finset.Ico a (a + k)).filter (fun j => ¬Even j) = (Finset.Ico a (a + k)).filter Odd by
                  ext j; simp [Nat.not_even_iff_odd]] at this
                simpa [Nat.card_Ico] using this
              have := Nat.odd_iff.mp ha; have := Nat.odd_iff.mp hbk'; omega
    have h := hdiff G_sep (rLow n - G_sep)
    rw [show G_sep + (rLow n - G_sep) = rLow n by omega] at h
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl (by have := congrArg (Nat.cast (R := ℝ)) h; push_cast at this; linarith)
    · exact Or.inr (Or.inl (by have := congrArg (Nat.cast (R := ℝ)) h; push_cast at this; linarith))
    · exact Or.inr (Or.inr (by have := congrArg (Nat.cast (R := ℝ)) h; push_cast at this; linarith))
  have hprod_ao : ∏ j ∈ I_r, (1 + a_j j) = (1 + a_e) ^ r_e * (1 + a_o) ^ r_o := by
    rw [← Finset.prod_filter_mul_prod_filter_not I_r Odd]
    have h1 : ∏ j ∈ I_r.filter Odd, (1 + a_j j) = (1 + a_o) ^ r_o := by
      rw [show ∏ j ∈ I_r.filter Odd, (1 + a_j j) = ∏ _ ∈ I_r.filter Odd, (1 + a_o) from
        Finset.prod_congr rfl fun j hj => by simp [a_j, (Finset.mem_filter.mp hj).2], Finset.prod_const]
    have h2 : ∏ j ∈ I_r.filter (fun j => ¬Odd j), (1 + a_j j) = (1 + a_e) ^ r_e := by
      have hf : I_r.filter (fun j => ¬Odd j) = I_r.filter Even := by ext j; simp [Nat.not_odd_iff_even]
      rw [hf, show ∏ j ∈ I_r.filter Even, (1 + a_j j) = ∏ _ ∈ I_r.filter Even, (1 + a_e) from
        Finset.prod_congr rfl fun j hj => by simp [a_j, Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hj).2], Finset.prod_const]
    rw [h1, h2, mul_comm]
  have hE9 : ‖M_trunc - (1 + a_e) ^ r_e * (1 + a_o) ^ r_o‖ < δ / 64 := by
    rw [norm_sub_rev, ← hprod_ao]
    let rI := I_r.card
    let eI : ℕ → ℕ := fun k => G_sep + k
    have hp_eq : ∏ j ∈ I_r, (1 + a_j j) = ∏ k ∈ Finset.range rI, (1 + a_j (eI k)) :=
      Finset.prod_bij (fun j _ => j - G_sep)
        (fun j hj => by have := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by dsimp [rI, I_r]; simp [Nat.card_Ico]; omega))
        (fun a ha b hb h => by have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega)
        (fun k hk => ⟨G_sep + k, Finset.mem_Ico.mpr ⟨by omega, by dsimp [rI, I_r] at hk; simp [Nat.card_Ico] at hk; omega⟩, by omega⟩)
        (fun j hj => by have := (Finset.mem_Ico.mp hj).1; dsimp [eI]; congr 2; omega)
    have htr_eq : M_trunc = ∑ S ∈ (Finset.range rI).powerset.filter (fun S => S.card ≤ T), ∏ k ∈ S, a_j (eI k) := by
      dsimp [M_trunc, P_trunc]; symm
      exact Finset.sum_bij (fun S _ => S.image eI)
        (fun S hS => by
          obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun j hj => ?_,
            (Finset.card_image_of_injective _ (fun _ _ h => by dsimp [eI] at h; omega)).le.trans hcard⟩
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          have hkr : k < rLow n - G_sep := by
            have := Finset.mem_range.mp (Finset.mem_powerset.mp hsub hk)
            simpa [rI, I_r, Nat.card_Ico] using this
          dsimp only [eI]; exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
        (fun S₁ _ S₂ _ h => by ext k; simpa [eI] using Finset.ext_iff.mp h (G_sep + k))
        (fun S hS => by
          obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hS
          refine ⟨S.image (· - G_sep), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun k hk => ?_,
            Finset.card_image_le.trans hcard⟩, by
            ext j; simp only [Finset.mem_image]; constructor
            · rintro ⟨k, ⟨m, hm, rfl⟩, rfl⟩; have := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hsub hm)).1; dsimp [eI]; rwa [show G_sep + (m - G_sep) = m by omega]
            · intro hj; have := (Finset.mem_Ico.mp (Finset.mem_powerset.mp hsub hj)).1; exact ⟨j - G_sep, ⟨j, hj, rfl⟩, by dsimp [eI]; omega⟩⟩
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
          have := Finset.mem_Ico.mp (Finset.mem_powerset.mp hsub hj); exact Finset.mem_range.mpr (by dsimp [rI, I_r]; simp [Nat.card_Ico]; omega))
        (fun S _ => by rw [Finset.prod_image (fun _ _ _ _ h => by dsimp [eI] at h; omega)])
    rw [hp_eq, htr_eq]
    calc _ ≤ ∑ S ∈ (Finset.range rI).powersetCard (T + 1), ∏ k ∈ S, ‖a_j (eI k)‖ :=
          prod_one_add_sub_trunc_le (fun k => a_j (eI k)) (fun k => h1aj_norm (eI k)) rI T
      _ ≤ ∑ _ ∈ (Finset.range rI).powersetCard (T + 1), (2 / (Real.log 2 * (ε * x))) ^ (T + 1) :=
          Finset.sum_le_sum fun S hS => (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ha_j_norm _).trans_eq
            (by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2])
      _ = (rI.choose (T + 1) : ℝ) * (2 / (Real.log 2 * (ε * x))) ^ (T + 1) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((c_hi * x) ^ (T + 1) / ((T + 1).factorial : ℝ)) * (2 / (Real.log 2 * (ε * x))) ^ (T + 1) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.choose_le_choose _ (by dsimp [rI, I_r]; simp [Nat.card_Ico]))).trans
            ((choose_le_pow_div_factorial _ _).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hrL_le _) (by positivity)))) (by positivity)
      _ ≤ (2 * C_big) ^ (T + 1) / ((T + 1).factorial : ℝ) := by
          rw [div_mul_eq_mul_div, ← mul_pow]; refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
          dsimp [C_big]; have h1 : 1 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          calc c_hi * x * (2 / (Real.log 2 * (ε * x))) = 2 * c_hi * 1 / (Real.log 2 * ε) := by field_simp [hx_pos.ne', hlog2.ne', hε.ne']
            _ ≤ 2 * (c_hi * Real.exp 2 / (Real.log 2 * ε)) := by
                rw [show 2 * (c_hi * Real.exp 2 / (Real.log 2 * ε)) = 2 * c_hi * Real.exp 2 / (Real.log 2 * ε) by ring]
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ < δ / 64 := hT_bd
  have hE10 : ‖(1 + a_e) ^ r_e * (1 + a_o) ^ r_o - Complex.exp (-(|t| / (2 * Real.pi)))‖ < t ^ 2 * ε + δ / 16 := by
    have hap := exp_prod_poisson_approx geom_approx_int_eval (t := t) hε hρ_gt1 hJ1 hx2 hεx4 hM_hi'_1 hM_hi'_lt hre_ro_diff μ_r hμ_nn hμ_sum hμ_app
    have hae_eq : a_e = ∑ q : Fin J, (μ_r q : ℂ) * ∫ v in (0 : ℝ)..1,
        (eChar 1 ((t / (2 * Real.pi)) * 1 * (1 / 2) * (ε * ρ ^ q.1) * v * (1 - v)) - 1) :=
      Finset.sum_congr rfl fun q _ => by rw [hc_zero q false]; simp [sgnOf, u_pt]
    have hao_eq : a_o = ∑ q : Fin J, (μ_r q : ℂ) * ∫ v in (0 : ℝ)..1,
        (eChar 1 ((t / (2 * Real.pi)) * (-1) * (1 / 2) * (ε * ρ ^ q.1) * v * (1 - v)) - 1) :=
      Finset.sum_congr rfl fun q _ => by rw [hc_zero q true]; simp [sgnOf, u_pt]
    rw [hae_eq, hao_eq]
    have hre_ro_le : ((r_e : ℝ) + (r_o : ℝ)) / x ≤ c_hi := by
      rw [show (r_e : ℝ) + (r_o : ℝ) = (I_r.card : ℝ) by exact_mod_cast hre_ro_sum]
      calc (I_r.card : ℝ) / x ≤ (rLow n : ℝ) / x := div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (by simp [I_r, Nat.card_Ico] : I_r.card ≤ rLow n)) hx_pos.le
        _ ≤ (c_hi * x) / x := div_le_div_of_nonneg_right hrL_le hx_pos.le
        _ = c_hi := by field_simp [hx_pos.ne']
    have hre_ro_abs : |((r_e : ℝ) + (r_o : ℝ)) / x - c_hi| ≤ c_hi * x ^ (-(1 / 4 : ℝ)) + ((G_sep : ℝ) + 1) / x := by
      have heq_sub : (r_e : ℝ) + (r_o : ℝ) = (rLow n : ℝ) - (G_sep : ℝ) := by
        have hnat : r_e + r_o = rLow n - G_sep := by rw [hre_ro_sum]; simp [I_r, Nat.card_Ico]
        have hcast : ((r_e + r_o : ℕ) : ℝ) = ((rLow n - G_sep : ℕ) : ℝ) := congrArg Nat.cast hnat
        rw [Nat.cast_add, Nat.cast_sub hrL_ge_Gsep] at hcast; exact hcast
      have hle' : ((rLow n : ℝ) - (G_sep : ℝ)) / x ≤ c_hi := by rwa [← heq_sub]
      rw [heq_sub]
      have hpow : x ^ (3 / 4 : ℝ) / x = x ^ (-(1 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]; norm_num
      have hlo' : c_hi - c_hi * x ^ (-(1 / 4 : ℝ)) - ((G_sep : ℝ) + 1) / x ≤ ((rLow n : ℝ) - (G_sep : ℝ)) / x := by
        calc c_hi - c_hi * x ^ (-(1 / 4 : ℝ)) - ((G_sep : ℝ) + 1) / x
            = (c_hi * (x - x ^ (3 / 4 : ℝ)) - 1 - (G_sep : ℝ)) / x := by
                rw [← hpow]; field_simp [hx_pos.ne']; ring
          _ ≤ ((rLow n : ℝ) - (G_sep : ℝ)) / x := div_le_div_of_nonneg_right (by linarith [hrL_lo]) hx_pos.le
      rw [abs_le]; constructor <;> linarith [hle', hlo']
    have hsq_term : ((r_e : ℝ) + (r_o : ℝ)) * (2 / (Real.log 2 * ε * x)) ^ 2 ≤
        2 * c_hi * (2 / (Real.log 2 * ε * x)) * (2 / (Real.log 2 * ε)) := by
      have : ((r_e : ℝ) + (r_o : ℝ)) * (2 / (Real.log 2 * ε * x)) ^ 2 =
          (((r_e : ℝ) + (r_o : ℝ)) / x) * (2 / (Real.log 2 * ε * x)) * (2 / (Real.log 2 * ε)) := by
        field_simp [hx_pos.ne', hlog2.ne', hε.ne']
      rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    have hriem_term : ((r_e : ℝ) + (r_o : ℝ)) / x * ((1 / Real.log 2) * (|t| * (ρ - 1) * Real.log (M_hi' / ε))) < δ / 64 := by
      have hlog_nn : 0 ≤ Real.log (M_hi' / ε) := Real.log_nonneg ((one_le_div hε).mpr hM_hi'_lt.le)
      have hρ1 : ρ - 1 = η_g := by dsimp [ρ]; ring
      rw [hρ1]
      exact (mul_le_mul_of_nonneg_right hre_ro_le (by positivity)).trans_lt (by
        rw [← mul_assoc]; exact hηg_riem)
    have htail_3M : 3 / M_hi' ≤ δ / 32 :=
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) hM_hi'_ge).trans hM_tail
    have hmid_comb : ((r_e : ℝ) + (r_o : ℝ)) / x *
        (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) + 4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x)) ≤
        2 * c_hi * (2 * (1 / (Real.log 2 * ε * x)) * (1 / (Real.log 2 * ε)) + 4 * (J : ℝ) / (Real.log 2 * ε ^ 2 * x)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have habs_mul : |((r_e : ℝ) + (r_o : ℝ)) / x - c_hi| * (2 / (Real.log 2 * ε)) ≤
        (c_hi * x ^ (-(1 / 4 : ℝ)) + ((G_sep : ℝ) + 1) / x) * (2 / (Real.log 2 * ε)) :=
      mul_le_mul_of_nonneg_right hre_ro_abs (by positivity)
    dsimp [c_hi, ρ, M_hi'] at *
    linarith [hap, hli_n.2.2.2.2.2.2.1]
  have hd_all :
      (∫ α in Ioo (0 : ℝ) 1, F0 α) - Complex.exp (-(|t| / (2 * Real.pi))) =
      ((∫ α in Ioo (0 : ℝ) 1, F0 α) - (∫ α in Ioo (0 : ℝ) 1, F1 α)) +
      ((∫ α in Ioo (0 : ℝ) 1, F1 α) - (∫ α in Ioo (0 : ℝ) 1, F2 α)) +
      ((∫ α in Ioo (0 : ℝ) 1, F2 α) - (∫ α in Ioo (0 : ℝ) 1, F3 α)) +
      ((∫ α in Ioo (0 : ℝ) 1, F3 α) - (∫ α in Ioo (0 : ℝ) 1, F5 α)) +
      ((∫ α in Ioo (0 : ℝ) 1, F5 α) - (∫ α in G_all, F5 α)) +
      ((∫ α in G_all, F5 α) - (∫ α in G_all, F6 α)) +
      ((∫ α in G_all, F6 α) - (∫ α in G_all, F7 α)) +
      ((∫ α in G_all, F7 α) - M_trunc) +
      (M_trunc - (1 + a_e) ^ r_e * (1 + a_o) ^ r_o) +
      ((1 + a_e) ^ r_e * (1 + a_o) ^ r_o - Complex.exp (-(|t| / (2 * Real.pi)))) := by ring
  change ‖(∫ α in Ioo (0 : ℝ) 1, F0 α) - Complex.exp (-(|t| / (2 * Real.pi)))‖ < t ^ 2 * ε + δ
  rw [hd_all]
  calc _ ≤ ‖(∫ α in Ioo (0 : ℝ) 1, F0 α) - (∫ α in Ioo (0 : ℝ) 1, F1 α)‖ +
          ‖(∫ α in Ioo (0 : ℝ) 1, F1 α) - (∫ α in Ioo (0 : ℝ) 1, F2 α)‖ +
          ‖(∫ α in Ioo (0 : ℝ) 1, F2 α) - (∫ α in Ioo (0 : ℝ) 1, F3 α)‖ +
          ‖(∫ α in Ioo (0 : ℝ) 1, F3 α) - (∫ α in Ioo (0 : ℝ) 1, F5 α)‖ +
          ‖(∫ α in Ioo (0 : ℝ) 1, F5 α) - (∫ α in G_all, F5 α)‖ +
          ‖(∫ α in G_all, F5 α) - (∫ α in G_all, F6 α)‖ +
          ‖(∫ α in G_all, F6 α) - (∫ α in G_all, F7 α)‖ +
          ‖(∫ α in G_all, F7 α) - M_trunc‖ +
          ‖M_trunc - (1 + a_e) ^ r_e * (1 + a_o) ^ r_o‖ +
          ‖(1 + a_e) ^ r_e * (1 + a_o) ^ r_o - Complex.exp (-(|t| / (2 * Real.pi)))‖ := by
        have htri : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℂ,
            ‖x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10‖ ≤
              ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ + ‖x7‖ + ‖x8‖ + ‖x9‖ + ‖x10‖ :=
          fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 =>
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
                ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
                  ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
                    (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
        exact htri _ _ _ _ _ _ _ _ _ _
    _ < t ^ 2 * ε + δ := by linarith [hE1, hE2, hE3, hE5, hE4, hE6, hE7, hE8, hE9, hE10]

end Erdos1002Proof

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1_H1_R2_H4_R1.H2 := by
  intro hg; exact fun {t ε δ} hε hε2 hδ =>
    (Erdos1002Proof.large_digits_charfun hg (t := t) hε hε2 hδ).mono fun n hn => by
      convert hn <;> first
        | exact neg_div _ _
        | exact congrArg Complex.exp (neg_div _ _)
        | (dsimp only [Erdos1002Proof.eChar, Erdos1002Proof.rLow, Erdos1002Proof.cfDigit, Erdos1002Proof.cfAlpha, Erdos1002Proof.recTerm, Erdos1002Proof.recU, Erdos1002Proof.recN]; congr 2)
