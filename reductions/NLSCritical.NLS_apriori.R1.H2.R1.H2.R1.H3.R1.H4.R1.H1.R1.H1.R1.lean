import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1` of the long-time Strichartz estimate `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1`
(Killip-Visan 2012, Theorem 4.1 / Sections 2-4).
Credit: @ssydyc2

- `H1` (Besov endpoint Strichartz, Killip-Visan Lemma 2.1): bounds `A(2^n)^2` by initial energy,
  `(2^n)^3 * ||F||_{L^2_t L^1_x}^2`, and `||∇ G||_{L^2_t L^(6/5)_x}^2` for `|u|^4 u = F + G`.
- `H2` (Double-Duhamel maximal Strichartz, Killip-Visan Prop 3.1): bounds `Atilde_8(2^n)^2` by
  the identical right-hand side.
- `H3` (Characteristic interval tiling and local constancy, Killip-Visan Lemmas 1.4 and 1.6):
  gives the global base bound `1 + ∫ N^2` and splits `[a, b]` into `[a, b']` (satisfying eq. (4.7)
  with `c^(-3) * ∫ N^(-1)`) plus a bounded tail `[b', b]`.
- `H4` (Nonlinear frequency decomposition and paraproduct bounds, Killip-Visan Lemma 4.2):
  constructs `F` and `G = |u|^4 u - F` closing the recurrence for `A(2^n)` and `Atilde_8(2^n)`.
- `main`: combines `H1`..`H4` by downward induction from `n_max` with `2^(n_max) >= sup N`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1

open MeasureTheory Set FourierTransform NLSCritical

private lemma schwartz_freq_sq_integrable (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖ξ‖ ^ 2 * ‖fourier (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2) := by
  set g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := SchwartzMap.fourierTransformCLM ℂ f
  have hfg : ∀ ξ, fourier (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ = g ξ := fun _ => rfl
  simp_rw [hfg]
  have hbound : ∃ C : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ 2 * ‖g ξ‖ ≤ C := by
    obtain ⟨C, hC⟩ := g.decay' 2 0
    refine ⟨C, fun ξ => ?_⟩
    have h := hC ξ
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  obtain ⟨C, hC⟩ := hbound
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => max C 0 * ‖g ξ‖) :=
    (g.integrable.norm).const_mul (max C 0)
  refine hint.mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖ξ‖ ^ 2 * ‖g ξ‖ ≤ max C 0 := (hC ξ).trans (le_max_left _ _)
  calc ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖g ξ‖) * ‖g ξ‖ := by ring
    _ ≤ max C 0 * ‖g ξ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- Besov endpoint Strichartz estimate on dyadic frequency projections (Killip-Visan Lemma 2.1). -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy : ℤ → (R3 → ℂ) → R3 → ℂ := fun k g => fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∃ C_S > (0 : ℝ),
    ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
      (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
      (∀ k : ℤ, ∀ j : Fin 3, IntegrableOn (fun t =>
        (∫ y : R3, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ)) (Icc a b)) ∧
      ∀ F : ℝ → R3 → ℂ,
        (∀ t ∈ Icc a b, ∃ Fs : SchwartzMap R3 ℂ, F t = Fs) →
        ContinuousOn (fun p : ℝ × R3 => F p.1 p.2) (Icc a b ×ˢ univ) →
        IntegrableOn (fun t => (∫ x : R3, ‖F t x‖) ^ 2) (Icc a b) →
        let G : ℝ → R3 → ℂ := fun t x => ((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x - F t x
        (∀ j : Fin 3, IntegrableOn (fun t => (∫ x : R3, ‖fderiv ℝ (G t) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) (Icc a b)) →
        ∀ n : ℤ, ∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
          ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b,
            (∫ y : R3, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
          C_S * (energy (s.u 0) +
            ((2 : ℝ) ^ n) ^ 3 * (∫ t in Icc a b, (∫ x : R3, ‖F t x‖) ^ 2) +
            ∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (G t) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ))

/-- Double-Duhamel maximal Strichartz estimate (Killip-Visan Proposition 3.1). -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy : ℤ → (R3 → ℂ) → R3 → ℂ := fun k g => fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∃ C_M > (0 : ℝ),
    ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
      (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
      (∀ S : Finset ℤ, ∀ hS : S.Nonempty, IntegrableOn (fun t =>
        S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖Pdy k (s.u t) y‖ ^ 8) ^ (1 / 4 : ℝ))) (Icc a b)) ∧
      ∀ F : ℝ → R3 → ℂ,
        (∀ t ∈ Icc a b, ∃ Fs : SchwartzMap R3 ℂ, F t = Fs) →
        ContinuousOn (fun p : ℝ × R3 => F p.1 p.2) (Icc a b ×ˢ univ) →
        IntegrableOn (fun t => (∫ x : R3, ‖F t x‖) ^ 2) (Icc a b) →
        let G : ℝ → R3 → ℂ := fun t x => ((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x - F t x
        (∀ j : Fin 3, IntegrableOn (fun t => (∫ x : R3, ‖fderiv ℝ (G t) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) (Icc a b)) →
        ∀ n : ℤ, ∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n ≤ k) →
          ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b,
            S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
              (∫ y : R3, ‖Pdy k (s.u t) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
          C_M * (energy (s.u 0) +
            ((2 : ℝ) ^ n) ^ 3 * (∫ t in Icc a b, (∫ x : R3, ‖F t x‖) ^ 2) +
            ∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (G t) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ))

/-- Characteristic interval tiling, local constancy, base W^(1,6) bound, and high-frequency L^2_t L^1_x bound. -/
def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let PgtR : ℝ → (R3 → ℂ) → R3 → ℂ := fun M g => fourierInv (fun ξ =>
    ((1 - φ (M⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E > (0 : ℝ), ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    ∃ η_C > (0 : ℝ), ∃ C_1 > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
      ∀ N : ℝ → ℝ, ContinuousOn N (Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Icc a b, N₀ ≤ N t) →
        (4 / 5) * E ≤ energy (s.u 0) → energy (s.u 0) ≤ (6 / 5) * E →
        (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
        (∀ η ≥ η_C, ∀ t ∈ Icc a b, ∃ x : R3,
          (∫ y in {y | R η / N t ≤ ‖y - x‖},
            ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (e j)‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
          (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
        let NL : ℝ → R3 → ℂ := fun t y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y
        (∀ j : Fin 3, IntegrableOn (fun t => (∫ x : R3, ‖fderiv ℝ (NL t) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) (Icc a b)) ∧
        (∑ j : Fin 3, ∫ t in Icc a b, (∫ x : R3, ‖fderiv ℝ (NL t) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
          C_1 * (1 + ∫ t in Icc a b, N t ^ 2)) ∧
        (∃ b' ∈ Icc a b,
          (b' < b → ∑ j : Fin 3, ∫ t in Icc b' b,
            (∫ x : R3, ‖fderiv ℝ (NL t) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤ C_1) ∧
          (∀ c > (0 : ℝ), c ≤ 1 → a < b' →
            ∫ t in Icc a b', (∫ x : R3, ‖PgtR (c * N t) (s.u t) x‖ ^ 2 * ‖s.u t x‖ ^ 3) ^ 2 ≤
              C_1 * c ^ (-3 : ℤ) * ∫ t in Icc a b, (N t)⁻¹))

/-- Nonlinear frequency decomposition and paraproduct bounds (Killip-Visan Lemma 4.2, eqs (4.7)-(4.11)). -/
def H4 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy : ℤ → (R3 → ℂ) → R3 → ℂ := fun k g => fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  let PgtR : ℝ → (R3 → ℂ) → R3 → ℂ := fun M g => fourierInv (fun ξ =>
    ((1 - φ (M⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E > (0 : ℝ), ∃ C_N > (0 : ℝ),
  ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
  let I := Icc a b
  ∀ N : ℝ → ℝ, ContinuousOn N I → (∀ t ∈ I, 0 < N t) → energy (s.u 0) ≤ (6 / 5) * E →
  (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
  ∀ c η : ℝ, 0 < c → c ≤ 1 → 0 < η → η ≤ 1 →
  (∀ t ∈ I, ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * c * N t}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η) →
  ∀ n : ℤ, ∀ B_A B_M : ℝ, 0 ≤ B_A → 0 ≤ B_M →
  (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
    ∑ k ∈ S, ∑ j : Fin 3, ∫ t in I,
      (∫ y : R3, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ B_A) →
  (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n + 1 ≤ k) →
    ((2 : ℝ) ^ (n + 1)) ^ 3 * ∫ t in I,
      S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) * (∫ y : R3, ‖Pdy k (s.u t) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤ B_M) →
  ∃ F : ℝ → R3 → ℂ,
    (∀ t ∈ I, ∃ Fs : SchwartzMap R3 ℂ, F t = Fs) ∧
    ContinuousOn (fun p : ℝ × R3 => F p.1 p.2) (I ×ˢ univ) ∧
    IntegrableOn (fun t => (∫ x : R3, ‖F t x‖) ^ 2) I ∧
    let G : ℝ → R3 → ℂ := fun t x => ((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x - F t x
    (∀ j : Fin 3, IntegrableOn (fun t => (∫ x : R3, ‖fderiv ℝ (G t) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) I) ∧
    ((2 : ℝ) ^ n) ^ 3 * (∫ t in I, (∫ x : R3, ‖F t x‖) ^ 2) ≤
      C_N * (((2 : ℝ) ^ n) ^ 3 * (∫ t in I, (∫ x : R3, ‖PgtR (c * N t) (s.u t) x‖ ^ 2 * ‖s.u t x‖ ^ 3) ^ 2) + η ^ 2 * B_M) ∧
    ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (G t) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤ C_N * η * B_A

section Main
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 E hE R hR
  obtain ⟨C_S, hC_S, hbesov⟩ := h1
  obtain ⟨C_M, hC_M, hmax⟩ := h2
  obtain ⟨η_C, hη_C, C_1, hC_1, hchar⟩ := h3 E hE R hR
  obtain ⟨C_N, hC_N, hnl⟩ := h4 E hE
  -- Choose small η depending only on E, C_S, C_M, C_N
  set denom : ℝ := max 1 (4 * (C_S + C_M) * C_N + 64 * (C_S + C_M) * C_N)
  have hdenom_pos : 0 < denom := lt_of_lt_of_le one_pos (le_max_left _ _)
  set η : ℝ := (4 * denom)⁻¹
  have hη_pos : 0 < η := inv_pos.mpr (by positivity)
  have hη_le1 : η ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]
    have : 1 ≤ denom := le_max_left _ _
    linarith
  have hCSCNη : C_S * C_N * η ≤ 1 / 4 := by
    have h1' : 4 * C_S * C_N ≤ denom := by
      have : 4 * C_S * C_N ≤ 4 * (C_S + C_M) * C_N + 64 * (C_S + C_M) * C_N := by nlinarith
      exact this.trans (le_max_right _ _)
    rw [show η = (4 * denom)⁻¹ from rfl]
    have : C_S * C_N * (4 * denom)⁻¹ ≤ denom * (4 * denom)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have hEq : denom * (4 * denom)⁻¹ = 1 / 4 := by field_simp [hdenom_pos.ne']
    linarith
  have hCMCNη : C_M * C_N * η ≤ 1 / 4 := by
    have h1' : 4 * C_M * C_N ≤ denom := by
      have : 4 * C_M * C_N ≤ 4 * (C_S + C_M) * C_N + 64 * (C_S + C_M) * C_N := by nlinarith
      exact this.trans (le_max_right _ _)
    rw [show η = (4 * denom)⁻¹ from rfl]
    have : C_M * C_N * (4 * denom)⁻¹ ≤ denom * (4 * denom)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have hEq : denom * (4 * denom)⁻¹ = 1 / 4 := by field_simp [hdenom_pos.ne']
    linarith
  have hCSCNη2 : 16 * C_S * C_N * η ^ 2 ≤ 1 / 4 := by
    have h1' : 64 * C_S * C_N ≤ denom := by
      have : 64 * C_S * C_N ≤ 4 * (C_S + C_M) * C_N + 64 * (C_S + C_M) * C_N := by nlinarith
      exact this.trans (le_max_right _ _)
    have hη2 : η ^ 2 ≤ η := by nlinarith
    have hstep : 16 * C_S * C_N * η ^ 2 ≤ 16 * C_S * C_N * η := by
      apply mul_le_mul_of_nonneg_left hη2 (by positivity)
    have hstep2 : 16 * C_S * C_N * (4 * denom)⁻¹ ≤ denom * (4 * denom)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have hEq : denom * (4 * denom)⁻¹ = 1 / 4 := by field_simp [hdenom_pos.ne']
    linarith
  have hCMCNη2 : 16 * C_M * C_N * η ^ 2 ≤ 1 / 4 := by
    have h1' : 64 * C_M * C_N ≤ denom := by
      have : 64 * C_M * C_N ≤ 4 * (C_S + C_M) * C_N + 64 * (C_S + C_M) * C_N := by nlinarith
      exact this.trans (le_max_right _ _)
    have hη2 : η ^ 2 ≤ η := by nlinarith
    have hstep : 16 * C_M * C_N * η ^ 2 ≤ 16 * C_M * C_N * η := by
      apply mul_le_mul_of_nonneg_left hη2 (by positivity)
    have hstep2 : 16 * C_M * C_N * (4 * denom)⁻¹ ≤ denom * (4 * denom)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have hEq : denom * (4 * denom)⁻¹ = 1 / 4 := by field_simp [hdenom_pos.ne']
    linarith
  set η_L : ℝ := min η_C η
  have hη_L_pos : 0 < η_L := lt_min hη_C hη_pos
  set c : ℝ := (2 * R η)⁻¹
  have hRη_ge1 : 1 ≤ R η := hR η hη_pos
  have hc_pos : 0 < c := inv_pos.mpr (by linarith)
  have hc_le1 : c ≤ 1 := by
    rw [inv_le_one₀ (by linarith)]
    linarith
  -- Base constant and recurrence constant
  set C_tail : ℝ := (C_S + C_M) * ((6 / 5) * E + C_1)
  have hC_tail_pos : 0 < C_tail := by positivity
  set C_base : ℝ := (C_S + C_M) * ((6 / 5) * E + C_1)
  set C_rec : ℝ := 4 * (2 * C_S + 2 * C_M) * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ))
  set C_0 : ℝ := max C_base C_rec
  have hC_0_pos : 0 < C_0 := lt_of_lt_of_le hC_tail_pos (le_max_left _ _)
  set C_L : ℝ := C_0 + C_tail
  have hC_L_pos : 0 < C_L := by positivity
  refine ⟨η_L, hη_L_pos, C_L, hC_L_pos, ?_⟩
  intro l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi hEcon htight
  have htight_C : ∀ η' ≥ η_C, ∀ t ∈ Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
      (∫ y in {y | R η' / N t ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η') ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η' ∨ R η' * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η') :=
    fun η' hη' t ht => htight η' ((min_le_left _ _).trans hη') t ht
  obtain ⟨hNL_int, hNL_glob, b', hb'_mem, htail_b', hhi_ab'⟩ :=
    hchar l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi hEcon htight_C
  set K : ℝ := ∫ t in Icc a b, (N t)⁻¹
  have hK_nonneg : 0 ≤ K :=
    setIntegral_nonneg measurableSet_Icc (fun t ht => inv_nonneg.mpr (hN₀.le.trans (hN_ge t ht)))
  have hE0_nonneg : 0 ≤ energy (s.u 0) := by linarith
  -- Integrability on [a, b] from H1 and H2
  have hA_int_ab := (hbesov l hl s a b ha hab hb hEcon).1
  have hM_int_ab := (hmax l hl s a b ha hab hb hEcon).1
  -- Step 1: Bound on tail [b', b] (if b' < b) for ALL n : ℤ by C_tail
  have htail_bound : ∀ n : ℤ,
      (b' < b →
        (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
          ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc b' b,
            (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                fourier (s.u t) ξ)) y (EuclideanSpace.single j 1)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C_tail) ∧
        (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n ≤ k) →
          ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc b' b,
            S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
              (∫ y : EuclideanSpace ℝ (Fin 3), ‖fourierInv (fun ξ =>
                ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                  Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                  fourier (s.u t) ξ) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤ C_tail)) := by
    intro n hb'lt
    have hsub : Icc b' b ⊆ Icc a b := Icc_subset_Icc_left hb'_mem.1
    have hF0_sch : ∀ t ∈ Icc b' b, ∃ Fs : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, (fun _ => (0 : ℂ)) = Fs :=
      fun _ _ => ⟨0, rfl⟩
    have hF0_cont : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 3) => (0 : ℂ)) (Icc b' b ×ˢ univ) :=
      continuousOn_const
    have hF0_int : IntegrableOn (fun _ : ℝ => (∫ _ : EuclideanSpace ℝ (Fin 3), ‖(0 : ℂ)‖) ^ 2) (Icc b' b) := by
      simp [integrableOn_const]
    have hG0_int : ∀ j : Fin 3, IntegrableOn (fun t =>
        (∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y - 0) x
          (EuclideanSpace.single j 1)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) (Icc b' b) := by
      intro j; simpa only [sub_zero] using (hNL_int j).mono_set hsub
    have hF0_zero : ∫ _ in Icc b' b, (∫ _ : EuclideanSpace ℝ (Fin 3), ‖(0 : ℂ)‖) ^ 2 = 0 := by simp
    have hNL_b' := htail_b' hb'lt
    constructor
    · intro S hS
      have hB := (hbesov l hl s b' b (ha.trans hb'_mem.1) hb'lt hb hEcon).2
        (fun _ _ => 0) hF0_sch hF0_cont hF0_int hG0_int n S hS
      dsimp only at hB
      rw [hF0_zero, mul_zero, add_zero] at hB
      simp only [sub_zero] at hB
      have h1' : energy (s.u 0) + ∑ j : Fin 3, ∫ t in Icc b' b,
          (∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x
            (EuclideanSpace.single j 1)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤ (6 / 5) * E + C_1 :=
        add_le_add hE_hi hNL_b'
      have h2' : C_S * ((6 / 5) * E + C_1) ≤ C_tail := by
        dsimp only [C_tail]; nlinarith only [hC_S, hC_M, hE, hC_1]
      exact hB.trans ((mul_le_mul_of_nonneg_left h1' hC_S.le).trans h2')
    · intro S hS hSn
      have hM := (hmax l hl s b' b (ha.trans hb'_mem.1) hb'lt hb hEcon).2
        (fun _ _ => 0) hF0_sch hF0_cont hF0_int hG0_int n S hS hSn
      dsimp only at hM
      rw [hF0_zero, mul_zero, add_zero] at hM
      simp only [sub_zero] at hM
      have h1' : energy (s.u 0) + ∑ j : Fin 3, ∫ t in Icc b' b,
          (∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x
            (EuclideanSpace.single j 1)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤ (6 / 5) * E + C_1 :=
        add_le_add hE_hi hNL_b'
      have h2' : C_M * ((6 / 5) * E + C_1) ≤ C_tail := by
        dsimp only [C_tail]; nlinarith only [hC_S, hC_M, hE, hC_1]
      exact hM.trans ((mul_le_mul_of_nonneg_left h1' hC_M.le).trans h2')
  -- Step 2: Main downward induction on [a, b'] (if a < b')
  have hmain_ab' : a < b' → ∀ n : ℤ,
      (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
        ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b',
          (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fourierInv (fun ξ =>
            ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
              Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
              fourier (s.u t) ξ)) y (EuclideanSpace.single j 1)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
          C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) ∧
      (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n ≤ k) →
        ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b',
          S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
            (∫ y : EuclideanSpace ℝ (Fin 3), ‖fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                fourier (s.u t) ξ) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
          C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) := by
    intro hab'
    have hsub : Icc a b' ⊆ Icc a b := Icc_subset_Icc_right hb'_mem.2
    -- Global upper bound on [a, b'] via F = 0
    have hF0_sch : ∀ t ∈ Icc a b', ∃ Fs : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, (fun _ => (0 : ℂ)) = Fs :=
      fun _ _ => ⟨0, rfl⟩
    have hF0_cont : ContinuousOn (fun _ : ℝ × EuclideanSpace ℝ (Fin 3) => (0 : ℂ)) (Icc a b' ×ˢ univ) :=
      continuousOn_const
    have hF0_int : IntegrableOn (fun _ : ℝ => (∫ _ : EuclideanSpace ℝ (Fin 3), ‖(0 : ℂ)‖) ^ 2) (Icc a b') := by
      simp [integrableOn_const]
    have hG0_int : ∀ j : Fin 3, IntegrableOn (fun t =>
        (∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y - 0) x
          (EuclideanSpace.single j 1)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) (Icc a b') := by
      intro j; simpa only [sub_zero] using (hNL_int j).mono_set hsub
    have hF0_zero : ∫ _ in Icc a b', (∫ _ : EuclideanSpace ℝ (Fin 3), ‖(0 : ℂ)‖) ^ 2 = 0 := by simp
    have hNL_ab' : ∑ j : Fin 3, ∫ t in Icc a b',
        (∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x
          (EuclideanSpace.single j 1)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
        C_1 * (1 + ∫ t in Icc a b, N t ^ 2) := by
      have hle : ∑ j : Fin 3, ∫ t in Icc a b',
          (∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x
            (EuclideanSpace.single j 1)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
          ∑ j : Fin 3, ∫ t in Icc a b,
          (∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x
            (EuclideanSpace.single j 1)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => setIntegral_mono_set (hNL_int j)
          (ae_of_all _ fun t => Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _)
          hsub.eventuallyLE
      exact hle.trans hNL_glob
    -- Find N_max on compact Icc a b and n_max with N_max ≤ 2^n_max
    have hcompact : IsCompact (Icc a b) := isCompact_Icc
    obtain ⟨t_max, ht_max_mem, ht_max⟩ := hcompact.exists_isMaxOn (nonempty_Icc.mpr hab.le) hN_cont
    set N_max : ℝ := N t_max
    have hN_le_max : ∀ t ∈ Icc a b, N t ≤ N_max := fun t ht => ht_max ht
    have hN_max_pos : 0 < N_max := lt_of_lt_of_le hN₀ (hN_ge t_max ht_max_mem)
    obtain ⟨m_max, hm_max⟩ := exists_nat_gt N_max
    set n_max : ℤ := (m_max : ℤ)
    have hN_max_le_pow : N_max ≤ (2 : ℝ) ^ n_max := by
      have h1' : (m_max : ℝ) ≤ (2 : ℝ) ^ m_max := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m_max)).le
      have h2' : (2 : ℝ) ^ n_max = (2 : ℝ) ^ m_max := zpow_natCast (2 : ℝ) m_max
      linarith
    have hN2_le_K : ∀ n : ℤ, n_max ≤ n → ∫ t in Icc a b, N t ^ 2 ≤ ((2 : ℝ) ^ n) ^ 3 * K := by
      intro n hn
      have hpow_le : N_max ≤ (2 : ℝ) ^ n := by
        have hmono : (2 : ℝ) ^ n_max ≤ (2 : ℝ) ^ n := zpow_le_zpow_right₀ (by norm_num) hn
        linarith
      have hN2_int : IntegrableOn (fun t => N t ^ 2) (Icc a b) := (hN_cont.pow 2).integrableOn_Icc
      have hinv_int : IntegrableOn (fun t => (N t)⁻¹) (Icc a b) :=
        (hN_cont.inv₀ (fun t ht => (lt_of_lt_of_le hN₀ (hN_ge t ht)).ne')).integrableOn_Icc
      have hpt : ∀ t ∈ Icc a b, N t ^ 2 ≤ ((2 : ℝ) ^ n) ^ 3 * (N t)⁻¹ := by
        intro t ht
        have hNt_pos : 0 < N t := lt_of_lt_of_le hN₀ (hN_ge t ht)
        have hNt_le : N t ≤ (2 : ℝ) ^ n := (hN_le_max t ht).trans hpow_le
        have hcube : N t ^ 3 ≤ ((2 : ℝ) ^ n) ^ 3 := pow_le_pow_left₀ hNt_pos.le hNt_le 3
        calc N t ^ 2 = N t ^ 3 * (N t)⁻¹ := by field_simp [hNt_pos.ne']
          _ ≤ ((2 : ℝ) ^ n) ^ 3 * (N t)⁻¹ := mul_le_mul_of_nonneg_right hcube (inv_nonneg.mpr hNt_pos.le)
      calc ∫ t in Icc a b, N t ^ 2
          ≤ ∫ t in Icc a b, ((2 : ℝ) ^ n) ^ 3 * (N t)⁻¹ :=
            setIntegral_mono_on hN2_int (hinv_int.const_mul _) measurableSet_Icc hpt
        _ = ((2 : ℝ) ^ n) ^ 3 * K := integral_const_mul _ _
    -- Base case: for all n ≥ n_max
    have hbase : ∀ n : ℤ, n_max ≤ n →
        (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
          ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b',
            (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                fourier (s.u t) ξ)) y (EuclideanSpace.single j 1)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
            C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) ∧
        (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n ≤ k) →
          ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b',
            S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
              (∫ y : EuclideanSpace ℝ (Fin 3), ‖fourierInv (fun ξ =>
                ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                  Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                  fourier (s.u t) ξ) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
            C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) := by
      intro n hn
      have hN2 := hN2_le_K n hn
      have h2K : 0 ≤ ((2 : ℝ) ^ n) ^ 3 * K := by positivity
      have hC_base_le : C_base ≤ C_0 := le_max_left _ _
      constructor
      · intro S hS
        have hB := (hbesov l hl s a b' ha hab' (hb'_mem.2.trans hb) hEcon).2
          (fun _ _ => 0) hF0_sch hF0_cont hF0_int hG0_int n S hS
        dsimp only at hB
        rw [hF0_zero, mul_zero, add_zero] at hB
        simp only [sub_zero] at hB
        have h0' : energy (s.u 0) + ∑ j : Fin 3, ∫ t in Icc a b',
            (∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x
              (EuclideanSpace.single j 1)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
            (6 / 5) * E + C_1 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) :=
          add_le_add hE_hi (hNL_ab'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hN2) hC_1.le))
        have h1' : C_S * ((6 / 5) * E + C_1 * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) ≤
            C_base * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
          dsimp only [C_base]
          have hA : (6 / 5) * E + C_1 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) ≤
              ((6 / 5) * E + C_1) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by nlinarith only [hE, h2K]
          have hA0 : 0 ≤ ((6 / 5) * E + C_1) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by positivity
          calc C_S * ((6 / 5) * E + C_1 * (1 + ((2 : ℝ) ^ n) ^ 3 * K))
              ≤ C_S * (((6 / 5) * E + C_1) * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) := mul_le_mul_of_nonneg_left hA hC_S.le
            _ ≤ (C_S + C_M) * (((6 / 5) * E + C_1) * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) :=
                mul_le_mul_of_nonneg_right (by linarith only [hC_M]) hA0
            _ = (C_S + C_M) * ((6 / 5) * E + C_1) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by ring
        have h2' : C_base * (1 + ((2 : ℝ) ^ n) ^ 3 * K) ≤ C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
          nlinarith only [hC_base_le, h2K]
        exact hB.trans ((mul_le_mul_of_nonneg_left h0' hC_S.le).trans (h1'.trans h2'))
      · intro S hS hSn
        have hM := (hmax l hl s a b' ha hab' (hb'_mem.2.trans hb) hEcon).2
          (fun _ _ => 0) hF0_sch hF0_cont hF0_int hG0_int n S hS hSn
        dsimp only at hM
        rw [hF0_zero, mul_zero, add_zero] at hM
        simp only [sub_zero] at hM
        have h0' : energy (s.u 0) + ∑ j : Fin 3, ∫ t in Icc a b',
            (∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y) x
              (EuclideanSpace.single j 1)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
            (6 / 5) * E + C_1 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) :=
          add_le_add hE_hi (hNL_ab'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hN2) hC_1.le))
        have h1' : C_M * ((6 / 5) * E + C_1 * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) ≤
            C_base * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
          dsimp only [C_base]
          have hA : (6 / 5) * E + C_1 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) ≤
              ((6 / 5) * E + C_1) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by nlinarith only [hE, h2K]
          have hA0 : 0 ≤ ((6 / 5) * E + C_1) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by positivity
          calc C_M * ((6 / 5) * E + C_1 * (1 + ((2 : ℝ) ^ n) ^ 3 * K))
              ≤ C_M * (((6 / 5) * E + C_1) * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) := mul_le_mul_of_nonneg_left hA hC_M.le
            _ ≤ (C_S + C_M) * (((6 / 5) * E + C_1) * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) :=
                mul_le_mul_of_nonneg_right (by linarith only [hC_S]) hA0
            _ = (C_S + C_M) * ((6 / 5) * E + C_1) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by ring
        have h2' : C_base * (1 + ((2 : ℝ) ^ n) ^ 3 * K) ≤ C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
          nlinarith only [hC_base_le, h2K]
        exact hM.trans ((mul_le_mul_of_nonneg_left h0' hC_M.le).trans (h1'.trans h2'))
    -- Frequency tightness at 2 * c * N t = N t / R η on [a, b']
    have hfreq_ab' : ∀ t ∈ Icc a b',
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ 2 * c * N t},
          ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η := by
      intro t ht
      have ht_ab : t ∈ Icc a b := hsub ht
      have ht_l : t ∈ Icc (-l) l := ⟨ha.trans ht_ab.1, ht_ab.2.trans hb⟩
      obtain ⟨f, hf⟩ := s.schwartz t ht_l
      have h2c : 2 * c * N t = N t / R η := by
        dsimp only [c]; field_simp [(lt_of_lt_of_le one_pos hRη_ge1).ne']
      obtain ⟨_, _, hft⟩ := htight η (min_le_right _ _) t ht_ab
      have hint_all : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2) := by
        rw [hf]; exact schwartz_freq_sq_integrable f
      have hsub_xi : {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ 2 * c * N t} ⊆
          {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖} := by
        intro ξ hξ; left; rw [← h2c]; exact hξ
      exact (setIntegral_mono_set hint_all.integrableOn
        (ae_of_all _ fun ξ => by positivity) hsub_xi.eventuallyLE).trans hft
    -- High-frequency L^2_t L^1_x bound on [a, b']
    have hhi_c := hhi_ab' c hc_pos hc_le1 hab'
    -- Downward induction step: from n + 1 to n
    have hstep : ∀ n : ℤ,
        (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n + 1 ≤ k) →
          ((2 : ℝ) ^ (n + 1)) ^ 3 * ∫ t in Icc a b',
            S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
              (∫ y : EuclideanSpace ℝ (Fin 3), ‖fourierInv (fun ξ =>
                ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                  Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                  fourier (s.u t) ξ) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
            C_0 * (1 + ((2 : ℝ) ^ (n + 1)) ^ 3 * K)) →
        (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
          ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b',
            (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                fourier (s.u t) ξ)) y (EuclideanSpace.single j 1)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
            C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) ∧
        (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n ≤ k) →
          ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b',
            S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
              (∫ y : EuclideanSpace ℝ (Fin 3), ‖fourierInv (fun ξ =>
                ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                  Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                  fourier (s.u t) ξ) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
            C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) := by
      intro n hIH
      set B_M : ℝ := C_0 * (1 + ((2 : ℝ) ^ (n + 1)) ^ 3 * K)
      have hBM_nonneg : 0 ≤ B_M := by positivity
      have hpow_step : ((2 : ℝ) ^ (n + 1)) ^ 3 = 8 * ((2 : ℝ) ^ n) ^ 3 := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
      have hBM_le : B_M ≤ 8 * C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
        dsimp only [B_M]; rw [hpow_step]; nlinarith [hC_0_pos, hK_nonneg]
      -- Finite supremum B_A of A_2(n) on [a, b']
      let fA : {S : Finset ℤ // ∀ k ∈ S, k ≤ n} → ℝ := fun S =>
        ∑ k ∈ S.1, ∑ j : Fin 3, ∫ t in Icc a b',
          (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fourierInv (fun ξ =>
            ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
              Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
              fourier (s.u t) ξ)) y (EuclideanSpace.single j 1)‖ ^ 6) ^ (1 / 3 : ℝ)
      have hfA_bdd : BddAbove (range fA) := by
        refine ⟨C_S * (energy (s.u 0) + C_1 * (1 + ∫ t in Icc a b, N t ^ 2)), ?_⟩
        rintro _ ⟨S, rfl⟩
        have hB := (hbesov l hl s a b' ha hab' (hb'_mem.2.trans hb) hEcon).2
          (fun _ _ => 0) hF0_sch hF0_cont hF0_int hG0_int n S.1 S.2
        dsimp only at hB
        rw [hF0_zero, mul_zero, add_zero] at hB
        simp only [sub_zero] at hB
        exact hB.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hNL_ab') hC_S.le)
      set B_A : ℝ := ⨆ S : {S : Finset ℤ // ∀ k ∈ S, k ≤ n}, fA S
      have hBA_ge : ∀ S : Finset ℤ, ∀ hS : (∀ k ∈ S, k ≤ n), fA ⟨S, hS⟩ ≤ B_A :=
        fun S hS => le_ciSup hfA_bdd ⟨S, hS⟩
      have hBA_nonneg : 0 ≤ B_A := by
        have h0 : fA ⟨∅, fun _ hk => absurd hk (Finset.notMem_empty _)⟩ = 0 := by simp [fA]
        rw [← h0]; exact le_ciSup hfA_bdd ⟨∅, fun _ hk => absurd hk (Finset.notMem_empty _)⟩
      obtain ⟨F, hF_sch, hF_cont, hF_int, hG_int, hF_bd, hG_bd⟩ :=
        hnl l hl s a b' ha hab' (hb'_mem.2.trans hb) N (hN_cont.mono hsub)
          (fun t ht => lt_of_lt_of_le hN₀ (hN_ge t (hsub ht))) hE_hi hEcon c η hc_pos hc_le1 hη_pos hη_le1
          hfreq_ab' n B_A B_M hBA_nonneg hBM_nonneg (fun S hS => hBA_ge S hS) hIH
      dsimp only at hF_bd hG_bd
      have hF_bd' : ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b', (∫ x : EuclideanSpace ℝ (Fin 3), ‖F t x‖) ^ 2 ≤
          C_N * (C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) + η ^ 2 * B_M) := by
        have h1' : ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b',
            (∫ x : EuclideanSpace ℝ (Fin 3), ‖fourierInv (fun ξ =>
              ((1 - Real.smoothTransition ((4 - ‖(c * N t)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                fourier (s.u t) ξ) x‖ ^ 2 * ‖s.u t x‖ ^ 3) ^ 2 ≤
            C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) := by
          have hm := mul_le_mul_of_nonneg_left hhi_c (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 3)
          linarith only [hm]
        have hm2 := mul_le_mul_of_nonneg_left (add_le_add h1' (le_refl (η ^ 2 * B_M))) hC_N.le
        exact hF_bd.trans hm2
      -- Bound B_A via H1 and absorb C_S * C_N * η * B_A
      have hBA_rec : B_A ≤ C_S * (energy (s.u 0) +
          C_N * (C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) + η ^ 2 * B_M) + C_N * η * B_A) := by
        haveI : Nonempty {S : Finset ℤ // ∀ k ∈ S, k ≤ n} := ⟨⟨∅, fun _ hk => absurd hk (Finset.notMem_empty _)⟩⟩
        refine ciSup_le fun S => ?_
        have hB := (hbesov l hl s a b' ha hab' (hb'_mem.2.trans hb) hEcon).2 F hF_sch hF_cont hF_int hG_int n S.1 S.2
        dsimp only at hB
        exact hB.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hF_bd') hG_bd) hC_S.le)
      have hBA_bound : B_A ≤ 2 * C_S * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) +
          C_N * η ^ 2 * B_M) := by
        have hcs1 : C_S * (C_N * η * B_A) ≤ (1 / 4) * B_A := by
          have : C_S * (C_N * η * B_A) = (C_S * C_N * η) * B_A := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hCSCNη hBA_nonneg
        have hrec_exp : C_S * (energy (s.u 0) +
            C_N * (C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) + η ^ 2 * B_M) + C_N * η * B_A) =
            C_S * (energy (s.u 0) + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) + C_N * η ^ 2 * B_M) +
            C_S * (C_N * η * B_A) := by ring
        rw [hrec_exp] at hBA_rec
        have hE_mul : C_S * (energy (s.u 0) + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) + C_N * η ^ 2 * B_M) ≤
            C_S * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) + C_N * η ^ 2 * B_M) :=
          mul_le_mul_of_nonneg_left (by linarith only [hE_hi]) hC_S.le
        linarith only [hBA_rec, hcs1, hE_mul, hBA_nonneg]
      have hC_rec_le : C_rec ≤ C_0 := le_max_right _ _
      have hBA_final : B_A ≤ C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
        have h2K : 0 ≤ ((2 : ℝ) ^ n) ^ 3 * K := by positivity
        have hc3 : 0 ≤ C_N * C_1 * c ^ (-3 : ℤ) := by positivity
        have hterm1 : 2 * C_S * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K)) ≤
            (1 / 4) * C_rec * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
          dsimp only [C_rec]
          have hA : (6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) ≤
              ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ)) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
            nlinarith only [hE, h2K, hc3]
          have hB' : 2 * C_S ≤ (1 / 4) * (4 * (2 * C_S + 2 * C_M)) := by linarith only [hC_M]
          have hA_nonneg : 0 ≤ ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ)) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by positivity
          calc 2 * C_S * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K))
              ≤ 2 * C_S * (((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ)) * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) :=
                mul_le_mul_of_nonneg_left hA (by positivity)
            _ ≤ ((1 / 4) * (4 * (2 * C_S + 2 * C_M))) * (((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ)) * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) :=
                mul_le_mul_of_nonneg_right hB' hA_nonneg
            _ = (1 / 4) * (4 * (2 * C_S + 2 * C_M) * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ))) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by ring
        have hterm2 : 2 * C_S * (C_N * η ^ 2 * B_M) ≤ (1 / 4) * C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
          have h1' : 2 * C_S * (C_N * η ^ 2 * B_M) ≤
              (16 * C_S * C_N * η ^ 2) * (C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) := by
            have := mul_le_mul_of_nonneg_left hBM_le (by positivity : 0 ≤ 2 * C_S * (C_N * η ^ 2))
            linarith only [this]
          have h2' : 0 ≤ C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by positivity
          nlinarith only [h1', h2', hCSCNη2]
        have h12K : 0 ≤ 1 + ((2 : ℝ) ^ n) ^ 3 * K := by positivity
        have hBA_exp : 2 * C_S * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) + C_N * η ^ 2 * B_M) =
            2 * C_S * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K)) + 2 * C_S * (C_N * η ^ 2 * B_M) := by ring
        rw [hBA_exp] at hBA_bound
        nlinarith only [hBA_bound, hterm1, hterm2, hC_rec_le, h12K, hC_0_pos]
      constructor
      · intro S hS; exact (hBA_ge S hS).trans hBA_final
      · intro S hS hSn
        have hM := (hmax l hl s a b' ha hab' (hb'_mem.2.trans hb) hEcon).2 F hF_sch hF_cont hF_int hG_int n S hS hSn
        dsimp only at hM
        have hM1 : ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc a b',
            S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
              (∫ y : EuclideanSpace ℝ (Fin 3), ‖fourierInv (fun ξ =>
                ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                  Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                  fourier (s.u t) ξ) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
            C_M * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) +
              C_N * η ^ 2 * B_M + C_N * η * B_A) := by
          have hm1 : energy (s.u 0) + ((2 : ℝ) ^ n) ^ 3 * (∫ t in Icc a b', (∫ x : EuclideanSpace ℝ (Fin 3), ‖F t x‖) ^ 2) +
              ∑ j : Fin 3, ∫ t in Icc a b', (∫ x : EuclideanSpace ℝ (Fin 3),
                ‖fderiv ℝ (fun y => ((‖s.u t y‖ ^ 4 : ℝ) : ℂ) * s.u t y - F t y) x (EuclideanSpace.single j 1)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
              (6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) +
                C_N * η ^ 2 * B_M + C_N * η * B_A := by
            have := add_le_add (add_le_add hE_hi hF_bd') hG_bd
            linarith only [this]
          exact hM.trans (mul_le_mul_of_nonneg_left hm1 hC_M.le)
        have h2K : 0 ≤ ((2 : ℝ) ^ n) ^ 3 * K := by positivity
        have hc3 : 0 ≤ C_N * C_1 * c ^ (-3 : ℤ) := by positivity
        have hterm1 : C_M * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K)) ≤
            (1 / 4) * C_rec * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
          dsimp only [C_rec]
          have hA : (6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) ≤
              ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ)) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
            nlinarith only [hE, h2K, hc3]
          have hB' : C_M ≤ (1 / 4) * (4 * (2 * C_S + 2 * C_M)) := by linarith only [hC_S, hC_M]
          have hA_nonneg : 0 ≤ ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ)) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by positivity
          calc C_M * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K))
              ≤ C_M * (((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ)) * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) :=
                mul_le_mul_of_nonneg_left hA hC_M.le
            _ ≤ ((1 / 4) * (4 * (2 * C_S + 2 * C_M))) * (((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ)) * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) :=
                mul_le_mul_of_nonneg_right hB' hA_nonneg
            _ = (1 / 4) * (4 * (2 * C_S + 2 * C_M) * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ))) * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by ring
        have hterm2 : C_M * (C_N * η ^ 2 * B_M) ≤ (1 / 4) * C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
          have h1' : C_M * (C_N * η ^ 2 * B_M) ≤
              (8 * C_M * C_N * η ^ 2) * (C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) := by
            have := mul_le_mul_of_nonneg_left hBM_le (by positivity : 0 ≤ C_M * (C_N * η ^ 2))
            linarith only [this]
          have h2' : 0 ≤ C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by positivity
          have hcm2 : 8 * C_M * C_N * η ^ 2 ≤ 1 / 4 := by
            have : 0 ≤ C_M * C_N * η ^ 2 := by positivity
            linarith only [hCMCNη2, this]
          nlinarith only [h1', h2', hcm2]
        have hterm3 : C_M * (C_N * η * B_A) ≤ (1 / 4) * C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by
          have h1' : C_M * (C_N * η * B_A) = (C_M * C_N * η) * B_A := by ring
          rw [h1']
          have h2' : (C_M * C_N * η) * B_A ≤ (1 / 4) * B_A := mul_le_mul_of_nonneg_right hCMCNη hBA_nonneg
          linarith only [h2', hBA_final]
        have h12K : 0 ≤ 1 + ((2 : ℝ) ^ n) ^ 3 * K := by positivity
        have hM2 : C_M * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K) +
              C_N * η ^ 2 * B_M + C_N * η * B_A) =
            C_M * ((6 / 5) * E + C_N * C_1 * c ^ (-3 : ℤ) * (((2 : ℝ) ^ n) ^ 3 * K)) +
            C_M * (C_N * η ^ 2 * B_M) + C_M * (C_N * η * B_A) := by ring
        rw [hM2] at hM1
        nlinarith only [hM1, hterm1, hterm2, hterm3, hC_rec_le, h12K, hC_0_pos]
    -- Close downward induction on d = (n_max - n).toNat
    have hind : ∀ d : ℕ,
        (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n_max - (d : ℤ)) →
          ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b',
            (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                fourier (s.u t) ξ)) y (EuclideanSpace.single j 1)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
            C_0 * (1 + ((2 : ℝ) ^ (n_max - (d : ℤ))) ^ 3 * K)) ∧
        (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n_max - (d : ℤ) ≤ k) →
          ((2 : ℝ) ^ (n_max - (d : ℤ))) ^ 3 * ∫ t in Icc a b',
            S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
              (∫ y : EuclideanSpace ℝ (Fin 3), ‖fourierInv (fun ξ =>
                ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                  Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                  fourier (s.u t) ξ) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
            C_0 * (1 + ((2 : ℝ) ^ (n_max - (d : ℤ))) ^ 3 * K)) := by
      intro d
      induction d with
      | zero => simpa only [Nat.cast_zero, sub_zero] using hbase n_max le_rfl
      | succ d ih =>
        have hrew : n_max - ((d + 1 : ℕ) : ℤ) + 1 = n_max - (d : ℤ) := by push_cast; ring
        have hIH' := ih.2
        rw [← hrew] at hIH'
        exact hstep (n_max - ((d + 1 : ℕ) : ℤ)) hIH'
    intro n
    by_cases hn : n_max ≤ n
    · exact hbase n hn
    · push_neg at hn
      have hd_eq : n_max - ((n_max - n).toNat : ℤ) = n := by omega
      have hres := hind (n_max - n).toNat
      rw [hd_eq] at hres
      exact hres
  -- Step 3: Combine [a, b'] and [b', b] into [a, b]
  intro n
  have h2K : 0 ≤ ((2 : ℝ) ^ n) ^ 3 * K := by positivity
  have htail_le : C_tail ≤ C_tail * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by nlinarith
  rcases eq_or_lt_of_le hb'_mem.1 with rfl | hab'
  · -- b' = a, so [a, b] = [b', b]
    have ht := htail_bound n hab
    exact ⟨fun S hS => (ht.1 S hS).trans (by dsimp only [C_L]; nlinarith),
      fun S hS hSn => (ht.2 S hS hSn).trans (by dsimp only [C_L]; nlinarith)⟩
  · rcases eq_or_lt_of_le hb'_mem.2 with rfl | hb'b
    · -- b' = b, so [a, b] = [a, b']
      have hm := hmain_ab' hab' n
      exact ⟨fun S hS => (hm.1 S hS).trans (by dsimp only [C_L]; nlinarith),
        fun S hS hSn => (hm.2 S hS hSn).trans (by dsimp only [C_L]; nlinarith)⟩
    · -- a < b' < b: split Icc a b = Icc a b' ∪ Ioc b' b
      have hm := hmain_ab' hab' n
      have ht := htail_bound n hb'b
      have hunion : Icc a b = Icc a b' ∪ Ioc b' b := (Icc_union_Ioc_eq_Icc hab'.le hb'b.le).symm
      have hdisj : Disjoint (Icc a b') (Ioc b' b) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
      constructor
      · intro S hS
        have hsplit : ∀ k ∈ S, ∀ j : Fin 3,
            ∫ t in Icc a b, (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                fourier (s.u t) ξ)) y (EuclideanSpace.single j 1)‖ ^ 6) ^ (1 / 3 : ℝ) =
            (∫ t in Icc a b', (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                fourier (s.u t) ξ)) y (EuclideanSpace.single j 1)‖ ^ 6) ^ (1 / 3 : ℝ)) +
            (∫ t in Icc b' b, (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (k - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                fourier (s.u t) ξ)) y (EuclideanSpace.single j 1)‖ ^ 6) ^ (1 / 3 : ℝ)) := by
          intro k _ j
          have hint := hA_int_ab k j
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc
            (hint.mono_set (Icc_subset_Icc_right hb'b.le))
            (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hab'.le))),
            setIntegral_congr_set Ioc_ae_eq_Icc]
        calc ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b, _
            = (∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b', _) + (∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc b' b, _) := by
              simp_rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j _ => hsplit k hk j
          _ ≤ C_0 * (1 + ((2 : ℝ) ^ n) ^ 3 * K) + C_tail := add_le_add (hm.1 S hS) (ht.1 S hS)
          _ ≤ C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K) := by dsimp only [C_L]; nlinarith only [htail_le, h2K, hC_0_pos, hC_tail_pos]
      · intro S hS hSn
        have hint := hM_int_ab S hS
        dsimp only at hint
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc
          (hint.mono_set (Icc_subset_Icc_right hb'b.le))
          (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hab'.le))),
          setIntegral_congr_set Ioc_ae_eq_Icc, mul_add]
        have h1' := hm.2 S hS hSn
        have h2' := ht.2 S hS hSn
        dsimp only [C_L]; nlinarith only [h1', h2', htail_le]
end Main

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
