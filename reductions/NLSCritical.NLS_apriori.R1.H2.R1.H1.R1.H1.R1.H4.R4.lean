import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4.R4` of the subcritical profile stability step `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4`
for the 3D energy-critical defocusing NLS.
Credit: @ssydyc2

Uses `ENNReal` Lebesgue integrals (`∫⁻`) and `C0H1` continuity on global nonlinear profiles so there
is zero Bochner default-to-zero ambiguity:
- `H1`: Global subcritical nonlinear profiles with `∫⁻` spacetime `L^10` & `L^{10/3}` gradient bounds,
  `C0H1` continuity, and `Ḣ^1 + L^6` energy scattering.
- `H2`: Orthogonal nonlinear profile assembly and long-time stability under those exact budgets.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4

open MeasureTheory Set Real FourierTransform NLSCritical Complex Function EuclideanSpace
open scoped Laplacian ContDiff ENNReal

/-- Global smooth spatially-Schwartz nonlinear profiles with `∫⁻` `L^10`/`L^{10/3}` bounds, `C0H1`, and energy scattering. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let S := SchwartzMap R3 ℂ
  let μ := (volume : Measure ℝ).prod (volume : Measure R3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => fourierInv (fun ξ =>
    exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  ∀ e M_e : ℝ, 0 ≤ M_e →
    (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, energy (s.u 0) ≤ e → L10_local l s.u ≤ M_e) →
    ∃ ε_s > (0 : ℝ), ∃ C_s > (0 : ℝ),
      ∀ φ : S, ∀ E_v : ℝ, E_v ≤ e → ∀ lam : ℝ, 0 < lam → ∀ x : R3, ∀ τ : ℝ, ∀ ψ : S,
        (∀ y, ψ y = U (-τ) (fun z => ((√lam : ℝ) : ℂ) * φ (lam • (z - x))) y) →
        energy ψ ≤ E_v → ∀ sgn : Int, (sgn = 0 → τ = 0) →
        ∃ v : ℝ → R3 → ℂ, ContDiff ℝ ∞ (uncurry v) ∧ (∀ t : ℝ, ∃ g : S, v t = g) ∧
          (∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (v t) y = w t y) ∧
          (∀ t y, I * deriv (fun s => v s y) t + Δ (v t) y = ((‖v t y‖ ^ 4 : ℝ) : ℂ) * v t y) ∧
          (∀ t, energy (v t) ≤ E_v) ∧
          (∫⁻ p : ℝ × R3, ENNReal.ofReal (‖v p.1 p.2‖ ^ 10) ∂μ ≤ ENNReal.ofReal M_e) ∧
          (E_v ≤ ε_s → ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖v p.1 p.2‖ ^ 10) ∂μ ≤ ENNReal.ofReal (C_s * E_v ^ 5)) ∧
          (∃ M : ℝ, ∑ k : Fin 3, ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖fderiv ℝ (v p.1) p.2 (single k 1)‖ ^ (10 / 3 : ℝ)) ∂μ ≤ ENNReal.ofReal M) ∧
          (sgn = 0 → ∀ y, v 0 y = φ y) ∧
          (sgn = 1 → ∀ ε > 0, ∃ T, ∀ t ≤ -T, energy (fun z => v t z - U t φ z) ≤ ε ∧ ∫ s : ℝ, ∫ y, ‖U s (fun z => v t z - U t φ z) y‖ ^ 10 ≤ ε) ∧
          (sgn = -1 → ∀ ε > 0, ∃ T, ∀ t ≥ T, energy (fun z => v t z - U t φ z) ≤ ε ∧ ∫ s : ℝ, ∫ y, ‖U s (fun z => v t z - U t φ z) y‖ ^ 10 ≤ ε)

/-- Orthogonal nonlinear profile assembly and long-time stability under `∫⁻` spacetime budgets and `C0H1`. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let S := SchwartzMap R3 ℂ
  let μ := (volume : Measure ℝ).prod (volume : Measure R3)
  let ofR := ENNReal.ofReal
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => fourierInv (fun ξ =>
    exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let D (f g : R3 → ℂ) (ε : ℝ) : Prop :=
    energy (fun z => f z - g z) ≤ ε ∧ ∫ s : ℝ, ∫ y, ‖U s (fun z => f z - g z) y‖ ^ 10 ≤ ε
  ∀ E₀ L₀ : ℝ, 0 < E₀ → 0 < L₀ → ∃ δ > (0 : ℝ), ∃ C₀ : ℝ,
    ∀ (J : ℕ) (v : Fin J → ℝ → R3 → ℂ) (φ : Fin J → S) (la τ : Fin J → ℕ → ℝ)
      (x : Fin J → ℕ → R3) (ψ : Fin J → ℕ → S) (Eb : Fin J → ℝ),
    (∀ j, ContDiff ℝ ∞ (uncurry (v j)) ∧ (∀ t, ∃ g : S, v j t = g) ∧
      (∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (v j t) y = w t y) ∧
      (∀ t y, I * deriv (fun s => v j s y) t + Δ (v j t) y = ((‖v j t y‖ ^ 4 : ℝ) : ℂ) * v j t y) ∧
      (∀ t, energy (v j t) ≤ Eb j) ∧
      (∃ M : ℝ, ∑ k : Fin 3, ∫⁻ p, ofR (‖fderiv ℝ (v j p.1) p.2 (single k 1)‖ ^ (10/3 : ℝ)) ∂μ ≤ ofR M)) →
    (∑ j, Eb j) ≤ E₀ → (∑ j, ∫⁻ p, ofR (‖v j p.1 p.2‖ ^ 10) ∂μ ≤ ofR L₀) →
    (∀ j n, 0 < la j n ∧ ∀ y, ψ j n y = U (-τ j n) (fun z => ((√(la j n) : ℝ) : ℂ) * φ j (la j n • (z - x j n))) y) →
    (∀ j, (∀ n, τ j n = 0 ∧ ∀ z, v j 0 z = φ j z) ∨
      ((∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ la j n ^ 2 * τ j n) ∧ (∀ ε > 0, ∃ T, ∀ t ≤ -T, D (v j t) (U t (φ j)) ε)) ∨
      ((∀ M : ℝ, ∃ N, ∀ n ≥ N, la j n ^ 2 * τ j n ≤ -M) ∧ (∀ ε > 0, ∃ T, ∀ t ≥ T, D (v j t) (U t (φ j)) ε))) →
    (∀ i j, i ≠ j → ∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ la i n / la j n + la j n / la i n +
      la i n * la j n * |τ i n - τ j n| + √(la i n * la j n) * ‖x i n - x j n‖) →
    ∀ (l : ℕ → ℝ), (∀ n, 0 < l n) → ∀ (s : ∀ n, LocalSchwartzSolution (l n)) (t₀ : ℕ → ℝ),
    (∀ n, t₀ n ∈ Icc (-l n) (l n)) → ∀ f : ℕ → S, (∀ n, (f n : R3 → ℂ) = (s n).u (t₀ n)) →
    (∀ n, energy (f n) ≤ E₀) → (∀ n, ∫ t : ℝ, ∫ y, ‖U t (f n - ∑ j, ψ j n) y‖ ^ 10 ≤ δ) →
    ∃ N, ∀ n ≥ N, L10_local (l n) (s n).u ≤ C₀

lemma sum_pow_five_le {J : ℕ} {a : Fin J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    ∑ j : Fin J, (a j) ^ 5 ≤ (∑ j : Fin J, a j) ^ 5 := by
  have hle : ∀ j : Fin J, a j ≤ ∑ i : Fin J, a i := fun j =>
    Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ j)
  calc ∑ j : Fin J, (a j) ^ 5
      = ∑ j : Fin J, a j * (a j) ^ 4 := Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin J, a j * (∑ i : Fin J, a i) ^ 4 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha j) (hle j) 4) (ha j)
    _ = (∑ j : Fin J, a j) * (∑ i : Fin J, a i) ^ 4 := (Finset.sum_mul _ _ _).symm
    _ = (∑ j : Fin J, a j) ^ 5 := by ring

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 E e M_e hE _he hsub l hl s t₀ ht₀ f hf_eq hf_E hprof
  have hMe_nn : 0 ≤ max M_e 0 := le_max_right _ _
  have hsub' : ∀ l' > (0 : ℝ), ∀ s' : LocalSchwartzSolution l',
      energy (s'.u 0) ≤ e → L10_local l' s'.u ≤ max M_e 0 :=
    fun l' hl' s' hEs' => (hsub l' hl' s' hEs').trans (le_max_left _ _)
  obtain ⟨ε_s, hε_s, C_s, hC_s, hprof_ex⟩ := h1 e (max M_e 0) hMe_nn hsub'
  set E_tot : ℝ := E + 1
  set L_tot : ℝ := ((E_tot / ε_s) * max M_e 0 + C_s * E_tot ^ 5) + 1
  have hE_tot : 0 < E_tot := by dsimp only [E_tot]; linarith
  have hL_tot : 0 < L_tot := by dsimp only [L_tot]; positivity
  obtain ⟨δ, hδ, C₀, hstab⟩ := h2 E_tot L_tot hE_tot hL_tot
  obtain ⟨J, k, hk_mono, φ, lam, x, τ, ψ, hψ, hτ, horth, hdec⟩ := hprof δ hδ
  have hEnn : ∀ j : Fin J, 0 ≤ energy (ψ j 0) := fun j =>
    MeasureTheory.integral_nonneg fun _ => add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  have hRem_nn : 0 ≤ energy (f (k 0) - ∑ j, ψ j 0) :=
    MeasureTheory.integral_nonneg fun _ => add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  have hsum_E : ∑ j : Fin J, energy (ψ j 0) ≤ E_tot := by
    have h0 := (hdec 0).1
    dsimp only [E_tot]; linarith
  let R3 := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure ℝ).prod (volume : Measure R3)
  have hex_v : ∀ j : Fin J, ∃ v : ℝ → R3 → ℂ,
      ContDiff ℝ ∞ (uncurry v) ∧
      (∀ t : ℝ, ∃ g : SchwartzMap R3 ℂ, v t = g) ∧
      (∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (v t) y = w t y) ∧
      (∀ t y, I * deriv (fun s => v s y) t + Δ (v t) y = ((‖v t y‖ ^ 4 : ℝ) : ℂ) * v t y) ∧
      (∀ t : ℝ, energy (v t) ≤ energy (ψ j 0)) ∧
      (∫⁻ p : ℝ × R3, ENNReal.ofReal (‖v p.1 p.2‖ ^ 10) ∂μ ≤
        ENNReal.ofReal (if energy (ψ j 0) ≤ ε_s then C_s * (energy (ψ j 0)) ^ 5 else max M_e 0)) ∧
      (∃ M : ℝ, ∑ k : Fin 3, ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖fderiv ℝ (v p.1) p.2 (single k 1)‖ ^ (10 / 3 : ℝ)) ∂μ ≤ ENNReal.ofReal M) ∧
      ((∀ n, τ j n = 0 ∧ ∀ z, v 0 z = φ j z) ∨
       ((∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam j n ^ 2 * τ j n) ∧
        (∀ ε > (0 : ℝ), ∃ T₀, ∀ t ≤ -T₀,
          energy (fun z => v t z - fourierInv (fun ξ =>
            exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ j : R3 → ℂ) ξ) z) ≤ ε ∧
          ∫ s : ℝ, ∫ y, ‖fourierInv (fun ξ =>
            exp ((-(4 * π ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * I) *
              fourier (fun z => v t z - fourierInv (fun ξ =>
                exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) *
                  fourier (φ j : R3 → ℂ) ξ) z) ξ) y‖ ^ 10 ≤ ε)) ∨
       ((∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam j n ^ 2 * τ j n ≤ -M) ∧
        (∀ ε > (0 : ℝ), ∃ T₀, ∀ t ≥ T₀,
          energy (fun z => v t z - fourierInv (fun ξ =>
            exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ j : R3 → ℂ) ξ) z) ≤ ε ∧
          ∫ s : ℝ, ∫ y, ‖fourierInv (fun ξ =>
            exp ((-(4 * π ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * I) *
              fourier (fun z => v t z - fourierInv (fun ξ =>
                exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) *
                  fourier (φ j : R3 → ℂ) ξ) z) ξ) y‖ ^ 10 ≤ ε))) := by
    intro j
    rcases hτ j with hτ0 | hτ_pos | hτ_neg
    · obtain ⟨v, hcd, hsch, hc0, hpde, hEv, hL10_Me, hL10_sm, hgrad, hv0, _, _⟩ :=
        hprof_ex (φ j) (energy (ψ j 0)) (hψ j 0).2.1 (lam j 0) (hψ j 0).1 (x j 0) (τ j 0) (ψ j 0) (hψ j 0).2.2 le_rfl 0 (fun _ => hτ0 0)
      refine ⟨v, hcd, hsch, hc0, hpde, hEv, ?_, hgrad, Or.inl fun n => ⟨hτ0 n, hv0 rfl⟩⟩
      split_ifs with hsm
      · exact hL10_sm hsm
      · exact hL10_Me
    · obtain ⟨v, hcd, hsch, hc0, hpde, hEv, hL10_Me, hL10_sm, hgrad, _, hv1, _⟩ :=
        hprof_ex (φ j) (energy (ψ j 0)) (hψ j 0).2.1 (lam j 0) (hψ j 0).1 (x j 0) (τ j 0) (ψ j 0) (hψ j 0).2.2 le_rfl 1 (fun h => absurd h (by decide))
      refine ⟨v, hcd, hsch, hc0, hpde, hEv, ?_, hgrad, Or.inr (Or.inl ⟨hτ_pos, hv1 rfl⟩)⟩
      split_ifs with hsm
      · exact hL10_sm hsm
      · exact hL10_Me
    · obtain ⟨v, hcd, hsch, hc0, hpde, hEv, hL10_Me, hL10_sm, hgrad, _, _, hvm1⟩ :=
        hprof_ex (φ j) (energy (ψ j 0)) (hψ j 0).2.1 (lam j 0) (hψ j 0).1 (x j 0) (τ j 0) (ψ j 0) (hψ j 0).2.2 le_rfl (-1) (fun h => absurd h (by decide))
      refine ⟨v, hcd, hsch, hc0, hpde, hEv, ?_, hgrad, Or.inr (Or.inr ⟨hτ_neg, hvm1 rfl⟩)⟩
      split_ifs with hsm
      · exact hL10_sm hsm
      · exact hL10_Me
  choose v hv using hex_v
  let E_bd : Fin J → ℝ := fun j => energy (ψ j 0)
  let L_bd : Fin J → ℝ := fun j => if E_bd j ≤ ε_s then C_s * (E_bd j) ^ 5 else max M_e 0
  have hsum_L : ∑ j : Fin J, L_bd j ≤ L_tot := by
    have hpt : ∀ j : Fin J, L_bd j ≤ C_s * (E_bd j) ^ 5 + (E_bd j / ε_s) * max M_e 0 := fun j => by
      dsimp only [L_bd]
      split_ifs with hsm
      · linarith [show 0 ≤ (E_bd j / ε_s) * max M_e 0 by exact mul_nonneg (div_nonneg (hEnn j) hε_s.le) hMe_nn]
      · push Not at hsm
        have h1 : (1 : ℝ) ≤ E_bd j / ε_s := (one_le_div hε_s).mpr hsm.le
        have h2 : max M_e 0 ≤ (E_bd j / ε_s) * max M_e 0 := by
          have := mul_le_mul_of_nonneg_right h1 hMe_nn; simpa using this
        have h3 : 0 ≤ C_s * (E_bd j) ^ 5 := mul_nonneg hC_s.le (pow_nonneg (hEnn j) 5)
        linarith
    calc ∑ j : Fin J, L_bd j
        ≤ ∑ j : Fin J, (C_s * (E_bd j) ^ 5 + (E_bd j / ε_s) * max M_e 0) := Finset.sum_le_sum fun j _ => hpt j
      _ = C_s * (∑ j : Fin J, (E_bd j) ^ 5) + ((∑ j : Fin J, E_bd j) / ε_s) * max M_e 0 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ C_s * (∑ j : Fin J, E_bd j) ^ 5 + (E_tot / ε_s) * max M_e 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (sum_pow_five_le hEnn) hC_s.le)
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_E hε_s.le) hMe_nn)
      _ ≤ C_s * E_tot ^ 5 + (E_tot / ε_s) * max M_e 0 :=
          add_le_add (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hEnn j) hsum_E 5) hC_s.le) le_rfl
      _ ≤ L_tot := by dsimp only [L_tot]; linarith
  have hLbd_nn : ∀ j : Fin J, 0 ≤ L_bd j := fun j => by
    dsimp only [L_bd]; split_ifs
    · exact mul_nonneg hC_s.le (pow_nonneg (hEnn j) 5)
    · exact hMe_nn
  have hsum_lint : ∑ j : Fin J, ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖v j p.1 p.2‖ ^ 10) ∂μ ≤ ENNReal.ofReal L_tot := by
    calc ∑ j : Fin J, ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖v j p.1 p.2‖ ^ 10) ∂μ
        ≤ ∑ j : Fin J, ENNReal.ofReal (L_bd j) := Finset.sum_le_sum fun j _ => (hv j).2.2.2.2.2.1
      _ = ENNReal.ofReal (∑ j : Fin J, L_bd j) := (ENNReal.ofReal_sum_of_nonneg fun j _ => hLbd_nn j).symm
      _ ≤ ENNReal.ofReal L_tot := ENNReal.ofReal_le_ofReal hsum_L
  obtain ⟨N₀, hN₀⟩ := hstab J v φ lam τ x ψ E_bd
    (fun j => ⟨(hv j).1, (hv j).2.1, (hv j).2.2.1, (hv j).2.2.2.1, (hv j).2.2.2.2.1, (hv j).2.2.2.2.2.2.1⟩)
    hsum_E hsum_lint (fun j n => ⟨(hψ j n).1, (hψ j n).2.2⟩)
    (fun j => (hv j).2.2.2.2.2.2.2) horth
    (fun n => l (k n)) (fun n => hl (k n)) (fun n => s (k n))
    (fun n => t₀ (k n)) (fun n => ht₀ (k n)) (fun n => f (k n))
    (fun n => hf_eq (k n)) (fun n => hf_E (k n)) (fun n => (hdec n).2)
  refine ⟨C₀, fun m => ⟨k (max m N₀), le_trans (le_max_left m N₀) (hk_mono.id_le _), hN₀ (max m N₀) (le_max_right m N₀)⟩⟩

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4
