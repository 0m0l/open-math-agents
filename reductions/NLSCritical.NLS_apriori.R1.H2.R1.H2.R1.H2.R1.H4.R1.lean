import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H4.R1` of the subcritical profile stability step `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H4`
for the 3D energy-critical defocusing NLS.
Credit: @ssydyc2

- `H1` (Global subcritical nonlinear profiles and small-energy `L^10` bounds): under the
  subcritical `L^10` bound `M_e` below energy `e`, any Schwartz profile `φ` whose transformed
  linear profile `ψ = U(-τ)(sqrt(lam) * φ(lam * (· - x)))` has energy `<= E_v <= e` admits a
  global smooth spatially-Schwartz NLS solution `v` with energy `<= E_v`, `L^10` bound `M_e`
  (and small-energy bound `C_s * E_v^5` when `E_v <= ε_s`), matching either `v 0 = φ` (for `τ = 0`)
  or the free scattering state `U t φ` as `t -> -infty` (`sgn = 1`) or `t -> +infty` (`sgn = -1`).
- `H2` (Orthogonal nonlinear profile assembly and long-time stability): given uniform total energy
  and `L^10` budgets `E_tot, L_tot > 0`, there exist `δ > 0` and `C₀` such that any sequence of
  local Schwartz solutions whose snapshots `s_n.u(t₀ n)` are within `δ` in free `L^10` norm of a
  finite sum of asymptotically orthogonal global nonlinear profiles with total energy `<= E_tot`
  and total `L^10` norm `<= L_tot` satisfies `L10_local (l n) (s n).u <= C₀` for all large `n`.
- `main`: bounds the total profile `L^10` budget independently of profile count `J` by counting
  at most `(E + 1) / ε_s` profiles above `ε_s` and applying the quintic small-energy bound to the
  rest, then invokes `H1` and `H2`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R1

open MeasureTheory Set Real
open scoped Laplacian

/-- Global smooth spatially-Schwartz nonlinear profiles and small-energy `L^10` bounds. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
  ∀ e M_e : ℝ, 0 ≤ M_e →
    (∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
      NLSCritical.energy (s.u 0) ≤ e → NLSCritical.L10_local l s.u ≤ M_e) →
    ∃ ε_s > (0 : ℝ), ∃ C_s > (0 : ℝ),
      ∀ φ : SchwartzMap R3 ℂ, ∀ E_v : ℝ, E_v ≤ e →
      ∀ lam : ℝ, 0 < lam → ∀ x : R3, ∀ τ : ℝ, ∀ ψ : SchwartzMap R3 ℂ,
        (∀ y, ψ y = U (-τ) (fun z => ((sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y) →
        NLSCritical.energy ψ ≤ E_v →
        ∀ sgn : Int, (sgn = 0 → τ = 0) →
        ∃ v : ℝ → R3 → ℂ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry v) ∧
          (∀ t : ℝ, ∃ g : SchwartzMap R3 ℂ, v t = g) ∧
          (∀ t y, Complex.I * deriv (fun s => v s y) t + Δ (v t) y = ((‖v t y‖ ^ 4 : ℝ) : ℂ) * v t y) ∧
          (∀ t, NLSCritical.energy (v t) ≤ E_v) ∧
          (∫ t : ℝ, ∫ y, ‖v t y‖ ^ 10 ≤ M_e) ∧
          (E_v ≤ ε_s → ∫ t : ℝ, ∫ y, ‖v t y‖ ^ 10 ≤ C_s * E_v ^ 5) ∧
          (sgn = 0 → ∀ y, v 0 y = φ y) ∧
          (sgn = 1 → ∀ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ t ≤ -T₀,
            ∫ s : ℝ, ∫ y, ‖U s (fun z => v t z - U t φ z) y‖ ^ 10 ≤ ε) ∧
          (sgn = -1 → ∀ ε > (0 : ℝ), ∃ T₀ : ℝ, ∀ t ≥ T₀,
            ∫ s : ℝ, ∫ y, ‖U s (fun z => v t z - U t φ z) y‖ ^ 10 ≤ ε)

/-- Orthogonal nonlinear profile assembly and long-time stability under uniform budgets. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
  ∀ E₀ L₀ : ℝ, 0 < E₀ → 0 < L₀ → ∃ δ > (0 : ℝ), ∃ C₀ : ℝ,
    ∀ J : ℕ, ∀ v : Fin J → ℝ → R3 → ℂ, ∀ φ : Fin J → SchwartzMap R3 ℂ,
    ∀ lam : Fin J → ℕ → ℝ, ∀ x : Fin J → ℕ → R3, ∀ τ : Fin J → ℕ → ℝ,
    ∀ ψ : Fin J → ℕ → SchwartzMap R3 ℂ, ∀ E_b L_b : Fin J → ℝ,
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (v j)) ∧
        (∀ t, ∃ g : SchwartzMap R3 ℂ, v j t = g) ∧
        (∀ t y, Complex.I * deriv (fun s => v j s y) t + Δ (v j t) y = ((‖v j t y‖ ^ 4 : ℝ) : ℂ) * v j t y) ∧
        (∀ t, NLSCritical.energy (v j t) ≤ E_b j) ∧ (∫ t : ℝ, ∫ y, ‖v j t y‖ ^ 10 ≤ L_b j)) →
      (∑ j, E_b j) ≤ E₀ → (∑ j, L_b j) ≤ L₀ →
      (∀ j n, 0 < lam j n ∧ ∀ y, ψ j n y = U (-(τ j n)) (fun z =>
        ((sqrt (lam j n) : ℝ) : ℂ) * φ j (lam j n • (z - x j n))) y) →
      (∀ j, (∀ n, τ j n = 0 ∧ ∀ z, v j 0 z = φ j z) ∨
        ((∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam j n ^ 2 * τ j n) ∧
         (∀ ε > (0 : ℝ), ∃ T₀, ∀ t ≤ -T₀, ∫ s : ℝ, ∫ y, ‖U s (fun z => v j t z - U t (φ j) z) y‖ ^ 10 ≤ ε)) ∨
        ((∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam j n ^ 2 * τ j n ≤ -M) ∧
         (∀ ε > (0 : ℝ), ∃ T₀, ∀ t ≥ T₀, ∫ s : ℝ, ∫ y, ‖U s (fun z => v j t z - U t (φ j) z) y‖ ^ 10 ≤ ε))) →
      (∀ j j', j ≠ j' → ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀,
        M ≤ lam j n / lam j' n + lam j' n / lam j n + lam j n * lam j' n * |τ j n - τ j' n| +
          sqrt (lam j n * lam j' n) * ‖x j n - x j' n‖) →
      ∀ l : ℕ → ℝ, (∀ n, 0 < l n) → ∀ s : ∀ n, NLSCritical.LocalSchwartzSolution (l n),
      ∀ t₀ : ℕ → ℝ, (∀ n, t₀ n ∈ Icc (-(l n)) (l n)) →
      ∀ f : ℕ → SchwartzMap R3 ℂ, (∀ n, (f n : R3 → ℂ) = (s n).u (t₀ n)) →
      (∀ n, NLSCritical.energy (f n) ≤ E₀) →
      (∀ n, ∫ t : ℝ, ∫ y, ‖U t (f n - ∑ j, ψ j n) y‖ ^ 10 ≤ δ) →
      ∃ N₀ : ℕ, ∀ n ≥ N₀, NLSCritical.L10_local (l n) (s n).u ≤ C₀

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

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 E e M_e hE _he hsub l hl s t₀ ht₀ f hf_eq hf_E hprof
  have hMe_nn : 0 ≤ max M_e 0 := le_max_right _ _
  have hsub' : ∀ l' > (0 : ℝ), ∀ s' : NLSCritical.LocalSchwartzSolution l',
      NLSCritical.energy (s'.u 0) ≤ e → NLSCritical.L10_local l' s'.u ≤ max M_e 0 :=
    fun l' hl' s' hEs' => (hsub l' hl' s' hEs').trans (le_max_left _ _)
  obtain ⟨ε_s, hε_s, C_s, hC_s, hprof_ex⟩ := h1 e (max M_e 0) hMe_nn hsub'
  set E_tot : ℝ := E + 1
  set L_tot : ℝ := ((E_tot / ε_s) * max M_e 0 + C_s * E_tot ^ 5) + 1
  have hE_tot : 0 < E_tot := by dsimp only [E_tot]; linarith
  have hL_tot : 0 < L_tot := by dsimp only [L_tot]; positivity
  obtain ⟨δ, hδ, C₀, hstab⟩ := h2 E_tot L_tot hE_tot hL_tot
  obtain ⟨J, k, hk_mono, φ, lam, x, τ, ψ, hψ, hτ, horth, hdec⟩ := hprof δ hδ
  have hEnn : ∀ j : Fin J, 0 ≤ NLSCritical.energy (ψ j 0) := fun j =>
    MeasureTheory.integral_nonneg fun _ => add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  have hRem_nn : 0 ≤ NLSCritical.energy (f (k 0) - ∑ j, ψ j 0) :=
    MeasureTheory.integral_nonneg fun _ => add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  have hsum_E : ∑ j : Fin J, NLSCritical.energy (ψ j 0) ≤ E_tot := by
    have h0 := (hdec 0).1
    dsimp only [E_tot]; linarith
  have hex_v : ∀ j : Fin J, ∃ v : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry v) ∧
      (∀ t : ℝ, ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, v t = g) ∧
      (∀ t y, Complex.I * deriv (fun s => v s y) t + Δ (v t) y =
        ((‖v t y‖ ^ 4 : ℝ) : ℂ) * v t y) ∧
      (∀ t : ℝ, NLSCritical.energy (v t) ≤ NLSCritical.energy (ψ j 0)) ∧
      (∫ t : ℝ, ∫ y, ‖v t y‖ ^ 10 ≤
        if NLSCritical.energy (ψ j 0) ≤ ε_s then C_s * (NLSCritical.energy (ψ j 0)) ^ 5 else max M_e 0) ∧
      ((∀ n, τ j n = 0 ∧ ∀ z, v 0 z = φ j z) ∨
       ((∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam j n ^ 2 * τ j n) ∧
        (∀ ε > (0 : ℝ), ∃ T₀, ∀ t ≤ -T₀, ∫ s : ℝ, ∫ y, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (fun z => v t z - FourierTransform.fourierInv (fun ξ =>
              Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
                FourierTransform.fourier (φ j : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ξ) y‖ ^ 10 ≤ ε)) ∨
       ((∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam j n ^ 2 * τ j n ≤ -M) ∧
        (∀ ε > (0 : ℝ), ∃ T₀, ∀ t ≥ T₀, ∫ s : ℝ, ∫ y, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (fun z => v t z - FourierTransform.fourierInv (fun ξ =>
              Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
                FourierTransform.fourier (φ j : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ξ) y‖ ^ 10 ≤ ε))) := by
    intro j
    rcases hτ j with hτ0 | hτ_pos | hτ_neg
    · obtain ⟨v, hcd, hsch, hpde, hEv, hL10_Me, hL10_sm, hv0, _, _⟩ :=
        hprof_ex (φ j) (NLSCritical.energy (ψ j 0)) (hψ j 0).2.1 (lam j 0) (hψ j 0).1 (x j 0) (τ j 0) (ψ j 0) (hψ j 0).2.2 le_rfl 0 (fun _ => hτ0 0)
      refine ⟨v, hcd, hsch, hpde, hEv, ?_, Or.inl fun n => ⟨hτ0 n, hv0 rfl⟩⟩
      split_ifs with hsm
      · exact hL10_sm hsm
      · exact hL10_Me
    · obtain ⟨v, hcd, hsch, hpde, hEv, hL10_Me, hL10_sm, _, hv1, _⟩ :=
        hprof_ex (φ j) (NLSCritical.energy (ψ j 0)) (hψ j 0).2.1 (lam j 0) (hψ j 0).1 (x j 0) (τ j 0) (ψ j 0) (hψ j 0).2.2 le_rfl 1 (fun h => absurd h (by decide))
      refine ⟨v, hcd, hsch, hpde, hEv, ?_, Or.inr (Or.inl ⟨hτ_pos, hv1 rfl⟩)⟩
      split_ifs with hsm
      · exact hL10_sm hsm
      · exact hL10_Me
    · obtain ⟨v, hcd, hsch, hpde, hEv, hL10_Me, hL10_sm, _, _, hvm1⟩ :=
        hprof_ex (φ j) (NLSCritical.energy (ψ j 0)) (hψ j 0).2.1 (lam j 0) (hψ j 0).1 (x j 0) (τ j 0) (ψ j 0) (hψ j 0).2.2 le_rfl (-1) (fun h => absurd h (by decide))
      refine ⟨v, hcd, hsch, hpde, hEv, ?_, Or.inr (Or.inr ⟨hτ_neg, hvm1 rfl⟩)⟩
      split_ifs with hsm
      · exact hL10_sm hsm
      · exact hL10_Me
  choose v hv using hex_v
  let E_bd : Fin J → ℝ := fun j => NLSCritical.energy (ψ j 0)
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
  obtain ⟨N₀, hN₀⟩ := hstab J v φ lam x τ ψ E_bd L_bd
    (fun j => ⟨(hv j).1, (hv j).2.1, (hv j).2.2.1, (hv j).2.2.2.1, (hv j).2.2.2.2.1⟩)
    hsum_E hsum_L (fun j n => ⟨(hψ j n).1, (hψ j n).2.2⟩)
    (fun j => (hv j).2.2.2.2.2) horth
    (fun n => l (k n)) (fun n => hl (k n)) (fun n => s (k n))
    (fun n => t₀ (k n)) (fun n => ht₀ (k n)) (fun n => f (k n))
    (fun n => hf_eq (k n)) (fun n => hf_E (k n)) (fun n => (hdec n).2)
  refine ⟨C₀, fun m => ⟨k (max m N₀), le_trans (le_max_left m N₀) (hk_mono.id_le _), hN₀ (max m N₀) (le_max_right m N₀)⟩⟩

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R1
