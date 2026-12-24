import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H3.R1` of the rapid frequency
cascade contradiction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H3`
(Killip-Visan 2012, Section 4: Lemma 4.1 and Theorem 4.2).
Credit: @ssydyc2

- `H1` (3-piece nonlinear decomposition for KV Lemma 4.1): splits `|u|^4 u = FA + FB + G` on `[a, b]`
  with `FA ∈ L^2_t L^1_x`, `FB ∈ L^2_t L^{6/5}_x` (`|FB| ≤ 2 |u|^5`), and `∇ G ∈ L^2_t L^{6/5}_x`.
- `H2` (Mass conservation for H^1 limit solutions): `∫ |uhat (T m)|^2 = ∫ |uhat 0|^2`.
- `H3` (Low-frequency mass decay, Killip-Visan Theorem 4.2 / `T:no cascade`): for all `r ∈ (0, 1]`,
  `∫_{{|ξ| <= r}} |uhat (T m)|^2 <= C_0 * r`.
- `H4` (Backward annular Duhamel + 3-piece Besov endpoint Strichartz): controls the annular `L^2`
  mass and `L^2_t L^6_x` gradient norms of `P_k u` (`k ≤ n`) from the final boundary `b` and
  the three nonlinear pieces `(FA, FB, G)`.
- `main`: runs the KV Lemma 4.1 bootstrap from `H1` + `H4` to obtain finite `L^2` mass, kinetic
  energy `<= 3 * E`, and frequency tightness at every `T m`, then combines with `H2` and `H3`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1

open MeasureTheory Set FourierTransform NLSCritical

/-- 3-piece nonlinear decomposition (`|u|^4 u = FA + FB + G`) for KV Lemma 4.1. -/
def H1 : Prop :=
  let R3:=EuclideanSpace ℝ (Fin 3); let e (j:Fin 3):=EuclideanSpace.single j (1:ℝ)
  let φ (ξ:R3):=Real.smoothTransition ((4-‖ξ‖^2)/3); let t2 (k:ℤ):=(2:ℝ)^k
  let Pdy (k:ℤ) (g:R3→ℂ):=fourierInv (λ ξ=>((φ ((t2 k)⁻¹•ξ)-φ ((t2 (k-1))⁻¹•ξ):ℝ):ℂ)*fourier g ξ)
  let L1 (f:R3→ℂ):=(∫ x,‖f x‖)^2; let L65 (f:R3→ℂ):=(∫ x,‖f x‖^(6/5:ℝ))^(5/3:ℝ)
  let L6 (g:R3→ℂ) r:=(∫ y,‖fderiv ℝ g y (e r)‖^6)^(1/3:ℝ)
  ∀ E K₁ C_L:ℝ, 0<E → 0<K₁ → 0<C_L → ∃ C_N>(0:ℝ),
  ∀ {l a b η Rη X₁ X₂:ℝ}, 0<l → -l≤a → a<b → b≤l → 0<η → 1≤Rη → 0≤X₁ → 0≤X₂ →
  let I:=Icc a b; let J:=Icc 0 (b-a); let U:=I×ˢ(univ:Set R3)
  ∀ (s:LocalSchwartzSolution l) (N:ℝ→ℝ) (n:ℤ), n≤-1 →
  (∀ t∈I, energy (s.u t)≤(6/5)*E) → ContinuousOn N J → (∀ t∈J, 1≤N t) → ∫ t in J,(N t)⁻¹≤K₁ →
  (∀ t∈J, ∫ ξ in {ξ | ‖ξ‖≤N t/Rη}, ‖ξ‖^2*‖fourier (s.u (a+t)) ξ‖^2≤η) →
  (∀ S:Finset ℤ, (∀ j∈S, j≤0) → ∑ j∈S, ∑ r, ∫ t in I, L6 (Pdy j (s.u t)) r≤C_L*(1+K₁)) →
  (∀ S:Finset ℤ, ∀ hS:S.Nonempty, (∀ j∈S, 0≤j) → ∫ t in I, S.sup' hS (λ j=>t2 j^(-5/4:ℝ)*(∫ y,‖Pdy j (s.u t) y‖^8)^(1/4:ℝ))≤C_L*(1+K₁)) →
  (∀ t∈I, ∫ ξ, (φ ξ-φ ((t2 n/2)⁻¹•ξ))^2*‖fourier (s.u t) ξ‖^2≤X₁^2) →
  (∀ S:Finset ℤ, (∀ j∈S, j≤n) → ∑ j∈S, ∑ r, ∫ t in I, L6 (Pdy j (s.u t)) r≤X₂) →
  ∃ FA FB:ℝ→R3→ℂ, (∀ t∈I, ∃ g:SchwartzMap R3 ℂ, FA t=g) ∧ (∀ t∈I, ∃ g:SchwartzMap R3 ℂ, FB t=g) ∧
  ContinuousOn (Function.uncurry FA) U ∧ ContinuousOn (Function.uncurry FB) U ∧
  IntegrableOn (L1∘FA) I ∧ IntegrableOn (L65∘FB) I ∧ (∀ t∈I, ∀ x, ‖FB t x‖≤2*‖s.u t x‖^5) ∧
  let G t x:=((‖s.u t x‖^4:ℝ):ℂ)*s.u t x-FA t x-FB t x; let dG t j x:=fderiv ℝ (G t) x (e j)
  (∀ j, IntegrableOn (λ t=>L65 (dG t j)) I) ∧ ∫ t in I, L1 (FA t)≤C_N*(Rη+η^2+1) ∧
  ∫ t in I, L65 (FB t)≤C_N*η*X₁^2 ∧ ∑ j, ∫ t in I, L65 (dG t j)≤C_N*η*X₂

/-- Mass conservation for finite-mass H^1 limit solutions of 3D quintic NLS. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  ∀ E C_M : ℝ, 0 < E → 0 < C_M →
    ∀ T : ℕ → ℝ, T 0 = 0 → StrictMono T →
    ∀ uhat : ℝ → R3 → ℂ, ∀ l τ : ℕ → ℝ, ∀ s : ∀ k, LocalSchwartzSolution (l k),
      (∀ t, AEStronglyMeasurable (uhat t) volume ∧ Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2)) →
      (∀ k, 0 < l k ∧ -(l k) ≤ τ k ∧ energy ((s k).u 0) ≤ (6 / 5) * E) →
      (∀ k, ∀ t ∈ Icc (-(l k)) (l k), energy ((s k).u t) = energy ((s k).u 0)) →
      (∀ m k : ℕ, m ≤ k → τ k + T m ≤ l k) →
      (∀ m : ℕ, ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ∈ Icc 0 (T m),
        ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ ε) →
      (∀ m : ℕ, ∀ t ∈ Icc 0 (T m), Integrable (fun ξ : R3 => ‖uhat t ξ‖ ^ 2) ∧ ∫ ξ : R3, ‖uhat t ξ‖ ^ 2 ≤ C_M) →
      ∀ m : ℕ, ∫ ξ : R3, ‖uhat (T m) ξ‖ ^ 2 = ∫ ξ : R3, ‖uhat 0 ξ‖ ^ 2

/-- Low-frequency L^2 mass decay for finite-mass rapid frequency cascades (KV Theorem 4.2). -/
def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
  let φ (ξ : R3) := Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy (k : ℤ) (g : R3 → ℂ) := fourierInv (fun ξ => ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E K₁ C_L C_M : ℝ, 0 < E → 0 < K₁ → 0 < C_L → 0 < C_M → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) → ∀ k₀ : ℕ,
    ∀ T : ℕ → ℝ, T 0 = 0 → StrictMono T → ∀ uhat : ℝ → R3 → ℂ, ∀ l τ : ℕ → ℝ, ∀ s : ∀ k, LocalSchwartzSolution (l k), ∀ N : ℕ → ℝ → ℝ,
      (∀ t, AEStronglyMeasurable (uhat t) volume ∧ Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2)) →
      (∀ k, 0 < l k ∧ -(l k) ≤ τ k ∧ energy ((s k).u 0) ≤ (6 / 5) * E) →
      (∀ k, ∀ t ∈ Icc (-(l k)) (l k), energy ((s k).u t) = energy ((s k).u 0)) →
      (∀ m k : ℕ, m ≤ k → τ k + T m ≤ l k ∧ ContinuousOn (N k) (Icc 0 (T m)) ∧
        (∀ t ∈ Icc 0 (T m), 1 ≤ N k t) ∧ (m + 1 : ℝ) ≤ N k (T m) ∧ ∫ t in Icc 0 (T m), (N k t)⁻¹ ≤ K₁ ∧
        (∀ η ≥ ((k + 1 : ℝ))⁻¹, ∀ t ∈ Icc 0 (T m), ∫ ξ in {ξ | ‖ξ‖ ≤ N k t / R η ∨ R η * N k t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 ≤ η)) →
      (∀ m k : ℕ, 1 ≤ m → max m k₀ ≤ k → ∀ n : ℤ,
        (∀ S : Finset ℤ, (∀ j ∈ S, j ≤ n) → ∑ j ∈ S, ∑ r, ∫ t in Icc (τ k) (τ k + T m), (∫ y, ‖fderiv ℝ (Pdy j ((s k).u t)) y (e r)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K₁)) ∧
        (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ j ∈ S, n ≤ j) → ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc (τ k) (τ k + T m), S.sup' hS (fun j => ((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ) * (∫ y, ‖Pdy j ((s k).u t) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤ C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K₁))) →
      (∀ m : ℕ, ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ∈ Icc 0 (T m), ∫ ξ, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ ε) →
      (∀ m : ℕ, ∀ t ∈ Icc 0 (T m), Integrable (fun ξ => ‖uhat t ξ‖ ^ 2) ∧ ∫ ξ, ‖uhat t ξ‖ ^ 2 ≤ C_M) →
      ∃ C_0 > (0 : ℝ), ∀ r > (0 : ℝ), r ≤ 1 → ∀ m : ℕ, ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ r}, ‖uhat (T m) ξ‖ ^ 2 ≤ C_0 * r

/-- Backward annular Duhamel and 3-piece Besov endpoint Strichartz estimates. -/
def H4 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
  let φ (ξ : R3) := Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let mA (r : ℝ) (ξ : R3) := φ ξ - φ ((r / 2)⁻¹ • ξ)
  let Pdy (k : ℤ) (g : R3 → ℂ) := fourierInv (fun ξ => ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  let L65 (f : R3 → ℂ) := (∫ x, ‖f x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)
  ∃ C > (0 : ℝ), ∀ {l a b : ℝ}, -l ≤ a → a < b → b ≤ l → let I := Icc a b
  ∀ (s : LocalSchwartzSolution l) (FA FB : ℝ → R3 → ℂ),
    (∀ t ∈ I, ∃ FAs : SchwartzMap R3 ℂ, FA t = (FAs : R3 → ℂ)) → (∀ t ∈ I, ∃ FBs : SchwartzMap R3 ℂ, FB t = (FBs : R3 → ℂ)) →
    ContinuousOn (fun p : ℝ × R3 => FA p.1 p.2) (I ×ˢ univ) → ContinuousOn (fun p : ℝ × R3 => FB p.1 p.2) (I ×ˢ univ) →
    IntegrableOn (fun t => (∫ x, ‖FA t x‖) ^ 2) I → IntegrableOn (fun t => L65 (FB t)) I →
    (∀ t ∈ I, ∀ x, ‖FB t x‖ ≤ 2 * ‖s.u t x‖ ^ 5) → let G t x := ((‖s.u t x‖ ^ 4 : ℝ) : ℂ) * s.u t x - FA t x - FB t x
    (∀ j, IntegrableOn (fun t => L65 (fun x => fderiv ℝ (G t) x (e j))) I) →
    ∀ n : ℤ, n ≤ -1 →
      (∀ t₀ ∈ I, (∫ ξ, mA ((2 : ℝ) ^ n) ξ ^ 2 * ‖fourier (s.u t₀) ξ‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        (∫ ξ, mA ((2 : ℝ) ^ n) ξ ^ 2 * ‖fourier (s.u b) ξ‖ ^ 2) ^ (1 / 2 : ℝ) +
        C * ((∫ t in I, (∫ x, ‖FA t x‖) ^ 2) + (∫ t in I, L65 (FB t)) +
          ((2 : ℝ) ^ n)⁻¹ ^ 2 * ∑ j, ∫ t in I, L65 (fun x => fderiv ℝ (G t) x (e j))) ^ (1 / 2 : ℝ)) ∧
      (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
        ∑ k ∈ S, ∑ j, ∫ t in I, (∫ y, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
          C * ((∫ ξ in {ξ | ‖ξ‖ ≤ 2 * (2 : ℝ) ^ n}, ‖ξ‖ ^ 2 * ‖fourier (s.u b) ξ‖ ^ 2) +
            ((2 : ℝ) ^ n) ^ 3 * (∫ t in I, (∫ x, ‖FA t x‖) ^ 2) + ((2 : ℝ) ^ n) ^ 2 * (∫ t in I, L65 (FB t)) +
            ∑ j, ∫ t in I, L65 (fun x => fderiv ℝ (G t) x (e j))))

section Main

open scoped ENNReal NNReal BigOperators

private lemma φ_nonneg (ξ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3) :=
  Real.smoothTransition.nonneg _

private lemma φ_le_one (ξ : EuclideanSpace ℝ (Fin 3)) :
    Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3) ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma φ_eq_one {ξ : EuclideanSpace ℝ (Fin 3)} (h : ‖ξ‖ ≤ 1) :
    Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3) = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg ξ])

private lemma φ_eq_zero {ξ : EuclideanSpace ℝ (Fin 3)} (h : 2 ≤ ‖ξ‖) :
    Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg ξ])

private lemma mA_abs_le_one {r : ℝ} (ξ : EuclideanSpace ℝ (Fin 3)) :
    |Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3) - Real.smoothTransition ((4 - ‖(r / 2)⁻¹ • ξ‖ ^ 2) / 3)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [φ_nonneg ξ, φ_le_one ((r / 2)⁻¹ • ξ)], by linarith [φ_le_one ξ, φ_nonneg ((r / 2)⁻¹ • ξ)]⟩

private lemma mA_eq_zero_of_le {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {ξ : EuclideanSpace ℝ (Fin 3)} (h : ‖ξ‖ ≤ r / 2) :
    Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3) - Real.smoothTransition ((4 - ‖(r / 2)⁻¹ • ξ‖ ^ 2) / 3) = 0 := by
  have h1 : ‖ξ‖ ≤ 1 := by linarith
  have h2 : ‖(r / 2)⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_le_one (by positivity)]; exact h
  rw [φ_eq_one h1, φ_eq_one h2, sub_self]

private lemma mA_eq_zero_of_ge {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {ξ : EuclideanSpace ℝ (Fin 3)} (h : 2 ≤ ‖ξ‖) :
    Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3) - Real.smoothTransition ((4 - ‖(r / 2)⁻¹ • ξ‖ ^ 2) / 3) = 0 := by
  have h2 : 2 ≤ ‖(r / 2)⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  rw [φ_eq_zero h, φ_eq_zero h2, sub_self]

private lemma mA_eq_one {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {ξ : EuclideanSpace ℝ (Fin 3)} (hlo : r ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ 1) :
    Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3) - Real.smoothTransition ((4 - ‖(r / 2)⁻¹ • ξ‖ ^ 2) / 3) = 1 := by
  have h2 : 2 ≤ ‖(r / 2)⁻¹ • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  rw [φ_eq_one hhi, φ_eq_zero h2, sub_zero]

private lemma freq_kin_int (f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖ξ‖ ^ 2 * ‖fourier (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2) volume := by
  set g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := fourier f
  have hfg : ∀ ξ, fourier (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ = g ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  simp_rw [hfg]
  obtain ⟨C, hC⟩ := g.decay' 2 0
  refine (g.integrable.norm.const_mul (max C 0)).mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖ξ‖ ^ 2 * ‖g ξ‖ ≤ max C 0 :=
    (by change ‖ξ‖ ^ 2 * ‖g.toFun ξ‖ ≤ C; simpa [norm_iteratedFDeriv_zero] using hC ξ : ‖ξ‖ ^ 2 * ‖g ξ‖ ≤ C).trans (le_max_left _ _)
  calc ‖ξ‖ ^ 2 * ‖g ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖g ξ‖) * ‖g ξ‖ := by ring
    _ ≤ max C 0 * ‖g ξ‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

private lemma plancherel_kin_le_energy {l E : ℝ} (s : LocalSchwartzSolution l) {t : ℝ}
    (uS : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) (huS : s.u t = (uS : EuclideanSpace ℝ (Fin 3) → ℂ))
    (hE : energy (s.u t) ≤ (6 / 5) * E) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ (12 / 5) * E := by
  let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
  have h9 : ∀ j : Fin 3, Integrable (fun x : EuclideanSpace ℝ (Fin 3) => ‖fderiv ℝ (uS : EuclideanSpace ℝ (Fin 3) → ℂ) x (e j)‖ ^ 2) volume := fun j =>
    ((LineDeriv.lineDerivOp (e j) uS).memLp 2 volume).norm.integrable_sq
  have h6 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) => ‖(uS : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 6) volume := by
    have hm := uS.memLp (6 : ℝ≥0∞) volume
    have h1 := hm.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h1
  have hgrad : ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (uS : EuclideanSpace ℝ (Fin 3) → ℂ) x (e j)‖ ^ 2 ≤ (12 / 5) * E := by
    have hle : ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (uS : EuclideanSpace ℝ (Fin 3) → ℂ) x (e j)‖ ^ 2 ≤ 2 * energy (s.u t) := by
      rw [← integral_finset_sum Finset.univ fun j _ => h9 j, NLSCritical.energy, ← integral_const_mul]
      have heq : (fun x => 2 * ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) x (e j)‖ ^ 2) + (1 / 6 : ℝ) * ‖s.u t x‖ ^ 6)) =
          fun x => 2 * ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (uS : EuclideanSpace ℝ (Fin 3) → ℂ) x (e j)‖ ^ 2) + (1 / 6 : ℝ) * ‖(uS : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 6) := by
        ext x; rw [huS]
      rw [heq]
      refine integral_mono (integrable_finset_sum Finset.univ fun j _ => h9 j)
        ((((integrable_finset_sum Finset.univ fun j _ => h9 j).const_mul (1 / 2)).add (h6.const_mul (1 / 6))).const_mul 2) fun x => ?_
      have hnn : 0 ≤ ‖(uS : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 6 := by positivity
      dsimp only; linarith only [hnn]
    linarith
  have hpl : ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (uS : EuclideanSpace ℝ (Fin 3) → ℂ) x (e j)‖ ^ 2 =
      (4 * Real.pi ^ 2) * ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ 2 * ‖fourier (uS : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2 := by
    have hint_j : ∀ j : Fin 3, Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => (ξ j) ^ 2 * ‖fourier (uS : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2) volume := fun j => by
      refine (freq_kin_int uS).mono' ?_ (ae_of_all _ fun ξ => ?_)
      · rw [← SchwartzMap.fourier_coe uS]
        exact (((PiLp.continuous_apply 2 _ j).pow 2).mul ((fourier uS).continuous.norm.pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]) (sq_nonneg _)
    have hterm : ∀ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (uS : EuclideanSpace ℝ (Fin 3) → ℂ) x (e j)‖ ^ 2 =
        (4 * Real.pi ^ 2) * ∫ ξ : EuclideanSpace ℝ (Fin 3), (ξ j) ^ 2 * ‖fourier (uS : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2 := fun j => by
      let df := LineDeriv.lineDerivOp (e j) uS
      have hL2 : ∫ x, ‖(df : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 2 = ∫ ξ, ‖fourier (df : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2 := by
        simpa [SchwartzMap.fourier_coe] using (SchwartzMap.integral_norm_sq_fourier df).symm
      change ∫ x, ‖(df : EuclideanSpace ℝ (Fin 3) → ℂ) x‖ ^ 2 = _
      rw [hL2]
      have hfun : (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖fourier (df : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2) =
          fun ξ => (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖fourier (uS : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2) := by
        ext ξ
        have h := congr_arg (fun g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ => g ξ) (SchwartzMap.fourier_lineDerivOp_eq uS (e j))
        have h1 : (fourier df : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) ξ = fourier (df : EuclideanSpace ℝ (Fin 3) → ℂ) ξ :=
          congrFun (SchwartzMap.fourier_coe df) ξ
        have h2 : (inner ℝ ξ (e j) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
        have htemp : Function.HasTemperateGrowth (fun y : EuclideanSpace ℝ (Fin 3) => inner ℝ y (e j)) :=
          ((innerSL ℝ).flip (e j)).hasTemperateGrowth
        rw [← h1, h]; simp only [SchwartzMap.smul_apply, smul_eq_mul]
        rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe uS) ξ, Complex.real_smul,
          norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_I,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Real.norm_eq_abs, mul_one, mul_pow, mul_pow, mul_pow, sq_abs]; ring
      rw [hfun, integral_const_mul]
    simp_rw [hterm]; rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun j _ => hint_j j]
    congr 1; congr 1; ext ξ; rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [huS]
  have h4pi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hnn : 0 ≤ ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ 2 * ‖fourier (uS : EuclideanSpace ℝ (Fin 3) → ℂ) ξ‖ ^ 2 := integral_nonneg fun _ => by positivity
  nlinarith

private lemma rpow_half_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) := by
  have hsq : ((x + y) ^ (1 / 2 : ℝ)) ^ 2 ≤ (x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (add_nonneg hx hy), show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      add_sq, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx, ← Real.rpow_natCast (y ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hy,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
    have hnn : 0 ≤ 2 * x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := by positivity
    linarith
  nlinarith [Real.rpow_nonneg (add_nonneg hx hy) (1 / 2 : ℝ), Real.rpow_nonneg hx (1 / 2 : ℝ), Real.rpow_nonneg hy (1 / 2 : ℝ)]

private lemma norm_sq_add_le_w {α : ℝ} (hα : 0 < α) (u v : ℂ) :
    ‖u‖ ^ 2 ≤ (1 + α) * ‖v‖ ^ 2 + (1 + α⁻¹) * ‖v - u‖ ^ 2 := by
  have htri : ‖u‖ ≤ ‖v‖ + ‖v - u‖ := by have h := norm_sub_le v (v - u); rwa [sub_sub_cancel] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg u) htri 2
  have hdiv : 2 * ‖v‖ * ‖v - u‖ ≤ α * ‖v‖ ^ 2 + α⁻¹ * ‖v - u‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (show 2 * α * ‖v‖ * ‖v - u‖ ≤ α ^ 2 * ‖v‖ ^ 2 + ‖v - u‖ ^ 2 by nlinarith [sq_nonneg (α * ‖v‖ - ‖v - u‖)]) (inv_nonneg.mpr hα.le)
    have heq1 : α⁻¹ * (2 * α * ‖v‖ * ‖v - u‖) = 2 * ‖v‖ * ‖v - u‖ := by field_simp [hα.ne']
    have heq2 : α⁻¹ * (α ^ 2 * ‖v‖ ^ 2 + ‖v - u‖ ^ 2) = α * ‖v‖ ^ 2 + α⁻¹ * ‖v - u‖ ^ 2 := by field_simp [hα.ne']
    linarith
  nlinarith

set_option maxHeartbeats 1200000 in
private lemma kv_lemma_4_1 (h1 : H1) (h4 : H4) :
    let R3 := EuclideanSpace ℝ (Fin 3); let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
    let φ (ξ : R3) := Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
    let Pdy (k : ℤ) (g : R3 → ℂ) := fourierInv (fun ξ => ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
    ∀ E K₁ C_L : ℝ, 0 < E → 0 < K₁ → 0 < C_L → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) → ∀ k₀ : ℕ,
    ∀ T : ℕ → ℝ, T 0 = 0 → StrictMono T → ∀ uhat : ℝ → R3 → ℂ, ∀ l τ : ℕ → ℝ, ∀ s : ∀ k, LocalSchwartzSolution (l k), ∀ N : ℕ → ℝ → ℝ,
    (∀ t, AEStronglyMeasurable (uhat t) volume ∧ Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2)) →
    (∀ k, 0 < l k ∧ -(l k) ≤ τ k ∧ energy ((s k).u 0) ≤ (6 / 5) * E) →
    (∀ k, ∀ t ∈ Icc (-(l k)) (l k), energy ((s k).u t) = energy ((s k).u 0)) →
    (∀ m k : ℕ, m ≤ k → τ k + T m ≤ l k ∧ ContinuousOn (N k) (Icc 0 (T m)) ∧
      (∀ t ∈ Icc 0 (T m), 1 ≤ N k t) ∧ (m + 1 : ℝ) ≤ N k (T m) ∧ ∫ t in Icc 0 (T m), (N k t)⁻¹ ≤ K₁ ∧
      (∀ η ≥ ((k + 1 : ℝ))⁻¹, ∀ t ∈ Icc 0 (T m), ∫ ξ in {ξ | ‖ξ‖ ≤ N k t / R η ∨ R η * N k t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 ≤ η)) →
    (∀ m k : ℕ, 1 ≤ m → max m k₀ ≤ k → ∀ n : ℤ,
      (∀ S : Finset ℤ, (∀ j ∈ S, j ≤ n) → ∑ j ∈ S, ∑ r, ∫ t in Icc (τ k) (τ k + T m), (∫ y, ‖fderiv ℝ (Pdy j ((s k).u t)) y (e r)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K₁)) ∧
      (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ j ∈ S, n ≤ j) → ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc (τ k) (τ k + T m), S.sup' hS (fun j => ((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ) * (∫ y, ‖Pdy j ((s k).u t) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤ C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K₁))) →
    (∀ m : ℕ, ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ∈ Icc 0 (T m), ∫ ξ, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ ε) →
    ∃ C_M > (0 : ℝ), ∀ m : ℕ,
      (∀ t ∈ Icc 0 (T m), Integrable (fun ξ => ‖uhat t ξ‖ ^ 2) ∧ ∫ ξ, ‖uhat t ξ‖ ^ 2 ≤ C_M) ∧
      ∫ ξ, ‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2 ≤ 3 * E ∧
      (∀ η > (0 : ℝ), ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ (m + 1 : ℝ) / R η}, ‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2 ≤ η) := by
  intro R3 e φ Pdy E K₁ C_L hE hK₁ hC_L R hR k₀ T hT0 hTmono uhat l τ s N huhat hEk hEcon hmk hlts hconv
  obtain ⟨C_N, hCN, hdec⟩ := h1 E K₁ C_L hE hK₁ hC_L
  obtain ⟨C_S, hCS, hstr⟩ := h4
  -- Choose small `η₀` so `(C_S + C_S^(1/2)) * (C_N * η₀)^(1/2) ≤ 1 / 2`
  set K_abs : ℝ := (C_S + C_S ^ (1 / 2 : ℝ)) * C_N ^ (1 / 2 : ℝ) + 1
  have hKabs : 0 < K_abs := by positivity
  set η₀ : ℝ := (2 * K_abs)⁻¹ ^ 2
  have hη₀ : 0 < η₀ := by positivity
  have hη₀_rt : η₀ ^ (1 / 2 : ℝ) = (2 * K_abs)⁻¹ := by
    dsimp only [η₀]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hRη₀ : 1 ≤ R η₀ := hR η₀ hη₀
  set C_low : ℝ := 4 + 2 * (C_S + C_S ^ (1 / 2 : ℝ)) * (1 + C_N * (R η₀ + η₀ ^ 2 + 1)) ^ (1 / 2 : ℝ)
  have hClow : 0 < C_low := by positivity
  -- Part A: Uniform annular L^2 mass bound via H1 + H4 bootstrap!
  have hann : ∀ (m₀ : ℕ) (n : ℤ), n ≤ -1 → ∃ K_n : ℕ, ∀ k ≥ K_n, ∀ t ∈ Icc 0 (T m₀),
      ∫ ξ : R3, (φ ξ - φ ((((2 : ℝ) ^ n) / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 ≤ C_low ^ 2 := by
    intro m₀ n hn
    set N_n : ℝ := (2 : ℝ) ^ n
    have hNn : 0 < N_n := by positivity
    have hNn_half : N_n ≤ 1 / 2 := by
      have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hn; norm_num at this; exact this
    have hNn1 : N_n < 1 := by linarith
    set η_bd : ℝ := N_n ^ 2
    have hηbd : 0 < η_bd := by positivity
    have hRηbd : 1 ≤ R η_bd := hR η_bd hηbd
    set M : ℕ := max (max m₀ 1) (Nat.ceil (2 * R η_bd))
    have hm₀M : m₀ ≤ M := (le_max_left m₀ 1).trans (le_max_left _ _)
    have h1M : 1 ≤ M := (le_max_right m₀ 1).trans (le_max_left _ _)
    have hRM : 2 * R η_bd ≤ (M : ℝ) + 1 := by
      have h1' : 2 * R η_bd ≤ (Nat.ceil (2 * R η_bd) : ℝ) := Nat.le_ceil _
      have h2' : (Nat.ceil (2 * R η_bd) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    set K_n : ℕ := max (max M k₀) (Nat.ceil (max η₀⁻¹ η_bd⁻¹))
    refine ⟨K_n, fun k hk => ?_⟩
    have hMk : M ≤ k := (le_max_left M k₀).trans ((le_max_left _ _).trans hk)
    have hmax_k : max M k₀ ≤ k := (le_max_left _ _).trans hk
    have hη₀_ge : ((k + 1 : ℝ))⁻¹ ≤ η₀ := by
      have h1' : η₀⁻¹ ≤ (k : ℝ) := (le_max_left η₀⁻¹ η_bd⁻¹).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk)))
      have h2' := inv_anti₀ (inv_pos.mpr hη₀) (show η₀⁻¹ ≤ (k + 1 : ℝ) by linarith)
      rwa [inv_inv] at h2'
    have hηbd_ge : ((k + 1 : ℝ))⁻¹ ≤ η_bd := by
      have h1' : η_bd⁻¹ ≤ (k : ℝ) := (le_max_right η₀⁻¹ η_bd⁻¹).trans
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hk)))
      have h2' := inv_anti₀ (inv_pos.mpr hηbd) (show η_bd⁻¹ ≤ (k + 1 : ℝ) by linarith)
      rwa [inv_inv] at h2'
    obtain ⟨hlk, hτl, hE0⟩ := hEk k
    obtain ⟨hbl, hNcont, hNge1, hNTM, hNint, htight⟩ := hmk M k hMk
    have hTM_pos : 0 < T M := by rw [← hT0]; exact hTmono (by omega : 0 < M)
    have hTm₀_le : T m₀ ≤ T M := hTmono.monotone hm₀M
    set a : ℝ := τ k; set b : ℝ := τ k + T M; set I : Set ℝ := Icc a b
    have hab : a < b := by dsimp only [a, b]; linarith
    have hba : b - a = T M := by dsimp only [a, b]; ring
    have hIsub : I ⊆ Icc (-(l k)) (l k) := Icc_subset_Icc hτl hbl
    -- Define `X₁`, `X₂sq`, `X₂`
    set S_X1 : Set ℝ := { r : ℝ | ∃ t ∈ I, r = (∫ ξ : R3, (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u t) ξ‖ ^ 2) ^ (1 / 2 : ℝ) }
    have hSX1_ne : S_X1.Nonempty := ⟨_, a, left_mem_Icc.mpr hab.le, rfl⟩
    have hSX1_bdd : BddAbove S_X1 := by
      refine ⟨2 * N_n⁻¹ * (3 * E) ^ (1 / 2 : ℝ), ?_⟩
      rintro r ⟨t, ht, rfl⟩
      obtain ⟨uS, huS⟩ := (s k).schwartz t (hIsub ht)
      have hkin_t : ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s k).u t) ξ‖ ^ 2 ≤ 3 * E :=
        (plancherel_kin_le_energy (s k) uS huS (by rw [hEcon k t (hIsub ht)]; exact hE0)).trans (by linarith)
      have hm_cont : Continuous (fun ξ : R3 => φ ξ - φ ((N_n / 2)⁻¹ • ξ)) := by
        have hc1 : Continuous (fun ξ : R3 => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)) :=
          Real.smoothTransition.continuous.comp (((continuous_const.sub (continuous_norm.pow 2)).div_const 3))
        exact hc1.sub (hc1.comp (continuous_const_smul _))
      have hint_m : Integrable (fun ξ : R3 => (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u t) ξ‖ ^ 2) volume := by
        rw [huS]
        have hF2 : Integrable (fun ξ : R3 => ‖fourier (uS : R3 → ℂ) ξ‖ ^ 2) volume := by
          have hm := (fourier uS).memLp 2 volume
          simpa [SchwartzMap.fourier_coe] using hm.norm.integrable_sq
        refine hF2.mono' ((hm_cont.pow 2).mul (by rw [← SchwartzMap.fourier_coe uS]; exact (fourier uS).continuous.norm.pow 2)).aestronglyMeasurable
          (ae_of_all _ fun ξ => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hm1 : (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 ≤ 1 := by
          have := mA_abs_le_one (r := N_n) ξ; rw [← sq_abs]; nlinarith [abs_nonneg (φ ξ - φ ((N_n / 2)⁻¹ • ξ))]
        nlinarith [sq_nonneg ‖fourier (uS : R3 → ℂ) ξ‖]
      have hle : ∫ ξ : R3, (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u t) ξ‖ ^ 2 ≤ (4 * N_n⁻¹ ^ 2) * (3 * E) := by
        have hfk : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u t) ξ‖ ^ 2) volume := by rw [huS]; exact freq_kin_int uS
        refine (integral_mono hint_m (hfk.const_mul (4 * N_n⁻¹ ^ 2)) fun ξ => ?_).trans (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hkin_t (by positivity))
        by_cases hlo : ‖ξ‖ ≤ N_n / 2
        · rw [mA_eq_zero_of_le hNn hNn1 hlo]; simp; positivity
        · push_neg at hlo
          have hm1 : (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 ≤ 1 := by
            have := mA_abs_le_one (r := N_n) ξ; rw [← sq_abs]; nlinarith [abs_nonneg (φ ξ - φ ((N_n / 2)⁻¹ • ξ))]
          have hξ2 : 1 ≤ 4 * N_n⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
            have h2' := pow_le_pow_left₀ hNn.le (show N_n ≤ 2 * ‖ξ‖ by linarith) 2
            rw [mul_pow] at h2'
            have h3' := mul_le_mul_of_nonneg_left h2' (sq_nonneg N_n⁻¹)
            have h4' : N_n⁻¹ ^ 2 * N_n ^ 2 = 1 := by field_simp [hNn.ne']
            linarith
          calc (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u t) ξ‖ ^ 2
              ≤ 1 * ‖fourier ((s k).u t) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
            _ ≤ (4 * N_n⁻¹ ^ 2 * ‖ξ‖ ^ 2) * ‖fourier ((s k).u t) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hξ2 (sq_nonneg _)
            _ = 4 * N_n⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖fourier ((s k).u t) ξ‖ ^ 2) := by ring
      refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hle (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity), show 4 * N_n⁻¹ ^ 2 = (2 * N_n⁻¹) ^ (2 : ℕ) by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    set X₁ : ℝ := sSup S_X1
    have hX1_nn : 0 ≤ X₁ := le_trans (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
      (le_csSup hSX1_bdd ⟨a, left_mem_Icc.mpr hab.le, rfl⟩)
    have hX1_ge : ∀ t ∈ I, (∫ ξ : R3, (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u t) ξ‖ ^ 2) ^ (1 / 2 : ℝ) ≤ X₁ :=
      fun t ht => le_csSup hSX1_bdd ⟨t, ht, rfl⟩
    set S_X2 : Set ℝ := { r : ℝ | ∃ S : Finset ℤ, (∀ j ∈ S, j ≤ n) ∧
      r = ∑ j ∈ S, ∑ c : Fin 3, ∫ t in I, (∫ y : R3, ‖fderiv ℝ (Pdy j ((s k).u t)) y (e c)‖ ^ 6) ^ (1 / 3 : ℝ) }
    have hSX2_ne : S_X2.Nonempty := ⟨0, ∅, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
    have hSX2_bdd : BddAbove S_X2 := ⟨C_L * (1 + N_n ^ 3 * K₁), by rintro r ⟨S, hSn, rfl⟩; exact (hlts M k h1M hmax_k n).1 S hSn⟩
    set X₂sq : ℝ := sSup S_X2
    have hX2sq_nn : 0 ≤ X₂sq := le_csSup hSX2_bdd ⟨∅, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
    set X₂ : ℝ := N_n⁻¹ * X₂sq ^ (1 / 2 : ℝ)
    have hX2_nn : 0 ≤ X₂ := by positivity
    have hX2sq_eq : X₂sq = N_n ^ 2 * X₂ ^ 2 := by
      dsimp only [X₂]
      rw [mul_pow, ← Real.rpow_natCast (X₂sq ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hX2sq_nn,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]; field_simp [hNn.ne']
    -- Apply H1 to obtain `(FA, FB, G)` on `I = Icc a b`!
    obtain ⟨FA, FB, hFA_s, hFB_s, hFA_c, hFB_c, hFA_i, hFB_i, hFB_dom, hG_i, hFA_bd, hFB_bd, hG_bd⟩ :=
      hdec hlk hτl hab hbl hη₀ hRη₀ hX1_nn hX2sq_nn (s k) (N k) n hn
        (fun t ht => by rw [hEcon k t (hIsub ht)]; exact hE0)
        (by rwa [hba]) (by rw [hba]; exact hNge1) (by rw [hba]; exact hNint)
        (fun t ht => by
          rw [hba] at ht
          have hsub : {ξ : R3 | ‖ξ‖ ≤ N k t / R η₀} ⊆ {ξ : R3 | ‖ξ‖ ≤ N k t / R η₀ ∨ R η₀ * N k t ≤ ‖ξ‖} := fun _ h => Or.inl h
          obtain ⟨uS, huS⟩ := (s k).schwartz (a + t) (hIsub ⟨by linarith [ht.1], by linarith [ht.2, hba]⟩)
          have hfk : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (a + t)) ξ‖ ^ 2) volume := by rw [huS]; exact freq_kin_int uS
          exact (setIntegral_mono_set hfk.integrableOn (ae_of_all _ fun _ => by positivity) hsub.eventuallyLE).trans (htight η₀ hη₀_ge t ht))
        (fun S hS0 => by have h := (hlts M k h1M hmax_k 0).1 S hS0; simpa only [zpow_zero, one_pow, one_mul] using h)
        (fun S hSne hS0 => by have h := (hlts M k h1M hmax_k 0).2 S hSne hS0; simpa only [zpow_zero, one_pow, one_mul] using h)
        (fun t ht => by
          have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) (hX1_ge t ht) 2
          rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
            show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq)
        (fun S hSn => le_csSup hSX2_bdd ⟨S, hSn, rfl⟩)
    -- Apply H4 to `(s k, FA, FB)`!
    obtain ⟨hAnn_str, hBes_str⟩ := hstr hτl hab hbl (s k) FA FB hFA_s hFB_s hFA_c hFB_c hFA_i hFB_i hFB_dom hG_i n hn
    -- Boundary tightness at `b = τ k + T M` with `η_bd = N_n ^ 2`
    obtain ⟨uSb, huSb⟩ := (s k).schwartz b (hIsub (right_mem_Icc.mpr hab.le))
    have hfk_b : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u b) ξ‖ ^ 2) volume := by rw [huSb]; exact freq_kin_int uSb
    have hbd_2 : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u b) ξ‖ ^ 2 ≤ N_n ^ 2 := by
      have h2le : 2 ≤ N k (T M) / R η_bd := by rw [le_div_iff₀ (by positivity : (0 : ℝ) < R η_bd)]; linarith [hRM, hNTM]
      have hsub : {ξ : R3 | ‖ξ‖ ≤ 2} ⊆ {ξ : R3 | ‖ξ‖ ≤ N k (T M) / R η_bd ∨ R η_bd * N k (T M) ≤ ‖ξ‖} := fun _ h => Or.inl (h.trans h2le)
      exact (setIntegral_mono_set hfk_b.integrableOn (ae_of_all _ fun _ => by positivity) hsub.eventuallyLE).trans
        (htight η_bd hηbd_ge (T M) (right_mem_Icc.mpr hTM_pos.le))
    have hbd_ann : (∫ ξ : R3, (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u b) ξ‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 2 := by
      have hSm : MeasurableSet {ξ : R3 | ‖ξ‖ ≤ 2} := measurableSet_le continuous_norm.measurable measurable_const
      have hm_cont : Continuous (fun ξ : R3 => φ ξ - φ ((N_n / 2)⁻¹ • ξ)) := by
        have hc1 : Continuous (fun ξ : R3 => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)) :=
          Real.smoothTransition.continuous.comp (((continuous_const.sub (continuous_norm.pow 2)).div_const 3))
        exact hc1.sub (hc1.comp (continuous_const_smul _))
      have hint_m : Integrable (fun ξ : R3 => (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u b) ξ‖ ^ 2) volume := by
        rw [huSb]
        have hF2 : Integrable (fun ξ : R3 => ‖fourier (uSb : R3 → ℂ) ξ‖ ^ 2) volume := by
          simpa [SchwartzMap.fourier_coe] using ((fourier uSb).memLp 2 volume).norm.integrable_sq
        refine hF2.mono' ((hm_cont.pow 2).mul (by rw [← SchwartzMap.fourier_coe uSb]; exact (fourier uSb).continuous.norm.pow 2)).aestronglyMeasurable
          (ae_of_all _ fun ξ => ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hm1 : (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 ≤ 1 := by
          have := mA_abs_le_one (r := N_n) ξ; rw [← sq_abs]; nlinarith [abs_nonneg (φ ξ - φ ((N_n / 2)⁻¹ • ξ))]
        nlinarith [sq_nonneg ‖fourier (uSb : R3 → ℂ) ξ‖]
      have hle4 : ∫ ξ : R3, (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u b) ξ‖ ^ 2 ≤ 4 := by
        have h1' := integral_mono hint_m ((hfk_b.indicator hSm).const_mul (4 * N_n⁻¹ ^ 2)) fun ξ => ?_
        · rw [integral_const_mul, integral_indicator hSm] at h1'
          exact h1'.trans ((mul_le_mul_of_nonneg_left hbd_2 (by positivity)).trans_eq (by field_simp [hNn.ne']))
        · by_cases hlo : ‖ξ‖ ≤ N_n / 2
          · rw [mA_eq_zero_of_le hNn hNn1 hlo]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
            exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
          · by_cases hhi : 2 ≤ ‖ξ‖
            · rw [mA_eq_zero_of_ge hNn hNn1 hhi]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
              exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
            · push Not at hlo hhi
              rw [Set.indicator_of_mem (show ξ ∈ {ξ : R3 | ‖ξ‖ ≤ 2} from hhi.le)]
              have hm1 : (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 ≤ 1 := by
                have := mA_abs_le_one (r := N_n) ξ; rw [← sq_abs]; nlinarith [abs_nonneg (φ ξ - φ ((N_n / 2)⁻¹ • ξ))]
              have hξ2 : 1 ≤ 4 * N_n⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
                have h2' := pow_le_pow_left₀ hNn.le (show N_n ≤ 2 * ‖ξ‖ by linarith) 2
                rw [mul_pow] at h2'
                have h3' := mul_le_mul_of_nonneg_left h2' (sq_nonneg N_n⁻¹)
                have h4' : N_n⁻¹ ^ 2 * N_n ^ 2 = 1 := by field_simp [hNn.ne']
                linarith
              calc (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u b) ξ‖ ^ 2
                  ≤ 1 * ‖fourier ((s k).u b) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
                _ ≤ (4 * N_n⁻¹ ^ 2 * ‖ξ‖ ^ 2) * ‖fourier ((s k).u b) ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hξ2 (sq_nonneg _)
                _ = 4 * N_n⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖fourier ((s k).u b) ξ‖ ^ 2) := by ring
      refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hle4 (by norm_num)).trans_eq ?_
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    -- Bootstrap for `X₁` and `X₂`!
    have hX1_boot : X₁ ≤ 2 + C_S * ((1 + C_N * (R η₀ + η₀ ^ 2 + 1)) ^ (1 / 2 : ℝ) +
        C_N ^ (1 / 2 : ℝ) * η₀ ^ (1 / 2 : ℝ) * X₁ + C_N ^ (1 / 2 : ℝ) * η₀ ^ (1 / 2 : ℝ) * X₂) := by
      refine csSup_le hSX1_ne ?_
      rintro r ⟨t₀, ht₀, rfl⟩
      have hst := hAnn_str t₀ ht₀
      have hG_cancel : N_n⁻¹ ^ 2 * (C_N * η₀ * X₂sq) = C_N * η₀ * X₂ ^ 2 := by rw [hX2sq_eq]; field_simp [hNn.ne']
      have hsum_le : (∫ t in I, (∫ x : R3, ‖FA t x‖) ^ 2) + (∫ t in I, (∫ x : R3, ‖FB t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) +
          N_n⁻¹ ^ 2 * ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (fun x => ((‖(s k).u t x‖ ^ 4 : ℝ) : ℂ) * (s k).u t x - FA t x - FB t x) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
          (1 + C_N * (R η₀ + η₀ ^ 2 + 1)) + C_N * η₀ * X₁ ^ 2 + C_N * η₀ * X₂ ^ 2 := by
        have h1' : ∫ t in I, (∫ x : R3, ‖FA t x‖) ^ 2 ≤ 1 + C_N * (R η₀ + η₀ ^ 2 + 1) := by linarith
        have h3' := (mul_le_mul_of_nonneg_left hG_bd (sq_nonneg N_n⁻¹)).trans_eq hG_cancel
        linarith
      have hrt := (Real.rpow_le_rpow (by
        have ha1 : 0 ≤ ∫ t in I, (∫ x : R3, ‖FA t x‖) ^ 2 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
        have ha2 : 0 ≤ ∫ t in I, (∫ x : R3, ‖FB t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) := setIntegral_nonneg measurableSet_Icc fun _ _ => Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
        have ha3 : 0 ≤ ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (fun x => ((‖(s k).u t x‖ ^ 4 : ℝ) : ℂ) * (s k).u t x - FA t x - FB t x) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) :=
          Finset.sum_nonneg fun _ _ => setIntegral_nonneg measurableSet_Icc fun _ _ => Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
        positivity) hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
        ((rpow_half_add_le (by positivity) (by positivity)).trans (add_le_add (rpow_half_add_le (by positivity) (by positivity)) le_rfl))
      have hr1 : (C_N * η₀ * X₁ ^ 2) ^ (1 / 2 : ℝ) = C_N ^ (1 / 2 : ℝ) * η₀ ^ (1 / 2 : ℝ) * X₁ := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow hCN.le hη₀.le,
          ← Real.rpow_natCast X₁ 2, ← Real.rpow_mul hX1_nn, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      have hr2 : (C_N * η₀ * X₂ ^ 2) ^ (1 / 2 : ℝ) = C_N ^ (1 / 2 : ℝ) * η₀ ^ (1 / 2 : ℝ) * X₂ := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow hCN.le hη₀.le,
          ← Real.rpow_natCast X₂ 2, ← Real.rpow_mul hX2_nn, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      rw [hr1, hr2] at hrt
      have hmul := mul_le_mul_of_nonneg_left hrt hCS.le
      linarith
    have hX2_boot : X₂ ≤ C_S ^ (1 / 2 : ℝ) * ((1 + C_N * (R η₀ + η₀ ^ 2 + 1)) ^ (1 / 2 : ℝ) +
        C_N ^ (1 / 2 : ℝ) * η₀ ^ (1 / 2 : ℝ) * X₁ + C_N ^ (1 / 2 : ℝ) * η₀ ^ (1 / 2 : ℝ) * X₂) := by
      have hX2sq_le : X₂sq ≤ N_n ^ 2 * (C_S * ((1 + C_N * (R η₀ + η₀ ^ 2 + 1)) + C_N * η₀ * X₁ ^ 2 + C_N * η₀ * X₂ ^ 2)) := by
        refine csSup_le hSX2_ne ?_
        rintro r ⟨S, hSn, rfl⟩
        have hbd_2n : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * N_n}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u b) ξ‖ ^ 2 ≤ N_n ^ 2 :=
          (setIntegral_mono_set hfk_b.integrableOn (ae_of_all _ fun _ => by positivity)
            (show {ξ : R3 | ‖ξ‖ ≤ 2 * N_n} ⊆ {ξ : R3 | ‖ξ‖ ≤ 2} from fun ξ (h : ‖ξ‖ ≤ 2 * N_n) => show ‖ξ‖ ≤ 2 by linarith).eventuallyLE).trans hbd_2
        have hN3_le : N_n ^ 3 ≤ N_n ^ 2 := by nlinarith [sq_nonneg N_n]
        have hFA_term : N_n ^ 3 * (∫ t in I, (∫ x : R3, ‖FA t x‖) ^ 2) ≤ N_n ^ 2 * (C_N * (R η₀ + η₀ ^ 2 + 1)) :=
          mul_le_mul hN3_le hFA_bd (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _) (sq_nonneg N_n)
        have hFB_term : N_n ^ 2 * (∫ t in I, (∫ x : R3, ‖FB t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤ N_n ^ 2 * (C_N * η₀ * X₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hFB_bd (sq_nonneg N_n)
        have hG_term : ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (fun x => ((‖(s k).u t x‖ ^ 4 : ℝ) : ℂ) * (s k).u t x - FA t x - FB t x) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
            N_n ^ 2 * (C_N * η₀ * X₂ ^ 2) := hG_bd.trans_eq (by rw [hX2sq_eq]; ring)
        have hsum4 : (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 2 * N_n}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u b) ξ‖ ^ 2) +
            N_n ^ 3 * (∫ t in I, (∫ x : R3, ‖FA t x‖) ^ 2) + N_n ^ 2 * (∫ t in I, (∫ x : R3, ‖FB t x‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) +
            ∑ j : Fin 3, ∫ t in I, (∫ x : R3, ‖fderiv ℝ (fun x => ((‖(s k).u t x‖ ^ 4 : ℝ) : ℂ) * (s k).u t x - FA t x - FB t x) x (e j)‖ ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) ≤
            N_n ^ 2 * ((1 + C_N * (R η₀ + η₀ ^ 2 + 1)) + C_N * η₀ * X₁ ^ 2 + C_N * η₀ * X₂ ^ 2) := by linarith
        refine (hBes_str S hSn).trans ((mul_le_mul_of_nonneg_left hsum4 hCS.le).trans_eq (by ring))
      have hX2_sq_le : X₂ ^ 2 ≤ C_S * ((1 + C_N * (R η₀ + η₀ ^ 2 + 1)) + C_N * η₀ * X₁ ^ 2 + C_N * η₀ * X₂ ^ 2) := by
        rw [hX2sq_eq] at hX2sq_le; exact le_of_mul_le_mul_left hX2sq_le (pow_pos hNn 2)
      have hrt := Real.rpow_le_rpow (sq_nonneg X₂) hX2_sq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      conv_lhs at hrt => rw [← Real.rpow_natCast X₂ 2, ← Real.rpow_mul hX2_nn, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      rw [Real.mul_rpow hCS.le (by positivity)] at hrt
      refine hrt.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine ((rpow_half_add_le (by positivity) (by positivity)).trans (add_le_add (rpow_half_add_le (by positivity) (by positivity)) le_rfl)).trans_eq ?_
      have hr1 : (C_N * η₀ * X₁ ^ 2) ^ (1 / 2 : ℝ) = C_N ^ (1 / 2 : ℝ) * η₀ ^ (1 / 2 : ℝ) * X₁ := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg X₁), Real.mul_rpow hCN.le hη₀.le,
          ← Real.rpow_natCast X₁ 2, ← Real.rpow_mul hX1_nn, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      have hr2 : (C_N * η₀ * X₂ ^ 2) ^ (1 / 2 : ℝ) = C_N ^ (1 / 2 : ℝ) * η₀ ^ (1 / 2 : ℝ) * X₂ := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg X₂), Real.mul_rpow hCN.le hη₀.le,
          ← Real.rpow_natCast X₂ 2, ← Real.rpow_mul hX2_nn, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      rw [hr1, hr2]
    have hcoef : (C_S + C_S ^ (1 / 2 : ℝ)) * C_N ^ (1 / 2 : ℝ) * η₀ ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
      rw [hη₀_rt]
      have h1' : (C_S + C_S ^ (1 / 2 : ℝ)) * C_N ^ (1 / 2 : ℝ) ≤ K_abs := by dsimp only [K_abs]; linarith
      exact (mul_le_mul_of_nonneg_right h1' (by positivity)).trans_eq (by field_simp [hKabs.ne'])
    have hX1_le_Clow : X₁ ≤ C_low := by
      have ha1 := mul_le_mul_of_nonneg_right hcoef hX1_nn
      have ha2 := mul_le_mul_of_nonneg_right hcoef hX2_nn
      dsimp only [C_low]; linarith
    intro t ht
    have ht_I : τ k + t ∈ I := ⟨by dsimp only [a]; linarith [ht.1], by dsimp only [b]; linarith [ht.2, hTm₀_le]⟩
    have h1' := (hX1_ge (τ k + t) ht_I).trans hX1_le_Clow
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) h1' 2
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
  -- Part B: Kinetic energy & tightness transfer to `uhat`
  have hdiff_int : ∀ (m k : ℕ) (t : ℝ), m ≤ k → t ∈ Icc 0 (T m) →
      Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) volume ∧
      Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) volume := fun m k t hle ht => by
    obtain ⟨_, hτl, _⟩ := hEk k
    have ht_dom : τ k + t ∈ Icc (-(l k)) (l k) := ⟨by linarith [ht.1], by linarith [ht.2, (hmk m k hle).1]⟩
    obtain ⟨uS, huS⟩ := (s k).schwartz (τ k + t) ht_dom
    have hFk : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) volume := by rw [huS]; exact freq_kin_int uS
    refine ⟨hFk, ?_⟩
    have hF_asm : AEStronglyMeasurable (fourier ((s k).u (τ k + t))) volume := by
      rw [huS, ← SchwartzMap.fourier_coe]; exact (fourier uS).continuous.aestronglyMeasurable
    refine ((hFk.const_mul 2).add ((huhat t).2.const_mul 2)).mono'
      ((continuous_norm.pow 2).aestronglyMeasurable.mul ((hF_asm.sub (huhat t).1).norm.pow 2)) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (fourier ((s k).u (τ k + t)) ξ) (uhat t ξ)) 2
    nlinarith [sq_nonneg (‖fourier ((s k).u (τ k + t)) ξ‖ - ‖uhat t ξ‖), sq_nonneg ‖ξ‖]
  have hkin : ∀ m : ℕ, ∀ t ∈ Icc 0 (T m), ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2 ≤ 3 * E := fun m t ht => by
    obtain ⟨K₀, hK₀⟩ := hconv m (E / 50) (by positivity)
    set k : ℕ := max m K₀
    obtain ⟨_, hτl, hE0⟩ := hEk k
    have ht_dom : τ k + t ∈ Icc (-(l k)) (l k) := ⟨by linarith [ht.1], by linarith [ht.2, (hmk m k (le_max_left _ _)).1]⟩
    obtain ⟨uS, huS⟩ := (s k).schwartz (τ k + t) ht_dom
    have hkin_k := plancherel_kin_le_energy (s k) uS huS (by rw [hEcon k _ ht_dom]; exact hE0)
    have hdi := hdiff_int m k t (le_max_left _ _) ht
    have hmono := integral_mono (huhat t).2 (Integrable.add (hdi.1.const_mul (6 / 5 : ℝ)) (hdi.2.const_mul 6)) fun ξ => by
      have h1' := norm_sq_add_le_w (α := 1 / 5) (by norm_num) (uhat t ξ) (fourier ((s k).u (τ k + t)) ξ)
      norm_num at h1'; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ‖ξ‖]
    have hadd_eq : ∫ ξ : R3, ((fun ξ => (6 / 5 : ℝ) * (‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2)) +
        fun ξ => (6 : ℝ) * (‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2)) ξ =
        (6 / 5 : ℝ) * (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) +
        (6 : ℝ) * (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) := by
      simp only [Pi.add_apply]; rw [integral_add (hdi.1.const_mul _) (hdi.2.const_mul _), integral_const_mul, integral_const_mul]
    rw [hadd_eq] at hmono
    linarith [hK₀ k (le_max_right _ _) t ht]
  have htight_u : ∀ m : ℕ, ∀ η > (0 : ℝ), ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ (m + 1 : ℝ) / R η}, ‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2 ≤ η := fun m η hη => by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set α : ℝ := δ / (2 * η); have hα : 0 < α := by positivity
    set ε_c : ℝ := δ / (2 * (1 + α⁻¹)); have hεc : 0 < ε_c := by positivity
    obtain ⟨K_c, hKc⟩ := hconv m ε_c hεc
    set k : ℕ := max (max m K_c) (Nat.ceil η⁻¹)
    have hmk_le : m ≤ k := (le_max_left m K_c).trans (le_max_left _ _)
    have hKc_le : K_c ≤ k := (le_max_right m K_c).trans (le_max_left _ _)
    have hη_ge : ((k + 1 : ℝ))⁻¹ ≤ η := by
      have h1' : η⁻¹ ≤ (k : ℝ) := (Nat.le_ceil η⁻¹).trans (Nat.cast_le.mpr (le_max_right _ _))
      have h2' := inv_anti₀ (inv_pos.mpr hη) (show η⁻¹ ≤ (k + 1 : ℝ) by linarith)
      rwa [inv_inv] at h2'
    have hTm_mem : T m ∈ Icc 0 (T m) := ⟨by rw [← hT0]; exact hTmono.monotone (Nat.zero_le m), le_rfl⟩
    have hdi := hdiff_int m k (T m) hmk_le hTm_mem
    set S_m : Set R3 := {ξ : R3 | ‖ξ‖ ≤ (m + 1 : ℝ) / R η}
    have hSm_meas : MeasurableSet S_m := measurableSet_le continuous_norm.measurable measurable_const
    have hmono := setIntegral_mono_on (huhat (T m)).2.integrableOn
      (IntegrableOn.add (hdi.1.integrableOn.const_mul (1 + α)) (hdi.2.integrableOn.const_mul (1 + α⁻¹))) hSm_meas fun ξ _ => by
      have h1' := norm_sq_add_le_w hα (uhat (T m) ξ) (fourier ((s k).u (τ k + T m)) ξ)
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ‖ξ‖]
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hdi.1.integrableOn.const_mul _) (hdi.2.integrableOn.const_mul _), integral_const_mul, integral_const_mul] at hmono
    have hsub : S_m ⊆ {ξ : R3 | ‖ξ‖ ≤ N k (T m) / R η ∨ R η * N k (T m) ≤ ‖ξ‖} := fun ξ hξ =>
      Or.inl (hξ.trans (div_le_div_of_nonneg_right (hmk m k hmk_le).2.2.2.1 (by have := hR η hη; linarith)))
    have h1' : ∫ ξ in S_m, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + T m)) ξ‖ ^ 2 ≤ η :=
      (setIntegral_mono_set hdi.1.integrableOn (ae_of_all _ fun _ => by positivity) hsub.eventuallyLE).trans
        ((hmk m k hmk_le).2.2.2.2.2 η hη_ge (T m) hTm_mem)
    have h2' : ∫ ξ in S_m, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + T m)) ξ - uhat (T m) ξ‖ ^ 2 ≤ ε_c :=
      (setIntegral_mono_set hdi.2.integrableOn (ae_of_all _ fun _ => by positivity) (subset_univ S_m).eventuallyLE).trans
        (by rw [Measure.restrict_univ]; exact hKc k hKc_le (T m) hTm_mem)
    have hcalc1 : (1 + α) * η = η + δ / 2 := by dsimp only [α]; field_simp [hη.ne']
    have hcalc2 : (1 + α⁻¹) * ε_c = δ / 2 := by
      dsimp only [ε_c]
      have hpos : (0 : ℝ) < 1 + α⁻¹ := by positivity
      field_simp [hpos.ne']
    have hstep1 := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 1 + α)
    have hstep2 := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ 1 + α⁻¹)
    linarith
  -- Part C: Finite L^2 mass transfer to `uhat` via monotone convergence on dyadic annuli
  refine ⟨2 * C_low ^ 2 + 2 + 3 * E, by positivity, fun m => ?_⟩
  have hTm_mem : T m ∈ Icc 0 (T m) := ⟨by rw [← hT0]; exact hTmono.monotone (Nat.zero_le m), le_rfl⟩
  refine ⟨fun t ht => ?_, hkin m (T m) hTm_mem, htight_u m⟩
  have hS_hi : MeasurableSet {ξ : R3 | (1 : ℝ) < ‖ξ‖} := measurableSet_lt measurable_const continuous_norm.measurable
  have hhi_li : ∫⁻ ξ in {ξ : R3 | (1 : ℝ) < ‖ξ‖}, ENNReal.ofReal (‖uhat t ξ‖ ^ 2) ≤ ENNReal.ofReal (3 * E) := by
    have h1' : ∫⁻ ξ in {ξ : R3 | (1 : ℝ) < ‖ξ‖}, ENNReal.ofReal (‖uhat t ξ‖ ^ 2) ≤
        ∫⁻ ξ : R3, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2) := by
      refine (lintegral_mono_ae (ae_restrict_of_forall_mem hS_hi fun ξ hξ => ENNReal.ofReal_le_ofReal ?_)).trans
        ((lintegral_mono_set (subset_univ _)).trans_eq (by rw [Measure.restrict_univ]))
      have := one_le_pow₀ (le_of_lt (show (1 : ℝ) < ‖ξ‖ from hξ)) (n := 2); nlinarith [sq_nonneg ‖uhat t ξ‖]
    rw [← ofReal_integral_eq_lintegral_ofReal (huhat t).2 (ae_of_all _ fun _ => by positivity)] at h1'
    exact h1'.trans (ENNReal.ofReal_le_ofReal (hkin m t ht))
  let A : ℕ → Set R3 := fun j => {ξ : R3 | (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 1}
  have hA_meas : ∀ j : ℕ, MeasurableSet (A j) := fun j =>
    (measurableSet_le measurable_const continuous_norm.measurable).inter (measurableSet_le continuous_norm.measurable measurable_const)
  have hA_bd : ∀ j : ℕ, ∫⁻ ξ in A j, ENNReal.ofReal (‖uhat t ξ‖ ^ 2) ≤ ENNReal.ofReal (2 * C_low ^ 2 + 2) := fun j => by
    set n : ℤ := -((j + 1 : ℕ) : ℤ); have hn : n ≤ -1 := by omega
    set N_n : ℝ := (2 : ℝ) ^ n; have hNn : 0 < N_n := by positivity
    have hNn1 : N_n < 1 := by have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hn; norm_num at this; linarith
    obtain ⟨K_n, hKn⟩ := hann m n hn
    obtain ⟨K_c, hKc⟩ := hconv m (N_n ^ 2) (by positivity)
    set k : ℕ := max (max m K_n) K_c
    have hmk_le : m ≤ k := (le_max_left m K_n).trans (le_max_left _ _)
    have hKn_le : K_n ≤ k := (le_max_right m K_n).trans (le_max_left _ _)
    have hKc_le : K_c ≤ k := le_max_right _ _
    have ht_dom : τ k + t ∈ Icc (-(l k)) (l k) := ⟨by linarith [ht.1, (hEk k).2.1], by linarith [ht.2, (hmk m k hmk_le).1]⟩
    obtain ⟨uS, huS⟩ := (s k).schwartz (τ k + t) ht_dom
    have hm_cont : Continuous (fun ξ : R3 => φ ξ - φ ((N_n / 2)⁻¹ • ξ)) := by
      have hc1 : Continuous (fun ξ : R3 => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)) :=
        Real.smoothTransition.continuous.comp (((continuous_const.sub (continuous_norm.pow 2)).div_const 3))
      exact hc1.sub (hc1.comp (continuous_const_smul _))
    have hF_int : Integrable (fun ξ : R3 => (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) volume := by
      rw [huS]
      have hF2 : Integrable (fun ξ : R3 => ‖fourier (uS : R3 → ℂ) ξ‖ ^ 2) volume := by
        simpa [SchwartzMap.fourier_coe] using ((fourier uS).memLp 2 volume).norm.integrable_sq
      refine hF2.mono' ((hm_cont.pow 2).mul (by rw [← SchwartzMap.fourier_coe uS]; exact (fourier uS).continuous.norm.pow 2)).aestronglyMeasurable
        (ae_of_all _ fun ξ => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hm1 : (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 ≤ 1 := by
        have := mA_abs_le_one (r := N_n) ξ; rw [← sq_abs]; nlinarith [abs_nonneg (φ ξ - φ ((N_n / 2)⁻¹ • ξ))]
      nlinarith [sq_nonneg ‖fourier (uS : R3 → ℂ) ξ‖]
    have hdi := (hdiff_int m k t hmk_le ht).2
    have hpt : ∀ ξ ∈ A j, ENNReal.ofReal (‖uhat t ξ‖ ^ 2) ≤
        ENNReal.ofReal (2 * ((φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2)) +
        ENNReal.ofReal (2 * N_n⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2)) := fun ξ hξ => by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1' := norm_sq_add_le_w (α := 1) one_pos (uhat t ξ) (fourier ((s k).u (τ k + t)) ξ)
      norm_num at h1'
      have hm1 : φ ξ - φ ((N_n / 2)⁻¹ • ξ) = 1 := mA_eq_one hNn hNn1 hξ.1 hξ.2
      have hξ2 : 1 ≤ N_n⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNn.le hξ.1 2) (sq_nonneg N_n⁻¹)
        have hc : N_n⁻¹ ^ 2 * N_n ^ 2 = 1 := by field_simp [hNn.ne']
        linarith
      rw [hm1, one_pow, one_mul]; nlinarith [sq_nonneg ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖]
    have hm_F : AEMeasurable (fun ξ : R3 => ENNReal.ofReal (2 * ((φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2))) (volume.restrict (A j)) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hF_int.const_mul 2).integrableOn.aestronglyMeasurable.aemeasurable
    calc ∫⁻ ξ in A j, ENNReal.ofReal (‖uhat t ξ‖ ^ 2)
        ≤ ∫⁻ ξ in A j, (ENNReal.ofReal (2 * ((φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2)) +
            ENNReal.ofReal (2 * N_n⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2))) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem (hA_meas j) hpt)
      _ = (∫⁻ ξ in A j, ENNReal.ofReal (2 * ((φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2))) +
          (∫⁻ ξ in A j, ENNReal.ofReal (2 * N_n⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2))) :=
          lintegral_add_left' hm_F _
      _ ≤ (∫⁻ ξ : R3, ENNReal.ofReal (2 * ((φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2))) +
          (∫⁻ ξ : R3, ENNReal.ofReal (2 * N_n⁻¹ ^ 2 * (‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2))) :=
          add_le_add ((lintegral_mono_set (subset_univ _)).trans_eq (by rw [Measure.restrict_univ]))
            ((lintegral_mono_set (subset_univ _)).trans_eq (by rw [Measure.restrict_univ]))
      _ = ENNReal.ofReal (2 * ∫ ξ : R3, (φ ξ - φ ((N_n / 2)⁻¹ • ξ)) ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2) +
          ENNReal.ofReal (2 * N_n⁻¹ ^ 2 * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2) := by
          rw [← integral_const_mul, ← integral_const_mul,
            ofReal_integral_eq_lintegral_ofReal (hF_int.const_mul 2) (ae_of_all _ fun _ => by positivity),
            ofReal_integral_eq_lintegral_ofReal (hdi.const_mul _) (ae_of_all _ fun _ => by positivity)]
      _ ≤ ENNReal.ofReal (2 * C_low ^ 2) + ENNReal.ofReal 2 :=
          add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hKn k hKn_le t ht) (by norm_num)))
            (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hKc k hKc_le t ht) (by positivity)).trans_eq (by field_simp [hNn.ne'])))
      _ = ENNReal.ofReal (2 * C_low ^ 2 + 2) := by rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
  have hlo_li : ∫⁻ ξ in {ξ : R3 | ‖ξ‖ ≤ (1 : ℝ)}, ENNReal.ofReal (‖uhat t ξ‖ ^ 2) ≤ ENNReal.ofReal (2 * C_low ^ 2 + 2) := by
    have hU : (⋃ j : ℕ, A j) = {ξ : R3 | 0 < ‖ξ‖ ∧ ‖ξ‖ ≤ 1} := by
      ext ξ; simp only [Set.mem_iUnion, A, mem_setOf_eq]
      constructor
      · rintro ⟨j, hlo, hhi⟩; exact ⟨lt_of_lt_of_le (by positivity) hlo, hhi⟩
      · rintro ⟨hpos, hhi⟩
        obtain ⟨j, hj⟩ := exists_nat_gt ‖ξ‖⁻¹
        refine ⟨j, ?_, hhi⟩
        have h2j : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by have := Nat.lt_two_pow_self (n := j + 1); exact_mod_cast this.le
        rw [show (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (j + 1))⁻¹ by rw [zpow_neg, zpow_natCast],
          inv_le_iff_one_le_mul₀ (by positivity)]
        have h1' : 1 ≤ ((j + 1 : ℕ) : ℝ) * ‖ξ‖ := by
          have := (inv_lt_iff_one_lt_mul₀ hpos).mp (show ‖ξ‖⁻¹ < ((j + 1 : ℕ) : ℝ) by push_cast; linarith); linarith
        nlinarith [norm_nonneg ξ]
    have hae_eq : (volume.restrict {ξ : R3 | ‖ξ‖ ≤ (1 : ℝ)}) = volume.restrict (⋃ j : ℕ, A j) := by
      rw [hU]; refine Measure.restrict_congr_set ?_
      change ∀ᵐ ξ : R3 ∂volume, (ξ ∈ {ξ : R3 | ‖ξ‖ ≤ (1 : ℝ)}) = (ξ ∈ {ξ : R3 | 0 < ‖ξ‖ ∧ ‖ξ‖ ≤ 1})
      rw [ae_iff]
      refine measure_mono_null (t := ({0} : Set R3)) (fun ξ hξ => ?_) (by simp)
      simp only [mem_setOf_eq, Set.mem_singleton_iff] at hξ ⊢
      by_contra hne; exact hξ (propext ⟨fun h => ⟨norm_pos_iff.mpr hne, h⟩, fun h => h.2⟩)
    rw [hae_eq]
    have hmono_ind : ∀ ξ : R3, Monotone (fun j : ℕ => (A j).indicator (fun ξ => ENNReal.ofReal (‖uhat t ξ‖ ^ 2)) ξ) := fun ξ j₁ j₂ hj => by
      dsimp only
      by_cases h1' : ξ ∈ A j₁
      · have h2' : ξ ∈ A j₂ := ⟨le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) h1'.1, h1'.2⟩
        rw [Set.indicator_of_mem h1', Set.indicator_of_mem h2']
      · rw [Set.indicator_of_notMem h1']; exact zero_le
    have hsup_eq : (⋃ j : ℕ, A j).indicator (fun ξ => ENNReal.ofReal (‖uhat t ξ‖ ^ 2)) =
        fun ξ => ⨆ j : ℕ, (A j).indicator (fun ξ => ENNReal.ofReal (‖uhat t ξ‖ ^ 2)) ξ := by
      ext ξ; by_cases hmem : ξ ∈ ⋃ j : ℕ, A j
      · rw [Set.indicator_of_mem hmem]; obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hmem
        refine le_antisymm (le_iSup_of_le j₀ (by rw [Set.indicator_of_mem hj₀])) (iSup_le fun j => ?_)
        by_cases hj : ξ ∈ A j
        · rw [Set.indicator_of_mem hj]
        · rw [Set.indicator_of_notMem hj]; exact zero_le
      · rw [Set.indicator_of_notMem hmem]
        exact le_antisymm zero_le (iSup_le fun j => by rw [Set.indicator_of_notMem (fun hj => hmem (Set.mem_iUnion.mpr ⟨j, hj⟩))])
    have haem_u : AEMeasurable (fun ξ : R3 => ENNReal.ofReal (‖uhat t ξ‖ ^ 2)) volume :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((huhat t).1.norm.pow 2).aemeasurable
    rw [← lintegral_indicator (MeasurableSet.iUnion hA_meas), hsup_eq,
      lintegral_iSup' (fun j => haem_u.indicator (hA_meas j)) (ae_of_all _ hmono_ind)]
    exact iSup_le fun j => by rw [lintegral_indicator (hA_meas j)]; exact hA_bd j
  have htot_li : ∫⁻ ξ : R3, ENNReal.ofReal (‖uhat t ξ‖ ^ 2) ≤ ENNReal.ofReal (2 * C_low ^ 2 + 2 + 3 * E) := by
    have hunion : (univ : Set R3) = {ξ : R3 | ‖ξ‖ ≤ (1 : ℝ)} ∪ {ξ : R3 | (1 : ℝ) < ‖ξ‖} := by
      ext ξ; simp only [mem_univ, mem_union, mem_setOf_eq, true_iff]; exact le_or_gt ‖ξ‖ 1
    have hdisj : Disjoint {ξ : R3 | ‖ξ‖ ≤ (1 : ℝ)} {ξ : R3 | (1 : ℝ) < ‖ξ‖} :=
      Set.disjoint_left.mpr fun _ h1' h2' => not_lt.mpr (show ‖_‖ ≤ 1 from h1') (show 1 < ‖_‖ from h2')
    calc ∫⁻ ξ : R3, ENNReal.ofReal (‖uhat t ξ‖ ^ 2)
        = ∫⁻ ξ in (univ : Set R3), ENNReal.ofReal (‖uhat t ξ‖ ^ 2) := by rw [Measure.restrict_univ]
      _ = (∫⁻ ξ in {ξ : R3 | ‖ξ‖ ≤ (1 : ℝ)}, ENNReal.ofReal (‖uhat t ξ‖ ^ 2)) +
          (∫⁻ ξ in {ξ : R3 | (1 : ℝ) < ‖ξ‖}, ENNReal.ofReal (‖uhat t ξ‖ ^ 2)) := by rw [hunion, lintegral_union hS_hi hdisj]
      _ ≤ ENNReal.ofReal (2 * C_low ^ 2 + 2) + ENNReal.ofReal (3 * E) := add_le_add hlo_li hhi_li
      _ = ENNReal.ofReal (2 * C_low ^ 2 + 2 + 3 * E) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hint : Integrable (fun ξ : R3 => ‖uhat t ξ‖ ^ 2) volume := by
    refine ⟨(huhat t).1.norm.pow 2, ?_⟩; unfold HasFiniteIntegral
    have heq : ∫⁻ ξ : R3, ‖‖uhat t ξ‖ ^ 2‖ₑ = ∫⁻ ξ : R3, ENNReal.ofReal (‖uhat t ξ‖ ^ 2) :=
      lintegral_congr fun ξ => by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    rw [heq]; exact lt_of_le_of_lt htot_li ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
  exact htot_li

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 E K₁ c_cut δ C_L hE hK₁ hc_cut hδ hC_L R hR k₀ T hT0 hTmono uhat l τ s N huhat hEk hEcon hmk hlts hconv hmass
  obtain ⟨C_M, hCM, h1_res⟩ := kv_lemma_4_1 h1 h4 E K₁ C_L hE hK₁ hC_L R hR k₀ T hT0 hTmono uhat l τ s N huhat hEk hEcon hmk hlts hconv
  have h2_res := h2 E C_M hE hCM T hT0 hTmono uhat l τ s huhat hEk hEcon (fun m k hle => (hmk m k hle).1) hconv
    (fun m => (h1_res m).1)
  obtain ⟨C_0, hC0, h3_res⟩ := h3 E K₁ C_L C_M hE hK₁ hC_L hCM R hR k₀ T hT0 hTmono uhat l τ s N
    huhat hEk hEcon hmk hlts hconv (fun m => (h1_res m).1)
  -- Choose r ∈ (0, 1] with C_0 * r ≤ δ / 4
  set r : ℝ := min 1 (δ / (4 * C_0))
  have hr_pos : 0 < r := lt_min one_pos (div_pos hδ (by positivity))
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hC0r : C_0 * r ≤ δ / 4 := by
    have h1' : r ≤ δ / (4 * C_0) := min_le_right _ _
    have h2' : C_0 * (δ / (4 * C_0)) = δ / 4 := by field_simp [hC0.ne']
    nlinarith only [h1', h2', hC0]
  -- Choose η > 0 with η / r^2 = δ / 4
  set η : ℝ := δ * r ^ 2 / 4
  have hη_pos : 0 < η := by positivity
  have hRη_pos : 0 < R η := lt_of_lt_of_le one_pos (hR η hη_pos)
  -- Choose m large enough that (m + 1) / R η > r and 3 * E / ((m + 1) / R η)^2 ≤ δ / 4
  set B : ℝ := max (r + 1) (Real.sqrt (12 * E / δ) + 1)
  obtain ⟨m, hm⟩ := exists_nat_gt (B * R η)
  set Λ : ℝ := (m + 1 : ℝ) / R η
  have hΛ_gt_B : B < Λ := by
    dsimp only [Λ]
    rw [lt_div_iff₀ hRη_pos]
    linarith only [hm]
  have hr_lt_Λ : r < Λ := lt_of_lt_of_le (by linarith only [le_max_left (r + 1) (Real.sqrt (12 * E / δ) + 1)]) hΛ_gt_B.le
  have hΛ_pos : 0 < Λ := hr_pos.trans hr_lt_Λ
  have h3E_le : 3 * E / Λ ^ 2 ≤ δ / 4 := by
    have hsq_lt : Real.sqrt (12 * E / δ) < Λ :=
      lt_of_lt_of_le (by linarith only [le_max_right (r + 1) (Real.sqrt (12 * E / δ) + 1)]) hΛ_gt_B.le
    have hsq_le : 12 * E / δ ≤ Λ ^ 2 := by
      have h1' : (Real.sqrt (12 * E / δ)) ^ 2 ≤ Λ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_lt.le 2
      rwa [Real.sq_sqrt (by positivity)] at h1'
    rw [div_le_iff₀ (by positivity : 0 < Λ ^ 2)]
    have hm1 := (div_le_iff₀ hδ).mp hsq_le
    linarith only [hm1]
  -- Lower bound: δ ≤ ∫ |uhat (T m)|^2
  have hTm_mem : ∀ n : ℕ, T n ∈ Icc 0 (T n) := fun n => ⟨by rw [← hT0]; exact hTmono.monotone (Nat.zero_le n), le_rfl⟩
  have hint0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖uhat 0 ξ‖ ^ 2) := by
    have h0 := ((h1_res 0).1 (T 0) (hTm_mem 0)).1; rwa [hT0] at h0
  have hlow_mass : δ ≤ ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖uhat (T m) ξ‖ ^ 2 := by
    rw [h2_res m]
    exact hmass.trans (setIntegral_le_integral hint0 (ae_of_all _ fun ξ => sq_nonneg _))
  -- Upper bound: split R^3 into {‖ξ‖ ≤ r} ∪ {r < ‖ξ‖ ≤ Λ} ∪ {Λ < ‖ξ‖}
  have hint_m : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖uhat (T m) ξ‖ ^ 2) := ((h1_res m).1 (T m) (hTm_mem m)).1
  have hint_kin : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => ‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2) := (huhat (T m)).2
  let A1 : Set (EuclideanSpace ℝ (Fin 3)) := {ξ | ‖ξ‖ ≤ r}
  let A2 : Set (EuclideanSpace ℝ (Fin 3)) := {ξ | r < ‖ξ‖ ∧ ‖ξ‖ ≤ Λ}
  let A3 : Set (EuclideanSpace ℝ (Fin 3)) := {ξ | Λ < ‖ξ‖}
  have hA1_m : MeasurableSet A1 := measurableSet_le continuous_norm.measurable measurable_const
  have hA2_m : MeasurableSet A2 := (measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hA3_m : MeasurableSet A3 := measurableSet_lt measurable_const continuous_norm.measurable
  have huniv : (univ : Set (EuclideanSpace ℝ (Fin 3))) = (A1 ∪ A2) ∪ A3 := by
    ext ξ; simp only [mem_univ, mem_union, mem_setOf_eq, true_iff, A1, A2, A3]
    by_cases h1' : ‖ξ‖ ≤ r
    · exact Or.inl (Or.inl h1')
    · by_cases h2' : ‖ξ‖ ≤ Λ
      · exact Or.inl (Or.inr ⟨lt_of_not_ge h1', h2'⟩)
      · exact Or.inr (lt_of_not_ge h2')
  have hdisj12 : Disjoint A1 A2 := Set.disjoint_left.mpr fun ξ h1' h2' => not_lt_of_ge h1' h2'.1
  have hdisj123 : Disjoint (A1 ∪ A2) A3 := Set.disjoint_left.mpr fun ξ h12 h3' => by
    rcases h12 with h1' | h2'
    · exact not_lt_of_ge (h1'.trans hr_lt_Λ.le) h3'
    · exact not_lt_of_ge h2'.2 h3'
  have hsplit : ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖uhat (T m) ξ‖ ^ 2 =
      (∫ ξ in A1, ‖uhat (T m) ξ‖ ^ 2) + (∫ ξ in A2, ‖uhat (T m) ξ‖ ^ 2) + (∫ ξ in A3, ‖uhat (T m) ξ‖ ^ 2) := by
    rw [← setIntegral_univ, huniv, setIntegral_union hdisj123 hA3_m hint_m.integrableOn hint_m.integrableOn,
      setIntegral_union hdisj12 hA2_m hint_m.integrableOn hint_m.integrableOn]
  -- Bound each of the 3 regions by δ / 4
  have hbd1 : ∫ ξ in A1, ‖uhat (T m) ξ‖ ^ 2 ≤ δ / 4 := (h3_res r hr_pos hr_le1 m).trans hC0r
  have hbd2 : ∫ ξ in A2, ‖uhat (T m) ξ‖ ^ 2 ≤ δ / 4 := by
    have hpt : ∀ ξ ∈ A2, ‖uhat (T m) ξ‖ ^ 2 ≤ (r ^ 2)⁻¹ * (‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2) := by
      intro ξ hξ
      have hr2 : r ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hr_pos.le hξ.1.le 2
      have h1' : (r ^ 2)⁻¹ * (‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2) = ((r ^ 2)⁻¹ * ‖ξ‖ ^ 2) * ‖uhat (T m) ξ‖ ^ 2 := by ring
      rw [h1']
      have hge1 : 1 ≤ (r ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
        rw [inv_mul_eq_div, one_le_div (by positivity : 0 < r ^ 2)]; exact hr2
      nlinarith only [hge1, sq_nonneg ‖uhat (T m) ξ‖]
    have hsub2 : A2 ⊆ {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ Λ} := fun _ hξ => hξ.2
    have hkin2 : ∫ ξ in A2, ‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2 ≤ η :=
      (setIntegral_mono_set hint_kin.integrableOn (ae_of_all _ fun _ => by positivity) hsub2.eventuallyLE).trans
        ((h1_res m).2.2 η hη_pos)
    calc ∫ ξ in A2, ‖uhat (T m) ξ‖ ^ 2
        ≤ ∫ ξ in A2, (r ^ 2)⁻¹ * (‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2) :=
          setIntegral_mono_on hint_m.integrableOn (hint_kin.integrableOn.const_mul _) hA2_m hpt
      _ = (r ^ 2)⁻¹ * ∫ ξ in A2, ‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2 := integral_const_mul _ _
      _ ≤ (r ^ 2)⁻¹ * η := mul_le_mul_of_nonneg_left hkin2 (by positivity)
      _ = δ / 4 := by dsimp only [η]; field_simp [hr_pos.ne']
  have hbd3 : ∫ ξ in A3, ‖uhat (T m) ξ‖ ^ 2 ≤ δ / 4 := by
    have hpt : ∀ ξ ∈ A3, ‖uhat (T m) ξ‖ ^ 2 ≤ (Λ ^ 2)⁻¹ * (‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2) := by
      intro ξ hξ
      have hΛ2 : Λ ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hΛ_pos.le hξ.le 2
      have h1' : (Λ ^ 2)⁻¹ * (‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2) = ((Λ ^ 2)⁻¹ * ‖ξ‖ ^ 2) * ‖uhat (T m) ξ‖ ^ 2 := by ring
      rw [h1']
      have hge1 : 1 ≤ (Λ ^ 2)⁻¹ * ‖ξ‖ ^ 2 := by
        rw [inv_mul_eq_div, one_le_div (by positivity : 0 < Λ ^ 2)]; exact hΛ2
      nlinarith only [hge1, sq_nonneg ‖uhat (T m) ξ‖]
    have hkin3 : ∫ ξ in A3, ‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2 ≤ 3 * E :=
      (setIntegral_le_integral hint_kin (ae_of_all _ fun _ => by positivity)).trans (h1_res m).2.1
    calc ∫ ξ in A3, ‖uhat (T m) ξ‖ ^ 2
        ≤ ∫ ξ in A3, (Λ ^ 2)⁻¹ * (‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2) :=
          setIntegral_mono_on hint_m.integrableOn (hint_kin.integrableOn.const_mul _) hA3_m hpt
      _ = (Λ ^ 2)⁻¹ * ∫ ξ in A3, ‖ξ‖ ^ 2 * ‖uhat (T m) ξ‖ ^ 2 := integral_const_mul _ _
      _ ≤ (Λ ^ 2)⁻¹ * (3 * E) := mul_le_mul_of_nonneg_left hkin3 (by positivity)
      _ = 3 * E / Λ ^ 2 := by ring
      _ ≤ δ / 4 := h3E_le
  linarith only [hlow_mass, hsplit, hbd1, hbd2, hbd3, hδ]
end Main

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
