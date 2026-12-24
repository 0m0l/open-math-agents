import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1` of the Keraani linear profile decomposition `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1`
for the 3D energy-critical defocusing NLS (flattened 3-child Wave-2 reduction).
Credit: @ssydyc2

- `H1` (3D improved Strichartz / Besov refinement): large free `L^10` norm forces a nontrivial
  `Ḣ^1` pairing against a fixed nonzero Schwartz test function `χ₀`.
- `H2` (Weak bubble extraction): uniform `Ḣ^1` pairing lower bound yields a subsequence and
  Schwartz linear profile with uniform `Ḣ^1`/energy drop and `Wbd` remainder.
- `H3` (Automatic frame orthogonality, `Wbd` preservation, and 3-term energy decoupling):
  `Wbd` in a prior frame forces asymptotic orthogonality and preserves `Wbd` after bubble
  subtraction, while orthogonal profiles preserve single-bubble energy differences up to `ε`.
- `main`: combines `H1` and `H2` into single-bubble extraction, then runs the bounded greedy
  extraction loop terminating in at most `floor((E+1)/η) + 1` steps.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

open MeasureTheory Set Filter Topology Real FourierTransform NLSCritical

/-- 3D improved Strichartz / Besov refinement: large free `L^10` norm forces a nontrivial `Ḣ^1` pairing. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => fourierInv (fun ξ =>
    Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * fourier g ξ)
  ∃ χ₀ : SchwartzMap R3 ℂ, (0 < ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (χ₀ : R3 → ℂ) ξ‖ ^ 2) ∧
    ∀ E_b δ : ℝ, 0 < E_b → 0 < δ → ∃ c > (0 : ℝ), ∀ f : SchwartzMap R3 ℂ,
      energy (f : R3 → ℂ) ≤ E_b → δ ≤ ∫ t : ℝ, ∫ y, ‖U t (f : R3 → ℂ) y‖ ^ 10 →
      ∃ lam : ℝ, 0 < lam ∧ ∃ x : R3, ∃ τ : ℝ,
        c ≤ ‖∫ ξ : R3, ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (Complex.exp ((-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          fourier (f : R3 → ℂ) ξ *
          star (fourier (fun z => ((sqrt lam : ℝ) : ℂ) * χ₀ (lam • (z - x))) ξ))‖

/-- Weak bubble extraction from a uniform `Ḣ^1` pairing lower bound against a fixed Schwartz function. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => fourierInv (fun ξ =>
    Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * fourier g ξ)
  let Wbd := fun (r : ℕ → S) (l : ℕ → ℝ) (x : ℕ → R3) (t : ℕ → ℝ) (ρ : ℝ) => ∃ ρ' < ρ, ∀ χ : S, ∃ N₀, ∀ n ≥ N₀,
    |∫ ξ : R3, ‖ξ‖ ^ 2 * (Complex.exp ((-(4 * π ^ 2 * t n * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * fourier (r n : R3 → ℂ) ξ *
      star (fourier (fun z => ((sqrt (l n) : ℝ) : ℂ) * χ (l n • (z - x n))) ξ)).re| ≤
    ρ' * sqrt (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (χ : R3 → ℂ) ξ‖ ^ 2)
  ∀ χ₀ : S, (0 < ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (χ₀ : R3 → ℂ) ξ‖ ^ 2) →
    ∀ E_b c : ℝ, 0 < E_b → 0 < c → ∃ η > (0 : ℝ), ∀ g : ℕ → S,
      (∀ n, energy (g n) ≤ E_b) →
      (∀ n, ∃ l : ℝ, 0 < l ∧ ∃ x : R3, ∃ t : ℝ,
        c ≤ ‖∫ ξ : R3, ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          fourier (g n : R3 → ℂ) ξ * star (fourier (fun z => ((sqrt l : ℝ) : ℂ) * χ₀ (l • (z - x))) ξ))‖) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ φ : S, ∃ l : ℕ → ℝ, ∃ x : ℕ → R3, ∃ t : ℕ → ℝ, ∃ ψ : ℕ → S,
        (∀ n, 0 < l n ∧ ∀ y, ψ n y = U (-(t n)) (fun z => ((sqrt (l n) : ℝ) : ℂ) * φ (l n • (z - x n))) y) ∧
        ((∀ n, t n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ l n ^ 2 * t n) ∨
          (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, l n ^ 2 * t n ≤ -M)) ∧
        (η ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (φ : R3 → ℂ) ξ‖ ^ 2) ∧
        (∀ n, η ≤ energy (ψ n)) ∧
        Wbd (fun n => g (k n) - ψ n) l x t (sqrt η / 4) ∧
        (∀ ε > (0 : ℝ), ∃ N₀, ∀ n ≥ N₀, energy (ψ n) + energy (g (k n) - ψ n) ≤ energy (g (k n)) + ε)

/-- Automatic frame orthogonality, `Wbd` preservation, and 3-term orthogonal energy decoupling. -/
def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ
  let N := ℕ → ℝ; let X := ℕ → R3; let Q := ℕ → S
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => fourierInv (fun ξ =>
    Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * fourier g ξ)
  let Prof := fun (φ : S) (l : N) (x : X) (t : N) (ψ : Q) =>
    ∀ n, 0 < l n ∧ ∀ y, ψ n y = U (-(t n)) (fun z => ((sqrt (l n) : ℝ) : ℂ) * φ (l n • (z - x n))) y
  let Orth := fun (l l' : N) (x x' : X) (t t' : N) => ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀,
    M ≤ l n / l' n + l' n / l n + l n * l' n * |t n - t' n| + sqrt (l n * l' n) * ‖x n - x' n‖
  let Wbd := fun (r : Q) (l : N) (x : X) (t : N) (ρ : ℝ) => ∃ ρ' < ρ, ∀ χ : S, ∃ N₀, ∀ n ≥ N₀,
    |∫ ξ : R3, ‖ξ‖ ^ 2 * (Complex.exp ((-(4 * π ^ 2 * t n * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * fourier (r n : R3 → ℂ) ξ *
      star (fourier (fun z => ((sqrt (l n) : ℝ) : ℂ) * χ (l n • (z - x n))) ξ)).re| ≤
    ρ' * sqrt (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (χ : R3 → ℂ) ξ‖ ^ 2)
  (∀ (E η : ℝ), 0 < E → 0 < η → ∀ (g ψ : Q) (φ : S) (l l' : N) (x x' : X) (t t' : N),
    (∀ n, energy (g n) ≤ E) → Prof φ l x t ψ → (η ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (φ : R3 → ℂ) ξ‖ ^ 2) →
    (∀ n, 0 < l' n) → Wbd (fun n => g n - ψ n) l x t (sqrt η / 4) → Wbd g l' x' t' (sqrt η / 4) →
    Orth l l' x x' t t' ∧ Wbd (fun n => g n - ψ n) l' x' t' (sqrt η / 4)) ∧
  (∀ (J : ℕ) (E : ℝ), 0 < E → ∀ (φn : S) (ln : N) (xn : X) (tn : N) (ψn rn : Q)
    (φ : Fin J → S) (l : Fin J → N) (x : Fin J → X) (t : Fin J → N) (ψ : Fin J → Q),
    Prof φn ln xn tn ψn →
    ((∀ n, tn n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ ln n ^ 2 * tn n) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, ln n ^ 2 * tn n ≤ -M)) →
    (∀ j, Prof (φ j) (l j) (x j) (t j) (ψ j)) → (∀ j, Orth ln (l j) xn (x j) tn (t j)) →
    (∀ n, energy (rn n) ≤ E) → (∀ n, energy (ψn n + rn n) ≤ E) → (∀ n, energy (ψn n + rn n + ∑ j, ψ j n) ≤ E) →
    ∀ ε > (0 : ℝ), ∃ N₀, ∀ n ≥ N₀,
      energy (rn n + ∑ j, ψ j n) - energy (ψn n + rn n + ∑ j, ψ j n) ≤ energy (rn n) - energy (ψn n + rn n) + ε)

section Main
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h_imp h_ext h2 E hE f hf δ hδ
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => fourierInv (fun ξ =>
    Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * fourier g ξ)
  let Wbd : (ℕ → SchwartzMap R3 ℂ) → (ℕ → ℝ) → (ℕ → R3) → (ℕ → ℝ) → ℝ → Prop :=
    fun r lam x τ ρ => ∃ ρ' < ρ, ∀ χ : SchwartzMap R3 ℂ, ∃ N₀, ∀ n ≥ N₀,
      |∫ ξ : R3, ‖ξ‖ ^ 2 * (Complex.exp ((-(4 * π ^ 2 * τ n * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        fourier (r n : R3 → ℂ) ξ *
        star (fourier (fun z => ((sqrt (lam n) : ℝ) : ℂ) * χ (lam n • (z - x n))) ξ)).re| ≤
      ρ' * sqrt (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (χ : R3 → ℂ) ξ‖ ^ 2)
  have h1 :
      ∀ E_b δ : ℝ, 0 < E_b → 0 < δ → ∃ η > (0 : ℝ), ∀ g : ℕ → SchwartzMap R3 ℂ,
        (∀ n, energy (g n) ≤ E_b) →
        (∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, ∫ t : ℝ, ∫ y, ‖U t (g (k n)) y‖ ^ 10 ≤ δ) ∨
        (∃ k : ℕ → ℕ, StrictMono k ∧ ∃ φ : SchwartzMap R3 ℂ,
          ∃ lam : ℕ → ℝ, ∃ x : ℕ → R3, ∃ τ : ℕ → ℝ, ∃ ψ : ℕ → SchwartzMap R3 ℂ,
            (∀ n, 0 < lam n ∧ ∀ y, ψ n y = U (-(τ n)) (fun z =>
              ((sqrt (lam n) : ℝ) : ℂ) * φ (lam n • (z - x n))) y) ∧
            ((∀ n, τ n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam n ^ 2 * τ n) ∨
              (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam n ^ 2 * τ n ≤ -M)) ∧
            (η ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier (φ : R3 → ℂ) ξ‖ ^ 2) ∧
            (∀ n, η ≤ energy (ψ n)) ∧
            Wbd (fun n => g (k n) - ψ n) lam x τ (sqrt η / 4) ∧
            (∀ ε > (0 : ℝ), ∃ N₀, ∀ n ≥ N₀,
              energy (ψ n) + energy (g (k n) - ψ n) ≤ energy (g (k n)) + ε)) := by
    intro E_b δ' hEb hδ'
    obtain ⟨χ₀, hχ₀, himp⟩ := h_imp
    obtain ⟨c, hc, hpair⟩ := himp E_b δ' hEb hδ'
    obtain ⟨η, hη, hextract⟩ := h_ext χ₀ hχ₀ E_b c hEb hc
    refine ⟨η, hη, fun g hgE => ?_⟩
    by_cases hfreq : ∃ᶠ n in atTop, ∫ t : ℝ, ∫ y : R3, ‖U t (g n : R3 → ℂ) y‖ ^ 10 ≤ δ'
    · left
      exact Filter.extraction_of_frequently_atTop hfreq
    · right
      rw [Filter.not_frequently, Filter.eventually_atTop] at hfreq
      obtain ⟨N₀, hN₀⟩ := hfreq
      let g' : ℕ → SchwartzMap R3 ℂ := fun n => g (n + N₀)
      have hg'E : ∀ n, NLSCritical.energy (g' n) ≤ E_b := fun n => hgE (n + N₀)
      have hg'_pair : ∀ n, ∃ l : ℝ, 0 < l ∧ ∃ x : R3, ∃ t : ℝ,
          c ≤ ‖∫ ξ : R3, ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (g' n : R3 → ℂ) ξ *
            star (FourierTransform.fourier (fun z => ((sqrt l : ℝ) : ℂ) * χ₀ (l • (z - x))) ξ))‖ := fun n => by
        have hgt : δ' < ∫ t : ℝ, ∫ y : R3, ‖U t (g' n : R3 → ℂ) y‖ ^ 10 := by
          have h := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
          push Not at h; exact h
        exact hpair (g' n) (hg'E n) hgt.le
      obtain ⟨k', hk'_mono, φ, l, x, t, ψ, hψ, hτ, hkin, hη_lb, hWbd, hdrop⟩ := hextract g' hg'E hg'_pair
      refine ⟨fun n => k' n + N₀, fun a b hab => Nat.add_lt_add_right (hk'_mono hab) N₀,
        φ, l, x, t, ψ, hψ, hτ, hkin, hη_lb, hWbd, hdrop⟩
  let R3 := EuclideanSpace ℝ (Fin 3)
  let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
    Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
  let Wbd : (ℕ → SchwartzMap R3 ℂ) → (ℕ → ℝ) → (ℕ → R3) → (ℕ → ℝ) → ℝ → Prop :=
    fun r lam x τ ρ => ∃ ρ' < ρ, ∀ χ : SchwartzMap R3 ℂ, ∃ N₀, ∀ n ≥ N₀,
      |∫ ξ : R3, ‖ξ‖ ^ 2 * (Complex.exp ((-(4 * π ^ 2 * τ n * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (r n : R3 → ℂ) ξ *
        star (FourierTransform.fourier (fun z => ((sqrt (lam n) : ℝ) : ℂ) * χ (lam n • (z - x n))) ξ)).re| ≤
      ρ' * sqrt (∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (χ : R3 → ℂ) ξ‖ ^ 2)
  set E_b : ℝ := E + 1
  have hEb : 0 < E_b := by dsimp only [E_b]; linarith
  obtain ⟨η, hη, hextract⟩ := h1 E_b δ hEb hδ
  obtain ⟨horth_step, hthree_dec⟩ := h2
  have hE_nn : ∀ g : SchwartzMap R3 ℂ, 0 ≤ NLSCritical.energy (g : R3 → ℂ) := fun g =>
    integral_nonneg fun _ => add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  have hWbd_comp : ∀ (r : ℕ → SchwartzMap R3 ℂ) (lam : ℕ → ℝ) (x : ℕ → R3) (τ : ℕ → ℝ)
      (ρ : ℝ) (s : ℕ → ℕ), StrictMono s → Wbd r lam x τ ρ →
      Wbd (fun n => r (s n)) (fun n => lam (s n)) (fun n => x (s n)) (fun n => τ (s n)) ρ := by
    intro r lam x τ ρ s hs ⟨ρ', hρ', hχ⟩
    refine ⟨ρ', hρ', fun χ => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hχ χ
    exact ⟨N₀, fun n hn => hN₀ (s n) (le_trans hn (hs.id_le n))⟩
  let Good (m : ℕ) : Prop :=
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ φ : Fin m → SchwartzMap R3 ℂ, ∃ lam : Fin m → ℕ → ℝ, ∃ x : Fin m → ℕ → R3,
      ∃ τ : Fin m → ℕ → ℝ, ∃ ψ : Fin m → ℕ → SchwartzMap R3 ℂ,
        (∀ j n, 0 < lam j n ∧ ∀ y, ψ j n y = U (-(τ j n)) (fun z =>
          ((sqrt (lam j n) : ℝ) : ℂ) * φ j (lam j n • (z - x j n))) y) ∧
        (∀ j, (∀ n, τ j n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam j n ^ 2 * τ j n) ∨
          (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam j n ^ 2 * τ j n ≤ -M)) ∧
        (∀ j j', j ≠ j' → ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀,
          M ≤ lam j n / lam j' n + lam j' n / lam j n + lam j n * lam j' n * |τ j n - τ j' n| +
            sqrt (lam j n * lam j' n) * ‖x j n - x j' n‖) ∧
        (∀ j n, η ≤ NLSCritical.energy (ψ j n)) ∧
        (∀ j, Wbd (fun n => f (k n) - ∑ i, ψ i n) (lam j) (x j) (τ j) (sqrt η / 4)) ∧
        (∀ ε > (0 : ℝ), ∃ N₀, ∀ n ≥ N₀,
          (∑ j, NLSCritical.energy (ψ j n)) + NLSCritical.energy (f (k n) - ∑ j, ψ j n) ≤ E + ε) ∧
        (∀ j₀ : Fin m, ∀ ε > (0 : ℝ), ∃ N₀, ∀ n ≥ N₀,
          NLSCritical.energy (ψ j₀ n) + NLSCritical.energy (f (k n) - ψ j₀ n) ≤ E + ε)
  have hGood0 : Good 0 := by
    refine ⟨id, strictMono_id, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_, fun j => j.elim0⟩
    intro ε hε
    refine ⟨Nat.ceil (1 / ε), fun n hn => ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, id_eq]
    have hsub0 : ((f n : R3 → ℂ) - ((0 : SchwartzMap R3 ℂ) : R3 → ℂ)) = (f n : R3 → ℂ) := by ext y; simp
    rw [hsub0]
    have h1 : 1 / ((n : ℝ) + 1) ≤ ε := by
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (1 / ε) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hpos]
      have h2 := (div_le_iff₀ hε).mp (hceil.trans hle)
      linarith
    linarith [hf n]
  have hGood_bound : ∀ m : ℕ, Good m → (m : ℝ) * η ≤ E + 1 := by
    intro m ⟨k, _, _, _, _, _, ψ, _, _, _, hη_lb, _, hdec, _⟩
    obtain ⟨N₀, hN₀⟩ := hdec 1 one_pos
    have h1 := hN₀ N₀ le_rfl
    have hsum_lb : (m : ℝ) * η ≤ ∑ j : Fin m, NLSCritical.energy (ψ j N₀) := by
      calc (m : ℝ) * η = ∑ _j : Fin m, η := by simp
        _ ≤ ∑ j : Fin m, NLSCritical.energy (ψ j N₀) := Finset.sum_le_sum fun j _ => hη_lb j N₀
    have hrem_nn : 0 ≤ NLSCritical.energy ((f (k N₀) : R3 → ℂ) - ((∑ j : Fin m, ψ j N₀ : SchwartzMap R3 ℂ) : R3 → ℂ)) :=
      hE_nn (f (k N₀) - ∑ j, ψ j N₀)
    linarith
  set M_cap : ℕ := Nat.floor ((E + 1) / η) + 1
  have hnot_cap : ¬ Good M_cap := by
    intro hG
    have h1 := hGood_bound M_cap hG
    have h2 : (E + 1) / η < (M_cap : ℝ) := by
      dsimp only [M_cap]; push_cast; exact Nat.lt_floor_add_one _
    have h3 : E + 1 < (M_cap : ℝ) * η := (div_lt_iff₀ hη).mp h2
    linarith
  have hex_max : ∃ J : ℕ, Good J ∧ ¬ Good (J + 1) := by
    by_contra hall; push Not at hall
    have hgood_all : ∀ m : ℕ, Good m := fun m => by
      induction m with
      | zero => exact hGood0
      | succ k ih => exact hall k ih
    exact hnot_cap (hgood_all M_cap)
  obtain ⟨J, ⟨k, hk_mono, φ, lam, x, τ, ψ, hψ_spec, hτ_trich, horth, hη_lb, hWbd, hdec, hsingle⟩, hno_succ⟩ := hex_max
  obtain ⟨N_shift, hN_shift⟩ := hdec 1 one_pos
  let k' : ℕ → ℕ := fun n => k (n + N_shift)
  have hsh_mono : StrictMono (fun n : ℕ => n + N_shift) := fun _ _ h => Nat.add_lt_add_right h N_shift
  have hk'_mono : StrictMono k' := hk_mono.comp hsh_mono
  let lam' : Fin J → ℕ → ℝ := fun j n => lam j (n + N_shift)
  let x' : Fin J → ℕ → R3 := fun j n => x j (n + N_shift)
  let τ' : Fin J → ℕ → ℝ := fun j n => τ j (n + N_shift)
  let ψ' : Fin J → ℕ → SchwartzMap R3 ℂ := fun j n => ψ j (n + N_shift)
  let r : ℕ → SchwartzMap R3 ℂ := fun n => f (k' n) - ∑ j : Fin J, ψ' j n
  have hr_Eb : ∀ n : ℕ, NLSCritical.energy (r n) ≤ E_b := fun n => by
    have h1 := hN_shift (n + N_shift) (Nat.le_add_left N_shift n)
    have hsum_nn : 0 ≤ ∑ j : Fin J, NLSCritical.energy (ψ' j n) := Finset.sum_nonneg fun j _ => hE_nn _
    have hcoe : (r n : R3 → ℂ) = (f (k (n + N_shift)) : R3 → ℂ) - ((∑ j : Fin J, ψ j (n + N_shift) : SchwartzMap R3 ℂ) : R3 → ℂ) := rfl
    rw [hcoe]; dsimp only [E_b, ψ'] at h1 hsum_nn ⊢; linarith
  rcases hextract r hr_Eb with ⟨sub, hsub_mono, hsmall⟩ |
    ⟨sub, hsub_mono, φ_new, lam_new, x_new, τ_new, ψ_new, hψ_new, hτ_new, hkin_new, hη_new, hWbd_new, hdrop_new⟩
  · -- Small L^10 remainder achieved! Pass to subsequence `sub`
    let K : ℕ → ℕ := k' ∘ sub
    have hK_mono : StrictMono K := hk'_mono.comp hsub_mono
    let Lam : Fin J → ℕ → ℝ := fun j n => lam' j (sub n)
    let X : Fin J → ℕ → R3 := fun j n => x' j (sub n)
    let Tau : Fin J → ℕ → ℝ := fun j n => τ' j (sub n)
    let Psi : Fin J → ℕ → SchwartzMap R3 ℂ := fun j n => ψ' j (sub n)
    have hsub_ge : ∀ n : ℕ, n ≤ sub n + N_shift := fun n => le_trans (hsub_mono.id_le n) (Nat.le_add_right _ _)
    have hLam_spec : ∀ j n, 0 < Lam j n ∧ ∀ y, Psi j n y = U (-(Tau j n)) (fun z =>
        ((sqrt (Lam j n) : ℝ) : ℂ) * φ j (Lam j n • (z - X j n))) y :=
      fun j n => hψ_spec j (sub n + N_shift)
    have hTau_trich : ∀ j, (∀ n, Tau j n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ Lam j n ^ 2 * Tau j n) ∨
        (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, Lam j n ^ 2 * Tau j n ≤ -M) := fun j => by
      rcases hτ_trich j with h0 | hp | hn
      · left; intro n; exact h0 _
      · right; left; intro M; obtain ⟨N₀, hN₀⟩ := hp M
        exact ⟨N₀, fun n hn => hN₀ _ (le_trans hn (hsub_ge n))⟩
      · right; right; intro M; obtain ⟨N₀, hN₀⟩ := hn M
        exact ⟨N₀, fun n hn => hN₀ _ (le_trans hn (hsub_ge n))⟩
    have hOrth : ∀ j j', j ≠ j' → ∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀,
        M ≤ Lam j n / Lam j' n + Lam j' n / Lam j n + Lam j n * Lam j' n * |Tau j n - Tau j' n| +
          sqrt (Lam j n * Lam j' n) * ‖X j n - X j' n‖ := fun j j' hne M => by
      obtain ⟨N₀, hN₀⟩ := horth j j' hne M
      exact ⟨N₀, fun n hn => hN₀ _ (le_trans hn (hsub_ge n))⟩
    refine ⟨J, K, hK_mono, φ, Lam, X, Tau, Psi, hLam_spec, hTau_trich, hOrth, ?_, ?_⟩
    · intro ε hε
      obtain ⟨N₁, hN₁⟩ := hdec ε hε
      have hall : ∀ j₀ : Fin J, ∃ N_j : ℕ, ∀ n ≥ N_j,
          NLSCritical.energy (Psi j₀ n) + NLSCritical.energy (f (K n) - Psi j₀ n) ≤ E + ε := fun j₀ => by
        obtain ⟨N_j, hN_j⟩ := hsingle j₀ ε hε
        exact ⟨N_j, fun n hn => hN_j (sub n + N_shift) (le_trans hn (hsub_ge n))⟩
      choose N_of hN_of using hall
      refine ⟨max N₁ (Finset.univ.sup N_of), fun n hn => ?_⟩
      refine ⟨hN₁ (sub n + N_shift) (le_trans (le_trans (le_max_left _ _) hn) (hsub_ge n)), fun j₀ => ?_⟩
      exact hN_of j₀ n (le_trans (le_trans (Finset.le_sup (f := N_of) (Finset.mem_univ j₀)) (le_max_right _ _)) hn)
    · intro n; exact hsmall n
  · -- Contradiction: we can construct `Good (J + 1)`!
    exfalso; apply hno_succ
    -- Shift `sub` by N_r so energy(r (sub (n + N_r)) - ψ_new (n + N_r)) ≤ E_b + 1 for ALL n!
    obtain ⟨N_r, hN_r⟩ := hdrop_new 1 one_pos
    let sub' : ℕ → ℕ := fun n => sub (n + N_r)
    have hsh_r : StrictMono (fun n : ℕ => n + N_r) := fun _ _ h => Nat.add_lt_add_right h N_r
    have hsub'_mono : StrictMono sub' := hsub_mono.comp hsh_r
    let K : ℕ → ℕ := k' ∘ sub'
    have hK_mono : StrictMono K := hk'_mono.comp hsub'_mono
    have hsub_ge : ∀ n : ℕ, n ≤ sub' n + N_shift := fun n => le_trans (hsub'_mono.id_le n) (Nat.le_add_right _ _)
    let lam_n : ℕ → ℝ := fun n => lam_new (n + N_r)
    let x_n : ℕ → R3 := fun n => x_new (n + N_r)
    let τ_n : ℕ → ℝ := fun n => τ_new (n + N_r)
    let ψ_n : ℕ → SchwartzMap R3 ℂ := fun n => ψ_new (n + N_r)
    have hψ_n : ∀ n, 0 < lam_n n ∧ ∀ y, ψ_n n y = U (-(τ_n n)) (fun z =>
        ((sqrt (lam_n n) : ℝ) : ℂ) * φ_new (lam_n n • (z - x_n n))) y := fun n => hψ_new (n + N_r)
    have hτ_n : (∀ n, τ_n n = 0) ∨ (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam_n n ^ 2 * τ_n n) ∨
        (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, lam_n n ^ 2 * τ_n n ≤ -M) := by
      rcases hτ_new with h0 | hp | hn
      · left; intro n; exact h0 _
      · right; left; intro M; obtain ⟨N₀, hN₀⟩ := hp M
        exact ⟨N₀, fun n hn => hN₀ _ (le_trans hn (Nat.le_add_right _ _))⟩
      · right; right; intro M; obtain ⟨N₀, hN₀⟩ := hn M
        exact ⟨N₀, fun n hn => hN₀ _ (le_trans hn (Nat.le_add_right _ _))⟩
    have hWbd_n : Wbd (fun n => r (sub' n) - ψ_n n) lam_n x_n τ_n (sqrt η / 4) :=
      hWbd_comp (fun n => r (sub n) - ψ_new n) lam_new x_new τ_new (sqrt η / 4) (fun n => n + N_r) hsh_r hWbd_new
    have hdrop_n : ∀ ε > (0 : ℝ), ∃ N₀, ∀ n ≥ N₀,
        NLSCritical.energy (ψ_n n) + NLSCritical.energy (r (sub' n) - ψ_n n) ≤ NLSCritical.energy (r (sub' n)) + ε := fun ε hε => by
      obtain ⟨N₀, hN₀⟩ := hdrop_new ε hε
      exact ⟨N₀, fun n hn => hN₀ _ (le_trans hn (Nat.le_add_right _ _))⟩
    let φ' : Fin (J + 1) → SchwartzMap R3 ℂ := Fin.snoc φ φ_new
    let Lam : Fin (J + 1) → ℕ → ℝ := Fin.snoc (fun j n => lam' j (sub' n)) lam_n
    let X : Fin (J + 1) → ℕ → R3 := Fin.snoc (fun j n => x' j (sub' n)) x_n
    let Tau : Fin (J + 1) → ℕ → ℝ := Fin.snoc (fun j n => τ' j (sub' n)) τ_n
    let Psi : Fin (J + 1) → ℕ → SchwartzMap R3 ℂ := Fin.snoc (fun j n => ψ' j (sub' n)) ψ_n
    have hsum_snoc : ∀ n, ∑ j : Fin (J + 1), Psi j n = (∑ j : Fin J, ψ' j (sub' n)) + ψ_n n := fun n => by
      rw [Fin.sum_univ_castSucc]; congr 1
      · exact Finset.sum_congr rfl fun j _ => by dsimp only [Psi]; rw [Fin.snoc_castSucc]
      · dsimp only [Psi]; rw [Fin.snoc_last]
    have hrem_eq : ∀ n, f (K n) - ∑ j : Fin (J + 1), Psi j n = r (sub' n) - ψ_n n := fun n => by
      rw [hsum_snoc n]; dsimp only [r, K, Function.comp_apply]; abel
    have hstep_old : ∀ j : Fin J,
        (∀ M : ℝ, ∃ N₀, ∀ n ≥ N₀, M ≤ lam_n n / lam' j (sub' n) + lam' j (sub' n) / lam_n n +
          lam_n n * lam' j (sub' n) * |τ_n n - τ' j (sub' n)| +
          sqrt (lam_n n * lam' j (sub' n)) * ‖x_n n - x' j (sub' n)‖) ∧
        Wbd (fun n => r (sub' n) - ψ_n n) (fun n => lam' j (sub' n)) (fun n => x' j (sub' n)) (fun n => τ' j (sub' n)) (sqrt η / 4) := fun j =>
      horth_step E_b η hEb hη (fun n => r (sub' n)) ψ_n φ_new lam_n (fun n => lam' j (sub' n))
        x_n (fun n => x' j (sub' n)) τ_n (fun n => τ' j (sub' n))
        (fun n => hr_Eb (sub' n)) hψ_n hkin_new (fun n => (hψ_spec j (sub' n + N_shift)).1)
        hWbd_n (hWbd_comp (fun n => f (k n) - ∑ i, ψ i n) (lam j) (x j) (τ j) (sqrt η / 4)
          (fun n => sub' n + N_shift) (hsh_mono.comp hsub'_mono) (hWbd j))
    refine ⟨K, hK_mono, φ', Lam, X, Tau, Psi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j n
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [φ', Lam, X, Tau, Psi, Fin.snoc_last]; exact hψ_n n
      · simp only [φ', Lam, X, Tau, Psi, Fin.snoc_castSucc]; exact hψ_spec i (sub' n + N_shift)
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Lam, Tau, Fin.snoc_last]; exact hτ_n
      · simp only [Lam, Tau, Fin.snoc_castSucc]
        rcases hτ_trich i with h0 | hp | hn
        · left; intro n; exact h0 _
        · right; left; intro M; obtain ⟨N₀, hN₀⟩ := hp M
          exact ⟨N₀, fun n hn => hN₀ _ (le_trans hn (hsub_ge n))⟩
        · right; right; intro M; obtain ⟨N₀, hN₀⟩ := hn M
          exact ⟨N₀, fun n hn => hN₀ _ (le_trans hn (hsub_ge n))⟩
    · intro j j' hne M
      revert hne
      refine Fin.lastCases ?_ (fun i => ?_) j
      · refine Fin.lastCases (fun h => absurd rfl h) (fun i' _ => ?_) j'
        simp only [Lam, X, Tau, Fin.snoc_last, Fin.snoc_castSucc]
        exact (hstep_old i').1 M
      · refine Fin.lastCases (fun _ => ?_) (fun i' hne' => ?_) j'
        · simp only [Lam, X, Tau, Fin.snoc_last, Fin.snoc_castSucc]
          obtain ⟨N₀, hN₀⟩ := (hstep_old i).1 M
          refine ⟨N₀, fun n hn => ?_⟩
          have h1 := hN₀ n hn
          rw [abs_sub_comm, norm_sub_rev] at h1
          have hmul : lam_n n * lam' i (sub' n) = lam' i (sub' n) * lam_n n := mul_comm _ _
          rw [hmul] at h1
          linarith
        · have hi : i ≠ i' := fun h => hne' (by rw [h])
          simp only [Lam, X, Tau, Fin.snoc_castSucc]
          obtain ⟨N₀, hN₀⟩ := horth i i' hi M
          exact ⟨N₀, fun n hn => hN₀ _ (le_trans hn (hsub_ge n))⟩
    · intro j n
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Psi, Fin.snoc_last]; exact hη_new (n + N_r)
      · simp only [Psi, Fin.snoc_castSucc]; exact hη_lb i (sub' n + N_shift)
    · intro j
      have hfun : (fun n => f (K n) - ∑ i : Fin (J + 1), Psi i n) = fun n => r (sub' n) - ψ_n n := funext hrem_eq
      rw [hfun]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Lam, X, Tau, Fin.snoc_last]; exact hWbd_n
      · simp only [Lam, X, Tau, Fin.snoc_castSucc]; exact (hstep_old i).2
    · intro ε hε
      obtain ⟨N₁, hN₁⟩ := hdec (ε / 2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hdrop_n (ε / 2) (by positivity)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have h1 := hN₁ (sub' n + N_shift) (le_trans (le_trans (le_max_left _ _) hn) (hsub_ge n))
      have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
      have hsumE : ∑ j : Fin (J + 1), NLSCritical.energy (Psi j n) =
          (∑ j : Fin J, NLSCritical.energy (ψ' j (sub' n))) + NLSCritical.energy (ψ_n n) := by
        rw [Fin.sum_univ_castSucc]; congr 1
        · exact Finset.sum_congr rfl fun j _ => by dsimp only [Psi]; rw [Fin.snoc_castSucc]
        · dsimp only [Psi]; rw [Fin.snoc_last]
      have hrem_coe : ((f (K n) : R3 → ℂ) - ((∑ j : Fin (J + 1), Psi j n : SchwartzMap R3 ℂ) : R3 → ℂ)) =
          ((r (sub' n) : R3 → ℂ) - (ψ_n n : R3 → ℂ)) := by
        ext y
        change ((f (K n) - ∑ j : Fin (J + 1), Psi j n : SchwartzMap R3 ℂ) : R3 → ℂ) y =
          ((r (sub' n) - ψ_n n : SchwartzMap R3 ℂ) : R3 → ℂ) y
        rw [hrem_eq n]
      have hr_coe : (r (sub' n) : R3 → ℂ) = (f (k (sub' n + N_shift)) : R3 → ℂ) - ((∑ j : Fin J, ψ j (sub' n + N_shift) : SchwartzMap R3 ℂ) : R3 → ℂ) := rfl
      rw [hsumE, hrem_coe]
      rw [hr_coe] at h2 ⊢
      dsimp only [ψ'] at *
      linarith
    · intro j₀
      refine Fin.lastCases ?_ (fun i => ?_) j₀
      · simp only [Psi, Fin.snoc_last]
        intro ε hε
        set E_b2 : ℝ := E_b + 1
        have hEb2 : 0 < E_b2 := by dsimp only [E_b2]; linarith
        let rn : ℕ → SchwartzMap R3 ℂ := fun n => r (sub' n) - ψ_n n
        have hrn_E : ∀ n, NLSCritical.energy (rn n) ≤ E_b2 := fun n => by
          have h1 := hN_r (n + N_r) (Nat.le_add_left N_r n)
          have h2 := hr_Eb (sub' n)
          have hnn := hE_nn (ψ_n n)
          have hcoe : (rn n : R3 → ℂ) = (r (sub (n + N_r)) : R3 → ℂ) - (ψ_new (n + N_r) : R3 → ℂ) := rfl
          rw [hcoe]; dsimp only [ψ_n, sub', E_b2] at h1 h2 hnn ⊢
          linarith
        have hprn_eq : ∀ n, ψ_n n + rn n = r (sub' n) := fun n => by dsimp only [rn]; abel
        have hprn_E : ∀ n, NLSCritical.energy ((ψ_n n + rn n : SchwartzMap R3 ℂ) : R3 → ℂ) ≤ E_b2 := fun n => by
          rw [hprn_eq n]; dsimp only [E_b2]; linarith [hr_Eb (sub' n)]
        have hall_eq : ∀ n, ψ_n n + rn n + ∑ j : Fin J, ψ' j (sub' n) = f (K n) := fun n => by
          rw [hprn_eq n]; dsimp only [r, K, Function.comp_apply]; abel
        have hall_E : ∀ n, NLSCritical.energy ((ψ_n n + rn n + ∑ j : Fin J, ψ' j (sub' n) : SchwartzMap R3 ℂ) : R3 → ℂ) ≤ E_b2 := fun n => by
          rw [hall_eq n]
          have h1 : 1 / ((K n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity : (0 : ℝ) < (K n : ℝ) + 1)]; linarith
          dsimp only [E_b2, E_b]; linarith [hf (K n)]
        obtain ⟨N₁, hN₁⟩ := hdrop_n (ε / 3) (by positivity)
        obtain ⟨N₂, hN₂⟩ := hthree_dec J E_b2 hEb2 φ_new lam_n x_n τ_n ψ_n rn
          φ (fun j n => lam' j (sub' n)) (fun j n => x' j (sub' n)) (fun j n => τ' j (sub' n)) (fun j n => ψ' j (sub' n))
          hψ_n hτ_n (fun j n => hψ_spec j (sub' n + N_shift)) (fun j => (hstep_old j).1)
          hrn_E hprn_E hall_E (ε / 3) (by positivity)
        set N₃ : ℕ := Nat.ceil (3 / ε)
        refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
        have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
        have h2 := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
        have h3_n : N₃ ≤ K n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hn (hK_mono.id_le n))
        have h1_eps : 1 / ((K n : ℝ) + 1) ≤ ε / 3 := by
          have hceil : 3 / ε ≤ (N₃ : ℝ) := Nat.le_ceil _
          have hle : (N₃ : ℝ) ≤ (K n : ℝ) := by exact_mod_cast h3_n
          have hpos : (0 : ℝ) < (K n : ℝ) + 1 := by positivity
          rw [div_le_iff₀ hpos]
          have hmul := (div_le_iff₀ hε).mp (hceil.trans hle)
          linarith
        have hsub_eq : rn n + ∑ j : Fin J, ψ' j (sub' n) = f (K n) - ψ_n n := by
          have := hall_eq n; rw [← this]; abel
        have hsub_coe : (rn n : R3 → ℂ) + ((∑ j : Fin J, ψ' j (sub' n) : SchwartzMap R3 ℂ) : R3 → ℂ) =
            (f (K n) : R3 → ℂ) - (ψ_n n : R3 → ℂ) := congrArg DFunLike.coe hsub_eq
        have hall_coe : (ψ_n n : R3 → ℂ) + (rn n : R3 → ℂ) + ((∑ j : Fin J, ψ' j (sub' n) : SchwartzMap R3 ℂ) : R3 → ℂ) =
            (f (K n) : R3 → ℂ) := congrArg DFunLike.coe (hall_eq n)
        have hprn_coe : (ψ_n n : R3 → ℂ) + (rn n : R3 → ℂ) = (r (sub' n) : R3 → ℂ) :=
          congrArg DFunLike.coe (hprn_eq n)
        have hrn_coe : (rn n : R3 → ℂ) = (r (sub' n) : R3 → ℂ) - (ψ_n n : R3 → ℂ) := rfl
        rw [hsub_coe, hall_coe, hprn_coe, hrn_coe] at h2
        linarith [h1, h2, hf (K n), h1_eps]
      · simp only [Psi, Fin.snoc_castSucc]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := hsingle i ε hε
        exact ⟨N₀, fun n hn => hN₀ (sub' n + N_shift) (le_trans hn (hsub_ge n))⟩

end Main

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
