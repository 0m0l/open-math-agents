import Mathlib.RingTheory.WittVector.Verschiebung
import Mathlib.Data.ZMod.Basic

namespace OMA.S_mo_337016

/-!
# MO 337016: Explicit Display Theory for the Multiplicative Formal Group `Ĝ_m`

Formalization from first principles (using Mathlib's `WittVector`, `WittVector.verschiebung`,
and `WittVector.ghostComponent`) of Zink's display exact sequence
`0 → G_P⁻¹(N) → G_P⁰(N) → BT_P(N) → 0` for the multiplicative formal group `Ĝ_m`, the
explicit Artin–Hasse / Witt exponential map `Φ : Ŵ_p(N) → Ĝ_m(N)`, and reconstruction of the
formal group law `X + Y + X * Y`:

1. **Pillar 1 (Arbitrary Nilpotent `ℚ`-Algebras — Exact Display Sequence & Formal Group Law):**
   - For any prime `p`, commutative `ℚ`-algebra `R`, and nilpotent ideal `I` (`I ^ N = 0`, `N ≥ 1`),
     the Witt exponential `wittExpQ p N M ξ = ∏_{n < M} artinHasseExp p N (ξ.coeff n)` agrees
     with the ghost-component exponential `truncExp N (∑_{m < M + N} p⁻ᵐ • w_m(ξ))`, is
     independent of the support bound `M`, maps `Ŵ_p(I)` homomorphically onto `Ĝ_m(I) = 1 + I`,
     is invariant under Verschiebung `V`, has kernel precisely `Im(id - V)` (with `id - V`
     injective on `Ŵ_p(I)`), and reconstructs the multiplicative formal group law
     `Φ(s(x) + s(y)) - 1 = x + y + x * y` via an explicit single-entry section `s : I → Ŵ_p(I)`.
2. **Pillar 2 (Integral Cube-Zero Algebras `I ^ 3 = 0` — Directly Covering `p W(k) / p³`):**
   - For `p = 2` over any commutative ring `R` with `I ^ 3 = 0` (no invertibility of `2` needed),
     Witt addition on `Ŵ_2(I)` satisfies `(ξ + η).coeff 0 = ξ.coeff 0 + η.coeff 0` and
     `(ξ + η).coeff (n + 1) = ξ.coeff (n + 1) + η.coeff (n + 1) - ξ.coeff n * η.coeff n`,
     and `wittExp2Cube M ξ = ∏_{n < M} (1 + ξ_n + ξ_n²)` gives the exact display sequence
     `0 → Ŵ_2(I) → Ŵ_2(I) → Ĝ_m(I) → 1` and reconstructs `x + y + x * y` via `a ↦ (a - a², 0, ...)`.
   - For any odd prime `p ≥ 3` over any commutative ring `R` with `I ^ 3 = 0` and `IsUnit (2 : R)`,
     Witt addition on `Ŵ_p(I)` is componentwise `(ξ + η).coeff n = ξ.coeff n + η.coeff n`,
     and `wittExpOddCube M h2 ξ = ∏_{n < M} (1 + ξ_n + 2⁻¹ ξ_n²)` gives the exact display
     sequence `0 → Ŵ_p(I) → Ŵ_p(I) → Ĝ_m(I) → 1` and reconstructs `x + y + x * y` via
     `a ↦ (a - 2⁻¹ a², 0, ...)`.
3. **Pillar 3 (Concrete Instantiation on `N = p (ℤ / p³ℤ) = p W(𝔽_p) / p³`):**
   - For every prime `p`, the ideal `I = Ideal.span {(p : ZMod (p ^ 3))}` satisfies `I ^ 3 = 0`
     (and `IsUnit (2 : ZMod (p ^ 3))` when `p ≠ 2`), directly instantiating Pillar 2.
-/

/-- Predicate that a Witt vector `ξ : WittVector p R` lies in the nilpotent Witt group
`Ŵ_p(I)` (all coefficients in `I` and finitely supported). -/
def IsNilpWitt (p : ℕ) {R : Type*} [CommRing R] (I : Ideal R) (ξ : WittVector p R) : Prop :=
  (∀ n : ℕ, ξ.coeff n ∈ I) ∧ ∃ M : ℕ, ∀ n ≥ M, ξ.coeff n = 0

/-- Predicate that `ξ : WittVector p R` lies in `Ŵ_p(I)` with support strictly below `M`. -/
def HasNilpSupport (p : ℕ) {R : Type*} [CommRing R] (I : Ideal R) (M : ℕ)
    (ξ : WittVector p R) : Prop :=
  (∀ n : ℕ, ξ.coeff n ∈ I) ∧ ∀ n ≥ M, ξ.coeff n = 0

/-- Predicate that `u : R` lies in the multiplicative formal group `Ĝ_m(I) = 1 + I`. -/
def IsFormalGm {R : Type*} [CommRing R] (I : Ideal R) (u : R) : Prop :=
  u - 1 ∈ I

/-- Single-entry Witt vector `(a, 0, 0, ...)`. -/
def singleWitt (p : ℕ) {R : Type*} [CommRing R] (a : R) : WittVector p R :=
  WittVector.mk p (fun n => if n = 0 then a else 0)

/-- Truncated exponential `∑_{m < N} (1 / m!) • z^m` in a `ℚ`-algebra `R`. -/
noncomputable def truncExp {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) (z : R) : R :=
  ∑ m ∈ Finset.range N, ((1 : ℚ) / (m.factorial : ℚ)) • z ^ m

/-- Truncated Artin–Hasse logarithm `∑_{k < N} (1 / p^k) • x^(p^k)` in a `ℚ`-algebra `R`. -/
noncomputable def artinHasseLog {R : Type*} [CommRing R] [Algebra ℚ R] (p N : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range N, ((1 : ℚ) / ((p : ℚ) ^ k)) • x ^ (p ^ k)

/-- Truncated Artin–Hasse exponential `E_p(x) = exp(∑_{k < N} x^(p^k) / p^k)` in a `ℚ`-algebra. -/
noncomputable def artinHasseExp {R : Type*} [CommRing R] [Algebra ℚ R] (p N : ℕ) (x : R) : R :=
  truncExp N (artinHasseLog p N x)

/-- Explicit Witt exponential display map `Φ(ξ) = ∏_{n < M} E_p(ξ.coeff n)` over a `ℚ`-algebra. -/
noncomputable def wittExpQ {R : Type*} [CommRing R] [Algebra ℚ R] (p N M : ℕ)
    (ξ : WittVector p R) : R :=
  ∏ n ∈ Finset.range M, artinHasseExp p N (ξ.coeff n)

/-- Ghost-component sum `∑_{m < M + N} p⁻ᵐ • w_m(ξ)` over a `ℚ`-algebra. -/
noncomputable def wittGhostSum {R : Type*} [CommRing R] [Algebra ℚ R] (p N M : ℕ)
    [Fact p.Prime] (ξ : WittVector p R) : R :=
  ∑ m ∈ Finset.range (M + N), ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m ξ

/-- Integral cube-zero Witt exponential for `p = 2`: `∏_{n < M} (1 + ξ_n + ξ_n²)`. -/
def wittExp2Cube {R : Type*} [CommRing R] (M : ℕ) (ξ : WittVector 2 R) : R :=
  ∏ n ∈ Finset.range M, (1 + ξ.coeff n + (ξ.coeff n) ^ 2)

/-- Integral cube-zero Witt exponential for odd primes `p ≥ 3` when `2` is a unit:
`∏_{n < M} (1 + ξ_n + 2⁻¹ ξ_n²)`. -/
def wittExpOddCube {R : Type*} [CommRing R] (p M : ℕ) (u2 : Rˣ) (ξ : WittVector p R) : R :=
  ∏ n ∈ Finset.range M, (1 + ξ.coeff n + u2.inv * (ξ.coeff n) ^ 2)

theorem main :
    -- Pillar 1: Exact display sequence & formal group law reconstruction over any nilpotent ℚ-algebra
    (∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra ℚ R]
        (I : Ideal R) (N : ℕ), 1 ≤ N → I ^ N = 0 →
        -- 1a. Ghost-component formula & landing in Ĝ_m(I)
        (∀ (M : ℕ) (ξ : WittVector p R), HasNilpSupport p I M ξ →
          wittExpQ p N M ξ = truncExp N (wittGhostSum p N M ξ) ∧
          IsFormalGm I (wittExpQ p N M ξ)) ∧
        -- 1b. Support-independence of wittExpQ
        (∀ (M1 M2 : ℕ) (ξ : WittVector p R),
          HasNilpSupport p I M1 ξ → HasNilpSupport p I M2 ξ →
          wittExpQ p N M1 ξ = wittExpQ p N M2 ξ) ∧
        -- 1c. Homomorphism on Ŵ_p(I)
        (∀ (M : ℕ) (ξ η : WittVector p R),
          HasNilpSupport p I M ξ → HasNilpSupport p I M η →
          HasNilpSupport p I (M + 2 * N) (ξ + η) ∧
          wittExpQ p N (M + 2 * N) (ξ + η) = wittExpQ p N M ξ * wittExpQ p N M η) ∧
        -- 1d. Injectivity of (id - V) on Ŵ_p(I)
        (∀ ξ : WittVector p R, IsNilpWitt p I ξ →
          ξ - WittVector.verschiebung ξ = 0 → ξ = 0) ∧
        -- 1e. Exactness at Ŵ_p(I): ker(Φ) = Im(id - V)
        (∀ (M : ℕ) (ξ : WittVector p R), HasNilpSupport p I M ξ →
          (wittExpQ p N M ξ = 1 ↔
            ∃ η : WittVector p R, IsNilpWitt p I η ∧ ξ = η - WittVector.verschiebung η)) ∧
        -- 1f. Surjectivity of Φ and reconstruction of the formal group law X + Y + X * Y
        (∃ s : R → WittVector p R,
          (∀ a ∈ I, HasNilpSupport p I 1 (s a) ∧ wittExpQ p N 1 (s a) = 1 + a) ∧
          (∀ a ∈ I, ∀ b ∈ I,
            wittExpQ p N (1 + 2 * N) (s a + s b) - 1 = a + b + a * b))) ∧
    -- Pillar 2a: Integral cube-zero display sequence for p = 2 (no invertibility of 2 required)
    (∀ (R : Type) [CommRing R] (I : Ideal R), I ^ 3 = 0 →
      (∀ ξ η : WittVector 2 R, (∀ n, ξ.coeff n ∈ I) → (∀ n, η.coeff n ∈ I) →
        (ξ + η).coeff 0 = ξ.coeff 0 + η.coeff 0 ∧
        ∀ n, (ξ + η).coeff (n + 1) = ξ.coeff (n + 1) + η.coeff (n + 1) - ξ.coeff n * η.coeff n) ∧
      (∀ (M : ℕ) (ξ η : WittVector 2 R),
        HasNilpSupport 2 I M ξ → HasNilpSupport 2 I M η →
        HasNilpSupport 2 I (M + 1) (ξ + η) ∧
        wittExp2Cube (M + 1) (ξ + η) = wittExp2Cube M ξ * wittExp2Cube M η) ∧
      (∀ (M : ℕ) (ξ : WittVector 2 R), HasNilpSupport 2 I M ξ →
        IsFormalGm I (wittExp2Cube M ξ) ∧
        (wittExp2Cube M ξ = 1 ↔
          ∃ η : WittVector 2 R, IsNilpWitt 2 I η ∧ ξ = η - WittVector.verschiebung η)) ∧
      (∀ a ∈ I, ∀ b ∈ I,
        wittExp2Cube 1 (singleWitt 2 (a - a ^ 2)) = 1 + a ∧
        wittExp2Cube 2 (singleWitt 2 (a - a ^ 2) + singleWitt 2 (b - b ^ 2)) - 1 =
          a + b + a * b)) ∧
    -- Pillar 2b: Integral cube-zero display sequence for odd primes p ≥ 3 (when 2 is a unit)
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (R : Type) [CommRing R] (u2 : Rˣ), (u2 : R) = 2 →
      ∀ (I : Ideal R), I ^ 3 = 0 →
      (∀ ξ η : WittVector p R, (∀ n, ξ.coeff n ∈ I) → (∀ n, η.coeff n ∈ I) →
        ∀ n, (ξ + η).coeff n = ξ.coeff n + η.coeff n) ∧
      (∀ (M : ℕ) (ξ η : WittVector p R),
        HasNilpSupport p I M ξ → HasNilpSupport p I M η →
        HasNilpSupport p I M (ξ + η) ∧
        wittExpOddCube p M u2 (ξ + η) = wittExpOddCube p M u2 ξ * wittExpOddCube p M u2 η) ∧
      (∀ (M : ℕ) (ξ : WittVector p R), HasNilpSupport p I M ξ →
        IsFormalGm I (wittExpOddCube p M u2 ξ) ∧
        (wittExpOddCube p M u2 ξ = 1 ↔
          ∃ η : WittVector p R, IsNilpWitt p I η ∧ ξ = η - WittVector.verschiebung η)) ∧
      (∀ a ∈ I, ∀ b ∈ I,
        wittExpOddCube p 1 u2 (singleWitt p (a - u2.inv * a ^ 2)) = 1 + a ∧
        wittExpOddCube p 1 u2
          (singleWitt p (a - u2.inv * a ^ 2) + singleWitt p (b - u2.inv * b ^ 2)) - 1 =
          a + b + a * b)) ∧
    -- Pillar 3: Concrete instantiation on N = p (ℤ / p³ℤ) = p W(𝔽_p) / p³ for every prime p
    (∀ (p : ℕ) [Fact p.Prime],
      (Ideal.span ({(p : ZMod (p ^ 3))} : Set (ZMod (p ^ 3)))) ^ 3 = 0 ∧
      (p ≠ 2 → ∃ u2 : (ZMod (p ^ 3))ˣ, (u2 : ZMod (p ^ 3)) = 2)) := by
  sorry

end OMA.S_mo_337016
