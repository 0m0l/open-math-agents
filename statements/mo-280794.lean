import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Riemann's Characterization of the Gauss Hypergeometric Equation and ₂F₁ (mo-280794)

Formalizes Riemann's 1857 characterization of the Gauss hypergeometric differential
equation and `₂F₁(a, b; c; z)` from global monodromy and local regular-singularity
data at `{0, 1, ∞}` over any field `K` of characteristic zero:

1. **Wronskian ODE uniqueness and `GL₂` monodromy invariance**: a basis `(y₁, y₂)`
   with nonvanishing Wronskian `W = y₁ y₂' - y₁' y₂` uniquely determines a monic
   second-order linear ODE `y'' + p y' + q y = 0` whose coefficients `p, q` are
   strictly invariant under invertible `GL₂(K)` linear transformations (analytic
   continuation / monodromy).
2. **Fuchs' relation and uniqueness of Riemann's P-equation**: matching the indicial
   polynomials at `{0, 1, ∞}` to local exponents `(α₀, β₀)`, `(α₁, β₁)`, `(α_∞, β_∞)`
   forces Fuchs' relation `α₀ + β₀ + α₁ + β₁ + α_∞ + β_∞ = 1` and uniquely determines
   the rational coefficients `riemannP` and `riemannQ`.
3. **Papperitz gauge reduction to Gauss's hypergeometric ODE**: the gauge factor
   `z^{α₀} (1 - z)^{α₁}` (via logarithmic derivative `ℓ(z) = α₀/z + α₁/(z - 1)`)
   transforms Riemann's P-equation identically into Gauss's hypergeometric equation
   `z(1 - z) u'' + (c - (a + b + 1) z) u' - a b u = 0` with
   `a = α₀ + α₁ + α_∞`, `b = α₀ + α₁ + β_∞`, `c = 1 + α₀ - β₀`.
4. **Frobenius uniqueness of `₂F₁(a, b; c; z)`**: formal power series solutions of
   the Gauss hypergeometric ODE with `c ∉ ℤ_{≤0}` are unique up to scalar multiple
   and equal `u₀ · ∑ ((a)_n (b)_n / ((c)_n n!)) z^n`; swapping `α₀ ↔ β₀` yields the
   second Frobenius branch `(a + 1 - c, b + 1 - c, 2 - c)`.
5. **Möbius `z ↦ 1 - z` symmetry**: `z ↦ 1 - z` transforms Riemann's P-equation into
   the P-equation with `(α₀, β₀)` and `(α₁, β₁)` exchanged.
-/

namespace OMA.S_mo_280794

/-- Wronskian determinant `W = y₁ y₂' - y₁' y₂`. -/
def wronskian {K : Type*} [Ring K] (y1 y1' y2 y2' : K) : K :=
  y1 * y2' - y1' * y2

/-- First-order coefficient `p = -(y₁ y₂'' - y₁'' y₂) / W` of the Wronskian ODE. -/
def wronskianP {K : Type*} [Field K] (y1 y1' y1'' y2 y2' y2'' : K) : K :=
  -(y1 * y2'' - y1'' * y2) / wronskian y1 y1' y2 y2'

/-- Zeroth-order coefficient `q = (y₁' y₂'' - y₁'' y₂') / W` of the Wronskian ODE. -/
def wronskianQ {K : Type*} [Field K] (y1 y1' y1'' y2 y2' y2'' : K) : K :=
  (y1' * y2'' - y1'' * y2') / wronskian y1 y1' y2 y2'

/-- Indicial polynomial `ρ(ρ - 1) + A ρ + B` of a second-order regular singular point. -/
def indicialPoly {K : Type*} [Ring K] (A B ρ : K) : K :=
  ρ * (ρ - 1) + A * ρ + B

/-- First-order rational coefficient of Riemann's P-differential equation. -/
def riemannP {K : Type*} [Field K] (α0 β0 α1 β1 z : K) : K :=
  (1 - α0 - β0) / z + (1 - α1 - β1) / (z - 1)

/-- Zeroth-order rational coefficient of Riemann's P-differential equation. -/
def riemannQ {K : Type*} [Field K] (α0 β0 α1 β1 αi βi z : K) : K :=
  (α0 * β0) / z ^ 2 + (α1 * β1) / (z - 1) ^ 2 +
    (αi * βi - α0 * β0 - α1 * β1) / (z * (z - 1))

/-- Logarithmic derivative `ℓ(z) = α₀ / z + α₁ / (z - 1)` of the Papperitz gauge factor
    `z^{α₀} (1 - z)^{α₁}`. -/
def gaugeLogDeriv {K : Type*} [Field K] (α0 α1 z : K) : K :=
  α0 / z + α1 / (z - 1)

/-- Derivative `ℓ'(z) = -α₀ / z² - α₁ / (z - 1)²` of `gaugeLogDeriv`. -/
def gaugeLogDeriv' {K : Type*} [Field K] (α0 α1 z : K) : K :=
  -α0 / z ^ 2 - α1 / (z - 1) ^ 2

/-- Pochhammer rising factorial `(x)_n = x (x + 1) ⋯ (x + n - 1)`. -/
def pochhammer {K : Type*} [Semiring K] (x : K) : ℕ → K
  | 0 => 1
  | n + 1 => pochhammer x n * (x + (n : K))

/-- Coefficient `((a)_n (b)_n) / ((c)_n n!)` of `z^n` in the Gauss hypergeometric series
    `₂F₁(a, b; c; z)`. -/
def hypCoeff {K : Type*} [Field K] (a b c : K) : ℕ → K
  | 0 => 1
  | n + 1 =>
    hypCoeff a b c n * ((a + (n : K)) * (b + (n : K))) /
      ((c + (n : K)) * ((n + 1 : ℕ) : K))

/-- Coefficient of `z^n` in the Gauss hypergeometric operator
    `L_{a,b,c}(u) = z(1 - z) u'' + (c - (a + b + 1) z) u' - a b u`
    acting on a formal power series `∑ u_n z^n`. -/
def gaussOpCoeff {K : Type*} [CommRing K] (a b c : K) (u : ℕ → K) (n : ℕ) : K :=
  ((n + 1 : ℕ) : K) * ((n : K) + c) * u (n + 1) - ((n : K) + a) * ((n : K) + b) * u n

/-- Main theorem (mo-280794): Riemann's characterization of the Gauss hypergeometric
    differential equation and `₂F₁(a, b; c; z)`. -/
theorem main :
    -- (1) Wronskian ODE uniqueness and GL₂ monodromy invariance
    (∀ {K : Type*} [Field K] (y1 y1' y1'' y2 y2' y2'' : K),
      wronskian y1 y1' y2 y2' ≠ 0 →
      (y1'' + wronskianP y1 y1' y1'' y2 y2' y2'' * y1' +
          wronskianQ y1 y1' y1'' y2 y2' y2'' * y1 = 0) ∧
      (y2'' + wronskianP y1 y1' y1'' y2 y2' y2'' * y2' +
          wronskianQ y1 y1' y1'' y2 y2' y2'' * y2 = 0) ∧
      (∀ p q : K, y1'' + p * y1' + q * y1 = 0 → y2'' + p * y2' + q * y2 = 0 →
        p = wronskianP y1 y1' y1'' y2 y2' y2'' ∧ q = wronskianQ y1 y1' y1'' y2 y2' y2'') ∧
      (∀ A B C D : K, A * D - B * C ≠ 0 →
        wronskian (A * y1 + B * y2) (A * y1' + B * y2')
          (C * y1 + D * y2) (C * y1' + D * y2') =
          (A * D - B * C) * wronskian y1 y1' y2 y2' ∧
        wronskianP (A * y1 + B * y2) (A * y1' + B * y2') (A * y1'' + B * y2'')
          (C * y1 + D * y2) (C * y1' + D * y2') (C * y1'' + D * y2'') =
          wronskianP y1 y1' y1'' y2 y2' y2'' ∧
        wronskianQ (A * y1 + B * y2) (A * y1' + B * y2') (A * y1'' + B * y2'')
          (C * y1 + D * y2) (C * y1' + D * y2') (C * y1'' + D * y2'') =
          wronskianQ y1 y1' y1'' y2 y2' y2'')) ∧
    -- (2) Fuchs' relation and unique determination of Riemann's P-equation parameters
    (∀ {K : Type*} [Field K] [CharZero K]
      (α0 β0 α1 β1 αi βi A0 A1 B0 B1 C : K),
      (∀ ρ : K, indicialPoly A0 B0 ρ = (ρ - α0) * (ρ - β0)) →
      (∀ ρ : K, indicialPoly A1 B1 ρ = (ρ - α1) * (ρ - β1)) →
      (∀ ρ : K, indicialPoly (2 - A0 - A1) (B0 + B1 + C) ρ = (ρ - αi) * (ρ - βi)) →
      α0 + β0 + α1 + β1 + αi + βi = 1 ∧
      A0 = 1 - α0 - β0 ∧ A1 = 1 - α1 - β1 ∧
      B0 = α0 * β0 ∧ B1 = α1 * β1 ∧
      C = αi * βi - α0 * β0 - α1 * β1) ∧
    -- (3) Papperitz gauge reduction of Riemann's P-equation to Gauss's hypergeometric ODE
    (∀ {K : Type*} [Field K] (α0 β0 α1 β1 αi βi z u u' u'' : K),
      α0 + β0 + α1 + β1 + αi + βi = 1 →
      z ≠ 0 → z ≠ 1 →
      let a := α0 + α1 + αi
      let b := α0 + α1 + βi
      let c := 1 + α0 - β0
      let ℓ := gaugeLogDeriv α0 α1 z
      let ℓ' := gaugeLogDeriv' α0 α1 z
      z * (1 - z) *
        ((u'' + 2 * ℓ * u' + (ℓ' + ℓ ^ 2) * u) +
          riemannP α0 β0 α1 β1 z * (u' + ℓ * u) +
          riemannQ α0 β0 α1 β1 αi βi z * u) =
        z * (1 - z) * u'' + (c - (a + b + 1) * z) * u' - a * b * u) ∧
    -- (4) Frobenius power series uniqueness of ₂F₁(a, b; c; z) and second Frobenius branch
    (∀ {K : Type*} [Field K] [CharZero K] (a b c : K),
      (∀ n : ℕ, c + (n : K) ≠ 0) →
      (∀ n : ℕ, gaussOpCoeff a b c (hypCoeff a b c) n = 0) ∧
      (∀ n : ℕ, hypCoeff a b c n * pochhammer c n * ((Nat.factorial n : ℕ) : K) =
        pochhammer a n * pochhammer b n) ∧
      (∀ v : ℕ → K, (∀ n : ℕ, gaussOpCoeff a b c v n = 0) →
        ∀ n : ℕ, v n = v 0 * hypCoeff a b c n) ∧
      (∀ α0 β0 α1 β1 αi βi : K,
        a = α0 + α1 + αi → b = α0 + α1 + βi → c = 1 + α0 - β0 →
        β0 + α1 + αi = a + 1 - c ∧
        β0 + α1 + βi = b + 1 - c ∧
        1 + β0 - α0 = 2 - c)) ∧
    -- (5) Möbius z ↦ 1 - z symmetry exchanging exponents at 0 and 1
    (∀ {K : Type*} [Field K] (α0 β0 α1 β1 αi βi z : K),
      z ≠ 0 → z ≠ 1 →
      -riemannP α0 β0 α1 β1 (1 - z) = riemannP α1 β1 α0 β0 z ∧
      riemannQ α0 β0 α1 β1 αi βi (1 - z) = riemannQ α1 β1 α0 β0 αi βi z) := by
  sorry

end OMA.S_mo_280794
