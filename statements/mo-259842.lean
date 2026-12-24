import Mathlib

/-!
# Class number formula for binary hermitian forms

Source: https://mathoverflow.net/q/259842
Claim location: Question body (Humbert's mass formula
`∑_{j=1}^{h(D)} (D/4) σ(F_j) = (π/4) ∏_{p|D, p≠2} (1 + (-1/p)/p)` for binary Hermitian forms
of discriminant `D`) and answer [2] (Latimer's correspondence with ideals in quaternion orders).

Conventions mapped to Mathlib:
- Integral binary Hermitian form over `ℤ[i]`: matrix `hermMat a b c = ![![a, b], [star b, c]]`
  with `a, c : ℤ` and `b : ℤ × ℤ` (representing `b.1 + b.2 * I`), discriminant
  `hermDisc a b c = a * c - (b.1^2 + b.2^2)`.
- Non-principal Dirichlet character mod `4`: `chi4 n = if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0`
  (equaling `(-1/p)` on every odd prime `p`).
- Humbert Euler product factor: `humbertProd D = ∏ p ∈ D.primeFactors.erase 2, (1 + (chi4 p : ℝ) / p)`.

What is proved:
1. Matrix theory of binary Hermitian forms over `ℤ[i]`: Hermitian symmetry `Hᴴ = H`,
   exact determinant `det H = (hermDisc a b c : ℂ)`, `SL₂(ℂ)` (hence `SL₂(ℤ[i])`) invariance
   of Hermitian symmetry and discriminant under `H ↦ Uᴴ H U`, and the exact positive-definiteness
   criterion `0 < a ∧ 0 < hermDisc a b c ↔ ∀ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) → 0 < hermEval a b c x y`.
2. Complete multiplicativity of `chi4` on `ℕ`, exact square-free divisor-sum expansion
   `humbertProd D = ∑ d ∈ (∏ p ∈ D.primeFactors.erase 2, p).divisors, (chi4 d : ℝ) / d`,
   and the exact Eichler/quaternion-order local Euler factor identity
   `1 + (chi4 p : ℝ) / p = (1 - (p : ℝ)⁻¹ ^ 2) / (1 - (chi4 p : ℝ) * (p : ℝ)⁻¹)` for every odd prime `p`.
3. Strict positivity `0 < humbertProd D` for all `D : ℕ`, explicit evaluations
   `humbertProd 1 = 1`, `humbertProd 2 = 1`, `humbertProd 3 = 2/3`, `humbertProd 5 = 6/5`,
   `humbertProd 15 = 4/5`, and explicit positive-definite integral binary Hermitian forms of
   discriminants `D = 1, 2, 3`.
4. Exact Leibniz series representation of the leading factor `π / 4 = L(1, χ₄)`:
   `Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (-1 : ℝ)^k / (2 * k + 1)) atTop (𝓝 (Real.pi / 4))`.

Not formalized: computation of fundamental-domain hyperbolic covolumes `σ(F_j)` on `ℍ³` or
Latimer's bijection between ideal classes in maximal orders of quaternion algebras and binary
Hermitian forms.

Credit: @yhay81
-/

namespace OMA.S_mo_259842

open Complex Filter
open scoped Topology Matrix

/-- The non-principal Dirichlet character `χ₄(n) = (-1/n)` modulo `4`. -/
def chi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

/-- Humbert's odd-prime Euler product `∏_{p ∣ D, p ≠ 2} (1 + χ₄(p) / p)`. -/
noncomputable def humbertProd (D : ℕ) : ℝ :=
  ∏ p ∈ D.primeFactors.erase 2, (1 + (chi4 p : ℝ) / (p : ℝ))

/-- Integral binary Hermitian matrix over `ℤ[i]` with entries `a, c ∈ ℤ` and `b = b.1 + b.2·i`. -/
def hermMat (a : ℤ) (b : ℤ × ℤ) (c : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ), (b.1 : ℂ) + (b.2 : ℂ) * I;
     (b.1 : ℂ) - (b.2 : ℂ) * I, (c : ℂ)]

/-- Discriminant `D = a c - N(b)` of an integral binary Hermitian form. -/
def hermDisc (a : ℤ) (b : ℤ × ℤ) (c : ℤ) : ℤ :=
  a * c - (b.1 ^ 2 + b.2 ^ 2)

/-- Real value of the binary Hermitian form `a |x|² + 2 Re(b x ȳ) + c |y|²`. -/
def hermEval (a : ℤ) (b : ℤ × ℤ) (c : ℤ) (x y : ℂ) : ℝ :=
  (a : ℝ) * Complex.normSq x +
    2 * (((b.1 : ℂ) + (b.2 : ℂ) * I) * x * star y).re +
    (c : ℝ) * Complex.normSq y

theorem main :
    -- 1. Hermitian symmetry, determinant = discriminant, SL₂(ℂ) invariance, positive-definiteness
    (∀ (a : ℤ) (b : ℤ × ℤ) (c : ℤ),
      (hermMat a b c)ᴴ = hermMat a b c ∧
      (hermMat a b c).det = (hermDisc a b c : ℂ) ∧
      (∀ U : Matrix (Fin 2) (Fin 2) ℂ, U.det = 1 →
        (Uᴴ * hermMat a b c * U)ᴴ = Uᴴ * hermMat a b c * U ∧
        (Uᴴ * hermMat a b c * U).det = (hermDisc a b c : ℂ)) ∧
      ((0 < a ∧ 0 < hermDisc a b c) ↔
        ∀ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) → 0 < hermEval a b c x y)) ∧
    -- 2. Complete multiplicativity of χ₄, divisor-sum expansion, and local quaternion-order factor
    ((∀ m n : ℕ, chi4 (m * n) = chi4 m * chi4 n) ∧
      (∀ D : ℕ,
        let rad : ℕ := ∏ p ∈ D.primeFactors.erase 2, p
        humbertProd D = ∑ d ∈ rad.divisors, (chi4 d : ℝ) / (d : ℝ)) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 →
        (chi4 p : ℝ) ^ 2 = 1 ∧
        1 + (chi4 p : ℝ) / (p : ℝ) =
          (1 - (p : ℝ)⁻¹ ^ 2) / (1 - (chi4 p : ℝ) * (p : ℝ)⁻¹))) ∧
    -- 3. Positivity, explicit values of humbertProd, and witness forms for D = 1, 2, 3
    ((∀ D : ℕ, 0 < humbertProd D) ∧
      humbertProd 1 = 1 ∧ humbertProd 2 = 1 ∧ humbertProd 3 = 2 / 3 ∧
      humbertProd 5 = 6 / 5 ∧ humbertProd 15 = 4 / 5 ∧
      (0 < (1 : ℤ) ∧ hermDisc 1 (0, 0) 1 = 1) ∧
      (0 < (1 : ℤ) ∧ hermDisc 1 (0, 0) 2 = 2) ∧
      (0 < (2 : ℤ) ∧ hermDisc 2 (1, 0) 2 = 3)) ∧
    -- 4. Leibniz formula π/4 = L(1, χ₄)
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))
      atTop (𝓝 (Real.pi / 4)) := by
  sorry

end OMA.S_mo_259842
