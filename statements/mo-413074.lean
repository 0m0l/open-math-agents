import Mathlib

/-!
# Non-commutative Fourier–Plancherel transform on finite Heisenberg groups

Source: https://mathoverflow.net/questions/413074
Credit: @Faisven22

Scope. The question asks for a Plancherel-isometric linear transform `ℱ` on the discrete
Heisenberg group turning convolution into a non-commutative blockwise product on minimal
frequency spaces. We formalize the finite Heisenberg quotients `H₃(ℤ/pℤ)` for every prime `p`,
represented by triples `(x, y, z) : ZMod p × ZMod p × ZMod p` corresponding to the upper
unitriangular matrices `[[1, x, z], [0, 1, y], [0, 0, 1]]` with group law
`(x₁, y₁, z₁) * (x₂, y₂, z₂) = (x₁ + x₂, y₁ + y₂, z₁ + z₂ + x₁ * y₂)`.

The transform `ℱ` maps `f : H(p) → ℂ` to:
- `p²` one-dimensional Fourier coefficients `fourier1D f a b : ℂ` (for `a, b : ZMod p`), and
- `p - 1` matrix-valued Schrödinger Fourier coefficients `fourierSchrod f l : Matrix (ZMod p) (ZMod p) ℂ`
  (for `l : ZMod p` with `l ≠ 0`).

The theorem establishes:
1. Convolution becomes scalar multiplication on each 1D block:
   `fourier1D (conv f g) a b = fourier1D f a b * fourier1D g a b`.
2. Convolution becomes `p × p` matrix multiplication on each Schrödinger block:
   `fourierSchrod (conv f g) l = fourierSchrod f l * fourierSchrod g l`.
3. Exact Plancherel identity:
   `∑ x, star (f x) * g x = (1 / p³) ∑ a b, star (fourier1D f a b) * fourier1D g a b
    + (1 / p²) ∑ l ≠ 0, Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l)`.
4. Necessity of a non-commutative product: no injective map into a commutative ring turns
   convolution on `H₃(ℤ/pℤ)` into ring multiplication.

Not formalized: the infinite discrete group `H₃(ℤ)` (`ℓ²(H₃(ℤ))`) and the motivating prime
representation problem `q = wx - xy + yz`.
-/

open scoped BigOperators

namespace OMA.S_mo_413074

/-- Elements of the finite Heisenberg group `H₃(ℤ/pℤ)` as triples `(x, y, z)`. -/
abbrev Heis (p : ℕ) := ZMod p × ZMod p × ZMod p

/-- Multiplication in `H₃(ℤ/pℤ)`: `(x₁, y₁, z₁) * (x₂, y₂, z₂) = (x₁ + x₂, y₁ + y₂, z₁ + z₂ + x₁ y₂)`. -/
def hMul {p : ℕ} (g₁ g₂ : Heis p) : Heis p :=
  (g₁.1 + g₂.1, g₁.2.1 + g₂.2.1, g₁.2.2 + g₂.2.2 + g₁.1 * g₂.2.1)

/-- Additive character `e_p(k) = exp(2πi k / p)` on `ZMod p`. -/
noncomputable def addChar {p : ℕ} (k : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (p : ℂ))

/-- Convolution of two functions on `H₃(ℤ/pℤ)`. -/
def conv {p : ℕ} [NeZero p] (f g : Heis p → ℂ) (x : Heis p) : ℂ :=
  ∑ u : Heis p, ∑ v : Heis p, if hMul u v = x then f u * g v else 0

/-- 1D character `χ_{a,b}(x, y, z) = e_p(a*x + b*y)`. -/
noncomputable def char1D {p : ℕ} (a b : ZMod p) (g : Heis p) : ℂ :=
  addChar (a * g.1 + b * g.2.1)

/-- 1D Fourier coefficient of `f` at `(a, b)`. -/
noncomputable def fourier1D {p : ℕ} [NeZero p] (f : Heis p → ℂ) (a b : ZMod p) : ℂ :=
  ∑ g : Heis p, f g * char1D a b g

/-- Schrödinger representation `π_l(x, y, z) ∈ M_{p×p}(ℂ)` acting by
`(π_l(x, y, z))_{i, j} = e_p(l * (z + i * y))` if `(j : ZMod p) = (i : ZMod p) + x`, else `0`. -/
noncomputable def schrod {p : ℕ} (l : ZMod p) (g : Heis p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun i j => if j = i + g.1 then addChar (l * (g.2.2 + i * g.2.1)) else 0

/-- Matrix-valued Schrödinger Fourier coefficient of `f` at `l`. -/
noncomputable def fourierSchrod {p : ℕ} [NeZero p] (f : Heis p → ℂ) (l : ZMod p) :
    Matrix (ZMod p) (ZMod p) ℂ :=
  ∑ g : Heis p, f g • schrod l g

/-- Main theorem: convolution homomorphism, exact Plancherel identity, and necessity of
non-commutativity on `H₃(ℤ/pℤ)` for every prime `p`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ (f g : Heis p → ℂ) (a b : ZMod p),
        fourier1D (conv f g) a b = fourier1D f a b * fourier1D g a b) ∧
      (∀ (f g : Heis p → ℂ) (l : ZMod p),
        fourierSchrod (conv f g) l = fourierSchrod f l * fourierSchrod g l) ∧
      (∀ (f g : Heis p → ℂ),
        ∑ x : Heis p, star (f x) * g x =
          (1 / (p : ℂ) ^ 3) * (∑ a : ZMod p, ∑ b : ZMod p,
            star (fourier1D f a b) * fourier1D g a b) +
          (1 / (p : ℂ) ^ 2) * (∑ l ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
            Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l))) ∧
      (∀ (R : Type) [CommRing R] (Φ : (Heis p → ℂ) → R),
        Function.Injective Φ →
        ¬ (∀ f g, Φ (conv f g) = Φ f * Φ g)) := by
  sorry

end OMA.S_mo_413074
