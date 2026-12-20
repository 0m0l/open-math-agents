import Mathlib

/-!
# On Kohnen's version of the Shimura lift

Source: https://mathoverflow.net/questions/514660
Credit: @chenyangsu

Let `f ∈ S_{k+1/2}(Γ₀(N), χ)` be a cusp form of half-integral weight, so `4 ∣ N`, lying in
the Kohnen plus space: its `n`-th Fourier coefficient vanishes when `(-1)^k n ≡ 2, 3 (mod 4)`.
Assume that `χ` is a quadratic character whose conductor divides `N/4`, and `k ≥ 2`.
Kohnen (for `N/4` odd squarefree) and his successors (for `N/4` squarefree) proved that the
Shimura lift of `f` lies in `S_{2k}(Γ₀(N/4), χ²)`; by Shimura and Niwa it always lies in level
`N/2`. The question asks whether the level always drops to `N/4` without assuming that `N/4`
is squarefree, or whether there is a counterexample. The theorem `main` states the positive
answer (the level drop holds for every `N/4`); a counterexample would refute it.

## Conventions

The conventions are those of H. Cohen, *The Shimura lift and Hilbert modular forms*,
arXiv:2608.29439, §2.1, §2.2 and Definition 3.6 / Theorem 3.7, where this question is
recorded after Theorem 3.7.

* We write `N = 4 * M` with `M ≥ 1`. A Dirichlet character modulo `N` whose conductor divides
  `M = N/4` is the same as a Dirichlet character `χ` modulo `M`, so we take
  `χ : DirichletCharacter ℂ M`. Quadratic means `χ ^ 2 = 1` (possibly trivial; the trivial
  character is Kohnen's original case, and Cohen's Theorem 3.7 (2) says `possibly trivial`).
  Then `χ²` is the principal character modulo `M`, which is trivial on `Γ₀(M)`, so
  `S_{2k}(Γ₀(N/4), χ²)` is Mathlib's `CuspForm (Gamma0 M) (2 * k)`.
* `θ(τ) = ∑_{n ∈ ℤ} q^{n²}` with `q = exp(2πiτ)`; in Mathlib this is `jacobiTheta (2 * τ)`.
  It has no zeros on the upper half plane. Shimura's automorphy factor on `Γ₀(4)` is
  `j(γ, τ) = θ(γτ) / θ(τ)`, and `f ∈ S_{k+1/2}(Γ₀(N), χ)` means: `f` is holomorphic on the
  upper half plane, `f(γτ) = χ(d) j(γ, τ)^(2k+1) f(τ)` for every `γ = (a, b; c, d) ∈ Γ₀(N)`,
  and `f` vanishes at every cusp, i.e. for every `α = (a, b; c, d) ∈ SL(2, ℤ)` the function
  `|f(ατ)| |cτ + d|^(-(k+1/2))` tends to `0` as `Im τ → ∞` (uniformly in `Re τ`, which is
  what Mathlib's filter `atImInfty` means). This is the analogue of Mathlib's `IsZeroAt` for
  the slash action in weight `k + 1/2`. For an odd `χ` the space is `0` (take `γ = -1`).
* Since `T = (1, 1; 0, 1) ∈ Γ₀(N)` and `θ(τ + 1) = θ(τ)`, `f` is `1`-periodic and has a
  Fourier expansion `f(τ) = ∑_{n ≥ 0} a(n) q^n`. We quantify over the coefficient sequence
  `a : ℕ → ℂ` with the hypothesis that this series converges to `f(τ)` for every `τ`; such an
  `a` exists and is unique, so this is the same as speaking of the coefficients of `f`.
* `D` is a fundamental discriminant (including `D = 1`) with `sign(D) = (-1)^k`, and
  `χ_D(d) = (D / d)` is the Kronecker symbol. The Shimura-Kohnen lift is
  `S_D(f) = ∑_{n ≥ 1} A_D(n) q^n` with
  `A_D(n) = ∑_{d ∣ n} χ(d) χ_D(d) d^(k-1) a(|D| (n/d)²)`,
  where `χ(d)` is the value of `χ` as a character modulo `M = N/4` (so it is `0` when
  `gcd(d, M) > 1`, and even divisors `d` are included when `M` is odd). This is Cohen's
  `S_2(h, D)` (Definition 3.6) for a cusp form `h`, whose constant term is `0`.
* The Kronecker symbol is `(D / d) = (D / 2)^e (D / d')` for `d = 2^e d'` with `d'` odd,
  where `(D / d')` is Mathlib's `jacobiSym` and `(D / 2)` is `0` for even `D`, `1` for
  `D ≡ ±1 (mod 8)` and `-1` for `D ≡ ±3 (mod 8)`.
-/

namespace OMA.S_mo_514660

open UpperHalfPlane Filter Topology
open scoped Manifold MatrixGroups

/-- Shimura's theta function `θ(τ) = ∑_{n ∈ ℤ} exp(2πi n² τ)`. -/
noncomputable def theta (τ : ℂ) : ℂ := jacobiTheta (2 * τ)

/-- Shimura's automorphy factor `j(γ, τ) = θ(γτ) / θ(τ)`. -/
noncomputable def thetaFactor (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  theta ((γ • τ : ℍ) : ℂ) / theta (τ : ℂ)

/-- `f ∈ S_{k+1/2}(Γ₀(4M), χ)`: holomorphic on the upper half plane, Shimura's transformation
law `f(γτ) = χ(d) j(γ, τ)^(2k+1) f(τ)` on `Γ₀(4M)`, and vanishing at every cusp. -/
def IsHalfIntegralCuspForm (k M : ℕ) (χ : DirichletCharacter ℂ M) (f : ℍ → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
  (∀ γ ∈ CongruenceSubgroup.Gamma0 (4 * M), ∀ τ : ℍ,
    f (γ • τ) = χ ((γ 1 1 : ℤ) : ZMod M) * thetaFactor γ τ ^ (2 * k + 1) * f τ) ∧
  (∀ α : SL(2, ℤ),
    Tendsto (fun τ : ℍ =>
        ‖f (α • τ)‖ * ‖((α 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((α 1 1 : ℤ) : ℂ)‖ ^ (-((k : ℝ) + 1 / 2)))
      atImInfty (𝓝 0))

/-- `a` is the Fourier expansion of `f`: `f(τ) = ∑_{n ≥ 0} a(n) exp(2πinτ)`. -/
def IsFourierExpansion (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * n * τ)) (f τ)

/-- Kohnen plus space condition: `a(n) = 0` whenever `(-1)^k n ≡ 2, 3 (mod 4)`. -/
def InPlusSpace (k : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, ((-1 : ℤ) ^ k * n) % 4 = 2 ∨ ((-1 : ℤ) ^ k * n) % 4 = 3 → a n = 0

/-- `D` is a fundamental discriminant: either `D ≡ 1 (mod 4)` and `D` is squarefree, or
`D = 4m` with `m ≡ 2, 3 (mod 4)` and `m` squarefree. This includes `D = 1`. -/
def IsFundamentalDiscriminant (D : ℤ) : Prop :=
  (D % 4 = 1 ∧ Squarefree D) ∨
  (D % 4 = 0 ∧ ((D / 4) % 4 = 2 ∨ (D / 4) % 4 = 3) ∧ Squarefree (D / 4))

/-- The Kronecker symbol `(D / 2)`. -/
def kroneckerTwo (D : ℤ) : ℤ :=
  if D % 2 = 0 then 0 else if D % 8 = 1 ∨ D % 8 = 7 then 1 else -1

/-- The Kronecker symbol `(D / d)` for `d ≥ 1`: writing `d = 2^e d'` with `d'` odd, it is
`(D / 2)^e` times the Jacobi symbol `(D / d')`. -/
def kronecker (D : ℤ) (d : ℕ) : ℤ :=
  kroneckerTwo D ^ (d.factorization 2) * jacobiSym D (d / 2 ^ (d.factorization 2))

/-- The `n`-th coefficient of the Shimura-Kohnen lift `S_D(f)`:
`A_D(n) = ∑_{d ∣ n} χ(d) (D / d) d^(k-1) a(|D| (n/d)²)`, with `χ` taken modulo `M = N/4`. -/
noncomputable def liftCoeff (k M : ℕ) (χ : DirichletCharacter ℂ M) (D : ℤ) (a : ℕ → ℂ)
    (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors,
    χ (d : ZMod M) * (kronecker D d : ℂ) * (d : ℂ) ^ (k - 1) * a (D.natAbs * (n / d) ^ 2)

/-- For `k ≥ 2`, `N = 4M`, `χ` quadratic modulo `M = N/4`, `f` in the Kohnen plus space of
`S_{k+1/2}(Γ₀(N), χ)` and `D` a fundamental discriminant with `sign(D) = (-1)^k`, the
Shimura-Kohnen lift `S_D(f)` is a cusp form of weight `2k` on `Γ₀(N/4)` (with the trivial
character `χ²`), with no squarefreeness assumption on `N/4`. -/
theorem main :
    ∀ (k M : ℕ), 2 ≤ k → 0 < M →
    ∀ (χ : DirichletCharacter ℂ M), χ ^ 2 = 1 →
    ∀ (f : ℍ → ℂ), IsHalfIntegralCuspForm k M χ f →
    ∀ (a : ℕ → ℂ), IsFourierExpansion f a → InPlusSpace k a →
    ∀ (D : ℤ), IsFundamentalDiscriminant D → 0 < (-1 : ℤ) ^ k * D →
    ∃ F : CuspForm (CongruenceSubgroup.Gamma0 M) (2 * k : ℤ),
      ∀ τ : ℍ, HasSum
        (fun n : ℕ => liftCoeff k M χ D a n * Complex.exp (2 * Real.pi * Complex.I * n * τ))
        (F τ) := by
  sorry

end OMA.S_mo_514660
