import Mathlib

/-!
# Asymptotics of Sturm-Liouville eigenvalues (KdV/Riccati and Lagrange-inversion polynomials, and inverse-square singularities)

Source: https://mathoverflow.net/questions/506551

Consider the Schrödinger-type Sturm-Liouville problem

  `-y''(x) + q(x) y(x) = λ^2 y(x)`,   `y(0) = y(1) = 0`.

For smooth bounded `q`, the eigenvalues satisfy the large-`n` asymptotic expansion

  `λ_n ~ π n + r_1 / (2 π n) + r_3 / (2 π n)^3 + r_5 / (2 π n)^5 + ⋯`

where

  `r_{2m+1} = -Q_{2m+1}(r_1, r_3, …, r_{2m-1}) + ∫_0^1 P_{2m+1}(q, q', …, q^{(2m)}) dx`,

involving two families of polynomials:
1. `P_{2m+1}` (`kdvPoly m`), the KdV conserved densities arising from the Riccati recurrence
   `R_1 = q`, `R_{n+2} = ∂ R_{n+1} - ∑_{j=1}^n R_j R_{n+1-j}`, with `P_{2m+1} = (-1)^m R_{2m+1}`;
2. `Q_{2m+1}` (`invPoly m`), the Lagrange-inversion / partial-Bell polynomials solving
   Delmastro's formal functional equation

     `f(z) + ∑_{m=0}^∞ x_{2m+1} / (2 f(z) + z)^{2m+1} = 0`

   via `f(z) = -∑_{m=0}^∞ (x_{2m+1} + Q_{2m+1}(x_1, …, x_{2m-1})) / z^{2m+1}`.

MathOverflow 506551 asks for:
- the combinatorial interpretation and structural properties of `P_{2m+1}` and `Q_{2m+1}`
  (positive integrality, quasi-homogeneity, explicit composition/Bell formula, and Lagrange inversion
  characterization), and
- the systematic generalization to singular potentials `q(x) ~ (ν^2 - 1/4) / x^2`.

This file formalizes both parts in `theorem main`:
1. Every nonzero coefficient of the combinatorial polynomial `Q_{2m+1}` (`invPoly m`) is a positive
   integer, and both `invPoly m` and `kdvPoly m` are quasi-homogeneous.
2. In any commutative `ℚ`-algebra `R`, `f = delmastroSeries x` is the unique formal power series
   with zero constant term solving Delmastro's functional equation (written in `t = 1/z`), and
   provides the exact Lagrange inversion equivalence between the formal quantization condition
   and the recursion `r_m = -Q_{2m+1}(r) + I_m`.
3. `kdvPoly 0, 1, 2` and `invPoly 0, 1, 2, 3` agree with the explicit polynomials `P_1, P_3, P_5`
   and `Q_1, Q_3, Q_5, Q_7` listed in the problem.
4. For the singular inverse-square potential `q(x) = (ν^2 - 1/4) / x^2` (arbitrary `ν ∈ ℂ`),
   replacing the divergent integral `∫_0^1 P_{2m+1}(q, …, q^{(2m)}) dx` by its Hadamard finite part
   `-c_{2m+1}(ν) / (2m + 1)` reproduces to all orders the exact Hankel phase series of the Bessel
   function `H_ν^{(1)}`.
5. For every centrifugal potential `q(x) = ℓ(ℓ+1) / x^2` (`ℓ ∈ ℕ`, corresponding to `ν = ℓ + 1/2`),
   there is a strictly increasing sequence of genuine Dirichlet eigenvalues `λ_n` of the singular
   Sturm-Liouville problem `-y'' + (ℓ(ℓ+1)/x^2) y = λ^2 y`, `lim_{x→0⁺} y(x) = 0`, `y(1) = 0`,
   satisfying the all-orders McMahon asymptotic expansion around `a_n = (n + ℓ/2) π` whose
   coefficients are given by the exact same `(P, Q)` recursion with Hadamard finite-part integrals.
-/

namespace OMA.S_mo_506551

/-- Formal total derivative `∂` on `ℤ[q, q', q'', …]` sending `X k` (representing `q^{(k)}`)
to `X (k + 1)`. -/
noncomputable def diffPoly (p : MvPolynomial ℕ ℤ) : MvPolynomial ℕ ℤ :=
  ∑ k ∈ p.vars, MvPolynomial.pderiv k p * MvPolynomial.X (k + 1)

/-- The integer Riccati polynomial sequence `R_n` in variables `X k = q^{(k)}`:
`R_0 = 0`, `R_1 = q`, `R_{n+2} = ∂ R_{n+1} - ∑_{j=1}^n R_j R_{n+1-j}`. -/
noncomputable def riccatiPoly : ℕ → MvPolynomial ℕ ℤ
  | 0 => 0
  | 1 => MvPolynomial.X 0
  | n + 2 =>
      diffPoly (riccatiPoly (n + 1)) -
        ∑ j : Fin n, riccatiPoly (j.1 + 1) * riccatiPoly (n - j.1)
termination_by n => n

/-- The KdV conserved-density polynomial `P_{2m+1}(q, q', …, q^{(2m)}) = (-1)^m R_{2m+1}`. -/
noncomputable def kdvPoly (m : ℕ) : MvPolynomial ℕ ℤ :=
  ((-1 : ℤ) ^ m) • riccatiPoly (2 * m + 1)

/-- The explicit combinatorial / Bell-type polynomial `Q_{2m+1}` in variables `X j`
(representing `r_{2j+1}`), defined as a weighted sum over compositions of `m + 1` into
`k ∈ {2, …, m + 1}` positive parts:

  `Q_{2m+1} = (1 / (2(2m+1))) ∑_{k=2}^{m+1} C(2m+1, k) 2^k ∑_{c_0 + ⋯ + c_{k-1} + k = m+1} ∏ X_{c_i}`. -/
noncomputable def invPoly (m : ℕ) : MvPolynomial ℕ ℚ :=
  ((2 * (2 * m + 1) : ℚ)⁻¹) •
    ∑ k ∈ Finset.Icc 2 (m + 1),
      (((Nat.choose (2 * m + 1) k * 2 ^ k : ℕ) : ℚ)) •
        ∑ c ∈ (Fintype.piFinset fun _ : Fin k => Finset.Iic m).filter
          (fun c => (∑ i : Fin k, (c i + 1)) = m + 1),
          ∏ i : Fin k, MvPolynomial.X (c i)

/-- The odd formal power series `∑_{m=0}^∞ x_m t^{2m+1}` associated to a sequence `x : ℕ → R`. -/
noncomputable def oddSeries {R : Type*} [Semiring R] (x : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun n => if n % 2 = 1 then x (n / 2) else 0

/-- Delmastro's formal series `f(t) = -∑_{m=0}^∞ (x_m + Q_{2m+1}(x)) t^{2m+1}` (with `t = 1/z`). -/
noncomputable def delmastroSeries {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    PowerSeries R :=
  -(oddSeries fun m => x m + MvPolynomial.aeval x (invPoly m))

/-- Coefficient `c_{2m+1}(ν)` in `P_{2m+1}(q, q', …, q^{(2m)})(x) = c_{2m+1}(ν) / x^{2m+2}`
for the inverse-square potential `q(x) = (ν^2 - 1/4) / x^2`. -/
noncomputable def singularKdVCoeff {K : Type*} [Field K] (ν : K) (m : ℕ) : K :=
  MvPolynomial.aeval
    (fun k => ((-1 : K) ^ k) * (Nat.factorial (k + 1) : K) * (ν ^ 2 - 1 / 4))
    (kdvPoly m)

/-- Hadamard finite-part integral `pf ∫_0^1 P_{2m+1}(q, …, q^{(2m)}) dx = -c_{2m+1}(ν) / (2m + 1)`
for `q(x) = (ν^2 - 1/4) / x^2`. -/
noncomputable def singularKdVIntegral {K : Type*} [Field K] (ν : K) (m : ℕ) : K :=
  -(singularKdVCoeff ν m) / (2 * m + 1 : K)

/-- The `k`-th Hankel asymptotic coefficient
`a_k(ν) = ∏_{j=0}^{k-1} (4 ν^2 - (2j + 1)^2) / (k! * 8^k)`. -/
noncomputable def hankelCoeff (ν : ℂ) (k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, (4 * ν ^ 2 - ((2 * j + 1 : ℕ) : ℂ) ^ 2)) /
    ((Nat.factorial k : ℂ) * (8 : ℂ) ^ k)

/-- The formal Hankel amplitude series `A_ν(t) = ∑_{k=0}^∞ (2 i t)^k a_k(ν)` (where `t = 1/(2λ)`). -/
noncomputable def hankelSeries (ν : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => (2 * Complex.I) ^ k * hankelCoeff ν k

/-- Recursive asymptotic expansion coefficients `r_{2m+1}(ν)` for the inverse-square potential
`q(x) = (ν^2 - 1/4) / x^2`, defined by the exact `(P, Q)` recursion
`r_{2m+1}(ν) = -Q_{2m+1}(r_1(ν), …, r_{2m-1}(ν)) + pf ∫_0^1 P_{2m+1}(q, …, q^{(2m)}) dx`. -/
noncomputable def singularR (ν : ℝ) : ℕ → ℝ
  | 0 => singularKdVIntegral ν 0
  | m + 1 =>
      -MvPolynomial.aeval (fun j => if j < m + 1 then singularR ν j else 0) (invPoly (m + 1)) +
        singularKdVIntegral ν (m + 1)
termination_by m => m

/-- `IsSingularDirichletEigenvalue ℓ lam` asserts that `lam > 0` is a Dirichlet eigenvalue of the
singular Sturm-Liouville problem `-y''(x) + (ℓ(ℓ+1) / x^2) y(x) = lam^2 y(x)` on `(0, 1]`, i.e.,
there exists a function `y : ℝ → ℝ` nontrivial on `(0, 1)`, solving the ODE for all `x > 0`,
satisfying `lim_{x → 0⁺} y(x) = 0` and `y(1) = 0`. -/
def IsSingularDirichletEigenvalue (ℓ : ℕ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∃ y : ℝ → ℝ,
    (∃ x ∈ Set.Ioo (0 : ℝ) 1, y x ≠ 0) ∧
    (∀ x : ℝ, 0 < x →
      HasDerivAt (deriv y) ((((ℓ * (ℓ + 1) : ℕ) : ℝ) / x ^ 2 - lam ^ 2) * y x) x ∧
      DifferentiableAt ℝ y x) ∧
    Filter.Tendsto y (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    y 1 = 0

theorem main :
    -- (1) Positive integrality and quasi-homogeneity of `Q_{2m+1}` and `P_{2m+1}`
    ((∀ m d, d ∈ (invPoly m).support →
        ∃ n : ℕ, 0 < n ∧ MvPolynomial.coeff d (invPoly m) = (n : ℚ)) ∧
     (∀ m (t : ℚ) (a : ℕ → ℚ),
        MvPolynomial.aeval (fun j => t ^ (j + 1) * a j) (invPoly m) =
          t ^ (m + 1) * MvPolynomial.aeval a (invPoly m)) ∧
     (∀ m (t : ℤ) (a : ℕ → ℤ),
        MvPolynomial.aeval (fun k => t ^ (k + 2) * a k) (kdvPoly m) =
          t ^ (2 * m + 2) * MvPolynomial.aeval a (kdvPoly m))) ∧
    -- (2) Delmastro's functional equation (existence and uniqueness) and Lagrange inversion
    (∀ (R : Type) [CommRing R] [Algebra ℚ R] (x : ℕ → R),
      (∀ f : PowerSeries R, PowerSeries.constantCoeff f = 0 →
        (f + (oddSeries x).subst
          (PowerSeries.X * PowerSeries.invOfUnit (1 + 2 • (PowerSeries.X * f)) 1) = 0 ↔
          f = delmastroSeries x)) ∧
      (∀ I : ℕ → R,
        oddSeries x = (oddSeries I).subst
          (PowerSeries.X * PowerSeries.invOfUnit (1 + 2 • (PowerSeries.X * oddSeries x)) 1) ↔
        ∀ m, x m = -MvPolynomial.aeval x (invPoly m) + I m)) ∧
    -- (3) Exact agreement with Delmastro's explicit polynomials P_1, P_3, P_5 and Q_1, Q_3, Q_5, Q_7
    ((kdvPoly 0 = MvPolynomial.X 0 ∧
      kdvPoly 1 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 2 ∧
      kdvPoly 2 = 2 * MvPolynomial.X 0 ^ 3 - 5 * MvPolynomial.X 1 ^ 2 -
        6 * MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 4) ∧
     (invPoly 0 = 0 ∧
      invPoly 1 = 2 * MvPolynomial.X 0 ^ 2 ∧
      invPoly 2 = 8 * MvPolynomial.X 0 ^ 3 + 8 * MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      invPoly 3 = 40 * MvPolynomial.X 0 ^ 4 + 60 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        6 * MvPolynomial.X 1 ^ 2 + 12 * MvPolynomial.X 0 * MvPolynomial.X 2)) ∧
    -- (4) All-orders singular inverse-square generalization: Hadamard finite-part integrals of
    --     `P_{2m+1}` at `q(x) = (ν^2 - 1/4)/x^2` match the Hankel phase series for all `ν ∈ ℂ`
    (∀ ν : ℂ,
      (PowerSeries.exp ℂ).subst ((-2 * Complex.I) • oddSeries (singularKdVIntegral ν)) *
        (hankelSeries ν).subst (-PowerSeries.X) = hankelSeries ν) ∧
    -- (5) Analytic all-orders eigenvalue asymptotics for every singular centrifugal potential
    --     `q(x) = ℓ(ℓ+1) / x^2` (`ℓ ∈ ℕ`) via the `(P, Q)` recursion
    (∀ ℓ : ℕ, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ lam : ℕ → ℝ,
      StrictMonoOn lam {n | N₀ ≤ n} ∧
      (∀ n, N₀ ≤ n → IsSingularDirichletEigenvalue ℓ (lam n)) ∧
      ∀ M : ℕ, ∃ C : ℝ, ∀ n, N₀ ≤ n →
        let a : ℝ := ((n : ℝ) + (ℓ : ℝ) / 2) * Real.pi
        |lam n - (a + ∑ m ∈ Finset.range (M + 1),
          singularR ((ℓ : ℝ) + 1 / 2) m / (2 * a) ^ (2 * m + 1))| ≤
          C / (n : ℝ) ^ (2 * M + 3)) := by
  sorry

end OMA.S_mo_506551
