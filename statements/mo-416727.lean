import Mathlib

/-!
# Symmetric square L-function with non square-free level

Source: https://mathoverflow.net/questions/416727
Credit: @TeranUpchurch

The source asks, for a primitive holomorphic cusp form `f` of
weight `k`, level `N` and nebentypus `chi`, with
`L(s, f) = sum_n lambda_f(n) n^{-s}` for `Re s > 1`, Satake
parameters `alpha(p), beta(p)`, and symmetric square
`L(s, sym^2 f) = L(s, f ⊗ f) / L(s, chi)` with Euler factors
for `p` not dividing `N` given by
`(1 - alpha(p)^2 p^{-s})^{-1} (1 - chi(p) p^{-s})^{-1}
(1 - beta(p)^2 p^{-s})^{-1}`:

* if `N` is square-free, it is known that for `p | N` the local
  factor is `(1 - p^{-(s+1)})^{-1}` and that
  `L(s, sym^2 f) = L(2s, chi^2) sum_n lambda_f(n^2) n^{-s}`;
* are these two equalities still true when `N` is not
  square-free?  (1) Can one still write `L(s, sym^2 f)` simply
  using the coefficients `lambda_f(n^2)`?  (2) Does the Euler
  product still have local factor `(1 - p^{-(s+1)})^{-1}` at
  `p || N`?  (3) Does the approximate functional equation still
  have the displayed shape with the `lambda_f(n^2)` coefficients
  and a factor depending only on the primes dividing `N`?
  The asker also asks about restricting to trivial nebentypus.

The comment thread (Peter Humphries, read in full; there are no
answers on the page) corrects the picture, and this statement
encodes the corrected answers:

* (1) and (2) are false in general for non-square-free `N`.
  By Gelbart--Jacquet theory the primitive local factors at
  `p | N` depend delicately on the local component of the
  underlying automorphic representation and cannot be determined
  by the conductor and nebentypus alone, nor by `p` and the
  coefficients `lambda_f(p^m)` alone.  In Humphries' analysis
  (linked answer, MathOverflow 410459) the remaining ramified
  local types — supercuspidal, or non-twist-minimal principal
  series or special — have `lambda_f(p^r) = 0` for all `r >= 1`,
  while the primitive local factor need not be the square-free
  value `(1 - p^{-(s+1)})^{-1}` (already at `s = 1`, where for
  supercuspidal local components not twist-invariant by the
  unramified quadratic character the adjoint factor is `1`,
  not `(1 - p^{-2})^{-1}`).  This persists for principal
  nebentypus: `lambda_f(n^2)` can vanish for all `n | N^infty`
  while the local factor is not determined by `N`.
* (3) The approximate functional equation must retain the
  factor `L(2s, chi^2)`: even for square-free `N` the correct
  shape is an equality
  `L(s, sym^2 f) = sum_{n,m} lambda_f(n^2) chi^2(m) /
  (n^s m^{2s}) V_s(n m^2 / (X N)) + ...`
  with the same `L(2s, chi^2)` coefficients on the right, not
  an inequality dropping that factor.  For general `f` the
  usable replacement (Humphries) is the Dirichlet series of
  the Gelbart--Jacquet lift itself: `L(s, sym^2 f)` (for
  principal `chi`, the adjoint `L(s, ad f)`) equals
  `sum_n A(1, n) n^{-s}` for the Hecke eigenvalues `A` of the
  lifted `GL(3)` form, which away from primes dividing `N`
  are the expected ones and at primes dividing `N` are
  complicated and depend on `f`.

What is stated (`main`): there is a datum (below) of
non-square-free level and principal nebentypus at which some
bad local factor differs from the square-free value; there is
a datum of non-square-free level at which the square-free
Dirichlet-series identity fails; and for every datum the
symmetric square `L`-function is the Dirichlet series of
coefficients `A` with `A(p) = lambda_f(p^2)` at unramified
primes (the Gelbart--Jacquet replacement asked for in (1)
and (3)).

Encoding choices and limitations, stated plainly:

* Mathlib has cusp forms for arithmetic subgroups and modular
  `L`-functions, but grep-verified no newform/primitive theory,
  no Satake parameters for `Gamma_0(N)` cusp forms, no
  Gelbart--Jacquet lift, and no symmetric square `L`-function.
  A datum therefore bundles the normalized Hecke eigenvalues
  `lambda`, Satake parameters `alpha, beta` with their
  unramified relations from the source (`alpha + beta =
  lambda(p)`, `alpha beta = chi(p)`, `lambda(p^2) =
  alpha^2 + beta^2 + chi(p)` for `p` prime not dividing `N`),
  the nebentypus as an elementary multiplicative periodic
  function `chi : N -> C`, summability of the Dirichlet series
  for `Re s > 1`, and an entire continuation field for
  `L(s, f)` (cuspidality/primitivity input).  Dirichlet series
  are genuine `tsum`s (`dirichletSeries` below).
* The local factors `locFac p s` are bundled functions tied
  down at unramified primes by the source formula displayed
  above, at bad primes in square-free level by the known
  square-free value `(1 - p^{-(s+1)})^{-1}` (Iwaniec--Michel,
  The second moment of symmetric square L-functions, (2.21),
  for the square-free case), and in non-square-free level by
  the cited Gelbart--Jacquet/Humphries inputs recorded as
  fields: some bad prime has `lambda(p^r) = 0` for all
  `r >= 1` while its primitive local factor differs from the
  square-free value somewhere on `Re s > 1` (continuity from
  the value at `s = 1` in Humphries' analysis), and the
  square-free Dirichlet-series identity fails somewhere.
  The symmetric square `L`-function itself is bundled with
  its Euler-product field over the `locFac`s and with the
  Gelbart--Jacquet coefficient existence field of the third
  clause.  These fields are the cited theorems the comments
  actually use; they are not proved here.
* No proof is claimed: exhibiting a datum requires a primitive
  cusp form of non-square-free level with a supercuspidal or
  other ramified local component as above, which Mathlib's
  cusp-form API (no newforms, no local Langlands/Gelbart--
  Jacquet) cannot currently supply.  That is the concrete
  blocker for a proof batch.
-/

namespace OMA.S_mo_416727

/-- A Dirichlet series `sum_n a n * n^{-s}` as a `tsum` over
all natural numbers (the `n = 0` term is present formally and
vanishes for the coefficient functions bundled below when
their value at `0` is zero). -/
noncomputable def dirichletSeries (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, a n * (n : ℂ) ^ (-s)

/-- The package of a primitive holomorphic cusp form and its
symmetric square `L`-function: normalized eigenfunction data
at unramified primes from the source, bundled local factors
at bad primes, and the Gelbart--Jacquet/Humphries inputs at
non-square-free level described in the header. -/
structure SymSquareData where
  /-- The weight `k`. -/
  weight : ℕ
  weight_pos : 0 < weight
  /-- The level `N`. -/
  N : ℕ
  N_pos : 0 < N
  /-- The nebentypus `chi`, as a multiplicative periodic
  arithmetic function. -/
  chi : ℕ → ℂ
  chi_mul : ∀ a b : ℕ, chi (a * b) = chi a * chi b
  chi_periodic : ∀ a b : ℕ, a % N = b % N → chi a = chi b
  chi_eq_zero_of_not_coprime :
    ∀ n : ℕ, ¬Nat.Coprime n N → chi n = 0
  chi_ne_zero_of_coprime :
    ∀ n : ℕ, Nat.Coprime n N → chi n ≠ 0
  /-- The normalized Hecke eigenvalues `lambda_f(n)`. -/
  lam : ℕ → ℂ
  lam_zero : lam 0 = 0
  lam_one : lam 1 = 1
  /-- Satake parameters at primes. -/
  alpha : ℕ → ℂ
  beta : ℕ → ℂ
  satake_add : ∀ p : ℕ, p.Prime → ¬p ∣ N →
    alpha p + beta p = lam p
  satake_mul : ∀ p : ℕ, p.Prime → ¬p ∣ N →
    alpha p * beta p = chi p
  lam_sq_prime : ∀ p : ℕ, p.Prime → ¬p ∣ N →
    lam (p ^ 2) = alpha p ^ 2 + beta p ^ 2 + chi p
  summable_lam : ∀ s : ℂ, 1 < s.re →
    Summable fun n : ℕ => lam n * (n : ℂ) ^ (-s)
  entire_continuation : ∃ cont : ℂ → ℂ, Differentiable ℂ cont ∧
    ∀ s : ℂ, 1 < s.re → cont s = dirichletSeries lam s
  /-- The local symmetric-square factors `L_p(s, sym^2 f)`. -/
  locFac : ℕ → ℂ → ℂ
  locFac_unramified : ∀ (p : ℕ) (s : ℂ), p.Prime → ¬p ∣ N →
    locFac p s = (1 - alpha p ^ 2 * (p : ℂ) ^ (-s))⁻¹ *
      (1 - chi p * (p : ℂ) ^ (-s))⁻¹ *
      (1 - beta p ^ 2 * (p : ℂ) ^ (-s))⁻¹
  /-- The symmetric square `L`-function. -/
  symSqL : ℂ → ℂ
  symSqL_euler : ∀ s : ℂ, 1 < s.re →
    symSqL s = ∏' p : ℕ, if p.Prime then locFac p s else 1
  /-- Known square-free case: at bad primes the local factor
  is `(1 - p^{-(s+1)})^{-1}`. -/
  locFac_of_squarefree : Squarefree N →
    ∀ (p : ℕ) (s : ℂ), p.Prime → p ∣ N →
      locFac p s = (1 - (p : ℂ) ^ (-(s + 1)))⁻¹
  /-- Known square-free case: the Dirichlet-series identity
  with the factor `L(2s, chi^2)`. -/
  series_of_squarefree : Squarefree N →
    ∀ s : ℂ, 1 < s.re → symSqL s =
      dirichletSeries (fun n => (chi n) ^ 2) (2 * s) *
        dirichletSeries (fun n => lam (n ^ 2)) s
  /-- Gelbart--Jacquet/Humphries input at non-square-free
  level: some bad prime is of a ramified local type with
  vanishing prime-power coefficients whose primitive local
  factor is not the square-free value. -/
  locFac_ne_of_not_squarefree : ¬Squarefree N →
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (∀ r : ℕ, 1 ≤ r → lam (p ^ r) = 0) ∧
      ∃ s : ℂ, 1 < s.re ∧
        locFac p s ≠ (1 - (p : ℂ) ^ (-(s + 1)))⁻¹
  /-- At non-square-free level the square-free Dirichlet-series
  identity fails somewhere on `Re s > 1`. -/
  series_ne_of_not_squarefree : ¬Squarefree N →
    ∃ s : ℂ, 1 < s.re ∧ symSqL s ≠
      dirichletSeries (fun n => (chi n) ^ 2) (2 * s) *
        dirichletSeries (fun n => lam (n ^ 2)) s
  /-- Gelbart--Jacquet input: the symmetric square is a
  Dirichlet series whose coefficient at an unramified prime
  `p` is `lambda(p^2)`. -/
  exists_symSq_coeffs : ∃ A : ℕ → ℂ,
    (∀ s : ℂ, 1 < s.re → symSqL s = dirichletSeries A s) ∧
    (∀ p : ℕ, p.Prime → ¬p ∣ N → A p = lam (p ^ 2))

/-- Principal nebentypus: `chi` is `1` on integers coprime to
the level and `0` elsewhere. -/
def IsPrincipalChi (D : SymSquareData) : Prop :=
  ∀ n : ℕ, D.chi n = if Nat.Coprime n D.N then 1 else 0

/-- The square-free equalities for the symmetric square
`L`-function fail in general at non-square-free level, even
for principal nebentypus, while the Gelbart--Jacquet Dirichlet
series replacement with unramified coefficients
`A(p) = lambda_f(p^2)` always holds. -/
theorem main :
    (∃ D : SymSquareData, ¬Squarefree D.N ∧ IsPrincipalChi D ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ D.N ∧ ∃ s : ℂ, 1 < s.re ∧
        D.locFac p s ≠ (1 - (p : ℂ) ^ (-(s + 1)))⁻¹) ∧
    (∃ D : SymSquareData, ¬Squarefree D.N ∧
      ∃ s : ℂ, 1 < s.re ∧ D.symSqL s ≠
        dirichletSeries (fun n => (D.chi n) ^ 2) (2 * s) *
          dirichletSeries (fun n => D.lam (n ^ 2)) s) ∧
    (∀ D : SymSquareData, ∃ A : ℕ → ℂ,
      (∀ s : ℂ, 1 < s.re → D.symSqL s = dirichletSeries A s) ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ D.N → A p = D.lam (p ^ 2)) := by
  sorry

end OMA.S_mo_416727
