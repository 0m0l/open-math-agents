import Mathlib

/-!
# Anderson localization for Bernoulli potentials on half-line

Source: https://mathoverflow.net/questions/350384
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The source recalls that Anderson localization for discrete Schrödinger
operators with Bernoulli potentials on `l^2(Z)` was proven by Carmona, Klein
and Martinelli (Commun. Math. Phys. 108, 1987), and asks whether there is a
similar reference for the corresponding result on `l^2(N)`, assuming it is
still true.

Reading choices, following the answer and comments on the source question:

* The half-line operator is the standard one on `l^2(N)`: the eigenvalue
  equation at `n = 0` has no `u(-1)` term (the Dirichlet extension
  `u(-1) = 0`), and at `n ≥ 1` it is `u(n+1) + u(n-1) + V(n) u(n) = E u(n)`.
  The answer on the source (RaphaelB4) states that the whole-line techniques
  also work on the half-line, and are easier there since exponential decay is
  needed in only one direction, with the one-dimensional theory in
  Carmona-Lacroix, Spectral Theory of Random Schrödinger Operators.
* Localization is encoded as density of the span of the eigenfunctions in
  `l^2(N)`, exactly as in the whole-line statement
  `statements/mo-158154.lean`: pure-point completeness, almost surely for the
  Bernoulli configuration. The stronger conclusion in the literature —
  exponential decay of eigenfunctions — is not encoded. The boundary-condition
  caveat from the comments (Remling: for a typical realization, localization
  is straightforward for almost all boundary conditions at the left endpoint,
  and there is an exceptional set of boundary conditions with no point
  spectrum; Bernoulli distributions are singular, which is the harder case)
  is recorded here: `main` is the fixed Dirichlet half-line operator of the
  source, almost surely in the configuration.
* The Bernoulli potential is two-valued: `V(n) = F(ω(n))` for
  `F : Bool → R` and i.i.d. Bernoulli(`p`) configurations `ω : N → Bool` with
  `0 < p < 1`, under the product measure. No growth or separation assumption
  on the two values is made, matching the source statement for the whole line.
* Mathlib has no random Schrödinger operators and no Anderson localization
  theory (fractional moment method, multiscale analysis, Kotani theory). This
  file is the Lean statement only, as required for a formalize task; the body
  of `main` stays `sorry` by design. A proof would require the half-line
  Bernoulli localization proof (adaptation of the Carmona-Klein-Martinelli
  argument, or its successors for singular distributions), which is not in
  Mathlib.
-/

namespace OMA.S_mo_350384

open MeasureTheory
open scoped NNReal

/-- The span of eigenfunctions in `l^2(N)` of the half-line discrete
Schrödinger operator with potential `V`, with the Dirichlet convention
`u(-1) = 0` at the endpoint. -/
noncomputable def eigenspanHalf (V : ℕ → ℝ) :
    Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
  Submodule.span ℂ {u | ∃ E : ℝ, ∀ n : ℕ,
    u (n + 1) + (if n = 0 then 0 else u (n - 1)) + (V n : ℂ) * u n = (E : ℂ) * u n}

/-- Anderson localization for Bernoulli potentials on the half-line: for almost
every Bernoulli configuration, the eigenfunctions of the half-line discrete
Schrödinger operator span a dense subspace of `l^2(N)`. -/
theorem main :
    ∀ (p : ℝ≥0) (hp : p ≤ 1) (_ : 0 < p) (_ : p < 1) (F : Bool → ℝ),
      ∀ᵐ ω : ℕ → Bool
        ∂Measure.infinitePi (fun _ : ℕ => (PMF.bernoulli p hp).toMeasure),
        Dense (eigenspanHalf (fun n => F (ω n)) :
          Set (lp (fun _ : ℕ => ℂ) 2)) := by
  sorry

end OMA.S_mo_350384
