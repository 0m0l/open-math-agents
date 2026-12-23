import Mathlib

/-!
# How to understand Givental's I- and J-functions?

Source: https://mathoverflow.net/questions/120958
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source quotes Givental's J-function for the quintic threefold
  `X` in the form
  `J = e^{(t0 + t1 H) h} (1 + h^{-2} sum_d N_d q^d l - 2 h^{-3} sum_d N_d q^d pt)`,
  with `q = e^{t1}`, `l` the line class, `pt` the point class and
  `N_d` the degree `d` Gromov-Witten invariants, and asks where
  these cohomology-valued functions come from, what is gained by
  cohomology-valued functions (in connection with Givental's proof
  of the mirror theorem), and what relation they bear to Hosono
  et al.'s cohomology-valued GKZ hypergeometric series (the
  `I`-function). The page's answer (Basalaev) points to
  Dubrovin-Zhang for the J-function, where genus one correlators
  are expressed through genus zero three-point correlators, i.e.
  through the Frobenius manifold algebra structure. The precise
  mathematical assertion formalized here is the quintic case of
  Givental's mirror theorem in its `I = J` form: after the mirror
  change of variables, Hosono's hypergeometric `I`-function of the
  quintic equals its `J`-function. The `h = 1`, `t0 = 0`
  specialization of the quoted J-formula is used, with the
  exponential prefactor absorbed into the mirror change of
  variables; this specialization and the resulting coefficient
  form of `J` are documented here as the reading adopted.
* Encoding: Mathlib has formal power series but no Gromov-Witten
  theory, no Givental formalism, no GKZ hypergeometric series and
  no mirror theorem (grep-verified in notes). The cohomology ring
  of the quintic is encoded by a `Q`-algebra `R` with classes
  `H, l, pt` satisfying `l = H^2`, `H^3 = 5 pt` and `H^4 = 0`; the
  Gromov-Witten numbers `N_d` and the hypergeometric coefficients
  `(5d)!/(d!)^5` determine the `J`- and `I`-series fields
  coefficientwise as below. The mirror map is encoded by an
  abstract invertible change of variables series `mu` (constant
  coefficient `0`, degree-one coefficient `1`), and the conclusion
  is the coefficientwise substitution identity
  `I_n = sum_d J_d * [q^{n-d}] mu^d`, which is the
  `I = J o mirror` identity expanded. Degenerate choices of the
  number sequences satisfy the coefficient fields by fiat, so the
  conclusion is exactly the mirror-theorem content linking them;
  it is not derivable in Mathlib. This is therefore a
  statement-only formalization, with the body of `main` staying
  `sorry` by design.
-/

namespace OMA.S_mo_120958

open PowerSeries

/-- Quintic mirror data: the cohomology ring classes, the
Gromov-Witten numbers, and the `J`- and `I`-series determined by
them, with the hypergeometric product formula for `I`. -/
structure QuinticMirrorData (R : Type) [CommRing R] [Algebra ℚ R] where
  /-- The hyperplane class. -/
  H : R
  /-- The line class. -/
  l : R
  /-- The point class. -/
  pt : R
  /-- The line class is the square of the hyperplane class. -/
  hl : l = H ^ 2
  /-- The point class times the degree of the quintic is the cube
  of the hyperplane class. -/
  hpt : H ^ 3 = 5 * pt
  /-- The hyperplane class is nilpotent in degree above the top
  class of the threefold. -/
  hnil : H ^ 4 = 0
  /-- The genus-zero Gromov-Witten numbers `N_d`. -/
  Nd : ℕ → ℚ
  /-- The `J`-function series (at `h = 1`, `t0 = 0`), with
  coefficients given by the quoted formula. -/
  Jseries : PowerSeries R
  /-- Coefficient form of the quoted J-formula. -/
  J_coeff : ∀ d : ℕ, PowerSeries.coeff d Jseries =
    if d = 0 then 1 else (Nd d) • (l - 2 * pt)
  /-- The `I`-function series. -/
  Iseries : PowerSeries R
  /-- Coefficient form of the Hosono-GKZ hypergeometric series
  for the quintic: the factorial coefficient times the ratio of
  shifted hyperplane products. -/
  I_coeff : ∀ d : ℕ, PowerSeries.coeff d Iseries =
    (((Nat.factorial (5 * d) : ℚ) / (Nat.factorial d) ^ 5) •
      ((∏ m ∈ Finset.Icc 1 (4 * d), (H + (m : R)) ^ 4) *
        Ring.inverse (∏ m ∈ Finset.Icc 1 (5 * d), (H + (m : R)))))

/-- Givental's mirror identity for the quintic: the hypergeometric
`I`-function equals the `J`-function after the mirror change of
variables. -/
theorem main :
    ∀ {R : Type} [CommRing R] [Algebra ℚ R] (D : QuinticMirrorData R),
      ∃ μ : PowerSeries R,
        PowerSeries.coeff 0 μ = 0 ∧ PowerSeries.coeff 1 μ = 1 ∧
        ∀ n : ℕ, PowerSeries.coeff n D.Iseries =
          ∑ d ∈ Finset.range (n + 1),
            PowerSeries.coeff d D.Jseries * PowerSeries.coeff (n - d) (μ ^ d) := by
  sorry

end OMA.S_mo_120958
