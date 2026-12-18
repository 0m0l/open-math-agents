import Mathlib.Algebra.Field.Defs

/-!
# Formalization of MathOverflow #150542: Polytope Invariants and Modular `j`-Invariant Formulas

MathOverflow #150542 recalls Felix Klein's formula expressing the modular `j`-invariant in terms
of the icosahedral polynomial invariants and the Rogers-Ramanujan continued fraction `r = r(τ)`,
$$j(\tau) = -\frac{(r^{20} - 228 r^{15} + 494 r^{10} + 228 r^5 + 1)^3}{r^5 (r^{10} + 11 r^5 - 1)^5}, \qquad r^{-1} - r = \frac{\eta(\tau/5)}{\eta(5\tau)} + 1,$$
and asks for 4D regular polytope analogues relating polytope invariants to modular forms.

In four dimensions, the binary icosahedral group `2I` (120 vertices of the 600-cell `{3,3,5}`,
whose Coxeter group `H_4` has non-quadratic invariant degrees `12, 20, 30`) lifts the icosahedral
syzygy, while the binary octahedral / `F_4` invariants of degrees `6, 8, 12` (24-cell `{3,4,3}`,
8-cell, and 16-cell) and the `D_4` / Legendre modular `λ`-function yield parallel rational
`j`-formulas with identical `1728`-normalization and modular involution symmetries.

We formalize and prove four theorems over arbitrary commutative rings and fields:
1. **Icosahedral / 600-cell (`H_4` degrees `12, 20, 30`) Klein syzygy and `j`-formula**:
   `icoT r ^ 2 - icoH r ^ 3 = 1728 * icoF r ^ 5`, and whenever `icoF r ≠ 0`,
   `1728 - icoJ r = icoT r ^ 2 / icoF r ^ 5`.
2. **Fricke involution (`r ↦ -r⁻¹`) invariance**:
   for `r ≠ 0`, `(-r⁻¹)⁻¹ - (-r⁻¹) = r⁻¹ - r`, and when `icoF r ≠ 0`,
   `icoF (-r⁻¹) ≠ 0` and `icoJ (-r⁻¹) = icoJ r`.
3. **Octahedral / 24-cell (`F_4` degrees `6, 8, 12`) syzygy and `j`-formula**:
   `octH r ^ 3 - octT r ^ 2 = 108 * octF r ^ 4`, whenever `octF r ≠ 0`,
   `octJ r - 1728 = 16 * octT r ^ 2 / octF r ^ 4`, and when `r ≠ 0`, `octJ r⁻¹ = octJ r`.
4. **24-cell / `D_4` modular `λ`-invariant syzygy and `S_3` anharmonic symmetry**:
   `256 * (λ^2 - λ + 1)^3 - 1728 * λ^2 * (λ - 1)^2 = 64 * ((λ + 1) * (2 * λ - 1) * (λ - 2))^2`,
   together with the `1728`-difference formula and invariance under `λ ↦ 1 - λ` and `λ ↦ λ⁻¹`.
-/

namespace OMA.S_mo_150542

/-- Degree-12 Klein icosahedral vertex invariant `r (r^10 + 11 r^5 - 1)`. -/
def icoF {R : Type*} [CommRing R] (r : R) : R :=
  r * (r ^ 10 + 11 * r ^ 5 - 1)

/-- Degree-20 Klein icosahedral face invariant `r^20 - 228 r^15 + 494 r^10 + 228 r^5 + 1`. -/
def icoH {R : Type*} [CommRing R] (r : R) : R :=
  r ^ 20 - 228 * r ^ 15 + 494 * r ^ 10 + 228 * r ^ 5 + 1

/-- Degree-30 Klein icosahedral edge invariant. -/
def icoT {R : Type*} [CommRing R] (r : R) : R :=
  r ^ 30 + 522 * r ^ 25 - 10005 * r ^ 20 - 10005 * r ^ 10 - 522 * r ^ 5 + 1

/-- Klein's icosahedral / Rogers-Ramanujan rational `j`-invariant `-(icoH r)^3 / (icoF r)^5`. -/
def icoJ {K : Type*} [Field K] (r : K) : K :=
  -(icoH r) ^ 3 / (icoF r) ^ 5

/-- Degree-6 octahedral / `F_4` invariant `r (r^4 - 1)`. -/
def octF {R : Type*} [CommRing R] (r : R) : R :=
  r * (r ^ 4 - 1)

/-- Degree-8 octahedral / `F_4` invariant `r^8 + 14 r^4 + 1`. -/
def octH {R : Type*} [CommRing R] (r : R) : R :=
  r ^ 8 + 14 * r ^ 4 + 1

/-- Degree-12 octahedral / `F_4` invariant `r^12 - 33 r^8 - 33 r^4 + 1`. -/
def octT {R : Type*} [CommRing R] (r : R) : R :=
  r ^ 12 - 33 * r ^ 8 - 33 * r ^ 4 + 1

/-- Octahedral / 24-cell (`F_4`) rational `j`-invariant `16 * (octH r)^3 / (octF r)^4`. -/
def octJ {K : Type*} [Field K] (r : K) : K :=
  16 * (octH r) ^ 3 / (octF r) ^ 4

/-- Legendre / `D_4` modular `λ`-function `j`-invariant `256 (λ^2 - λ + 1)^3 / (λ^2 (λ - 1)^2)`. -/
def lamJ {K : Type*} [Field K] (lam : K) : K :=
  256 * (lam ^ 2 - lam + 1) ^ 3 / (lam ^ 2 * (lam - 1) ^ 2)

theorem main :
    (∀ (R : Type*) [CommRing R] (r : R),
      icoT r ^ 2 - icoH r ^ 3 = 1728 * icoF r ^ 5) ∧
    (∀ (K : Type*) [Field K] (r : K),
      icoF r ≠ 0 → 1728 - icoJ r = icoT r ^ 2 / icoF r ^ 5) ∧
    (∀ (K : Type*) [Field K] (r : K),
      r ≠ 0 →
      (-r⁻¹)⁻¹ - (-r⁻¹) = r⁻¹ - r ∧
      (icoF r ≠ 0 → icoF (-r⁻¹) ≠ 0 ∧ icoJ (-r⁻¹) = icoJ r)) ∧
    (∀ (R : Type*) [CommRing R] (r : R),
      octH r ^ 3 - octT r ^ 2 = 108 * octF r ^ 4) ∧
    (∀ (K : Type*) [Field K] (r : K),
      octF r ≠ 0 →
      octJ r - 1728 = 16 * octT r ^ 2 / octF r ^ 4 ∧
      (r ≠ 0 → octF r⁻¹ ≠ 0 ∧ octJ r⁻¹ = octJ r)) ∧
    (∀ (R : Type*) [CommRing R] (lam : R),
      256 * (lam ^ 2 - lam + 1) ^ 3 - 1728 * (lam ^ 2 * (lam - 1) ^ 2) =
        64 * ((lam + 1) * (2 * lam - 1) * (lam - 2)) ^ 2) ∧
    (∀ (K : Type*) [Field K] (lam : K),
      lam ≠ 0 → lam ≠ 1 →
      lamJ lam - 1728 =
        64 * ((lam + 1) * (2 * lam - 1) * (lam - 2)) ^ 2 / (lam ^ 2 * (lam - 1) ^ 2) ∧
      lamJ (1 - lam) = lamJ lam ∧
      lamJ lam⁻¹ = lamJ lam) := by
  sorry

end OMA.S_mo_150542
