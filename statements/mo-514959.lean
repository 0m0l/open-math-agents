import Mathlib

/-!
# Algebraic multiplication in coordinates on a modular formal group

Source [MathOverflow 514959](https://mathoverflow.net/questions/514959).

This states the post's question about the formal group of a cuspidal
modular newform of weight greater than two. We use integral Fourier
coefficients, as in the question over the integers, and the trivial
character convention at level Gamma0. A normalized newform is a cusp
form whose coefficients satisfy the normalized Hecke recurrences at all
primes and which is Petersson-orthogonal to the oldforms. The oldforms
are spanned by the degeneracy images g(dz) from proper divisor levels.
The Petersson integral is computed over the usual level-one fundamental
domain, summing over representatives for the right cosets of Gamma0.

The standard formal logarithm has coefficient a(n)/n in degree n for
positive n, and zero constant term. The multiplication series is
specified by its equality after applying this logarithm. Its constant
term is zero, so the substitutions are defined. The index is at least
two, excluding the zero and identity series.

Coordinates and their inverse have coefficients in the localization
of the integers obtained by inverting one positive integer M. This
means each reduced denominator divides some power of M. Algebraicity
over the rational function field means a nonzero polynomial in the
series with polynomial coefficients in X evaluates to zero.
-/

namespace OMA.S_mo_514959

open CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory UpperHalfPlane
open scoped BigOperators MatrixGroups ModularForm

abbrev LevelCuspForm (N k : ℕ) :=
  CuspForm (↑(Gamma0 N) : Subgroup (GL (Fin 2) ℝ)) (k : ℤ)

def IsCosetTransversal (N : ℕ) (reps : Finset SL(2, ℤ)) : Prop :=
  ∀ γ : SL(2, ℤ), ∃! ρ : ↥reps, γ * (ρ.val)⁻¹ ∈ Gamma0 N

def levelOneDomain : Set ℂ :=
  {z | 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖}

noncomputable def peterssonIntegrand (k : ℤ) (reps : Finset SL(2, ℤ))
    (f g : ℍ → ℂ) (z : ℂ) : ℂ :=
  ((z.im ^ (-2 : ℤ) : ℝ) : ℂ) *
    ∑ γ ∈ reps, petersson k (f ∣[k] mapGL ℝ γ) (g ∣[k] mapGL ℝ γ) (ofComplex z)

def IsOrthogonalToOldforms {N k : ℕ} (f : LevelCuspForm N k) : Prop :=
  ∃ reps : Finset SL(2, ℤ), IsCosetTransversal N reps ∧
    ∀ (M : ℕ) (_ : 0 < M) (_ : M ∣ N) (_ : M < N)
      (d : ℕ) (_ : 0 < d) (_ : d ∣ N / M) (g : LevelCuspForm M k),
      let integrand := peterssonIntegrand (k : ℤ) reps f
        (fun z => g (ofComplex ((d : ℂ) * (z : ℂ))))
      IntegrableOn integrand levelOneDomain ∧
        (∫ z in levelOneDomain, integrand z) = 0

def HasNormalizedHeckeCoefficients (N k : ℕ) (a : ℕ → ℤ) : Prop :=
  a 1 = 1 ∧ ∀ (p r : ℕ), Nat.Prime p → 0 < r →
    a (p * r) + (if p ∣ N ∨ ¬ p ∣ r then 0 else (p : ℤ) ^ (k - 1) * a (r / p)) =
      a p * a r

def formalLog (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 0
    | n + 1 => (a (n + 1) : ℚ) / (n + 1 : ℕ)

def HasLocalizedCoefficients (M : ℕ) (f : PowerSeries ℚ) : Prop :=
  ∀ i : ℕ, ∃ e : ℕ, (PowerSeries.coeff i f).den ∣ M ^ e

def IsAlgebraicSeries (f : PowerSeries ℚ) : Prop :=
  ∃ P : Polynomial (Polynomial ℚ), P ≠ 0 ∧
    P.eval₂ Polynomial.coeToPowerSeries.ringHom f = 0

def HasAlgebraicMultiplicationInNewCoordinates (a : ℕ → ℤ) : Prop :=
  ∃ M n : ℕ, 0 < M ∧ 2 ≤ n ∧
    ∃ forward inverse mulSeries : PowerSeries ℚ,
      PowerSeries.constantCoeff forward = 0 ∧
      PowerSeries.constantCoeff inverse = 0 ∧
      PowerSeries.constantCoeff mulSeries = 0 ∧
      HasLocalizedCoefficients M forward ∧ HasLocalizedCoefficients M inverse ∧
      PowerSeries.subst forward inverse = PowerSeries.X ∧
      PowerSeries.subst inverse forward = PowerSeries.X ∧
      PowerSeries.subst mulSeries (formalLog a) = n • formalLog a ∧
      IsAlgebraicSeries (PowerSeries.subst (PowerSeries.subst inverse mulSeries) forward)

theorem main :
    ∀ (N k : ℕ) (f : LevelCuspForm N k) (a : ℕ → ℤ),
      0 < N → 2 < k →
      (∀ j, (UpperHalfPlane.qExpansion 1 f).coeff j = (a j : ℂ)) →
      HasNormalizedHeckeCoefficients N k a →
      IsOrthogonalToOldforms f →
      HasAlgebraicMultiplicationInNewCoordinates a := by
  sorry

end OMA.S_mo_514959
