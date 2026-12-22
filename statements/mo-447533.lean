import Mathlib

/-!
# Epstein zeta function for non-fundamental discriminant to L-series

Source: https://mathoverflow.net/questions/447533
Asker: pisco

For every primitive positive-definite integral binary quadratic form of nonfundamental
discriminant, its Epstein zeta series is a finite sum of Artin L-functions of characters
of the associated ring class field, with finite Euler products as coefficients.

Not stated here: an explicit prescription for the coefficients. The asker says their
existence is already enough.

The displayed lattice sum is taken on its half-plane of absolute convergence, Re(s) > 1.
The sum counts every nonzero lattice vector with weight one, as in the display.
The sentence introducing the associated non-maximal order
is expressed by writing D as the quadratic field discriminant times the square of a
conductor f > 1 and using the order ℤ + f𝓞_K. The ring class field in the question is
specified by its Artin isomorphism from the group of invertible ideal classes of that
order, with arithmetic Frobenius at primes away from f. Its irreducible characters
are one-dimensional since this Galois group is abelian. The Artin L-functions in (*) are
uncompleted and include the local factors on inertia invariants at ramified primes.
This includes the full Dedekind zeta function for the trivial character, as in the
submitted example.

Each finite Euler product is a scalar times a product of local power series in p^(-s)
over a finite set of rational primes, with each series absolutely convergent in the
stated half-plane. The scalar is allowed by the leading 2 in the example.

Controls: direct lattice counts for x² + 4y² agree through n = 4096 with the
Dirichlet coefficients of the example in the question. Counts for x² + 15y²
and 3x² + 5y² agree through the same bound with the sum and difference,
respectively, of the two corrected L-series in Kani, The Space of Binary
Theta Series, Example 37(b). Theorem 3 and Corollary 31 give the general
factorization after character inversion and the Artin–Hecke identification.
https://www.queensu.ca/academia/kani/sites/acadkaniwww/files/uploaded_files/Papers/theta3.pdf
-/

namespace OMA.S_mo_447533

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

def quadraticForm (a b c : ℤ) (v : ℤ × ℤ) : ℤ :=
  a * v.1 ^ 2 + b * v.1 * v.2 + c * v.2 ^ 2

noncomputable def epsteinZeta (a b c : ℤ) (s : ℂ) : ℂ :=
  ∑' v : {v : ℤ × ℤ // v ≠ 0}, 1 / ((quadraticForm a b c v : ℂ) ^ s)

def quadraticOrder (K : Type*) [Field K] (f : ℕ) : Subalgebra ℤ (𝓞 K) :=
  Algebra.adjoin ℤ (Set.range fun x : 𝓞 K => (f : 𝓞 K) * x)

abbrev ArtinCharacter (K L : Type*) [Field K] [Field L] [Algebra K L] :=
  (L ≃ₐ[K] L) →* ℂˣ

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Artin reciprocity for a ring class field, with the Artin map specified on the
nonzero primes of the maximal order away from the conductor. -/
def IsRingClassField [NumberField K] [NumberField L] [IsGalois K L] (f : ℕ) : Prop :=
  ∃ Art : ClassGroup (quadraticOrder K f) ≃* (L ≃ₐ[K] L),
    ∀ p : HeightOneSpectrum (𝓞 K), (f : 𝓞 K) ∉ p.asIdeal →
      ∃ I : (FractionalIdeal (quadraticOrder K f)⁰
            (FractionRing (quadraticOrder K f)))ˣ,
        I.val = (p.asIdeal.under (quadraticOrder K f) :
          FractionalIdeal (quadraticOrder K f)⁰ (FractionRing (quadraticOrder K f))) ∧
        ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver p.asIdeal →
          P.toAddSubgroup.inertia (L ≃ₐ[K] L) = ⊥ ∧
          IsArithFrobAt (𝓞 K) (Art (ClassGroup.mk (FractionRing (quadraticOrder K f)) I)) P

/-- At a prime of K, evaluate the character on an arithmetic Frobenius lift when the
character is trivial on inertia. Otherwise the inertia-invariant subspace is zero. -/
noncomputable def artinParameter (χ : ArtinCharacter K L)
    (p : HeightOneSpectrum (𝓞 K)) [NumberField K] [NumberField L]
    [IsGalois K L] : ℂ := by
  classical
  let P := Classical.indefiniteDescription
    (fun P : Ideal (𝓞 L) => P.IsMaximal ∧ P.LiesOver p.asIdeal)
    (Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p.asIdeal)
  letI : P.val.IsMaximal := P.property.1
  exact if ∀ σ ∈ P.val.toAddSubgroup.inertia (L ≃ₐ[K] L), χ σ = 1
    then (χ (arithFrobAt (𝓞 K) (L ≃ₐ[K] L) P.val) : ℂ)
    else 0

noncomputable def artinL [NumberField K] [NumberField L] [IsGalois K L]
    (χ : ArtinCharacter K L) (s : ℂ) : ℂ :=
  ∏' p : HeightOneSpectrum (𝓞 K),
    (1 - artinParameter χ p * (p.asIdeal.absNorm : ℂ) ^ (-s))⁻¹

/-- An Euler product with only finitely many prime-indexed local factors, up to
a constant scalar. Each local factor is an absolutely convergent power series. -/
def IsFiniteEulerProduct (F : ℂ → ℂ) : Prop :=
  ∃ C : ℂ, ∃ S : Finset ℕ, ∃ A : ℕ → ℕ → ℂ,
    (∀ p ∈ S, p.Prime ∧ A p 0 = 1) ∧
    (∀ p ∈ S, ∀ z : ℂ, ‖z‖ < (1 : ℝ) / p →
      Summable fun n : ℕ => ‖A p n * z ^ n‖) ∧
    ∀ s : ℂ, 1 < s.re →
      F s = C * ∏ p ∈ S, (∑' n : ℕ, A p n * ((p : ℂ) ^ (-s)) ^ n)

theorem main :
    ∀ {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
      [Algebra K L] [IsGalois K L] (a b c : ℤ) (f : ℕ),
    Int.gcd (Int.gcd a b : ℤ) c = 1 →
    (∀ v : ℤ × ℤ, v ≠ 0 → 0 < quadraticForm a b c v) →
    Module.finrank ℚ K = 2 →
    1 < f →
    b ^ 2 - 4 * a * c = (f : ℤ) ^ 2 * NumberField.discr K →
    IsRingClassField (K := K) (L := L) f →
    ∃ S : Finset (ArtinCharacter K L), ∃ F : ArtinCharacter K L → ℂ → ℂ,
      (∀ χ ∈ S, IsFiniteEulerProduct (F χ)) ∧
      ∀ s : ℂ, 1 < s.re →
        epsteinZeta a b c s = ∑ χ ∈ S, F χ s * artinL χ s := by
  sorry

end OMA.S_mo_447533
