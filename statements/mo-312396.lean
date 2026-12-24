import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Polynomial.Basic

/-!
Source: https://mathoverflow.net/questions/312396
Credit: @Kay0k1

Character formula for all Chern classes after restriction to a finite
abelian subgroup A, in particular on the whole group when it is abelian.
The homomorphism j also permits arbitrary pullbacks. The representation
is given together with a weight basis on restriction, the usual splitting
of a complex representation of a finite abelian group.

The input on the character side is only the trace on j(A). The Fourier
equations have a unique natural-valued solution. With those exponents
the product over the dual group gives the entire Whitney polynomial,
so its coefficient of degree n gives the n-th class. The target R can be
the even integral cohomology ring and c the first class of a character;
no division in R is used. We formalize this algebraic splitting formula,
not a construction of classifying spaces or a detection theorem for
nonabelian groups.
-/

namespace OMA.S_mo_312396

open Polynomial

def Fourier {A : Type} [AddCommGroup A] [Fintype A] (χ : A → ℂ)
    (m : AddChar A ℂ → ℕ) : Prop :=
  ∀ ψ : AddChar A ℂ, ∑ a : A, χ a * ψ (-a) = (m ψ : ℂ) * Fintype.card A

theorem main :
    ∀ (G A V ι : Type) [Group G] [AddCommGroup A] [Fintype A]
      [AddCommGroup V] [Module ℂ V] [Fintype ι]
      (ρ : G →* Module.End ℂ V) (j : Multiplicative A →* G)
      (b : Module.Basis ι ℂ V) (w : ι → AddChar A ℂ),
      (∀ a : A, ∀ i, ρ (j (Multiplicative.ofAdd a)) (b i) = w i a • b i) →
      let χ := fun a : A => LinearMap.trace ℂ V (ρ (j (Multiplicative.ofAdd a)))
      (∃! m, Fourier χ m) ∧
      ∀ m, Fourier χ m → ∀ (R : Type) [CommRing R] (c : AddChar A ℂ → R),
        (∏ i, (1 + C (c (w i)) * X : Polynomial R)) =
          ∏ ψ : AddChar A ℂ, (1 + C (c ψ) * X : Polynomial R) ^ m ψ := by
  sorry

end OMA.S_mo_312396
