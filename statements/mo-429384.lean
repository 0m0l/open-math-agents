import Mathlib

/-!
# Uniform trace approximation of an infinitely ramified representation

Source: https://mathoverflow.net/questions/429384

The absolute Galois group of ℚ is the automorphism group of Mathlib's
algebraic closure, with the Krull topology. A two-dimensional p-adic
representation is a group homomorphism to invertible matrices over ℚₚ.
Continuity is expressed on the matrix entries using the p-adic topology.
Absolute irreducibility means that after scalar extension to an algebraic
closure of ℚₚ, every invariant linear subspace is zero or the whole space.

The ramification set consists of rational primes q for which the
representation is nontrivial on inertia at a prime over q in the integral
closure of ℤ in the algebraic closure of ℚ. Using some prime over q is
equivalent to using any choice, by conjugacy. The approximation keeps p
and the dimension fixed and requires the approximating representations
to be continuous and finitely ramified, with no additional ramified primes.
Uniformity is quantified over all elements of the absolute Galois group.
-/

namespace OMA.S_mo_429384

abbrev GaloisGroup := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ
noncomputable abbrev AlgebraicIntegers := integralClosure ℤ (AlgebraicClosure ℚ)

abbrev PadicRepresentation (p : ℕ) [Fact p.Prime] :=
  GaloisGroup →* Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]

def IsContinuous {p : ℕ} [Fact p.Prime] (ρ : PadicRepresentation p) : Prop :=
  Continuous fun g => (ρ g : Matrix (Fin 2) (Fin 2) ℚ_[p])

def IsAbsolutelyIrreducible {p : ℕ} [Fact p.Prime] (ρ : PadicRepresentation p) : Prop :=
  ∀ W : Submodule (AlgebraicClosure ℚ_[p]) (Fin 2 → AlgebraicClosure ℚ_[p]),
    (∀ g : GaloisGroup, ∀ v ∈ W,
      ((ρ g : Matrix (Fin 2) (Fin 2) ℚ_[p]).map
        (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]))).mulVec v ∈ W) →
    W = ⊥ ∨ W = ⊤

def ramifiedPrimes {p : ℕ} [Fact p.Prime] (ρ : PadicRepresentation p) : Set ℕ :=
  {q | q.Prime ∧
    ∃ P : Ideal AlgebraicIntegers,
      P.IsPrime ∧
      P.comap (algebraMap ℤ AlgebraicIntegers) = Ideal.span ({(q : ℤ)} : Set ℤ) ∧
      ∃ g ∈ P.inertia GaloisGroup, ρ g ≠ 1}

noncomputable def trace {p : ℕ} [Fact p.Prime] (ρ : PadicRepresentation p) (g : GaloisGroup) : ℚ_[p] :=
  Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℚ_[p])

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (ρ : PadicRepresentation p),
      IsContinuous ρ → IsAbsolutelyIrreducible ρ → (ramifiedPrimes ρ).Infinite →
      ∃ ρs : ℕ → PadicRepresentation p,
        (∀ i, IsContinuous (ρs i) ∧
          (ramifiedPrimes (ρs i)).Finite ∧ ramifiedPrimes (ρs i) ⊆ ramifiedPrimes ρ) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ g : GaloisGroup,
          ‖trace (ρs i) g - trace ρ g‖ < ε := by
  sorry

end OMA.S_mo_429384
