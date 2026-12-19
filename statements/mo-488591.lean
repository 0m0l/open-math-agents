import Mathlib

/-!
# Sum of representations of primes by a quaternary quadratic form

Source: https://mathoverflow.net/questions/488591 (Alexander)
Credit: @samuelkahessay

The question asks for estimates, including for general determinant. We give a
uniform upper estimate O_Q(x² / log log x) for the entire interval sum for arbitrary
determinant and every lower endpoint y. We also give a lower estimate in the
range of the representation premise stated in the question. If N is a threshold
above which Q represents every integer coprime to the prime p, the sum for y ≥ N
is at least twice the number of primes in [y,x] other than p. Thus the estimates
apply in particular to determinant p² and the stated range y ≫ p^(4+ε) when
that premise holds. The upper estimate uses no such premise.

Use xᵀAx, with integral A allowed to be nonsymmetric. This includes odd mixed
coefficients by taking A upper triangular. Real positive definiteness is the
usual strict positivity away from the origin. Round the lower real endpoint up
and the upper one down to include both endpoints of the interval.
-/

namespace OMA.S_mo_488591

open Matrix Finset

abbrev Four (R : Type) := Fin 4 → R
abbrev Coeff (R : Type) := Matrix (Fin 4) (Fin 4) R

def form {R : Type} [CommRing R] (A : Coeff R) (v : Four R) : R := v ⬝ᵥ A *ᵥ v

def positive (A : Coeff ℤ) : Prop :=
  ∀ v : Four ℝ, v ≠ 0 → 0 < form (A.map (Int.cast : ℤ → ℝ)) v

def representations (A : Coeff ℤ) (q : ℕ) : Set (Four ℤ) :=
  {v | form A v = (q : ℤ)}

noncomputable def r (A : Coeff ℤ) (q : ℕ) : ℕ := (representations A q).ncard

def primes (y x : ℕ) : Finset ℕ := (Icc y x).filter Nat.Prime

noncomputable def primeSum (A : Coeff ℤ) (y x : ℕ) : ℕ :=
  ∑ q ∈ primes y x, r A q

noncomputable def intervalSum (A : Coeff ℤ) (y x : ℝ) : ℕ :=
  primeSum A ⌈y⌉₊ ⌊x⌋₊

theorem main : ∀ (A : Coeff ℤ), positive A →
    (∀ q : ℕ, (representations A q).Finite) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → ∀ y : ℝ,
      (intervalSum A y x : ℝ) * Real.log (Real.log x) ≤ C * x^2) ∧
    (∀ p : ℕ, p.Prime → ∀ N : ℕ,
      (∀ n : ℕ, N ≤ n → n.Coprime p → (representations A n).Nonempty) →
      ∀ y x : ℝ, (N : ℝ) ≤ y →
        2 * ((primes ⌈y⌉₊ ⌊x⌋₊).erase p).card ≤ intervalSum A y x) := by
  sorry

end OMA.S_mo_488591
