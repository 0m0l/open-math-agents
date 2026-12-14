import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Singular locus of the second secant variety of a spinor variety

Source: https://arxiv.org/abs/2302.05295
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

Conjecture 8.4 in affine-cone coordinates. The positive half-spin space is
the even exterior space. Exterior multiplication and contraction give the
action of the split quadratic space on it, and its pure spinors are those
with maximal-dimensional annihilator. Two pure spinors have distance two
when their annihilators intersect in dimension n - 4. At a nonzero cone
point the tangent dimension is one higher than the projective tangent
dimension, and the second secant cone has dimension n(n - 1) + 2.
-/

namespace OMA.S_arxiv_2302_05295

open scoped BigOperators

abbrev EvenIndex (n : ℕ) := {I : Finset (Fin n) // Even I.card}

abbrev OddIndex (n : ℕ) := {I : Finset (Fin n) // Odd I.card}

abbrev HalfSpin (n : ℕ) := EvenIndex n → ℂ

abbrev SplitSpace (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)

/-- Extend half-spin coefficients by zero to the odd subsets. -/
noncomputable def coefficient {n : ℕ} (s : HalfSpin n) (I : Finset (Fin n)) : ℂ :=
  if h : Even I.card then s ⟨I, h⟩ else 0

/-- Coefficient of wedge plus contraction in the ordered exterior basis. -/
noncomputable def cliffordCoefficient {n : ℕ} (s : HalfSpin n) (v : SplitSpace n)
    (I : OddIndex n) : ℂ :=
  ∑ i : Fin n,
    (-1 : ℂ) ^ ((I.val.filter fun j => j < i).card) *
      (if i ∈ I.val then v.1 i * coefficient s (I.val.erase i)
       else v.2 i * coefficient s (insert i I.val))

/-- The common kernel of the odd coefficients of Clifford multiplication. -/
noncomputable def annihilator {n : ℕ} (s : HalfSpin n) : Submodule ℂ (SplitSpace n) :=
  Submodule.span ℂ {v | ∀ I : OddIndex n, cliffordCoefficient s v I = 0}

/-- Affine cone of the pure-spinor variety. -/
def pureCone (n : ℕ) : Set (HalfSpin n) :=
  {s | s = 0 ∨ Module.finrank ℂ (annihilator s) = n}

/-- Common zeros of all coordinate polynomials vanishing on a set. -/
def zariskiClosure {n : ℕ} (S : Set (HalfSpin n)) : Set (HalfSpin n) :=
  {s | ∀ p : MvPolynomial (EvenIndex n) ℂ,
    (∀ t ∈ S, MvPolynomial.eval t p = 0) → MvPolynomial.eval s p = 0}

/-- The affine cone over the secant variety of lines. -/
def secantCone (n : ℕ) : Set (HalfSpin n) :=
  zariskiClosure {s | ∃ a ∈ pureCone n, ∃ b ∈ pureCone n, s = a + b}

/-- Closure of sums of nonzero pure spinors at distance two. -/
def distanceTwoCone (n : ℕ) : Set (HalfSpin n) :=
  zariskiClosure {s | ∃ a ∈ pureCone n, ∃ b ∈ pureCone n,
    a ≠ 0 ∧ b ≠ 0 ∧
    Module.finrank ℂ ↥(annihilator a ⊓ annihilator b) = n - 4 ∧ s = a + b}

/-- The kernel of the differentials of all polynomials vanishing on the set. -/
noncomputable def tangentSpace {n : ℕ} (S : Set (HalfSpin n)) (s : HalfSpin n) :
    Submodule ℂ (HalfSpin n) :=
  Submodule.span ℂ {v | ∀ p : MvPolynomial (EvenIndex n) ℂ,
    (∀ t ∈ S, MvPolynomial.eval t p = 0) →
      (∑ i : EvenIndex n, MvPolynomial.eval s (MvPolynomial.pderiv i p) * v i) = 0}

theorem main :
    ∀ (n : ℕ), 7 ≤ n → ∀ s ∈ secantCone n, s ≠ 0 →
      (n * (n - 1) + 2 < Module.finrank ℂ (tangentSpace (secantCone n) s) ↔
        s ∈ distanceTwoCone n) := by
  sorry

end OMA.S_arxiv_2302_05295
