import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# A classification by finite linear tests in each degree
https://mathoverflow.net/questions/353925

In a basis of the representation, take R(g) to be the action matrices and
Y(u) the matrices of the infinitesimal action, indexed by Lie algebra elements
(or just a basis). The test works for arbitrary matrix data, so does not need
a faithfulness, connectedness or even reductivity hypothesis.

The scheme-theoretic shell has ring P/J. Its invariant ring is written as
the image in P/J of the simultaneous equalizers of the two maps P → P/J
given by cotangent pullback followed by projection, and by projection alone.
This tests invariance *modulo J*, with no assumption about lifting invariants.

Classification: in every degree bound d, one must be able to select at most
dim P_{≤d} tests, each either a group matrix or a classical conormal pair.
The linear constraints are equality modulo the moment quadrics after that
substitution, or zero evaluation at that pair. Their common solutions of
degree ≤ d must be in the span of the moment quadrics with polynomial
coefficients. In particular no generators of an invariant ring are required.
This is a degree-by-degree criterion, with no asserted uniform cutoff.
-/

noncomputable section
namespace OMA.S_mo_353925

open MvPolynomial

abbrev Mat (n : ℕ) := Fin n → Fin n → ℂ
abbrev Coord (n : ℕ) := Fin n ⊕ Fin n
abbrev P (n : ℕ) := MvPolynomial (Coord n) ℂ

variable {n : ℕ} {G U : Type} [Group G]

def moment (A : Mat n) : P n :=
  ∑ i, ∑ j, X (Sum.inr i) * C (A i j) * X (Sum.inl j)

def J (Y : U → Mat n) : Ideal (P n) :=
  Ideal.span (Set.range fun u => moment (Y u))

def conormal (Y : U → Mat n) : Set (Coord n → ℂ) :=
  {z | ∀ u, (∑ i, ∑ j, z (Sum.inr i) * Y u i j * z (Sum.inl j)) = 0}

def pull (R : G → Mat n) (g : G) : P n →ₐ[ℂ] P n :=
  aeval (Sum.elim (fun i => ∑ j, C (R g i j) * X (Sum.inl j))
    (fun i => ∑ j, C (R g⁻¹ j i) * X (Sum.inr j)))

abbrev proj (Y : U → Mat n) := Ideal.Quotient.mkₐ ℂ (J Y)

def fixed (R : G → Mat n) (Y : U → Mat n) (g : G) : Subalgebra ℂ (P n) :=
  AlgHom.equalizer ((proj Y).comp (pull R g)) (proj Y)

def reduction (R : G → Mat n) (Y : U → Mat n) : Subalgebra ℂ (P n ⧸ J Y) :=
  (⨅ g, fixed R Y g).map (proj Y)

def test (R : G → Mat n) (Y : U → Mat n) : G ⊕ ↥(conormal Y) → Submodule ℂ (P n)
  | .inl g => (fixed R Y g).toSubmodule
  | .inr z => LinearMap.ker (aeval (R := ℂ) z.val).toLinearMap

theorem main : ∀ {n : ℕ} {G U : Type} [Group G] (R : G → Mat n) (Y : U → Mat n),
    IsReduced (reduction R Y) ↔ ∀ d : ℕ, ∃ s : Finset (G ⊕ ↥(conormal Y)),
      s.card ≤ Module.finrank ℂ (restrictTotalDegree (Coord n) ℂ d) ∧
      ∀ p : P n, p.totalDegree ≤ d → (∀ i ∈ s, p ∈ test R Y i) → p ∈ J Y := by
  sorry

end OMA.S_mo_353925
