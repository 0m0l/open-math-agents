import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uncountably many rational Tate modules of abelian surfaces
Source: https://mathoverflow.net/questions/368577/uncountably-many-non-isomorphic-tate-modules
Credit: @Cameron-Lyons

Use Fontaine's contravariant filtered Frobenius description of
crystalline representations and the realization criterion in
M. Volkov, arXiv:2301.05564, §1, Theorem 1.2 (including the remark
for p = 2). These are the external dictionary for this formulation.

A good-reduction rational Tate module is represented by an admissible
filtered Frobenius space of type (0,1), with semisimple Frobenius of
p-Weil characteristic polynomial and an alternating perfect pairing
of multiplier p for which Fil¹ is isotropic. Dimension four gives
abelian surfaces. Maps are ALL Frobenius-equivariant filtered linear
maps, without any pairing condition.

We give a stronger positive answer inside a single ordinary isogeny
class of special fibres. Use the diagonal Frobenius with eigenvalues
u,-u,v,-v, where u+v=1 and uv=p. This fixes the characteristic
polynomial to (X²-X+p)(X²+X+p), a p-Weil polynomial (both quadratic
discriminants are 1-4p < 0). Use the standard symplectic pairing.
Fil⁰ is all of D, Fil² is zero. The only variable step is Fil¹.

The family is indexed by Cantor space. Between distinct members even
the space of intertwiners is zero. All endomorphisms are scalar.
The filtered-module calculation, including existence over the actual
p-adic field and all determinant inequalities, is the Lean theorem.
-/

namespace OMA.S_mo_368577

open Function Set Module
open scoped Classical BigOperators

noncomputable section

variable {p : ℕ} [Fact p.Prime]

abbrev Space (p : ℕ) [Fact p.Prime] := Fin 4 → ℚ_[p]
abbrev Plane (p : ℕ) [Fact p.Prime] := Submodule ℚ_[p] (Space p)

/-- The split p-Weil spectrum in the indicated order. -/
def Spectrum (w : Space p) : Prop :=
  Injective w ∧ (∀ i, w i ≠ 0) ∧
  w 1 = -w 0 ∧ w 3 = -w 2 ∧ w 0 + w 2 = 1 ∧ w 0 * w 2 = (p : ℚ_[p]) ∧
  (∀ i, (w i).valuation = if 2 ≤ i.val then 1 else 0)

def frob (w : Space p) : Space p →ₗ[ℚ_[p]] Space p where
  toFun x i := w i * x i
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by ext i; exact mul_left_comm _ _ _

def symp (x y : Space p) : ℚ_[p] :=
  x 0 * y 2 + x 1 * y 3 - x 2 * y 0 - x 3 * y 1

/-- Weak admissibility in Hodge type (0,1). The Hodge number of
a stable subspace is the dimension of its intersection with Fil¹. -/
def Admissible (w : Space p) (F : Plane p) : Prop :=
  (finrank ℚ_[p] F : ℤ) = (LinearMap.det (frob w)).valuation ∧
  ∀ (W : Plane p) (h : ∀ x ∈ W, frob w x ∈ W),
    (finrank ℚ_[p] ↥(W ⊓ F) : ℤ) ≤
      (LinearMap.det ((frob w).restrict h)).valuation

def SurfaceData (w : Space p) (F : Plane p) : Prop :=
  finrank ℚ_[p] F = 2 ∧ Admissible w F ∧
  (∀ x y : Space p, symp (frob w x) (frob w y) = (p : ℚ_[p]) * symp x y) ∧
  (∀ x ∈ F, ∀ y ∈ F, symp x y = 0)

def Morphism (w : Space p) (F G : Plane p) (f : Space p →ₗ[ℚ_[p]] Space p) : Prop :=
  (∀ x, f (frob w x) = frob w (f x)) ∧ ∀ x ∈ F, f x ∈ G

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ∃ (w : Space p) (F : (ℕ → Bool) → Plane p), Spectrum w ∧
      (∀ i, SurfaceData w (F i)) ∧
      (∀ i j (f : Space p →ₗ[ℚ_[p]] Space p), Morphism w (F i) (F j) f →
        (i ≠ j → f = 0) ∧ ∃ c : ℚ_[p], ∀ x, f x = c • x) := by
  sorry

end

end OMA.S_mo_368577
