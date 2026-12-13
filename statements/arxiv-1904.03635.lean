import Mathlib.Algebra.Quaternion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.PiTensorProduct

/-!
# Suslin's reduced norm conjecture for Brauer classes of period two

Source: https://arxiv.org/abs/1904.03635
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This is the period-two, characteristic unequal to two case of Hu and Wu's
Conjecture 6.2. The norm residue isomorphism identifies the cohomological
dimension bound with vanishing of mod-two Milnor K-theory in degree four
over every finite extension. It identifies the Rost cup product with the
sum of the mod-two symbols of the quaternion factors cupped with the
given unit. Reduced norms are computed by determinant over a splitting
field, and the Suslin subgroup in period two is the product of those
norms and the squares.
-/

namespace OMA.S_arxiv_1904_03635

open scoped TensorProduct

/-- The free mod-two vector space on tuples of units. -/
abbrev Symbols (F : Type) [Field F] (n : ℕ) := (Fin n → Fˣ) →₀ ZMod 2

/-- A generator of the presentation of mod-two Milnor K-theory. -/
noncomputable def symbol {F : Type} [Field F] {n : ℕ}
    (a : Fin n → Fˣ) : Symbols F n := Finsupp.single a 1

/-- Multilinearity in each coordinate and adjacent Steinberg relations. -/
noncomputable def relations (F : Type) [Field F] (n : ℕ) : Submodule (ZMod 2) (Symbols F n) :=
  Submodule.span (ZMod 2)
    ({r | ∃ (a : Fin n → Fˣ) (i : Fin n) (x y : Fˣ),
      r = symbol (Function.update a i (x * y)) -
        symbol (Function.update a i x) - symbol (Function.update a i y)} ∪
      {r | ∃ (a : Fin n → Fˣ) (i j : Fin n), j.val = i.val + 1 ∧
        (↑(a i) : F) + ↑(a j) = 1 ∧ r = symbol a})

/-- The at-most-three bound on the 2-cohomological dimension. -/
def CohomologicalBound (F : Type) [Field F] : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] [Module.Finite F E],
    relations E 4 = ⊤

/-- The tensor product of the quaternion algebras with the given symbol entries. -/
abbrev QuaternionProduct {F : Type} [Field F] {n : ℕ} (a b : Fin n → Fˣ) :=
  ⨂[F] i : Fin n, QuaternionAlgebra F (↑(a i)) 0 (↑(b i))

theorem main :
    ∀ (F : Type) [Field F], (2 : F) ≠ 0 → CohomologicalBound F →
    ∀ (n : ℕ) (a b : Fin n → Fˣ)
      (split : AlgebraicClosure F ⊗[F] QuaternionProduct a b ≃ₐ[AlgebraicClosure F]
        Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (AlgebraicClosure F))
      (u : Fˣ),
      (∑ i : Fin n, symbol ![a i, b i, u]) ∈ relations F 3 ↔
      ∃ (x : QuaternionProduct a b) (s : Fˣ),
        Matrix.det (split (1 ⊗ₜ[F] x)) * algebraMap F (AlgebraicClosure F) ((s : F) ^ 2) =
          algebraMap F (AlgebraicClosure F) (u : F) := by
  sorry

end OMA.S_arxiv_1904_03635
