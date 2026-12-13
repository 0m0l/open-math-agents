import Mathlib

/-!
# Lazard's theorem and Hopf structures on the polynomial algebra

Source: https://mathoverflow.net/questions/256318

Let `k` be an algebraically closed field of characteristic `0`. By Lazard's theorem (1955),
any algebraic group over `k` isomorphic as a variety to an affine space `𝔸ⁿ` is unipotent.
In the language of Hopf algebras, any Hopf algebra over `k` isomorphic as a `k`-algebra to
the polynomial algebra `k[x₁, ..., xₙ]` is connected, i.e., its coradical (the sum of its
simple subcoalgebras) equals the base field `k`.
-/

namespace OMA.S_mo_256318

universe u v

/-- A `k`-submodule `D` of a `k`-coalgebra `C` is a subcoalgebra if the comultiplication maps
`D` into the image of `D ⊗[k] D` in `C ⊗[k] C`. -/
def IsSubcoalgebra {k : Type u} {C : Type v} [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] (D : Submodule k C) : Prop :=
  ∀ x ∈ D, Coalgebra.comul (R := k) x ∈ LinearMap.range (TensorProduct.map D.subtype D.subtype)

/-- A subcoalgebra is simple if it is nonzero and contains no proper nonzero subcoalgebra. -/
def IsSimpleSubcoalgebra {k : Type u} {C : Type v} [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] (D : Submodule k C) : Prop :=
  IsSubcoalgebra D ∧ D ≠ ⊥ ∧
    ∀ D' : Submodule k C, IsSubcoalgebra D' → D' ≤ D → D' = ⊥ ∨ D' = D

/-- The coradical of a coalgebra `C` over `k` is the sum of all its simple subcoalgebras. -/
def coradical (k : Type u) (C : Type v) [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] : Submodule k C :=
  sSup {D : Submodule k C | IsSimpleSubcoalgebra D}

/-- Lazard's theorem in Hopf-algebraic form: over an algebraically closed field `k` of
characteristic `0`, any Hopf algebra isomorphic as a `k`-algebra to `k[x₁, ..., xₙ]` is
connected (its coradical equals the base field `k`). -/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
      (H : Type v) [Ring H] [HopfAlgebra k H]
      (n : ℕ), Nonempty (H ≃ₐ[k] MvPolynomial (Fin n) k) →
      coradical k H = LinearMap.range (Algebra.linearMap k H) := by
  sorry

end OMA.S_mo_256318
