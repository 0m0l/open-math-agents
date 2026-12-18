import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers

namespace OMA.S_arxiv_2506_06932

noncomputable def scale (p : ℕ) [Fact p.Prime] (d : Type*) (m : ℕ) :
    Matrix d d ℤ_[p] →ₗ[ℤ_[p]] Matrix d d ℤ_[p] :=
  ((p : ℤ_[p]) ^ m) • LinearMap.id

noncomputable def lattice (p : ℕ) [Fact p.Prime] (d : Type*) (m : ℕ) :
    Submodule ℤ_[p] (Matrix d d ℤ_[p]) :=
  LinearMap.range (scale p d m)

noncomputable def nextLattice (p : ℕ) [Fact p.Prime] (d : Type*) (m : ℕ) :
    Submodule ℤ_[p] (lattice p d m) :=
  (lattice p d (m + 1)).comap (lattice p d m).subtype

-- arXiv:2506.06932, displayed Lie algebra isomorphism in the proof of Proposition 2.7.
theorem main : ∀ (p : ℕ) [Fact p.Prime] (d : Type*) (m : ℕ),
    ∃ e : (lattice p d m ⧸ nextLattice p d m) ≃ₗ[ℤ_[p]]
        (lattice p d (m + 1) ⧸ nextLattice p d (m + 1)),
      ∀ A : lattice p d m, ∀ B : lattice p d (m + 1),
        B.val = (p : ℤ_[p]) • A.val →
          e (Submodule.Quotient.mk A) = Submodule.Quotient.mk B := by
  sorry

end OMA.S_arxiv_2506_06932
