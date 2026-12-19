import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

namespace OMA.S_mo_87132

/-- Affine counterexample to the general existence question (smooth varieties,
no properness assumption). Take X = Spec A for A = k[t], Y = Spec k, and
both the kernel on X × Y and the input on X equal to the structure sheaf.
These are rank-one free modules in degree zero. The first projection is the
identity. In the affine module description of the integral transform the
derived tensor is the ordinary tensor A ⊗[A] A because the factors are free,
and pushforward to Y is exact restriction of scalars along k → A.

An object of Perf(k) is represented by a bounded complex of finite-dimensional
spaces. In degree zero its cohomology is Z/B with Z the cycles in V and B the
boundaries in Z. A quasi-functor inducing the stated transform must in particular
supply such an object for this input. No such cohomology is possible, even with
arbitrary cycles and boundaries. -/
theorem main :
    ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
          (Z : Submodule k V) (B : Submodule k Z),
        ¬ Nonempty ((Z ⧸ B) ≃ₗ[k] TensorProduct (Polynomial k) (Polynomial k) (Polynomial k)) := by
  sorry

end OMA.S_mo_87132
