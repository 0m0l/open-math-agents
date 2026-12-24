import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Source: https://mathoverflow.net/questions/150627
Credit: @Kay0k1

Pointwise cuspidal kernel expansion under a smoothing factorization.
Write the convolution as a product with intermediate orthonormal basis b,
so evaluation after the left factor and evaluation after the adjoint
right factor are bounded functionals L and R. The original unsplit
formula is included when evaluation at y itself is bounded. We prove
absolute convergence and identify the basis independent value. Conversely,
even a rank one kernel on a countably infinite Hilbert basis can have
every term nonzero, by prescribing geometric Fourier coefficients.
The result isolates the Hilbert space argument; it does not establish
point evaluation bounds from compact support alone, or realize the
example as a particular automorphic convolution.
-/
namespace OMA.S_mo_150627

open InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (∀ (ι : Type) (b : HilbertBasis ι ℂ H) (L R : H →L[ℂ] ℂ),
      HasSum (fun i => L (b i) * conj (R (b i))) (L ((toDual ℂ H).symm R)) ∧
      Summable (fun i => ‖L (b i) * conj (R (b i))‖)) ∧
    (∀ b : HilbertBasis ℕ ℂ H, ∃ L : H →L[ℂ] ℂ,
      (∀ i, L (b i) * conj (L (b i)) ≠ 0) ∧
      HasSum (fun i => L (b i) * conj (L (b i))) (4 / 3 : ℂ)) := by
  sorry

end OMA.S_mo_150627
