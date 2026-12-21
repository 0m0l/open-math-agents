import Mathlib

/-!
# Weak limits of elementary tensors of two weakly null sequences

MathOverflow question by Onur Oktay, https://mathoverflow.net/questions/463904

The post restates Question 3.9 of Rodríguez and Rueda Zoca. The two factors are
arbitrary complex Banach spaces, indexed by `Bool` to use the binary case of the
Mathlib projective `PiTensorProduct`. `UniformSpace.Completion` gives its completed
projective tensor product, with elementary tensors mapped into it by the completion
map. The post takes complex-valued bilinear forms, so the continuous linear
functionals that test weak convergence are complex-linear.

The hypotheses express weak convergence to zero in each factor and weak convergence
of the elementary tensors to an actual element of the completed product. The weak
limit is required to be zero, equivalently the tensor sequence is weakly null,
since the continuous dual separates points of a complex Banach space.
-/

namespace OMA.S_mo_463904

open Filter UniformSpace
open scoped Topology

universe u

theorem main :
    ∀ (E : Bool → Type u) [∀ b, NormedAddCommGroup (E b)]
      [∀ b, NormedSpace ℂ (E b)] [∀ b, CompleteSpace (E b)]
      (x : ∀ b, ℕ → E b),
      (∀ (b : Bool) (φ : E b →L[ℂ] ℂ),
        Tendsto (fun n => φ (x b n)) atTop (𝓝 0)) →
      ∀ z : Completion (PiTensorProduct ℂ E),
        (∀ Φ : Completion (PiTensorProduct ℂ E) →L[ℂ] ℂ,
          Tendsto (fun n => Φ ↑(PiTensorProduct.tprod ℂ (fun b => x b n))) atTop (𝓝 (Φ z))) →
        z = 0 := by
  sorry

end OMA.S_mo_463904
