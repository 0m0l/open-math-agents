import Mathlib

/-!
# Kernel of multiplication in noncommutative 2-torus

Source: https://mathoverflow.net/questions/312486
Credit: @marcusbuffett

For the algebraic tensor product the kernel is canonically
`A ⊗[k] (A ⧸ k ∙ 1)`. The identification is induced by
quotienting the second tensor factor. It applies to the
noncommutative torus and to its unital twisted convolution algebra,
since neither commutativity nor a norm is needed.
-/

open scoped TensorProduct

namespace OMA.S_mo_312486

theorem main : ∀ (k A : Type*) [Field k] [Ring A] [Algebra k A],
    ∃ e : LinearMap.ker (LinearMap.mul' k A) ≃ₗ[k] A ⊗[k] (A ⧸ k ∙ (1 : A)),
      ∀ x, e x = ((k ∙ (1 : A)).mkQ.lTensor A) x.val := by
  sorry

end OMA.S_mo_312486
