import Mathlib

/-!
# Semisimplicity of Smooth Weil-Group Representations from Frobenius Semisimplicity (Lemma lem:liftss)

Source: https://arxiv.org/abs/2003.14154
Paper: Local Langlands correspondences in l-adic coefficients, by Naoki Imai.
Location: Lemma `lem:liftss` (Section 1.1).

Claim formalized:
Let C be a field of characteristic 0, V a finite-dimensional C-vector space, W a group equipped
with a normal subgroup I and an element sigma_q such that every element w in W can be written as
w = sigma_q^m * s with m in Z and s in I (modeling the Weil group W_F, inertia subgroup I_F,
and a lift sigma_q of the q-th power Frobenius element). Let phi : W ->* GL(V) be a group
homomorphism such that the image phi(I) is finite (modeling smoothness on inertia in a faithful
linear representation of the L-group). If phi(sigma_q) is semisimple, then phi(w) is semisimple
for every w in W.

Conventions:
- `GL(V)` is modeled as `V ≃ₗ[C] V`, and semisimplicity of an element `g` means
  `g.toLinearMap.IsSemisimple` (Mathlib's `Module.End.IsSemisimple`).
- In a linear algebraic group over a field of characteristic 0, an element is semisimple iff its
  image in a faithful finite-dimensional linear representation is semisimple.

Not formalized here:
- The construction of the Weil group W_F from local class field theory and the L-group
  `{}^L G = G_hat ⋊ W_F` (the hypothesis `phi '' I` finite already encompasses the finite
  quotient through which W_F acts on G_hat and smoothness of `p_{G_hat} o phi`).
- The rest of the paper on l-adic local Langlands correspondences.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2003_14154

theorem main :
    ∀ (C : Type*) [Field C] [CharZero C]
      (V : Type*) [AddCommGroup V] [Module C V] [FiniteDimensional C V]
      (W : Type*) [Group W] (I : Subgroup W) [I.Normal] (σq : W),
      (∀ w : W, ∃ (m : ℤ) (s : W), s ∈ I ∧ w = σq ^ m * s) →
      ∀ (φ : W →* (V ≃ₗ[C] V)),
        (φ '' (I : Set W)).Finite →
        Module.End.IsSemisimple (φ σq).toLinearMap →
        ∀ w : W, Module.End.IsSemisimple (φ w).toLinearMap := by
  sorry

end OMA.S_arxiv_2003_14154
