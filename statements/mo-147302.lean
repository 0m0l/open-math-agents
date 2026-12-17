import Mathlib

/-!
# Integrals in Hopf algebras

Source: https://mathoverflow.net/questions/147302
Credit: @kent234535

Setup of the source. Let `H` be a Hopf algebra over a field `k`, and let `g` be a
group-like element in `H*`. Define `L_g = {x ∈ H | ∀ h ∈ H, h * x = g(h) x}`.
The source asks: if `H` is not semisimple, when can we find a group-like element `g`
in `H*` such that `g(L_g) ≠ 0`?

Translation notes.

* A group-like element of the dual `H*` (or of the finite dual `H°`) is a linear
  functional `g : H →ₗ[k] k` satisfying `g(1) = 1` and `g(a * b) = g(a) * g(b)`, i.e.
  a `k`-algebra homomorphism `g : H →ₐ[k] k`.
* Since `L_g` is a `k`-subspace of `H`, the condition `g(L_g) ≠ {0}` is equivalent to
  `∃ x ∈ L_g, g x ≠ 0`.
* Semisimplicity of `H` is `IsSemisimpleRing H`. The answer to the question is never:
  if `H` is not semisimple, no such `g` and `x ∈ L_g` with `g x ≠ 0` exist.
-/

namespace OMA.S_mo_147302

/-- If a Hopf algebra `H` over a field `k` is not semisimple, there is no group-like
element `g : H →ₐ[k] k` in `H*` and `x ∈ L_g` with `g x ≠ 0`. -/
theorem main :
    ∀ {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H],
      ¬ IsSemisimpleRing H →
      ¬ ∃ (g : H →ₐ[k] k) (x : H), (∀ h : H, h * x = g h • x) ∧ g x ≠ 0 := by
  sorry

end OMA.S_mo_147302
