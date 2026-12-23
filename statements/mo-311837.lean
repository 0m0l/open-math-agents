import Mathlib

/-!
# Pairing the Arf invariant with the Stiefel-Whitney class

Source: https://mathoverflow.net/questions/311837
Credit: @TeranUpchurch

The MathOverflow question asks for a precise pairing of the Arf invariant with
Stiefel-Whitney classes. Its algebraic core, stated in the question, is the
Gauss-sum formula for a nonsingular quadratic form `q` over `𝔽₂`:

  `S(q) = |H¹(M², 𝔽₂)|^(-1/2) * Σ_{x ∈ H¹(M², 𝔽₂)} exp(π i q(x))`,

where `q(x + y) = q(x) + q(y) + x ∩ y` for the intersection pairing. The bordism
invariant is the Arf invariant, i.e. this normalized sum is `±1`.

Reading choices, documented here: we formalize the underlying finite algebra
identity for an arbitrary finite-dimensional `𝔽₂`-vector space `V` with a
quadratic form `q` whose polar form is nondegenerate (`QuadraticMap.polar q x y ≠ 0`
for some `y` whenever `x ≠ 0`). Writing `ε(x) = (-1)^(q x) ∈ {±1} ⊆ ℤ` (the same
sign as `exp(π i q(x))`), the identity `S(q) = ±1` is equivalent to
`(Σ_x ε(x))² = |V|`, which is the assertion formalized. The manifold realization
`V = H¹(M², 𝔽₂)` with its intersection pairing is the motivating example.
-/

namespace OMA.S_mo_311837

/-- MathOverflow 311837: for a finite-dimensional `𝔽₂`-vector space `V` and a
quadratic form `q` with nondegenerate polar form, the Gauss sum satisfies
`(Σ_x (-1)^(q x))² = |V|` (equivalently, the normalized Arf–Gauss sum `S(q)` is ±1). -/
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
      [FiniteDimensional (ZMod 2) V] [Fintype V]
      (q : QuadraticForm (ZMod 2) V)
      (hnd : ∀ x : V, x ≠ 0 → ∃ y : V, QuadraticMap.polar q x y ≠ 0),
      (∑ x : V, (if q x = 0 then (1 : ℤ) else -1)) ^ 2 = (Fintype.card V : ℤ) := by
  sorry

end OMA.S_mo_311837
