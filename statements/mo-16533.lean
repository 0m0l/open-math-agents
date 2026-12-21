import Mathlib

/-! # Slicing the fibres of a meromorphic function with the zero set of a section of an ample line bundle

Source: https://mathoverflow.net/questions/16533

Counterexample specialization: take the identity of the complex projective line and
`L = O(1)`. Its fibres are singletons, indexed by the affine points and infinity.
A section of `O(m)` is a binary form of degree `m`, equivalently its dehomogenization
`p` of degree at most `m`. Its values in the standard representatives `[z:1]` and
`[1:0]` are respectively `p.eval z` and `p.coeff m`.
-/
namespace OMA.S_mo_16533

 theorem main : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ p : Polynomial ℂ,
    p.natDegree ≤ m ∧ (∀ z : ℂ, p.eval z ≠ 0) ∧ p.coeff m ≠ 0 := by sorry

end OMA.S_mo_16533
