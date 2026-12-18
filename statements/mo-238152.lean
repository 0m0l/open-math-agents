import Mathlib

namespace OMA.S_mo_238152

/-- Title: A question about the definition of complete dg Lie algebras in a paper of Lazarev and Markl.
Source: https://mathoverflow.net/questions/238152

A counterexample in the abelian, degree-zero, zero-differential subcategory of rational
dg Lie algebras. Set `I = ℕ → ℚ` and `P = I → ℚ`. The finite-coordinate spaces
are finite dimensional (and, with zero bracket, nilpotent). Their bonding maps are
restriction for inclusions of finite subsets. The second clause is the inverse-limit
universal property in elementwise form: every compatible family has exactly one
lift to P. The final clause rules out even an injection of P into any countable
product of finite-dimensional rational vector spaces, and hence rules out every
sequential inverse-limit presentation, including ones with nonzero brackets or
differentials. Thus arbitrary inverse limits cannot be replaced by sequential ones.
-/
theorem main :
    (∀ s : Finset (ℕ → ℚ), FiniteDimensional ℚ (s → ℚ)) ∧
    (∀ x : (s : Finset (ℕ → ℚ)) → s → ℚ,
      (∀ (s t : Finset (ℕ → ℚ)) (h : s ⊆ t) (i : s),
        x t ⟨i, h i.property⟩ = x s i) →
      ∃! y : (ℕ → ℚ) → ℚ, ∀ (s : Finset (ℕ → ℚ)) (i : s), y i = x s i) ∧
    (∀ (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℚ (V n)]
      [∀ n, FiniteDimensional ℚ (V n)],
      ¬ ∃ e : ((ℕ → ℚ) → ℚ) → ((n : ℕ) → V n), Function.Injective e) := by
  sorry

end OMA.S_mo_238152
