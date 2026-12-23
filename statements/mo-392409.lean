import Mathlib

/-!
# The stochastic approximation algorithm of Robbins-Monro
Source: https://mathoverflow.net/questions/392409

The asserted existence on the given probability space, specialized to arbitrary
finite uniform probability spaces. Counts divided by N are probabilities, and
`Y x` supplies the observation law H at x. The conditional CDF identity is
cross-multiplied on each fiber of X (and is automatically true on empty fibers).
Index zero denotes the first step. A disproof shows that the stated assumptions
alone do not guarantee construction on the space carrying the given variables;
this does not preclude construction on an enlarged probability space.
-/
namespace OMA.S_mo_392409

noncomputable def count {N : ℕ} (p : Fin N → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter p).card

theorem main : ∀ (N : ℕ), 0 < N → ∀ (Y : ℝ → Fin N → ℝ) (α c : ℝ),
    (∃! x : ℝ, (∑ w, Y x w) / N = α) →
    ∀ a : ℕ → ℝ, Summable (fun n => (a n)^2) →
    ∃ X Z : ℕ → Fin N → ℝ, (∀ w, X 0 w = c) ∧
      (∀ n w, X (n+1) w - X n w = a n * (α - Z n w)) ∧
      ∀ n x y, N * count (fun w => X n w = x ∧ Z n w ≤ y) =
        count (fun w => X n w = x) * count (fun w => Y x w ≤ y) := by
  sorry

end OMA.S_mo_392409
