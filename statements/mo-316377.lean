import Mathlib

/-!
Source: https://mathoverflow.net/questions/316377
Credit: @Kay0k1

Normalized increasing lifts of circle actions: the integer translation defect is a bounded Euler cocycle with values zero and one. This constructs the invariant, not a Fuchsian rigidity theorem.
-/

namespace OMA.S_mo_316377

theorem main :
  ∀ (G : Type) [Group G] (F : G → ℝ → ℝ) (c : G → G → ℤ),
    (∀ g, StrictMono (F g)) → (∀ g, 0 ≤ F g 0) → (∀ g, F g 0 < 1) →
    (∀ g x (n : ℤ), F g (x + n) = F g x + n) →
    (∀ g h x, F g (F h x) = F (g*h) x + c g h) →
    ∀ g h k, (c g h = 0 ∨ c g h = 1) ∧
      c (g*h) k + c g h = c g (h*k) + c h k := by
  sorry

end OMA.S_mo_316377
