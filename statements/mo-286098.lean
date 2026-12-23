import Mathlib

/-!
# Max-plus representations of continuous piecewise linear functions whose complex is a line arrangement
Source: https://mathoverflow.net/questions/286098

The asker recalls that every continuous piecewise linear (CPWL) function `f : ℝⁿ → ℝ` is a signed sum
`f = ∑ⱼ sⱼ · max_{i ∈ Sⱼ} ℓᵢ` of maxima of at most `n + 1` affine functions `ℓᵢ` (`sⱼ = ±1`), a
representation that does not see hyperplane arrangements, and asks whether a CPWL function whose
polyhedral complex is a hyperplane arrangement is guaranteed to have a more specific (more economical)
max-plus representation.

Claim proved here (n = 2, so n + 1 = 3): the bound `n + 1` of that representation cannot be lowered
for functions whose complex is a hyperplane arrangement.  We exhibit
`F(x, y) = |x| + |y| + |x - y| + max(0, x, y)`, a continuous function which is affine on each of the six
open regions of the arrangement of the three lines `x = 0`, `y = 0`, `x = y`, and is not differentiable
at any point (other than the origin) of these lines (so its polyhedral complex is exactly this
arrangement); `F` has a representation with every `|Sⱼ| ≤ 3`, but none with every `|Sⱼ| ≤ 2`.  In
particular the natural guess "arrangement functions are signed sums of maxima of two affine functions
(equivalently, `affine + ∑ cⱼ |λⱼ|`, one-hidden-layer ReLU/abs networks)" is false.
-/

namespace OMA.S_mo_286098

/-- The function `|x| + |y| + |x - y| + max(0, x, y)` on `ℝ²`. -/
noncomputable def F (z : ℝ × ℝ) : ℝ := |z.1| + |z.2| + |z.1 - z.2| + max 0 (max z.1 z.2)

/-- `g` is a signed sum `∑ⱼ sⱼ max_{i ∈ Sⱼ} ℓᵢ` of maxima of affine functions `ℓᵢ(x, y) = aᵢ x + bᵢ y + cᵢ`,
with every index set `Sⱼ` nonempty of cardinality at most `m` and `sⱼ ∈ {1, -1}`. -/
def IsMaxPlusRep (m : ℕ) (g : ℝ × ℝ → ℝ) : Prop :=
  ∃ (k p : ℕ) (a b c : Fin k → ℝ) (S : Fin p → Finset (Fin k)) (s : Fin p → ℝ),
    (∀ j, (S j).Nonempty ∧ (S j).card ≤ m) ∧ (∀ j, s j = 1 ∨ s j = -1) ∧
    ∀ z : ℝ × ℝ, g z = ∑ j, s j *
      (if h : (S j).Nonempty then (S j).sup' h (fun i => a i * z.1 + b i * z.2 + c i) else 0)

theorem main :
    (Continuous F ∧
      (∀ e₁ e₂ e₃ : ℝ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) → (e₃ = 1 ∨ e₃ = -1) →
        ∃ A B C : ℝ, ∀ x y : ℝ, 0 < e₁ * x → 0 < e₂ * y → 0 < e₃ * (x - y) →
          F (x, y) = A * x + B * y + C) ∧
      (∀ p : ℝ × ℝ, p ≠ 0 → (p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2) → ¬ DifferentiableAt ℝ F p)) ∧
    IsMaxPlusRep 3 F ∧ ¬ IsMaxPlusRep 2 F := by
  sorry

end OMA.S_mo_286098
