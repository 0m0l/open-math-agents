import Mathlib

/-!
# Elements of a free product of copies of C₂ as products of pairwise non-conjugate involutions

Source: https://mathoverflow.net/questions/440876
Credit: Sudharsan Rajendiran

MathOverflow question 440876: let `G` be a free product of finitely many copies of `C₂`. Is it
true that every `g ∈ G` can be written as `g = s₁ ⋯ sₘ` where each `sᵢ` has order `2` and, for
`i ≠ j`, the terms `sᵢ` and `sⱼ` lie in distinct conjugacy classes of the subgroup
`⟨s₁, …, sₘ⟩ ⊆ G`? The asker believes the answer is positive; we state the positive answer.

Conventions: `G` is `Monoid.CoprodI` of `n` copies of `Multiplicative (ZMod 2)` (every group
isomorphic to such a free product inherits the property). The factorisation is a list `l` with
product `g`; conjugacy of `sᵢ` and `sⱼ` in `H = ⟨s₁, …, sₘ⟩` means `h sᵢ h⁻¹ = sⱼ` for some
`h ∈ H`. The empty product (`m = 0`) is allowed, which is needed for `g = 1`.
-/

namespace OMA.S_mo_440876

/-- The free product of `n` copies of the cyclic group of order `2`. -/
abbrev FreeC2 (n : ℕ) : Type := Monoid.CoprodI (fun _ : Fin n => Multiplicative (ZMod 2))

theorem main :
    ∀ (n : ℕ) (g : FreeC2 n), ∃ l : List (FreeC2 n),
      (∀ s ∈ l, orderOf s = 2) ∧ l.prod = g ∧
      ∀ i j : Fin l.length, i ≠ j →
        ¬ ∃ h ∈ Subgroup.closure {x | x ∈ l}, h * l.get i * h⁻¹ = l.get j := by
  sorry

end OMA.S_mo_440876
