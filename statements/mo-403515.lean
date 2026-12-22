import Mathlib

/-! # Periodic functions on groups
Source: https://mathoverflow.net/questions/403515

For left translation by a cyclic subgroup, periodic functions are functions on
its orbit space. This construction applies to arbitrary groups, including
`GL(2, ℝ)`. The logarithmic coordinate identifies the two real examples.
-/

namespace OMA.S_mo_403515

theorem main :
    (∀ (G A : Type) [Group G] (a : G),
      ∃ e : (Quotient (QuotientGroup.rightRel (Subgroup.zpowers a)) → A) ≃
          {f : G → A // ∀ (n : ℤ) (x : G), f (a ^ n * x) = f x},
        ∀ F x, (e F).1 x = F (Quotient.mk _ x)) ∧
    (∀ (ω : ℝ) (hω : 0 < ω) (f : {x : ℝ // 0 < x} → ℝ),
      (∀ (n : ℤ) (x : {x : ℝ // 0 < x}),
        f ⟨ω ^ n * x.1, mul_pos (zpow_pos hω n) x.2⟩ = f x) ↔
      Function.Periodic (fun t : ℝ => f ⟨Real.exp t, Real.exp_pos t⟩) (Real.log ω)) := by
  sorry

end OMA.S_mo_403515
