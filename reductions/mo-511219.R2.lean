import OMAStatements.S_mo_511219

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_511219_R2

open OMA.S_mo_511219 (Tri s)

/-- Exact distance profiles through the hexagon, extended by zeros. This can be
certified by listing the maximal non-crossing diagonal sets and enumerating
successive walk layers in each of the four finite flip graphs. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 6 → ∀ T : Tri n,
    ∃ p : List ℕ,
      ((n = 3 ∧ p = [1]) ∨ (n = 4 ∧ p = [1, 1]) ∨
       (n = 5 ∧ p = [1, 2, 2]) ∨
       (n = 6 ∧ (p = [1, 3, 5, 5] ∨ p = [1, 3, 5, 4, 1] ∨ p = [1, 3, 6, 3, 1]))) ∧
      ∀ k : ℕ, s n T k = p.getD k 0

/-- The complementary log-concavity problem, starting with the heptagon. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ T : Tri n, ∀ k : ℕ, 1 ≤ k →
    s n T (k - 1) * s n T (k + 1) ≤ s n T k ^ 2

private lemma profile_lc (p : List ℕ)
    (hp : p = [1] ∨ p = [1, 1] ∨ p = [1, 2, 2] ∨ p = [1, 3, 5, 5] ∨
      p = [1, 3, 5, 4, 1] ∨ p = [1, 3, 6, 3, 1]) (k : ℕ) (hk : 1 ≤ k) :
    p.getD (k - 1) 0 * p.getD (k + 1) 0 ≤ p.getD k 0 ^ 2 := by
  by_cases h : k ≤ 4
  · interval_cases k <;> rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hlen : p.length ≤ 5 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [List.getD_eq_default _ _ (by omega : p.length ≤ k + 1), Nat.mul_zero]
    exact Nat.zero_le _

theorem main : H1 → H2 → type_of% @OMA.S_mo_511219.main := by
  intro small large n hn T k hk
  by_cases h : n ≤ 6
  · obtain ⟨p, hp, hs⟩ := small n hn h T
    have hp' : p = [1] ∨ p = [1, 1] ∨ p = [1, 2, 2] ∨ p = [1, 3, 5, 5] ∨
        p = [1, 3, 5, 4, 1] ∨ p = [1, 3, 6, 3, 1] := by
      rcases hp with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ <;> tauto
    simpa only [hs] using (profile_lc p hp' k hk)
  · exact large n (by omega) T k hk

end OMA.R_mo_511219_R2
