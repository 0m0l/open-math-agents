import OMAStatements.S_oeis_a227456

-- Credit: @gblacher2

namespace OMA.R_oeis_a227456_R1

/-- Prime cycles up to 120. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 120 → 0 < n →
    ∃ s : Equiv.Perm (Fin (n + 1)), s 0 = 0 ∧ s (Fin.last n) = 1 ∧
      ∀ k : Fin (n + 1), (4 * ((s k).val ^ 2 + (s (k + 1)).val) - 1).Prime

/-- A successor step for the open paths from zero to one in the remaining range. -/
def H2 : Prop :=
  ∀ n : ℕ, 120 ≤ n →
    (∃ s : Equiv.Perm (Fin (n + 1)), s 0 = 0 ∧ s (Fin.last n) = 1 ∧
      ∀ k : Fin (n + 1), k ≠ Fin.last n →
        (4 * ((s k).val ^ 2 + (s (k + 1)).val) - 1).Prime) →
    ∃ s : Equiv.Perm (Fin ((n + 1) + 1)), s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      ∀ k : Fin ((n + 1) + 1), k ≠ Fin.last (n + 1) →
        (4 * ((s k).val ^ 2 + (s (k + 1)).val) - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227456.main := by
  intro h1 h2 n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn
    by_cases h : n + 1 ≤ 120
    · exact h1 (n + 1) h hn
    · obtain ⟨s, hzero, hlast, hprime⟩ := ih (by omega)
      obtain ⟨t, htzero, htlast, htprime⟩ :=
        h2 n (by omega) ⟨s, hzero, hlast, fun k _ => hprime k⟩
      refine ⟨t, htzero, htlast, fun k => ?_⟩
      by_cases hk : k = Fin.last (n + 1)
      · subst k
        rw [Fin.last_add_one, htzero, htlast]
        norm_num [Fin.val_one, Nat.mod_eq_of_lt (show 1 < (n + 1) + 1 by omega)]
      · exact htprime k hk

end OMA.R_oeis_a227456_R1
