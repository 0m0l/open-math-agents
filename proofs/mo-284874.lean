import OMAStatements.S_mo_284874

theorem OMA.solution : type_of% @OMA.S_mo_284874.main := by
  intro p _ k _ _ hk
  have hS : Set.Countable {x : k | ∃ n : ℕ, 0 < n ∧ x ^ (p ^ n) = x} := by
    have : {x : k | ∃ n : ℕ, 0 < n ∧ x ^ (p ^ n) = x} ⊆
        ⋃ n : ℕ, {x : k | 0 < n ∧ x ^ (p ^ n) = x} := by
      intro x hx
      obtain ⟨n, hn, h⟩ := hx
      exact Set.mem_iUnion.mpr ⟨n, hn, h⟩
    refine Set.Countable.mono this (Set.countable_iUnion fun n => ?_)
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      simp
    · have hne : (Polynomial.X ^ p ^ n - Polynomial.X : Polynomial k) ≠ 0 :=
        FiniteField.X_pow_card_pow_sub_X_ne_zero k (Nat.pos_iff_ne_zero.mp hn)
          (Fact.out : p.Prime).one_lt
      refine (Polynomial.finite_setOfPred_isRoot hne).countable.mono ?_
      intro x hx
      obtain ⟨_, h⟩ := hx
      simp [Polynomial.IsRoot, h]
  refine ⟨hS, fun hT => ?_⟩
  have : (Set.univ : Set k) ⊆ {x : k | ∃ n : ℕ, 0 < n ∧ x ^ (p ^ n) = x} ∪
      {x : k | ∀ n : ℕ, 0 < n → x ^ (p ^ n) ≠ x} := by
    intro x _
    by_cases h : ∃ n : ℕ, 0 < n ∧ x ^ (p ^ n) = x
    · exact Or.inl h
    · push Not at h
      exact Or.inr h
  exact (Set.not_countable_univ (α := k)) ((hS.union hT).mono this)
