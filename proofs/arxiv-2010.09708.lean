import OMAStatements.S_arxiv_2010_09708

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n _ q hq A m hm hA
  have hmul : q ^ m.val * (∑ a ∈ A, q ^ a.val) = ∑ a ∈ A, q ^ a.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ => a + m) ?_ ?_ ?_ ?_
    · intro a ha; exact (hA a).mpr ha
    · intro a₁ _ a₂ _ h; exact add_right_cancel h
    · intro b hb
      refine ⟨b - m, ?_, sub_add_cancel b m⟩
      exact (hA (b - m)).mp (by rwa [sub_add_cancel])
    · intro a _
      rw [← pow_add, ZMod.val_add]
      have hmod : q ^ ((a.val + m.val) % n) = q ^ (a.val + m.val) := by
        have hdiv : a.val + m.val = n * ((a.val + m.val) / n) + (a.val + m.val) % n :=
          (Nat.div_add_mod (a.val + m.val) n).symm
        conv_rhs => rw [hdiv, pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
      rw [hmod, add_comm]
  have hne : q ^ m.val - 1 ≠ 0 := by
    rw [sub_ne_zero]
    have hpos : 0 < m.val := Nat.pos_of_ne_zero (fun h => hm (by
      have : (m.val : ZMod n) = 0 := by simp [h]
      simpa using this))
    exact hq.pow_ne_one_of_pos_of_lt hpos.ne' m.val_lt
  have hzero : (q ^ m.val - 1) * (∑ a ∈ A, q ^ a.val) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left hne
