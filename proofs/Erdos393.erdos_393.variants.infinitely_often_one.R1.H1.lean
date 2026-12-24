import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1

open scoped Nat

theorem OMA.solution : OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1.H1 := by
  intro h
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hn, y, hy⟩ := h (max (N + 1) 2)
  refine ⟨n, le_antisymm ?_ (Erdos393.one_le_f n (by omega)), by omega⟩
  have hy_odd : y % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
    · exfalso
      have hmod := congr_arg (· % 2) hy
      simp [pow_two, Nat.mul_mod, h0] at hmod
      omega
    · exact h1
  let a := y / 2
  have hya : y = 2 * a + 1 := by omega
  have haa : a * (a + 1) = n ! := by
    have : (2 * a + 1) ^ 2 = 4 * n ! + 1 := hya ▸ hy
    linarith
  refine Nat.sInf_le ⟨le_rfl, a, {a, a + 1}, ?_, by simp, by simp, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp <;> omega
  · rw [Finset.prod_pair (by omega)]
    exact haa
