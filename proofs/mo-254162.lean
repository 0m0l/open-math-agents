import OMAStatements.S_mo_254162

theorem OMA.solution : type_of% @OMA.S_mo_254162.main := by
  intro Q _ _ H c q n N hn hN hunit hneg hformula
  have hp : ∀ k : ℕ, k < N → c^k ∈ H (2*(k:ℤ)) := by
    intro k
    induction k with
    | zero => simp [hunit]
    | succ k ih =>
      intro hk
      obtain ⟨a,s,v,ha,hv,he⟩ := hformula _ _ (ih (by omega))
      have hz : ∑ m ∈ s, q^m * v m = 0 := Finset.sum_eq_zero fun m hm => by
        obtain ⟨hmpos, hvm⟩ := hv m hm
        have hb : (N : ℤ) ≤ (m : ℤ) * N := le_mul_of_one_le_left (by positivity) (by omega)
        have hd : 2 * (k : ℤ) + 2 - 2 * ((m : ℤ) * N) < 0 := by omega
        rw [mul_assoc, hneg _ hd, Submodule.mem_bot] at hvm
        simp [hvm]
      rw [pow_succ, he, hz, add_zero]
      simpa [Nat.cast_succ, mul_add] using ha
  exact ⟨(n+1)/2, le_rfl, by omega, hp _ hN⟩
