import OMAStatements.S_oeis_a285802

open Nat OMA.S_oeis_a285802

theorem OMA.solution : type_of% @OMA.S_oeis_a285802.main := by
  refine ⟨?_, ?_, by unfold HasSeven; decide⟩
  · intro n hn
    obtain ⟨e,m,h,rfl⟩ := exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 10 (by decide)
    have key : ∀ r < 100, r % 10 ≠ 0 → ∃ k < 36, 0 < k ∧
        (k*r % 10 = 7 ∨ k*r/10 % 10 = 7) := by decide +kernel
    obtain ⟨k,b,a,d⟩ := key (m%100) (by omega) (by omega)
    have : k*m%100 = k*(m%100)%100 := by simp [Nat.mul_mod]
    have p : 0 < k*m := by omega
    refine ⟨k,a,by omega,?_⟩
    unfold HasSeven
    rw [mul_left_comm, digits_base_pow_mul (by decide) p]
    apply List.mem_append_right
    rw [digits_def' (by decide) p, List.mem_cons]
    by_cases t : k*m%10 = 7
    · exact Or.inl t.symm
    right
    rw [digits_def' (by decide) (by omega), List.mem_cons]
    left
    omega
  · have d : ∀ k < 35, 1 ≤ k → ¬ HasSeven (k * 2) := by unfold HasSeven; decide +kernel
    exact fun k hk hlt => d k hlt hk
