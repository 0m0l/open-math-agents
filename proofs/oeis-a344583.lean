import OMAStatements.S_oeis_a344583

open OMA.S_oeis_a344583 Function

-- Strong induction on n gives a parameter c sending n to 2T for any T at least n; the shortcut orbit of 1 stays at most 2.
theorem OMA.solution : type_of% @OMA.S_oeis_a344583.main := by
  intro C n
  rcases n.eq_zero_or_pos with rfl | p
  · exact iff_of_true (Nat.sInf_eq_zero.2 (.inl ⟨1, one_pos, rfl⟩)) (.inl rfl)
  have K (n) : 0 < n → ∀ T ≥ n, ∃ c j, (f c)^[j] n = 2 * T := n.strong_induction_on fun n i _ T _ => by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have ⟨c, j, h⟩ := i m (by omega) (by omega) T (by omega)
      exact ⟨c, j + 1, by simpa [f] using h⟩
    · exact ⟨2 * T - (3 * m + 2), 1, by simp [f]; omega⟩
  have ⟨c, j, h⟩ := K n p n le_rfl
  rw [a, Nat.sInf_eq_zero, or_iff_left]
  · constructor
    · rintro ⟨_ | j, _, h⟩
      · omega
      have ⟨k, e⟩ := C n p
      have := (h.mul_const k).eq
      rw [add_one_mul, iterate_add_apply, e] at this
      have : (f 0)^[j * k] 1 ≤ 2 := Set.MapsTo.iterate (f := f 0) (s := Set.Iic 2) (fun x h => by simp [f] at *; split <;> omega) _ (by simp)
      omega
    · rintro (rfl | rfl | rfl) <;> exact ⟨2, two_pos, rfl⟩
  exact Set.Nonempty.ne_empty ⟨c, j + 1, by omega, (iterate_succ_apply' _ _ _).trans (by simp [h, f])⟩

