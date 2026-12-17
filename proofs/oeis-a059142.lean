import OMAStatements.S_oeis_a059142

open PowerSeries OMA.S_oeis_a059142

lemma OMA.A059142.closed (n : ℕ) : (a n : ℤ) = -25 + 9 * 2 ^ (2 + n) - 7 * n := by
  have sv : ∀ N, ∑ k ∈ Finset.range N, padicValNat 2 (k + 1) = padicValNat 2 N.factorial := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
        padicValNat.mul (by omega) (Nat.factorial_ne_zero _), add_comm]
  have ds : ∀ m, (Nat.digits 2 (2 ^ m - 1)).sum = m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have := Nat.one_le_two_pow (n := m)
      rw [show 2 ^ (m + 1) - 1 = 1 + 2 * (2 ^ m - 1) by rw [pow_succ]; omega,
        Nat.digits_add 2 (by norm_num) 1 _ (by norm_num) (Or.inl one_ne_zero), List.sum_cons, ih, add_comm]
  have h := sub_one_mul_padicValNat_factorial (p := 2) (2 ^ (n + 1) - 1)
  rw [ds, show 2 - 1 = 1 from rfl, one_mul] at h
  have hm : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  have hc : ∀ k, ((phrase (k + 1)).sum : ℤ) = 7 * padicValNat 2 (k + 1) + 11 := fun k => by
    simp [phrase, ruler]; ring
  unfold a
  rw [Nat.cast_sum, Finset.sum_congr rfl (fun k _ => hc k), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Nat.cast_sum, sv, h, Nat.cast_sub (by omega : n + 1 ≤ 2 ^ (n + 1) - 1), Nat.cast_sub h1]
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a059142.main := by
  have c := OMA.A059142.closed
  refine ⟨fun n hn => ?_, c, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simp only [Nat.reduceSubDiff, add_tsub_cancel_right, c]
    push_cast; ring
  · have q : ∀ n, (a n : ℚ) = -25 + 9 * 2 ^ (2 + n) - 7 * n := fun n => by exact_mod_cast c n
    have e1 : ∀ f : PowerSeries ℚ, f * ((X - 1) ^ 2 * (2 * X - 1)) =
        C 2 * (X * (X * (X * f))) - C 5 * (X * (X * f)) + C 4 * (X * f) - f := fun f => by
      simp only [map_ofNat]; ring
    rw [e1, show (4 * X - 11 : PowerSeries ℚ) = C 4 * X - C 11 by simp only [map_ofNat]]
    ext n
    rcases n with _ | _ | _ | k <;> simp [q, coeff_X] <;> ring
