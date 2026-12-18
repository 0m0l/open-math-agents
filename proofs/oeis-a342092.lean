import OMAStatements.S_oeis_a342092

open Nat Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a342092.main := by
  refine ⟨?_, fun h k => ⟨?_, (· ▸ ⟨⟨2, rfl⟩, by simp, fun n t (s : ∑ d ∈ _, d = _) => ?_⟩)⟩⟩
  · rintro h _ ⟨j, rfl⟩ _
    have ⟨p, q, a, b, c, e⟩ := h _ ⟨j, rfl⟩ (by omega)
    have x := ((coprime_primes a b).2 c).sum_divisors_mul
    simp [*, sum_divisors_eq_sum_properDivisors_add_self] at x
    exact ⟨p, q, a, b, c, by omega, (by linarith : ∑ d ∈ _, d = _)⟩
  · rintro ⟨a, -, t⟩
    have := mt (h k a) fun ⟨p, q, u, v, _, _, e⟩ => t _ (mul_pos u.pos v.pos) e
    have x := t _ k.succ_pos
    revert a x
    interval_cases k <;> decide
  · by_cases n ≤ 25
    · revert s
      interval_cases n <;> decide
    nlinarith [s ▸ single_le_sum (by simp) (mem_properDivisors.2 ⟨div_dvd_of_dvd n.minFac_dvd, div_lt_self t (minFac_prime (by omega)).one_lt⟩), Nat.div_mul_cancel n.minFac_dvd, minFac_le_div t fun _ => by simp_all]
