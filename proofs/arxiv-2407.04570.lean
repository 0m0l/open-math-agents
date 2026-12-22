import OMAStatements.S_arxiv_2407_04570

open OMA.S_arxiv_2407_04570

/- The exponent 86 is congruent to 5·42 modulo 124, and 42=(5³+1)/3.
Thus replacing equality in exception (ii) by congruence modulo q-1 would
include this example. It concerns the digit conjecture in characteristic 5. -/
theorem outside : ¬ exception 5 3 86 := by
  rintro (hs | ⟨_, _, i, j, h⟩)
  · exact absurd hs (by decide)
  · cases j with
    | zero =>
      have hpow : 5^i = 257 := by norm_num at h; omega
      have hi : i ≤ 3 := by
        by_contra! big
        have bound : 5^4 ≤ 5^i := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      interval_cases i <;> norm_num at hpow
    | succ j =>
      have : 5 ∣ 3 * 86 := ⟨5^j * (5^i + 1), by rw [h, pow_succ]; ring⟩
      norm_num at this

theorem bounded : ∀ e : Fin 125,
    2 * digitSum 5 (star 125 e 86) ≤ 12 + 2 * digitSum 5 e := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_04570.main) := by
  intro claim
  obtain ⟨e, _, hle, h⟩ := claim 5 3 86 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) outside
  norm_num at hle
  change 12 + 2 * digitSum 5 e < 2 * digitSum 5 (star 125 e 86) at h
  exact (Nat.not_lt_of_ge (bounded ⟨e, by omega⟩)) h
