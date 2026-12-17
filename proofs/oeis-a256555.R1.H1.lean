import OMAReductions.R_oeis_a256555_R1

/- Finite step of reduction #153650 for Zhi-Wei Sun's conjecture in OEIS A256555.
For these moduli and sums the smaller quotient can always be taken at most four. -/

open OMA.S_oeis_a256555

private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range (p.sqrt + 1)).all fun d => d < 2 || p % d != 0

private theorem prime_of_test {p : ℕ} (h : primeTest p = true) : p.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hdp hdiv
  have ht := h.2 d (List.mem_range.mpr (Nat.lt_succ_of_le hdp))
  simp [show ¬ d < 2 by omega, Nat.mod_eq_zero_of_dvd hdiv] at ht

private def occupied (m u : ℕ) : Bool :=
  (List.range m).any fun d => primeTest (m * u + d)

private theorem mem_of_occupied {m u : ℕ} (hm : 0 < m) (h : occupied m u = true) :
    u ∈ S m := by
  simp only [occupied, List.any_eq_true, List.mem_range] at h
  obtain ⟨d, hd, hp⟩ := h
  exact ⟨m * u + d, prime_of_test hp, by rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hd, Nat.add_zero]⟩

private def covered (m n : ℕ) : Bool :=
  (List.range 5).any fun u =>
    decide (u < n - u) && occupied m u && occupied m (n - u)

private def row (m : ℕ) : Bool :=
  (List.range 100).all fun j => covered m (j + 1)

set_option maxHeartbeats 3000000 in
private theorem covers_box (m : ℕ) (lo : 2 < m) (hi : m ≤ 30) : row m = true := by
  interval_cases m <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a256555_R1.H1 := by
  intro m hm hm' n hn hn'
  have hr := covers_box m hm hm'
  simp only [row, List.all_eq_true] at hr
  have h := hr (n - 1) (List.mem_range.mpr (by omega))
  rw [show n - 1 + 1 = n by omega] at h
  simp only [covered, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨u, _, ⟨hlt, hu⟩, hv⟩ := h
  exact ⟨u, n - u, mem_of_occupied (by omega) hu, mem_of_occupied (by omega) hv,
    by omega, by omega⟩
