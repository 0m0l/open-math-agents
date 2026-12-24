import OMAStatements.S_oeis_a061265

open OMA.S_oeis_a061265 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a061265.main := by
  constructor
  · intro legendre n hn
    apply card_le_one.mpr
    intro i hi j hj
    simp only [mem_filter, mem_range] at hi hj
    have impossible {u v : ℕ} (huv : u < v) (hu : prime n < u ^ 2)
        (hv : v ^ 2 < prime (n + 1)) : False := by
      have hu0 : 1 ≤ u := by
        by_contra! h
        interval_cases u
        simp at hu
      obtain ⟨p, hp, hpu, hpv⟩ := legendre u hu0
      have hpow := Nat.pow_le_pow_left (show u + 1 ≤ v by omega) 2
      have hnext : p < Nat.nth Nat.Prime (n - 1 + 1) := by
        simpa [prime, show n - 1 + 1 = n by omega] using hpv.trans_le hpow |>.trans hv
      have := Nat.le_nth_of_lt_nth_succ hnext hp
      exact (hu.trans hpu).not_ge this
    rcases lt_trichotomy i j with h | rfl | h
    · exact (impossible h hi.2.1 hj.2.2).elim
    · rfl
    · exact (impossible h hj.2.1 hi.2.2).elim
  · intro fewSquares m hm
    by_contra hnone
    obtain rfl | hm' := hm.eq_or_lt
    · exact hnone ⟨2, by norm_num, by norm_num, by norm_num⟩
    let n := Nat.count Nat.Prime (m ^ 2)
    have hn : 1 ≤ n := (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr (by
      rw [Nat.nth_prime_zero_eq_two]
      nlinarith)
    have hlo : prime n < m ^ 2 := Nat.nth_lt_of_lt_count (show n - 1 < n by omega)
    let p := Nat.nth Nat.Prime n
    have hp : p.Prime := Nat.prime_nth_prime n
    have hnext : prime (n + 1) = p := by simp [prime, p]
    have hle : m ^ 2 ≤ p := Nat.le_nth_count Nat.infinite_setOfPred_prime _
    have nonsquare {v : ℕ} (h : v ^ 2 = p) : False := (by decide : (2 : ℕ) ≠ 1) (hp.pow_eq_iff.mp h).2
    have hlt := lt_of_le_of_ne hle (fun h => nonsquare h)
    have hup : (m + 1) ^ 2 < p := by
      by_contra! h
      exact hnone ⟨p, hp, hlt, lt_of_le_of_ne h (fun h' => nonsquare h'.symm)⟩
    have q : m ^ 2 < (m + 1) ^ 2 := by nlinarith
    have := card_le_one.mp (fewSquares n hn) m (by
      simp only [mem_filter, mem_range, hnext]; exact ⟨by nlinarith, hlo, by omega⟩) (m + 1) (by
      simp only [mem_filter, mem_range, hnext]; exact ⟨by nlinarith, by omega, hup⟩)
    omega
