import OMAStatements.S_oeis_a190272

open OMA.S_oeis_a190272

private theorem derivative_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    derivative (p * q) = p + q := by
  have factors := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at factors
  unfold derivative
  rw [(factors.map (fun r => p * q / r)).sum_eq]
  simp [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos, add_comm]

private theorem gcd_gt_one_of_common_prime {p a n : ℕ} (hp : p.Prime)
    (ha : p ∣ a) (hn : p ∣ n) (hnpos : 0 < n) : 1 < a.gcd n :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hnpos) (Nat.dvd_gcd ha hn))

theorem OMA.solution : type_of% @OMA.S_oeis_a190272.main := by
  refine ⟨fun hd => ?_, fun p q r ⟨hp, _, hq, hr, _, heq⟩ hoverlap => ?_, fun n ⟨_, a, _, h⟩ => ⟨a, h⟩,
    fun n ⟨hn, a, ha, heq, _⟩ => ⟨hn, a, ha, heq⟩, fun n hn => ⟨n - 2, by have := hn.2; have := hn.1; omega⟩⟩
  · have hmultiples : ∀ p : ℕ, p.Prime → {n ∈ terms | p ∣ n}.Infinite := fun p hp => by
      have hinf := hd 2 ![1, p] ![1, -1] (by decide) (fun i => by fin_cases i <;> simp [hp.pos])
        fun l hl => ⟨0, fun i => by
          fin_cases i <;> simpa [Int.dvd_neg] using (show ¬ ((l : ℤ) ∣ 1) by exact_mod_cast hl.not_dvd_one)⟩
      apply Set.infinite_of_forall_exists_gt
      intro bound
      obtain ⟨x, hx, hbound⟩ := hinf.exists_gt bound
      have hq : (((p : ℤ) * x + -1).toNat).Prime := by simpa using hx.2 1
      have ht : (x + 1).Prime := by simpa using hx.2 0
      have hmul : (2 : ℤ) * x ≤ p * x := by gcongr; exact_mod_cast hp.two_le
      have hxpos : (0 : ℤ) < x := by exact_mod_cast hx.1
      generalize hqd : ((p : ℤ) * x + -1).toNat = q at hq
      have hqCast : (q : ℤ) = p * x + -1 := hqd ▸ Int.toNat_of_nonneg (by omega)
      have hderiv : p + q + 1 = p * (x + 1) := by
        have : (p + q + 1 : ℤ) = p * (x + 1) := by rw [hqCast]; ring
        exact_mod_cast this
      have hxq : (x : ℤ) ≤ q := by omega
      refine ⟨p * q, ⟨⟨hp.mul_isAlmostPrime_two hq, p * (x + 1), hp.mul_isAlmostPrime_two ht, by
        rw [derivative_prime_mul hp hq, hderiv],
        gcd_gt_one_of_common_prime hp ⟨x + 1, rfl⟩ ⟨q, rfl⟩ (Nat.mul_pos hp.pos hq.pos)⟩, ⟨q, rfl⟩⟩, ?_⟩
      have := hp.two_le
      have : x ≤ q := by exact_mod_cast hxq
      nlinarith
    exact ⟨(hmultiples 2 Nat.prime_two).mono (fun _ hn => hn.1), hmultiples⟩
  · refine ⟨hq.mul_isAlmostPrime_two hr, p * q, hp.mul_isAlmostPrime_two hq, by
      rw [derivative_prime_mul hq hr, heq], gcd_gt_one_of_common_prime hp ⟨q, rfl⟩ ?_ (Nat.mul_pos hq.pos hr.pos)⟩
    rcases hoverlap with rfl | rfl
    · exact ⟨r, rfl⟩
    · exact ⟨q, Nat.mul_comm q p⟩
