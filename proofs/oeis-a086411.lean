import OMAStatements.S_oeis_a086411

open OMA.S_oeis_a086411 Nat

theorem P (r : ℕ) : Odd r → φ r ∣ 2 * r → ∃ j, r = 3 ^ j := by
  induction r using recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    rintro o d
    rcases n with _ | n
    · exact ⟨0, rfl⟩
    have := pow_pos hp.pos (n + 1)
    have := Nat.dvd_sub ((dvd_mul_left _ _).trans (totient_prime_pow_succ hp n ▸ d))
      ((show p - 1 ∣ p ^ (n + 1) - 1 by simpa using Nat.sub_dvd_pow_sub_pow p 1 (n + 1)).mul_left 2)
    rw [show 2 * p ^ (n + 1) - 2 * (p ^ (n + 1) - 1) = 2 by omega] at this
    have := le_of_dvd two_pos this
    have := hp.two_le
    have : p ≠ 2 := by rintro rfl; exact absurd (Nat.odd_mul.1 (pow_succ 2 n ▸ o)).2 (by decide)
    exact ⟨_, by rw [show p = 3 by omega]⟩
  | coprime a b ha hb c _ _ =>
    rintro o d
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := Nat.odd_mul.1 o
    have := Nat.dvd_of_mul_dvd_mul_left two_pos ((mul_dvd_mul (totient_even (by omega)).two_dvd (totient_even (by omega)).two_dvd).trans (totient_mul c ▸ d))
    exact absurd this (by simpa [Nat.dvd_iff_mod_eq_zero] using Nat.odd_iff.1 o)

theorem T : (Set.ofPred Is3Smooth).Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective le_rfl) fun i => ⟨i, 0, by simp⟩

theorem S k : ∃ i j, nth Is3Smooth k = 2 ^ i * 3 ^ j := nth_mem_of_infinite T k

noncomputable def h : ℕ → ℕ | 0 => 1 | k + 1 => 2 * nth Is3Smooth k

theorem M k : PhiDvd (h k) := by
  rcases k with _ | k
  · simp [h, PhiDvd]
  obtain ⟨i, j, e⟩ := S k
  rw [h, e, ← mul_assoc, ← _root_.pow_succ']
  refine ⟨by positivity, ?_⟩
  rw [ totient_mul (Coprime.pow _ _ (by norm_num)), totient_prime_pow_succ prime_two]
  rcases j with _ | j
  · simp [pow_succ]
  · rw [totient_prime_pow_succ prime_three]; exact ⟨3, by ring⟩

theorem U m (hm : PhiDvd m) : ∃ k, h k = m := by
  classical
  obtain ⟨a, r, o, rfl⟩ := exists_eq_two_pow_mul_odd hm.1.ne'
  obtain ⟨-, d⟩ := hm
  rcases a with _ | a
  · rw [pow_zero, one_mul] at d ⊢
    rcases eq_or_ne r 1 with rfl | r1
    · exact ⟨0, rfl⟩
    obtain ⟨k, rfl⟩ := o
    exact absurd ((totient_even (by omega)).two_dvd.trans d) (by omega)
  rw [totient_mul (Coprime.pow_left _ (coprime_two_left.2 o)), totient_prime_pow_succ prime_two] at d
  obtain ⟨j, rfl⟩ := P r o (Nat.dvd_of_mul_dvd_mul_left (pow_pos two_pos a) (by simpa [pow_succ, mul_assoc] using d))
  exact ⟨count Is3Smooth (2 ^ a * 3 ^ j) + 1, by simp [h, nth_count (p := Is3Smooth) ⟨a, j, rfl⟩]; ring⟩

theorem N k : nth PhiDvd k = h k := by
  have hs : StrictMono h := strictMono_nat_of_lt_succ fun k => by
    rcases k with _ | k
    · obtain ⟨i, j, e⟩ := S 0
      have : 0 < 2 ^ i * 3 ^ j := by positivity
      simp [h, e]; omega
    · simp [h, nth_lt_nth T]
  have hi : (Set.ofPred PhiDvd).Infinite := Set.infinite_of_injective_forall_mem hs.injective M
  exact (eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn h (fun m hm => (U m hm).imp fun j hj => ⟨fun hf => absurd hf hi, hj⟩) (fun j _ => M j) (hs.strictMonoOn _) fun hf => absurd hf hi).symm

theorem OMA.solution : type_of% @OMA.S_oeis_a086411.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨i, j, e⟩ := S (k + 1)
  obtain ⟨i', j', e'⟩ := S 0
  have := nth_strictMono T k.succ_pos
  rw [e, e'] at this
  simp only [a, b, smooth3, phiDvdSeq, add_tsub_cancel_right, N, h, e]
  rw [← mul_assoc, ← _root_.pow_succ', totient_mul (Coprime.pow _ _ (by norm_num)), totient_prime_pow_succ prime_two]
  rcases i with _ | i <;> rcases j with _ | j <;> simp [e, gpf, primeFactors_mul, primeFactors_pow_succ, totient_prime_pow_succ prime_three, prime_two.primeFactors, prime_three.primeFactors] at this ⊢ <;> exact (Nat.div_eq_of_eq_mul_left (by positivity) (by ring)).symm
