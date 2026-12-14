import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# A run longer than the Mersenne exponent is impossible

Write j = 2^k·m with m odd. Since 9 ∣ j, m ≥ 3, so e = 2^(k+1) - 1 < j < s and 2^e·o + 1 is a
prime of S. With X = 2^(2^k): X + 1 ∣ X^m + 1 = o + 2, and 2·(2^e·o + 1) = X²·(o + 2) - 2(X² - 1),
so the odd number X + 1 divides the prime 2^e·o + 1, which is larger than X + 1. Contradiction:
the set is empty, so the bound holds with M = K = 0.
-/

theorem OMA.mersenne_run_absurd (o j s : ℕ) (ho : o + 1 = 2^j) (dj : 1260 ∣ j) (hjs : j < s)
    (run : ∀ e : ℕ, 1 ≤ e → e ≤ s + 28 → (2^e*o+1).Prime) : False := by
  have j0 : j ≠ 0 := by
    rintro rfl
    have h := run 1 le_rfl (by omega)
    have : o = 0 := by simpa using ho
    subst this
    norm_num at h
  obtain ⟨k, m, hm, hjk⟩ := Nat.exists_eq_two_pow_mul_odd j0
  have h3 : 3 ∣ m := by
    have : 3 ∣ 2^k * m := hjk ▸ dvd_trans (by norm_num : 3 ∣ 1260) dj
    exact (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.Coprime.pow_right k (by norm_num : Nat.Coprime 3 2)) this)
  have m3 : 3 ≤ m := Nat.le_of_dvd hm.pos h3
  have g1 : 1 ≤ 2^k := Nat.one_le_two_pow
  have hg : 2^k * 3 ≤ j := hjk ▸ Nat.mul_le_mul_left _ m3
  set g := 2^k with hgdef
  set e := 2*g - 1 with hedef
  have he1 : 1 ≤ e := by omega
  have hes : e ≤ s + 28 := by omega
  have hq := run e he1 hes
  set X := 2^g with hX
  have X2 : 2 ≤ X := by
    rw [hX]; calc 2 = 2^1 := by norm_num
      _ ≤ 2^g := Nat.pow_le_pow_right (by norm_num) g1
  have hXm : 2^j = X^m := by rw [hjk, hX, pow_mul]
  obtain ⟨A, hA⟩ : X + 1 ∣ X^m + 1 := by
    simpa using hm.nat_add_dvd_pow_add_pow X 1
  have hXe : 2^e * 2 = X^2 := by
    rw [hX, ← pow_mul, ← pow_succ]; congr 1; omega
  -- X + 1 divides 2·q
  have key : 2 * (2^e*o+1) + 2 * ((X - 1) * (X + 1)) = (X + 1) * (X^2 * A) := by
    have h1 : o + 2 = (X + 1) * A := by rw [← hA, ← hXm]; omega
    have h2 : 2 * (2^e*o+1) = X^2 * o + 2 := by rw [← hXe]; ring
    have h3 : (X - 1) * (X + 1) + 1 = X^2 := by
      have hx1 : 1 ≤ X := by omega
      zify [hx1]; ring
    have h4 : X^2 * (o + 2) = (X + 1) * (X^2 * A) := by rw [h1]; ring
    nlinarith [h1, h2, h3, h4]
  have d2 : X + 1 ∣ 2 * (2^e*o+1) := by
    have : X + 1 ∣ 2 * (2^e*o+1) + 2 * ((X - 1) * (X + 1)) := key ▸ dvd_mul_right _ _
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) 2)).mp this
  have Xeven : 2 ∣ X := by rw [hX]; exact dvd_pow_self 2 (by omega)
  have cop : Nat.Coprime (X + 1) 2 := by
    have : ¬ 2 ∣ X + 1 := by omega
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr this).symm
  have d1 : X + 1 ∣ 2^e*o+1 := cop.dvd_of_dvd_mul_left d2
  rcases (Nat.dvd_prime hq).mp d1 with h | h
  · omega
  · have o2 : 2 ≤ o := by
      have : 4 ≤ 2^j := by
        calc 4 = 2^2 := by norm_num
          _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have : X ≤ 2^e := by
      rw [hX]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2^e * 2 ≤ 2^e * o := Nat.mul_le_mul_left _ o2
    omega

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro c hc hpow
  refine ⟨0, 0, ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  apply Nat.le_zero.mpr
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q hq ⟨qf, s, o, oodd, qo, hs, mlt, six, run, w1, j, hj, jp, dj, hjs⟩
  exact OMA.mersenne_run_absurd o j s hj dj hjs (fun e h1 h2 => (hp _ (run e h1 h2)).1)
