import OMAReductions.R_oeis_a301391_R1

open OMA.R_oeis_a301391_R1

private lemma four_pow_repunit (r : ℕ) : 4^r = 3 * ((4^r - 1) / 3) + 1 := by
  have h : (4 : ℕ)^r % 3 = 1 := by simp [Nat.pow_mod]
  generalize (4 : ℕ)^r = m at *
  have := Nat.zero_le (m / 3)
  omega

theorem OMA.solution : OMA.R_oeis_a301391_R1.H1 := by
  intro x y
  constructor
  · rintro ⟨hy, ⟨t, ht⟩, k, hk⟩
    have hlt : 6 * y < x := by
      by_contra! h
      have h' : (x : ℤ) ≤ 6 * (y : ℤ) := by exact_mod_cast h
      have hsq := pow_le_pow_left₀ (Int.natCast_nonneg x) h' 2
      have hpos : (0 : ℤ) < 4^k := by positivity
      omega
    have hprod : (x - 6*y) * (x + 6*y) = 2^(k+k) := by
      have hi : ((x : ℤ) - 6*(y : ℤ)) * (x + 6*(y : ℤ)) = (2 : ℤ)^(k+k) := by
        rw [show (2 : ℤ)^(k+k) = 4^k by rw [← two_mul, pow_mul]; norm_num]
        linear_combination hk
      exact_mod_cast (show (((x - 6*y : ℕ) : ℤ) * ((x + 6*y : ℕ) : ℤ)) = (2 : ℤ)^(k+k) by
        simpa [Nat.cast_sub hlt.le] using hi)
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show x - 6*y ∣ 2^(k+k) from ⟨_, hprod.symm⟩)
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (show x + 6*y ∣ 2^(k+k) from ⟨x - 6*y, by rw [← hprod, mul_comm]⟩)
    have hab : a + b = k + k := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (by change (2 : ℕ)^(a+b) = 2^(k+k); rw [pow_add, ← ha, ← hb, hprod])
    have hab_lt : a < b := by
      have hp : (2 : ℕ)^a < 2^b := by omega
      exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hp
    let r := k - a
    have hr : 0 < r := by dsimp [r]; omega
    have he : b = a + 2*r := by dsimp [r]; omega
    have hplus : x + 6*y = 2^a * 4^r := by
      rw [hb, he, pow_add, pow_mul]
      norm_num
    have hminus : x = 2^a + 6*y := by omega
    have heven : 4^r % 2 = 0 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      rw [hj, pow_succ]
      omega
    have ha3 : 3 ≤ a := by
      by_contra! h
      interval_cases a <;> norm_num at hplus hminus <;> omega
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ha3
    have ha' : 2^a = 8 * 2^s := by rw [hs, pow_add]; norm_num
    rw [ha'] at hplus hminus
    have hrep := congrArg (fun u : ℕ => 2^s * u) (four_pow_repunit r)
    refine ⟨s, r, hr, ?_, ?_⟩ <;> nlinarith only [hplus, hminus, hrep]
  · rintro ⟨s, r, hr, rfl, rfl⟩
    have hrep := four_pow_repunit r
    have hfour : 4 ≤ 4^r := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ r from hr)
    have hpos : 0 < (4^r - 1) / 3 := by omega
    refine ⟨by positivity, ⟨2^s * ((4^r - 1) / 3), by ring⟩, s+3+r, ?_⟩
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast (show (2^s * 4 * (4^r + 1))^2 =
        4^(s+3+r) + (6 * (2^s * 2 * ((4^r - 1) / 3)))^2 by
      have hs : (4 : ℕ)^s = (2^s)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      let u := (4^r - 1) / 3
      change (2^s * 4 * (4^r + 1))^2 = 4^(s+3+r) + (6 * (2^s * 2 * u))^2
      change 4^r = 3*u + 1 at hrep
      rw [pow_add, pow_add, hs, hrep]
      ring)
