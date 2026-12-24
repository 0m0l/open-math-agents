import OMAReductions.R_oeis_a376084_R2

/-!
# A lower bound for primes in a decimal block

Credit: @Cameron-Lyons

At the right endpoint use the explicit lower Chebyshev bound. At the left
endpoint the asymptotic upper bound suffices, since the endpoints differ
by a factor of ten. This gives a positive constant on the 10^n / n scale.
-/

open Filter Finset Real OMA.S_oeis_a376084

namespace DecimalPrimeBlock

lemma cover (n : ℕ) (hn : 2 ≤ n) :
    Nat.primeCounting (10 ^ n) ≤ Nat.primeCounting (10 ^ (n-1)) + A006879 n := by
  have hend : ¬ (10 ^ n : ℕ).Prime :=
    Nat.not_prime_of_dvd_of_ne (dvd_pow_self 10 (by omega : n ≠ 0)) (by decide)
      (by simpa using (Nat.pow_lt_pow_right (by decide : 1 < 10) (show 1 < n by omega)).ne)
  let B := (Ico (10 ^ (n-1)) (10 ^ n)).filter Nat.Prime
  have hB : A006879 n = B.card := by
    rw [A006879, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [B, and_comm]
  have hs : Nat.primesLE (10 ^ n) ⊆ Nat.primesLE (10 ^ (n-1)) ∪ B := by
    intro p hp
    obtain ⟨h, hp⟩ := Nat.mem_primesLE.mp hp
    apply mem_union.mpr
    rcases le_or_gt p (10 ^ (n-1)) with h'|h'
    · exact .inl (Nat.mem_primesLE.mpr ⟨h', hp⟩)
    · exact .inr (mem_filter.mpr ⟨mem_Ico.mpr
        ⟨h'.le, h.lt_of_ne (fun he => hend (he ▸ hp))⟩, hp⟩)
  rw [hB, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  exact (card_le_card hs).trans (card_union_le _ _)

lemma log_error (n : ℕ) (hn : 2 ≤ n) :
    5 * log ((10 : ℝ) ^ n + 1) ≤ 10 ^ n * log 2 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hpow : 5 * (1 + 4 * (n : ℝ)) ≤ (10 : ℝ) ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog : log 10 ≤ 4 * log 2 := by
    simpa only [log_pow, Nat.cast_ofNat] using
      (log_le_log (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≤ 2 ^ 4))
  have hb : log ((10 : ℝ) ^ n + 1) ≤ log (2 * 10 ^ n) :=
    log_le_log (by positivity) (by linarith [one_le_pow₀ (show (1 : ℝ) ≤ 10 by norm_num) (n := n)])
  rw [log_mul (by norm_num) (by positivity), log_pow] at hb
  nlinarith [mul_le_mul_of_nonneg_right hpow h₂.le,
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

lemma upper :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting (10 ^ (n-1)) : ℝ) * ((n : ℝ) * log 10) ≤
        3 / 5 * 10 ^ n * log 2 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have grow : Tendsto (fun n : ℕ => (10 : ℝ) ^ (n-1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)).comp
      (tendsto_sub_atTop_nat 1)
  filter_upwards [grow.eventually (Chebyshev.eventually_primeCounting_le h₂),
    eventually_ge_atTop 2] with n h hn
  have hcast : ⌊(10 : ℝ) ^ (n-1)⌋₊ = (10 : ℕ) ^ (n-1) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 10), ← Nat.cast_pow, Nat.floor_natCast]
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have h10 : 0 < log 10 := log_pos (by norm_num)
  have hsub : 0 < (↑(n-1) : ℝ) := by exact_mod_cast (by omega : 0 < n-1)
  change (Nat.primeCounting ⌊(10 : ℝ) ^ (n-1)⌋₊ : ℝ) ≤ _ at h
  rw [hcast, h4, log_pow] at h
  have hu := (le_div_iff₀ (mul_pos hsub h10)).mp h
  have hb : (n : ℝ) ≤ 2 * (↑(n-1) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n-1))
  have hp : (10 : ℝ) ^ n = 10 ^ (n-1) * 10 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  calc
    _ ≤ (Nat.primeCounting (10 ^ (n-1)) : ℝ) * (2 * (↑(n-1) : ℝ) * log 10) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb h10.le) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [hp]; linarith

end DecimalPrimeBlock

theorem OMA.solution : OMA.R_oeis_a376084_R2.H1 := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h10 : 0 < log 10 := log_pos (by norm_num)
  refine ⟨log 2 / (5 * log 10), by positivity, ?_⟩
  filter_upwards [DecimalPrimeBlock.upper, eventually_ge_atTop 2] with n hu hn
  have h := Chebyshev.pi_ge (10 ^ n)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl := (div_le_iff₀ (mul_pos hn' h10)).mp h
  have hc : (Nat.primeCounting (10 ^ n) : ℝ) ≤
      (Nat.primeCounting (10 ^ (n - 1)) : ℝ) + A006879 n := by
    exact_mod_cast DecimalPrimeBlock.cover n hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 5 * log 10)]
  linarith [DecimalPrimeBlock.log_error n hn,
    mul_le_mul_of_nonneg_right hc (mul_pos hn' h10).le]
