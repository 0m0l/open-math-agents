import OMAReductions.R_oeis_a128280_R1_H1_R1
-- Step oeis-a128280.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a128280.R1.H1.R1
-- Credit: @lennyRug
-- For even m the numbers 2j+1+m (j < L) cover every odd prime in (m, 2L-1], so the count is at
-- least π(2L-1) - m - 2. Chebyshev's elementary bound 2^n ≤ (n+1) lcm(1..n) gives
-- (n-1) log 2 ≤ (π(n)+1) log n, and with n = s^4, log n ≤ 4s this yields π(n)+1 ≥ s^3/16,
-- which beats sqrt n + const once s ≥ 32 and s^2 ≥ 16 (T+m+3).

open Finset

namespace OMA.A128280Count

lemma pi_lower (n : ℕ) (hn : 2 ≤ n) :
    ((n : ℝ) - 1) * Real.log 2 ≤ ((Nat.primeCounting n : ℝ) + 1) * Real.log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Chebyshev.psi (n : ℝ) ≤ (Nat.primeCounting n : ℝ) * Real.log n :=
    Chebyshev.psi_le_primeCounting_mul_log n
  have h2 : Chebyshev.psi (n : ℝ) = Real.log (Nat.lcmUpto n) := Chebyshev.psi_eq_log_lcmUpto n
  have h3 : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (Nat.lcmUpto n : ℝ) := by
    exact_mod_cast Chebyshev.two_pow_le_mul_lcmUpto n
  have hl : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have h4 : (n : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1) + Real.log (Nat.lcmUpto n) := by
    have h := Real.log_le_log (by positivity) h3
    rw [Real.log_pow, Real.log_mul (by positivity) hl.ne'] at h
    exact h
  have h5 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hn0.ne']
    apply Real.log_le_log (by positivity)
    linarith
  linarith

lemma count_ge (m L : ℕ) (hm : Even m) (hL : 1 ≤ L) :
    Nat.primeCounting (2 * L - 1)
      ≤ ((Finset.range L).filter (fun j => (2 * j + 1 + m).Prime)).card + m + 2 := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  obtain ⟨r, hr⟩ := hm
  have h1 := Finset.le_card_sdiff (Finset.range (m + 1) ∪ {2}) (Nat.primesLE (2 * L - 1))
  have h2 : (Finset.range (m + 1) ∪ {2}).card ≤ m + 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range, Finset.card_singleton]
  have hfacts : ∀ p ∈ (Nat.primesLE (2 * L - 1)) \ (Finset.range (m + 1) ∪ {2}),
      p ≤ 2 * L - 1 ∧ p.Prime ∧ m + 1 ≤ p ∧ p % 2 = 1 := by
    intro p hp
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_union, Finset.mem_range,
      Finset.mem_singleton] at hp
    obtain ⟨⟨hple, hpp⟩, hnot⟩ := hp
    have hn1 : ¬ p < m + 1 := fun h => hnot (Or.inl h)
    have hn2 : p ≠ 2 := fun h => hnot (Or.inr h)
    refine ⟨hple, hpp, by omega, ?_⟩
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hn2
    · exact h
  have h3 : ((Nat.primesLE (2 * L - 1)) \ (Finset.range (m + 1) ∪ {2})).card
      ≤ ((Finset.range L).filter (fun j => (2 * j + 1 + m).Prime)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (p - 1 - m) / 2)
    · intro p hp
      obtain ⟨hple, hpp, hgt, hodd⟩ := hfacts p hp
      show (p - 1 - m) / 2 ∈ (Finset.range L).filter (fun j => (2 * j + 1 + m).Prime)
      rw [Finset.mem_filter, Finset.mem_range]
      have hval : 2 * ((p - 1 - m) / 2) + 1 + m = p := by omega
      refine ⟨by omega, ?_⟩
      rw [hval]
      exact hpp
    · intro p hp q hq hpq
      obtain ⟨_, _, hgt, hodd⟩ := hfacts p hp
      obtain ⟨_, _, hgt', hodd'⟩ := hfacts q hq
      have hpq' : (p - 1 - m) / 2 = (q - 1 - m) / 2 := hpq
      omega
  omega

end OMA.A128280Count

open OMA.A128280Count in
theorem OMA.solution : OMA.R_oeis_a128280_R1_H1_R1.H2 := by
  intro m hm T
  refine ⟨1048576 + 256 * (T + m + 3) ^ 2, ?_⟩
  intro L hL
  have hL' : 1048576 + 256 * (T + m + 3) ^ 2 ≤ L := hL
  have hsq : 0 ≤ 256 * (T + m + 3) ^ 2 := Nat.zero_le _
  have hL1 : 1 ≤ L := by omega
  have hcount := count_ge m L hm hL1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * L - 1 := ⟨_, rfl⟩
  rw [← hn] at hcount
  have hnL : L ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hA := pi_lower n hn2
  have hcountR : (Nat.primeCounting n : ℝ)
      ≤ (((Finset.range L).filter (fun j => (2 * j + 1 + m).Prime)).card : ℝ) + m + 2 := by
    exact_mod_cast hcount
  have hnbig : (1048576 : ℝ) ≤ n := by
    exact_mod_cast (by omega : 1048576 ≤ n)
  have hnK : (16 * ((T : ℝ) + m + 3)) ^ 2 ≤ n := by
    have h : (16 * (T + m + 3)) ^ 2 ≤ n := by
      have h256 : (16 * (T + m + 3)) ^ 2 = 256 * (T + m + 3) ^ 2 := by ring
      omega
    exact_mod_cast h
  have hLn : ((Nat.sqrt L : ℕ) : ℝ) ^ 2 ≤ n := by
    have h : Nat.sqrt L ^ 2 ≤ n := le_trans (Nat.sqrt_le' L) hnL
    exact_mod_cast h
  obtain ⟨t, ht0, ht2⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 2 = n :=
    ⟨Real.sqrt n, Real.sqrt_nonneg _, Real.sq_sqrt (Nat.cast_nonneg _)⟩
  obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = t :=
    ⟨Real.sqrt t, Real.sqrt_nonneg _, Real.sq_sqrt ht0⟩
  have hn4 : (n : ℝ) = s ^ 4 := by
    rw [← ht2, ← hs2]
    ring
  have hs32 : 32 ≤ s := by
    by_contra h
    push_neg at h
    have h4 : s ^ 4 < 32 ^ 4 := pow_lt_pow_left₀ h hs0 (by norm_num)
    rw [← hn4] at h4
    norm_num at h4
    linarith
  have hspos : 0 < s := by linarith
  have htK : 16 * ((T : ℝ) + m + 3) ≤ t := by
    by_contra h
    push_neg at h
    have h2 : t ^ 2 < (16 * ((T : ℝ) + m + 3)) ^ 2 := pow_lt_pow_left₀ h ht0 (by norm_num)
    rw [ht2] at h2
    linarith
  have htL : ((Nat.sqrt L : ℕ) : ℝ) ≤ t := by
    by_contra h
    push_neg at h
    have h2 : t ^ 2 < ((Nat.sqrt L : ℕ) : ℝ) ^ 2 := pow_lt_pow_left₀ h ht0 (by norm_num)
    rw [ht2] at h2
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlogn : Real.log n ≤ 4 * s := by
    rw [hn4, Real.log_pow]
    have h := Real.log_le_sub_one_of_pos hspos
    push_cast
    linarith
  have hpi0 : (0 : ℝ) ≤ (Nat.primeCounting n : ℝ) + 1 := by positivity
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hB : ((n : ℝ) - 1) * (1 / 2) ≤ ((Nat.primeCounting n : ℝ) + 1) * (4 * s) := by
    calc ((n : ℝ) - 1) * (1 / 2) ≤ ((n : ℝ) - 1) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2 (by linarith)
      _ ≤ ((Nat.primeCounting n : ℝ) + 1) * Real.log n := hA
      _ ≤ ((Nat.primeCounting n : ℝ) + 1) * (4 * s) := mul_le_mul_of_nonneg_left hlogn hpi0
  have hC : s ^ 3 * s ≤ (16 * ((Nat.primeCounting n : ℝ) + 1)) * s := by
    have h : s ^ 3 * s = n := by
      rw [hn4]
      ring
    rw [h]
    linarith
  have hD : s ^ 3 ≤ 16 * ((Nat.primeCounting n : ℝ) + 1) := le_of_mul_le_mul_right hC hspos
  have hE : 32 * t ≤ s ^ 3 := by
    rw [← hs2]
    calc 32 * s ^ 2 ≤ s * s ^ 2 := mul_le_mul_of_nonneg_right hs32 (sq_nonneg s)
      _ = s ^ 3 := by ring
  have hfinal : ((Nat.sqrt L : ℕ) : ℝ) + (T : ℝ)
      < (((Finset.range L).filter (fun j => (2 * j + 1 + m).Prime)).card : ℝ) := by
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  exact_mod_cast hfinal
