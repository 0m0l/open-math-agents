import OMAStatements.S_mo_488750

open Finset

private lemma squarefreeCountBound {n : ℕ} (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have hpos : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  omega

/-- Count the pairs (k,d) with 1 ≤ k ≤ N and d dividing k by their second entry. -/
private lemma divisorTotal (N : ℕ) :
    ∑ k ∈ Icc 1 N, k.divisors.card = ∑ d ∈ Icc 1 N, N / d := by
  have rows (k : ℕ) (hk : k ∈ Icc 1 N) :
      k.divisors = (Icc 1 N).filter (· ∣ k) := by
    obtain ⟨hk₀, hkN⟩ := mem_Icc.mp hk
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hk₀, (Nat.le_of_dvd hk₀ hd).trans hkN⟩, hd⟩
    · exact fun h => ⟨h.2, by omega⟩
  have cols (d : ℕ) : (Icc 1 N).filter (d ∣ ·) =
      (range N.succ).filter (fun k => k ≠ 0 ∧ d ∣ k) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  calc
    _ = ∑ k ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ k then 1 else 0 :=
      sum_congr rfl fun k hk => by rw [rows k hk, Finset.card_filter]
    _ = ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 N, if d ∣ k then 1 else 0 := sum_comm
    _ = _ := sum_congr rfl fun d _ => by
      rw [← Finset.card_filter, cols, Nat.card_multiples']

private lemma divisorTotalReal (N : ℕ) :
    ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) ≤ N * (1 + Real.log N) := by
  calc
    _ = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) := by exact_mod_cast divisorTotal N
    _ ≤ ∑ d ∈ Icc 1 N, (N : ℝ) / d := sum_le_sum fun _ _ => Nat.cast_div_le
    _ = N * (harmonic N : ℝ) := by
      simp [harmonic_eq_sum_Icc, mul_sum, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_488750.main := by
  intro x hx
  let N := ⌊x⌋₊ + 2
  let primes := (range (⌊x⌋₊ + 1)).filter Nat.Prime
  let weight := Real.sqrt N * Real.log x
  have hw : 0 ≤ weight := mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))
  have terms (p : ℕ) (hp : p ∈ primes) :
      (2 : ℝ) ^ (p+2).primeFactors.card * Real.sqrt (p+2) * Real.log p ≤
        weight * ((p+2).divisors.card : ℝ) := by
    obtain ⟨hpr, hprime⟩ := mem_filter.mp hp
    have hfloor := mem_range.mp hpr
    have hpN : p + 2 ≤ N := by dsimp [N]; omega
    have hpX : (p : ℝ) ≤ x :=
      (Nat.cast_le.mpr (show p ≤ ⌊x⌋₊ by omega)).trans (Nat.floor_le (by linarith))
    have hcount : (2 : ℝ) ^ (p+2).primeFactors.card ≤ (p+2).divisors.card := by
      exact_mod_cast squarefreeCountBound (show p + 2 ≠ 0 by omega)
    have hs : Real.sqrt ((p:ℝ)+2) ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hpN)
    have hl : Real.log p ≤ Real.log x := Real.log_le_log (by exact_mod_cast hprime.pos) hpX
    calc
      _ ≤ ((p+2).divisors.card : ℝ) * Real.sqrt N * Real.log x :=
        mul_le_mul (mul_le_mul hcount hs (Real.sqrt_nonneg _) (by positivity)) hl
          (Real.log_nonneg (by exact_mod_cast hprime.one_le)) (by positivity)
      _ = _ := by dsimp [weight]; ring
  have subset : primes.image (fun p => p+2) ⊆ Icc 1 N := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
    have hr := mem_range.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨by omega, by dsimp [N]; omega⟩
  have onlyPrimes : ∑ p ∈ primes, ((p+2).divisors.card : ℝ) ≤
      ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) := by
    calc
      _ = ∑ k ∈ primes.image (fun p => p+2), (k.divisors.card : ℝ) := by
        rw [sum_image]
        exact fun _ _ _ _ h => Nat.add_right_cancel h
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (f := fun k : ℕ => (k.divisors.card : ℝ)) subset (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑ p ∈ primes, weight * ((p+2).divisors.card : ℝ) := sum_le_sum terms
    _ = weight * ∑ p ∈ primes, ((p+2).divisors.card : ℝ) := (mul_sum ..).symm
    _ ≤ weight * (N * (1 + Real.log N)) :=
      mul_le_mul_of_nonneg_left (onlyPrimes.trans (divisorTotalReal N)) hw
    _ = _ := by dsimp [weight, N]; ring
