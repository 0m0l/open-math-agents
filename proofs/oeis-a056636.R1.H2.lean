import OMAReductions.R_oeis_a056636_R1

open OMA.S_oeis_a056636

-- Check the prime mask independently by trial division through 66, which
-- suffices because every composite in the table has a factor below 67.
private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

set_option maxRecDepth 10000 in
private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp (show smallPrimes.all
    (fun p => decide p.Prime) = true by decide) p hp)

set_option maxRecDepth 10000 in
private theorem smallPrimes_complete {p : ℕ} (h : p ≤ 66) (hp : p.Prime) : p ∈ smallPrimes := by
  have t : (List.range 67).all (fun n => !decide n.Prime || smallPrimes.contains n) = true := by decide
  have hw := List.all_eq_true.mp t p (List.mem_range.mpr (by omega))
  simpa [hp] using hw

private def fdiv (n : ℕ) : Option ℕ := smallPrimes.find? (fun p => n % p == 0)

private theorem found {n p : ℕ} (h : fdiv n = some p) : p.Prime ∧ p ∣ n :=
  ⟨smallPrimes_prime p (List.mem_of_find?_eq_some h),
    Nat.dvd_of_mod_eq_zero (by simpa using List.find?_some h)⟩

private theorem absent {n : ℕ} (h : fdiv n = none) (hn : 2 ≤ n) (hu : n ≤ 4412) : n.Prime := by
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hml : n.minFac ≤ 66 := by
    by_contra! hbig
    have hl := Nat.pow_le_pow_left (show 67 ≤ n.minFac by omega) 2
    norm_num at hl
    omega
  have hmem := smallPrimes_complete hml (Nat.minFac_prime (by omega : n ≠ 1))
  have he := List.find?_eq_none.mp h n.minFac hmem
  exact he (by simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)])

private def fprime (n : ℕ) : Bool :=
  if 4412 < n then decide n.Prime else
  if n < 2 then false else
  match fdiv n with
  | none => true
  | some p => n == p

private theorem fprime_eq (n : ℕ) : fprime n = decide n.Prime := by
  unfold fprime
  split
  · rfl
  rename_i hhi
  split
  · rename_i hlo
    exact (decide_eq_false (fun h : n.Prime => (Nat.not_lt_of_ge h.two_le hlo))).symm
  rename_i hlo
  cases h : fdiv n with
  | none => simp [absent h (by omega) (by omega)]
  | some p =>
    obtain ⟨hp, hd⟩ := found h
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro rfl; exact hp
    · intro hn
      exact ((Nat.dvd_prime hn).mp hd).resolve_left hp.ne_one |>.symm

private def primeMask : ℕ :=
  0x200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem mask_matches :
    ∀ n : Fin 4413, primeMask.testBit n.val = fprime n.val := by
  decide +kernel

private theorem mask_prime {n : ℕ} (hn : n ≤ 4412) :
    primeMask.testBit n = true ↔ n.Prime := by
  have h := mask_matches ⟨n, by omega⟩
  rw [h, fprime_eq, decide_eq_true_eq]

private def count (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (n / 2)).filter fun p =>
    primeMask.testBit p && primeMask.testBit (n - p)).card

private theorem count_eq {n : ℕ} (hn : n ≤ 4412) : count n = r n := by
  unfold count r
  congr 1
  apply Finset.filter_congr
  intro p hp
  have hpn := (Finset.mem_Icc.mp hp).2
  rw [Bool.and_eq_true, mask_prime (by omega), mask_prime (by omega)]

-- Only the summand at most half the total is tested, so a Goldbach
-- partition contributes one count even if the two summands coincide.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem table_bound :
    ∀ i : Fin terms.length, terms.getD i.val 0 ≤ 4412 ∧ count (terms.getD i.val 0) ≤ i.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a056636_R1.H2 := by
  intro i hi
  obtain ⟨hl, hc⟩ := table_bound ⟨i, hi⟩
  rwa [count_eq hl] at hc
