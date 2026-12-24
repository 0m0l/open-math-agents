import OMAReductions.R_mse_1159159_R1

-- Credit: @bigdegenenergy.

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97]

set_option maxHeartbeats 2000000 in
private theorem smallPrimes_complete (p : ℕ) (hp : p.Prime) (hle : p ≤ 100) :
    p ∈ smallPrimes := by
  interval_cases p <;> first | decide | exact (absurd hp (by decide))

private def primeTest (n : ℕ) : Bool :=
  (n != 0) && ((n != 1) && smallPrimes.all (fun d => (n % d != 0) || (n == d)))

-- A composite in this range has a prime factor at most 100.
private theorem primeTest_sound {n : ℕ} (hn : n ≤ 10002) (ht : primeTest n = true) :
    n.Prime := by
  simp only [primeTest, Bool.and_eq_true, bne_iff_ne] at ht
  by_contra hp
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime ht.2.1
  have hsq : d ^ 2 ≤ n := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero ht.1) hp
  have hle : d ≤ 100 := by
    by_contra h
    have hbig := Nat.pow_le_pow_left (show 101 ≤ d by omega) 2
    norm_num at hbig
    omega
  have ht' := List.all_eq_true.mp ht.2.2 d (smallPrimes_complete d hd hle)
  have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  have hne : n ≠ d := fun h => hp (h ▸ hd)
  simp [hmod, hne] at ht'

private def candidates : List ℕ :=
  smallPrimes ++ [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

private theorem candidates_prime {p : ℕ} (hp : p ∈ candidates) : p.Prime := by
  have h : candidates.all (fun a => (a ≤ 10002 : Prop) |> decide) = true := by decide
  have h' : candidates.all primeTest = true := by decide
  exact primeTest_sound (of_decide_eq_true (List.all_eq_true.mp h p hp))
    (List.all_eq_true.mp h' p hp)

private def checkBlock (q : ℕ) : Bool :=
  (List.range 100).all fun r =>
    candidates.any fun a => primeTest (2 * (100 * q + r + 2) - a)

-- Each closed check is verified by kernel reduction.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem checkBlocks (q : ℕ) (hq : q < 50) : checkBlock q = true := by
  interval_cases q <;> decide

theorem OMA.solution : OMA.R_mse_1159159_R1.H1 := by
  intro n hlo hhi hev
  obtain ⟨k, hk⟩ := hev
  let j := k - 2
  have hq : j / 100 < 50 := by dsimp [j]; omega
  have hr : j % 100 ∈ List.range 100 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := List.all_eq_true.mp (checkBlocks (j / 100) hq) (j % 100) hr
  have he : 2 * (100 * (j / 100) + j % 100 + 2) = n := by dsimp [j]; omega
  simp only [he] at h
  obtain ⟨a, hamem, ha⟩ := List.any_eq_true.mp h
  have hb : (n - a).Prime := primeTest_sound (by omega) ha
  exact ⟨a, n - a, candidates_prime hamem, hb, by have := hb.two_le; omega⟩
