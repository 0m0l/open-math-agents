import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2
/- References:
Left to Solve, Erdos1052.erdos_1052.R1.H1 (2026), two-factor product divisibility: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H1.lean
Left to Solve, ResidualLedger.balance (2026), prime-product valuations: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.lean
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2.H1 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2.H1
  intro a c S hc hprime hbalance
  let f : ℕ → ℕ := fun p => (ordCompl[2] (1 + p)).minFac
  change Set.InjOn f (↑(S.filter (fun p => max 2 c < f p)) : Set ℕ)
  intro x hx y hy hxy
  have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
  have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
  by_contra hne
  let r := f x
  have hr2 : 2 < r := lt_of_le_of_lt (le_max_left 2 c) hx'.2
  have hcr : c < r := lt_of_le_of_lt (le_max_right 2 c) hx'.2
  have hr : r.Prime := by
    apply Nat.minFac_prime
    intro h
    have : r = 1 := by simp [r, f, h]
    omega
  have shift_dvd (p : ℕ) : f p ∣ 1 + p := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2]
    exact (Nat.minFac_dvd (ordCompl[2] (1 + p))).mul_left _
  have hpair : ({x, y} : Finset ℕ) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hx'.1
    · rw [Finset.mem_singleton.mp hz]
      exact hy'.1
  have hpairs : (1 + x) * (1 + y) ∣ ∏ p ∈ S, (1 + p) := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p) hpair
    rwa [Finset.prod_pair hne] at h
  have hsquare : r ^ 2 ∣ 2 ^ (a + 1) * c * (∏ p ∈ S, p) := by
    rw [pow_two]
    have hydiv : r ∣ 1 + y := by
      change f x ∣ 1 + y
      rw [hxy]
      exact shift_dvd y
    exact (mul_dvd_mul (shift_dvd x) hydiv).trans (hpairs.trans hbalance)
  have hprod : (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (hprime p hp).ne_zero),
      Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun p hp => by rw [(hprime p hp).factorization,
      Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S r _
  have hc0 : c.factorization r = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (not_le_of_gt hcr) (Nat.le_of_dvd hc h))
  have hprod0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime p hp).ne_zero)
  have hva := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hr.ne_zero)
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) hc.ne') hprod0)).mpr hsquare r
  have hvalSquare : (r ^ 2).factorization r = 2 := by
    simp [hr.factorization_pow]
  have hvalTwo : (2 ^ (a + 1)).factorization r = 0 := by
    simp [Nat.prime_two.factorization_pow, ne_of_lt hr2, ne_of_gt hr2]
  rw [hvalSquare, Nat.factorization_mul (Nat.mul_ne_zero (by positivity) hc.ne') hprod0,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply, Finsupp.add_apply,
    hvalTwo, hc0, hprod] at hva
  by_cases hmem : r ∈ S <;> simp [hmem] at hva
