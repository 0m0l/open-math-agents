import OMAReductions.R_mo_338377_R1_H2_R1

-- Step mo-338377.R1.H2.R1.H1: (i+1)/p_i → 0, p_i the i-th prime (0-indexed).
-- π(p_i) = i + 1, and Chebyshev's bound gives eventually π(x) ≤ (log 4 + 1) x / log x, so
-- 0 ≤ (i+1)/p_i ≤ (log 4 + 1)/log p_i → 0.

open Filter Topology

theorem OMA.solution : OMA.R_mo_338377_R1_H2_R1.H1 := by
  unfold OMA.R_mo_338377_R1_H2_R1.H1
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  have hp : Tendsto (fun i : ℕ => ((Nat.nth Nat.Prime i : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmono.tendsto_atTop
  have hlog : Tendsto (fun i : ℕ => Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hp
  have hg : Tendsto (fun i : ℕ => (Real.log 4 + 1) / Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hev := hp.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hgt := hp.eventually (eventually_gt_atTop (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [hev, hgt] with i h1 h2
    have hpi : Nat.primeCounting (Nat.nth Nat.Prime i) = i + 1 := by
      simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
      rw [show Nat.count Nat.Prime (Nat.nth Nat.Prime i) = i from Nat.primeCounting'_nth_eq i]
      simp [Nat.prime_nth_prime i]
    simp only [Nat.floor_natCast, hpi] at h1
    have hlogpos : 0 < Real.log ((Nat.nth Nat.Prime i : ℕ) : ℝ) := Real.log_pos h2
    rw [le_div_iff₀ hlogpos] at h1
    rw [div_le_div_iff₀ (by linarith) hlogpos]
    push_cast at h1 ⊢
    nlinarith
