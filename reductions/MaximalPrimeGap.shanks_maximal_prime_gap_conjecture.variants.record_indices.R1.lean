import FormalConjectures.Wikipedia.MaximalPrimeGap

-- Reduction MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices.R1 of Shanks's asymptotic conjecture for maximal prime gaps — record indices
-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
An eventual upper bound and a lower bound in power windows imply convergence
of the normalized gaps along the strict record indices.
-/

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1

open Filter MaximalPrimeGap
open scoped Topology

/-- An eventual upper bound on all prime gaps in the conjectured scale. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (primeGap n : ℝ) ≤ (1 + ε) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2

/-- Every sufficiently large power window contains a gap near the conjectured scale. -/
def H2 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ,
      x ^ θ ≤ (Nat.nth Nat.Prime n : ℝ) ∧
      (Nat.nth Nat.Prime n : ℝ) ≤ x ∧
      (1 - δ) * (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 ≤ (primeGap n : ℝ)

section

private lemma log_prime_pos (n : ℕ) :
    0 < Real.log (Nat.nth Nat.Prime n : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (Nat.prime_nth_prime n).one_lt

private lemma window_log_lower {x θ : ℝ} (hx : 0 < x) {n : ℕ}
    (hn : x ^ θ ≤ (Nat.nth Nat.Prime n : ℝ)) :
    θ * Real.log x ≤ Real.log (Nat.nth Nat.Prime n : ℝ) := by
  have h := Real.log_le_log (Real.rpow_pos_of_pos hx _) hn
  simpa only [Real.log_rpow hx] using h

private lemma gaps_unbounded (hwindow : H2) (B : ℕ) : ∃ n, B < primeGap n := by
  obtain ⟨X, hX⟩ :=
    eventually_atTop.mp (hwindow (1 / 2) (by norm_num) (by norm_num)
      (1 / 2) (by norm_num) (by norm_num))
  let y : ℝ := Real.exp (2 * ((B : ℝ) + 2))
  let x := max X y
  obtain ⟨n, hlow, _, hgap⟩ := hX x (le_max_left _ _)
  have hy : 0 < y := Real.exp_pos _
  have hyx : y ≤ x := le_max_right _ _
  have hlog : 2 * ((B : ℝ) + 2) ≤ Real.log x := by
    simpa [y] using Real.log_le_log hy hyx
  have hlogn := window_log_lower (hy.trans_le hyx) hlow
  have hB : 0 ≤ (B : ℝ) := Nat.cast_nonneg _
  have hlarge : (B : ℝ) + 2 ≤ Real.log (Nat.nth Nat.Prime n : ℝ) := by
    linarith
  have hsquare : ((B : ℝ) + 2) ^ 2 ≤ (Real.log (Nat.nth Nat.Prime n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlarge 2
  refine ⟨n, ?_⟩
  exact_mod_cast (show (B : ℝ) < (primeGap n : ℝ) by
    nlinarith [sq_nonneg (B : ℝ)])

private lemma records_cofinal (hwindow : H2) (N : ℕ) :
    ∃ k : {n : ℕ // IsMaximalPrimeGapIndex n}, N ≤ k.1 := by
  let B := (Finset.range N).sup primeGap
  let hex := gaps_unbounded hwindow B
  let n := Nat.find hex
  have hn : B < primeGap n := Nat.find_spec hex
  have hn_record : IsMaximalPrimeGapIndex n := by
    intro m hm
    exact (le_of_not_gt (Nat.find_min hex hm)).trans_lt hn
  refine ⟨⟨n, hn_record⟩, le_of_not_gt ?_⟩
  intro h
  exact (not_lt_of_ge (Finset.le_sup (f := primeGap) (Finset.mem_range.mpr h))) hn

theorem main : H1 → H2 → type_of% @MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices := by
  intro hupper hwindow
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d : ℝ := min (ε / 4) (1 / 2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hdhalf : d ≤ 1 / 2 := min_le_right _ _
  have hdeps : d ≤ ε / 4 := min_le_left _ _
  have hdlt : d < 1 := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hupper d hd)
  obtain ⟨X, hX⟩ :=
    eventually_atTop.mp (hwindow (1 - d) (by linarith) (by linarith) d hd hdlt)
  obtain ⟨M, hM⟩ := exists_nat_ge X
  obtain ⟨k₀, hk₀⟩ := records_cofinal hwindow (max N M)
  let _ : Nonempty {n : ℕ // IsMaximalPrimeGapIndex n} := ⟨k₀⟩
  apply eventually_atTop.mpr
  refine ⟨k₀, ?_⟩
  intro k hk
  have hkn : N ≤ k.1 := (le_max_left _ _).trans (hk₀.trans hk)
  have hkm : M ≤ k.1 := (le_max_right _ _).trans (hk₀.trans hk)
  let p : ℝ := Nat.nth Nat.Prime k.1
  have hpX : X ≤ p := hM.trans (by
    change (M : ℝ) ≤ (Nat.nth Nat.Prime k.1 : ℝ)
    have hindex : k.1 ≤ Nat.nth Nat.Prime k.1 := by
      have := Nat.add_two_le_nth_prime k.1
      omega
    exact_mod_cast hkm.trans hindex)
  obtain ⟨j, hjlow, hjhigh, hjgap⟩ := hX p hpX
  have hjk : j ≤ k.1 := by
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_iff_le.mp
    change (Nat.nth Nat.Prime j : ℝ) ≤ (Nat.nth Nat.Prime k.1 : ℝ) at hjhigh
    exact_mod_cast hjhigh
  have hgap : (primeGap j : ℝ) ≤ (primeGap k.1 : ℝ) := by
    exact_mod_cast (show primeGap j ≤ primeGap k.1 from
      (lt_or_eq_of_le hjk).elim (fun h => (k.2 j h).le) (fun h => h ▸ le_rfl))
  have hp : 0 < p := by
    change 0 < (Nat.nth Nat.Prime k.1 : ℝ)
    exact_mod_cast (Nat.prime_nth_prime k.1).pos
  have hlogp : 0 < Real.log p := log_prime_pos k.1
  have hlogs := window_log_lower hp hjlow
  have hsq :
      ((1 - d) * Real.log p) ^ 2 ≤ (Real.log (Nat.nth Nat.Prime j : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hlogp.le) hlogs 2
  have hlower : (1 - d) ^ 3 * (Real.log p) ^ 2 ≤ (primeGap k.1 : ℝ) := by
    calc
      _ = (1 - d) * ((1 - d) * Real.log p) ^ 2 := by ring
      _ ≤ (1 - d) * (Real.log (Nat.nth Nat.Prime j : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by linarith)
      _ ≤ (primeGap j : ℝ) := hjgap
      _ ≤ (primeGap k.1 : ℝ) := hgap
  have hden : 0 < (Real.log p) ^ 2 := sq_pos_of_pos hlogp
  have hlo := (le_div_iff₀ hden).mpr hlower
  have hhi := (div_le_iff₀ hden).mpr (hN k.1 hkn)
  have hcube : 1 - 3 * d ≤ (1 - d) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ 3 - d by linarith)]
  change dist ((primeGap k.1 : ℝ) / (Real.log p) ^ 2) 1 < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R1
