import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R1

-- Step Erdos950.erdos_950.variants.sum_primes.R1.H3: sum f(p)^2 = sum (f(p)-1)^2 + 2 sum (f(p)-1) + pi(x-1), and pi(x-1) differs from pi(x) by at most 1 while pi(x) tends to infinity, so the difference is little-o of pi(x).

open Filter Asymptotics Topology in
open scoped Nat.Prime in
theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R1.H3 := by
  intro h1 h2
  have hcard : ∀ x : ℕ, ((Finset.range x).filter Prime).card = Nat.primeCounting' x := by
    intro x
    rw [← Nat.primesBelow_card_eq_primeCounting']
    congr 1
    ext p
    simp [Nat.mem_primesBelow, Nat.prime_iff]
  have hid : ∀ x : ℕ, ∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p) ^ 2 =
      (∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p - 1) ^ 2) +
      2 * (∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p - 1)) + (Nat.primeCounting' x : ℝ) := by
    intro x
    rw [← hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    push_cast
    ring
  have hstep : ∀ x : ℕ, π x = Nat.primeCounting' x + (if x.Prime then 1 else 0) := by
    intro x
    exact Nat.count_succ _ _
  have hpos : ∀ x : ℕ, 2 ≤ x → (0 : ℝ) < π x := by
    intro x hx
    have h2 : π 2 = 1 := by decide
    have := Nat.monotone_primeCounting hx
    exact_mod_cast (show 0 < π x by omega)
  have hpi : Tendsto (fun x : ℕ => (π x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have h3 : Tendsto (fun x : ℕ => ((Nat.primeCounting' x : ℝ) - π x) / π x) atTop (𝓝 0) := by
    have hb : Tendsto (fun x : ℕ => (1 : ℝ) / π x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpi
    apply squeeze_zero_norm' _ hb
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hp0 := hpos x hx
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp0]
    apply div_le_div_of_nonneg_right _ hp0.le
    rw [hstep x]
    split_ifs <;> push_cast <;> simp
  rw [IsEquivalent, isLittleO_iff_tendsto']
  · have := (h2.add (h1.const_mul 2)).add h3
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    simp only [Pi.sub_apply]
    rw [hid x]
    ring
  · filter_upwards [eventually_ge_atTop 2] with x hx h0
    exact absurd h0 (hpos x hx).ne'
