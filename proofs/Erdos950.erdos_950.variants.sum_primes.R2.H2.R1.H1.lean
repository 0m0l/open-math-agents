import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1
import Mathlib

/-!
# Erdos950.erdos_950.variants.sum_primes.R2.H2.R1.H1: from prime ranks back to `x`

By `sum_primes_by_rank` (parent reduction) the sum over `x.primesBelow` is the sum over the first
`π' x` primes. Given `ε > 0` take `k + 1 > 1 / ε`; since `π' x → ∞`, eventually `π' x ≥ M₀` and
`(k+1) S ≤ (k+2) M` gives `S ≤ (1 + ε) M`.
-/

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1.H1 := by
  intro hA ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨M₀, hM⟩ := hA (k + 1) (by omega)
  filter_upwards [Nat.tendsto_primeCounting'.eventually_ge_atTop M₀] with x hx
  rw [OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.sum_primes_by_rank]
  have h := hM (Nat.primeCounting' x) hx
  generalize ∑ i ∈ Finset.range (Nat.primeCounting' x), Erdos950.f (Nat.nth Nat.Prime i) = S at h ⊢
  generalize Nat.primeCounting' x = M at h ⊢
  push_cast at h
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1 : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1.le) hM0]
