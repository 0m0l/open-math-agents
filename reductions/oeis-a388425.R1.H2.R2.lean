import OMAReductions.R_oeis_a388425_R1

-- Reduction oeis-a388425.R1.H2.R2 of step oeis-a388425.R1.H2
-- Credit: @MBimrose
-- Uses reductions/oeis-a388425.R1.lean (lefttosolve main), specifically periodic_digit_count.

/-!
Step H2 asks for `(k,q,s)` with `q*s+1 = 3^k`, `3 ∤ q` and `#{w ∈ words_k : s ∣ w} = 2*(4t+3)` for every `t`.

This reduction isolates ONE explicit infinite sub-family and proves the whole certificate assembly:

* `H1` is the closed form `A368558 ((3^(10j) − 1)/11) = (32^(2j) − 1)/11 + 1` for `j ≥ 1` — the family
  `s = 11`, `k = 10j`.  It is an exact combinatorial identity: one 5-digit block has subset-sum
  distribution `d(0) = 2`, `d(r) = 3` (r = 1..10) modulo 11 (32 subsets), and `3^5 ≡ 1 (mod 11)` makes
  consecutive blocks independent, giving `c_{m+1} = 3·32^m − c_m` and hence
  `c_m = (32^m − (−1)^m)/11 + (−1)^m`; for even `m = 2j` this is the displayed form (verified to m = 10,
  artifacts/sw-ehj.14.3/s11check.py).
* `H2` is H2 with the indices of that infinite family removed.

`main` derives the full step from the two and PROVES OUTRIGHT that every family index is a certificate:
`(k,q,s) = (10j, (3^(10j)−1)/11, 11)` satisfies the side conditions and has count
`c_{2j} = 8t+6` with `t = (c_{2j} − 6)/8`, so the family supplies infinitely many `t`
(`t = 11, 11915, 12201611, …` for j = 1, 2, 3).
-/

namespace OMA.R_oeis_a388425_R1_H2_R2

open OMA.S_oeis_a388425

/-- The `s = 11`, `k = 10j` closed form (the isolated combinatorial identity). -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → A368558 (((3:ℕ)^(10*j) - 1)/11) = (32^(2*j) - 1)/11 + 1

/-- H2 with the indices of the infinite family of `H1` removed. -/
def H2 : Prop :=
  ∀ t : ℕ, (∀ j : ℕ, 1 ≤ j → 2*(4*t+3) ≠ (32^(2*j) - 1)/11 + 1) →
    ∃ k q s : ℕ, 0 < k ∧ 0 < q ∧ ¬ 3 ∣ q ∧ q*s+1=3^k ∧ A368558 q = 2*(4*t+3)

/-- The reduction: the closed form for the `s = 11` family plus the residual gives step H2. -/
theorem main : H1 → H2 → OMA.R_oeis_a388425_R1.H2 := by
  intro h1 h2
  intro t
  by_cases hfam : ∃ j : ℕ, 1 ≤ j ∧ 2*(4*t+3) = (32^(2*j) - 1)/11 + 1
  · -- a family index: build the certificate explicitly
    obtain ⟨j, hj, hval⟩ := hfam
    have hk : 0 < 10*j := by omega
    have hmod : (3:ℕ)^5 ≡ 1 [MOD 11] := by decide
    have hpow : (3:ℕ)^(10*j) ≡ 1 [MOD 11] := by
      have h1' : 10*j = 5*(2*j) := by ring
      rw [h1', pow_mul]
      exact (hmod.pow (2*j)).trans (by norm_num)
    have hle : 1 ≤ (3:ℕ)^(10*j) := Nat.one_le_pow _ _ (by decide)
    have hdvd : 11 ∣ (3:ℕ)^(10*j) - 1 := (Nat.modEq_iff_dvd' hle).mp hpow.symm
    have hq11 : ((3:ℕ)^(10*j) - 1)/11 * 11 = (3:ℕ)^(10*j) - 1 := Nat.div_mul_cancel hdvd
    have hbig : 11 ≤ (3:ℕ)^(10*j) - 1 := by
      have h10 : (3:ℕ)^10 ≤ 3^(10*j) := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h10 ⊢
      omega
    have hqpos : 0 < ((3:ℕ)^(10*j) - 1)/11 := Nat.div_pos (by omega) (by decide)
    have hndvd : ¬ 3 ∣ ((3:ℕ)^(10*j) - 1)/11 := by
      intro h3
      have h31 : (3:ℕ) ∣ (3:ℕ)^(10*j) - 1 := by
        rw [← hq11]; exact Dvd.dvd.mul_right h3 11
      have h3pow : (3:ℕ) ∣ 3^(10*j) := dvd_pow_self 3 (by omega)
      have h3one : (3:ℕ) ∣ 1 := by omega
      omega
    have hkey : ((3:ℕ)^(10*j) - 1)/11 * 11 + 1 = (3:ℕ)^(10*j) := by omega
    refine ⟨10*j, ((3:ℕ)^(10*j) - 1)/11, 11, hk, hqpos, hndvd, hkey, ?_⟩
    rw [← ParallelA388425.periodic_digit_count (10*j) (((3:ℕ)^(10*j) - 1)/11) 11 hk hqpos hkey]
    rw [h1 j hj]
    omega
  · -- residual indices: use H2
    obtain ⟨k, q, s, hk, hq, h3, he, hA⟩ := h2 t (fun j hj hv => hfam ⟨j, hj, hv⟩)
    exact ⟨k, q, s, hk, hq, h3, he, by
      rw [← ParallelA388425.periodic_digit_count k q s hk hq he]; exact hA⟩

end OMA.R_oeis_a388425_R1_H2_R2
