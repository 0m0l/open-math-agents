import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4

-- Reduction CollatzConjecture.collatz_conjecture.R4.H2.R1 of step CollatzConjecture.collatz_conjecture.R4.H2
-- Credit: @gmarisi

/-!
Dyadic Threshold and 2-Adic Ray Reduction of the Logarithmic Almost-Universal Collatz Target

This reduction decomposes `OMA.R_CollatzConjecture_collatz_conjecture_R4.H2` along dyadic
harmonic-weight thresholds and relaxes single-target hitting to hitting an infinite 2-adic
geometric ray:

1. **Unconditional `d = 1` proof and power-of-two target hitting**:
   via `collatzStep_pow2_mul`, every power of two `2 ^ k` reaches `1` in `k` steps and is
   therefore excluded from the `a = 1` missed filter. At scale `X = max N 2` with target `a = 1`,
   `1 = 2 ^ 0` is excluded from the missed filter while contributing harmonic weight `1` to
   `Finset.Ico 1 X`, proving `d = 1` unconditionally in Lean.
2. **Relaxation from a single target `a` to its infinite 2-adic ray `{2 ^ k * a | k : ℕ}`**:
   hitting any `2 ^ k * a` at step `t` implies hitting `a` at step `k + t`, so the single-target
   missed harmonic sum is bounded above by the 2-adic-ray missed harmonic sum.
3. **Dyadic weight split (`d = 2` vs `2 ^ m` for `m ≥ 2`) on scales `N ≥ 2`**:
   `H1` isolates the half-weight threshold `d = 2` (missed harmonic fraction `< 1 / 2`), while
   `H2` isolates dyadic arbitrarily small missed fractions `< 1 / 2 ^ m` (`m ≥ 2`), which imply
   all `d ≥ 3` via `d ≤ 2 ^ d` and harmonic sum monotonicity.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1

open CollatzConjecture
open scoped Classical

private lemma pow_two_reaches_one (k : ℕ) : collatzStep^[k] (2 ^ k) = 1 := by
  have h := OMA.R_CollatzConjecture_collatz_conjecture_R4.collatzStep_pow2_mul k 1
  simpa only [mul_one] using h

private lemma pow_two_not_mem_missed_one (X k : ℕ)
    {inst : DecidablePred (fun n : ℕ =>
      (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)} :
    2 ^ k ∉ @Finset.filter ℕ
      (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
      inst (Finset.Ico 1 X) := by
  intro hmem
  rw [Finset.mem_filter] at hmem
  exact hmem.2.2 ⟨k, pow_two_reaches_one k⟩

private lemma collatz_r4_h2_one_bound (N : ℕ)
    {inst : DecidablePred (fun n : ℕ =>
      (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)} :
    ((1 : ℕ) : ℚ) * ∑ n ∈ @Finset.filter ℕ
        (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
        inst (Finset.Ico 1 (max N 2)), (1 : ℚ) / n <
      ∑ n ∈ Finset.Ico 1 (max N 2), (1 : ℚ) / n := by
  have hsub : @Finset.filter ℕ
      (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
      inst (Finset.Ico 1 (max N 2)) ⊆ Finset.Ico 2 (max N 2) := by
    intro n hn
    have hnot1 : n ≠ 1 := by
      intro h1
      have hmem1 : 2 ^ 0 ∈ @Finset.filter ℕ
          (fun m => (∃ i : ℕ, (collatzStep^[i] m) ^ 2 < m) ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
          inst (Finset.Ico 1 (max N 2)) := by
        simpa only [pow_zero, ← h1] using hn
      exact pow_two_not_mem_missed_one (max N 2) 0 hmem1
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    rw [Finset.mem_Ico]
    exact ⟨by omega, hn.1.2⟩
  have hle : ∑ n ∈ @Finset.filter ℕ
      (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
      inst (Finset.Ico 1 (max N 2)), (1 : ℚ) / n ≤
      ∑ n ∈ Finset.Ico 2 (max N 2), (1 : ℚ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
  have hsplit : (∑ n ∈ Finset.Ico (1 : ℕ) 2, (1 : ℚ) / n) +
      ∑ n ∈ Finset.Ico 2 (max N 2), (1 : ℚ) / n =
      ∑ n ∈ Finset.Ico 1 (max N 2), (1 : ℚ) / n :=
    Finset.sum_Ico_consecutive (fun n : ℕ => (1 : ℚ) / n) (by decide : (1 : ℕ) ≤ 2)
      (le_max_right N 2)
  have hIco : Finset.Ico (1 : ℕ) 2 = {1} := by decide
  have hone : ∑ n ∈ Finset.Ico (1 : ℕ) 2, (1 : ℚ) / n = 1 := by
    rw [hIco, Finset.sum_singleton]
    norm_num
  have hcast : ((1 : ℕ) : ℚ) = 1 := Nat.cast_one
  linarith

private lemma harmonic_sum_nonneg (s : Finset ℕ) :
    0 ≤ ∑ n ∈ s, (1 : ℚ) / n :=
  Finset.sum_nonneg (fun n _ => div_nonneg zero_le_one (Nat.cast_nonneg n))

private lemma missed_single_le_ray (X a : ℕ)
    {inst : DecidablePred (fun n : ℕ =>
      (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = a)} :
    ∑ n ∈ @Finset.filter ℕ
        (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = a)
        inst (Finset.Ico 1 X), (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico 1 X).filter
        (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧
          ¬ ∃ t k : ℕ, collatzStep^[t] n = 2 ^ k * a),
        (1 : ℚ) / n := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
  intro n hn
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, hn.2.1, ?_⟩
  rintro ⟨t, k, htk⟩
  refine hn.2.2 ⟨k + t, ?_⟩
  rw [Function.iterate_add_apply, htk]
  exact OMA.R_CollatzConjecture_collatz_conjecture_R4.collatzStep_pow2_mul k a

private lemma missed_bound_mono_d {d d' : ℕ} {S₁ S₂ H : ℚ}
    (hd : d ≤ d') (hS0 : 0 ≤ S₁) (hS : S₁ ≤ S₂) (hbound : (d' : ℚ) * S₂ < H) :
    (d : ℚ) * S₁ < H := by
  have hdq : (d : ℚ) ≤ (d' : ℚ) := Nat.cast_le.mpr hd
  have hS₂0 : 0 ≤ S₂ := le_trans hS0 hS
  have h1 : (d : ℚ) * S₁ ≤ (d : ℚ) * S₂ :=
    mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg d)
  have h2 : (d : ℚ) * S₂ ≤ (d' : ℚ) * S₂ :=
    mul_le_mul_of_nonneg_right hdq hS₂0
  exact lt_of_le_of_lt (le_trans h1 h2) hbound

private lemma nat_le_two_pow (d : ℕ) : d ≤ 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    rw [pow_succ]
    omega

/-- Half-weight almost-universal 2-adic target ray (`d = 2`): for every scale `N ≥ 2`, there exist
`X ≥ N` and a positive integer `a` whose infinite 2-adic ray `{2 ^ k * a | k : ℕ}` is missed by
less than half of the harmonic weight `∑_{1 ≤ n < X} 1 / n` among sub-square-root contracting
orbits. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ X a : ℕ, N ≤ X ∧ 0 < a ∧
    (2 : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
      (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧
        ¬ ∃ t k : ℕ, collatzStep^[t] n = 2 ^ k * a),
      (1 : ℚ) / n <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

/-- Dyadic arbitrarily small missed harmonic fraction (`2 ^ m` for `m ≥ 2`): for every dyadic
exponent `m ≥ 2` and scale `N ≥ 2`, there exist `X ≥ N` and a positive integer `a` whose infinite
2-adic ray `{2 ^ k * a | k : ℕ}` is missed by less than `1 / 2 ^ m` of `∑_{1 ≤ n < X} 1 / n`
among sub-square-root contracting orbits. -/
def H2 : Prop :=
  ∀ m N : ℕ, 2 ≤ m → 2 ≤ N → ∃ X a : ℕ, N ≤ X ∧ 0 < a ∧
    ((2 ^ m : ℕ) : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
      (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧
        ¬ ∃ t k : ℕ, collatzStep^[t] n = 2 ^ k * a),
      (1 : ℚ) / n <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4.H2 := by
  intro h1 h2 d N hd
  by_cases hd1 : d = 1
  · subst hd1
    exact ⟨max N 2, 1, le_max_left N 2, Nat.zero_lt_one, collatz_r4_h2_one_bound N⟩
  · by_cases hd2 : d = 2
    · subst hd2
      obtain ⟨X, a, hNX, ha, hbound⟩ := h1 (max N 2) (le_max_right N 2)
      refine ⟨X, a, le_trans (le_max_left N 2) hNX, ha, ?_⟩
      have hbound' : ((2 : ℕ) : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
          (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧
            ¬ ∃ t k : ℕ, collatzStep^[t] n = 2 ^ k * a),
          (1 : ℚ) / n < ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n := by
        simpa using hbound
      exact missed_bound_mono_d (le_refl 2) (harmonic_sum_nonneg _)
        (missed_single_le_ray X a) hbound'
    · have hd3 : 3 ≤ d := by omega
      obtain ⟨X, a, hNX, ha, hbound⟩ := h2 d (max N 2) (by omega) (le_max_right N 2)
      refine ⟨X, a, le_trans (le_max_left N 2) hNX, ha, ?_⟩
      exact missed_bound_mono_d (nat_le_two_pow d) (harmonic_sum_nonneg _)
        (missed_single_le_ray X a) hbound

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1
