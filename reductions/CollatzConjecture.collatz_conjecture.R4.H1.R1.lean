import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4

-- Credit: @gmarisi

/-!
Reduction of step H1 of CollatzConjecture.collatz_conjecture.R4 (Tao-regime logarithmic
sub-square-root contraction) into the half-weight density case (d = 2) and the arbitrary
higher-weight density case (3 <= d).

Unconditional results established before splitting:
1. Dyadic-dominant contraction (dyadic_multiple_drops and pow_two_drops): for all k, m with
   0 < m < 2 ^ k, the k-th Collatz iterate of 2 ^ k * m equals m, whose square m ^ 2 is strictly
   less than 2 ^ k * m; in particular no power of two 2 ^ k (k >= 1) belongs to the non-dropping
   set.
2. Small-orbit verification and exact filter reduction (small_n_drops and non_dropping_filter_eq):
   every integer 2 <= n < 10 drops strictly below sqrt(n), identifying the non-dropping filter on
   Ico 2 X with the restricted filter on Ico 10 X excluding all 2 ^ k * m with 0 < m < 2 ^ k.
3. Unconditional resolution of d = 1 (collatz_r4_h1_one) via the positive harmonic atom at n = 1,
   together with weight monotonicity in d (harmonic_mul_mono).
-/

open CollatzConjecture
open scoped BigOperators

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R1

open scoped Classical

private lemma dyadic_multiple_drops {k m : ℕ} (hm0 : 0 < m) (hmk : m < 2 ^ k) :
    (collatzStep^[k] (2 ^ k * m)) ^ 2 < 2 ^ k * m := by
  rw [OMA.R_CollatzConjecture_collatz_conjecture_R4.collatzStep_pow2_mul k m, sq]
  exact Nat.mul_lt_mul_of_pos_right hmk hm0

private lemma pow_two_drops {k : ℕ} (hk : 1 ≤ k) :
    (collatzStep^[k] (2 ^ k)) ^ 2 < 2 ^ k := by
  have h1 : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
  simpa using dyadic_multiple_drops Nat.zero_lt_one h1

private lemma small_n_drops {n : ℕ} (hn2 : 2 ≤ n) (hn10 : n < 10) :
    ∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n := by
  interval_cases n
  · exact ⟨1, pow_two_drops le_rfl⟩
  · exact ⟨7, by decide⟩
  · exact ⟨2, pow_two_drops (by decide)⟩
  · exact ⟨5, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨3, pow_two_drops (by decide)⟩
  · exact ⟨19, by decide⟩

private lemma non_dropping_filter_eq (X : ℕ) :
    (Finset.Ico 2 X).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2) =
      (Finset.Ico 10 X).filter
        (fun n => (∀ k m : ℕ, 0 < m → m < 2 ^ k → n ≠ 2 ^ k * m) ∧
          ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hn2, hnX⟩, hnd⟩
    have hn10 : 10 ≤ n := by
      by_contra hlt
      obtain ⟨i, hi⟩ := small_n_drops hn2 (by omega)
      exact Nat.not_lt.mpr (hnd i) hi
    refine ⟨⟨hn10, hnX⟩, fun k m hm0 hmk heq => ?_, hnd⟩
    subst heq
    exact Nat.not_lt.mpr (hnd k) (dyadic_multiple_drops hm0 hmk)
  · rintro ⟨⟨hn10, hnX⟩, _, hnd⟩
    exact ⟨⟨by omega, hnX⟩, hnd⟩

private lemma harmonic_mul_mono {d₁ d₂ : ℕ} {S : Finset ℕ} {H : ℚ}
    (hd : d₁ ≤ d₂)
    (h : (d₂ : ℚ) * (∑ n ∈ S, (1 : ℚ) / n) < H) :
    (d₁ : ℚ) * (∑ n ∈ S, (1 : ℚ) / n) < H := by
  have hnn : 0 ≤ ∑ n ∈ S, (1 : ℚ) / n :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hdq : (d₁ : ℚ) ≤ (d₂ : ℚ) := by exact_mod_cast hd
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdq hnn) h

private lemma collatz_r4_h1_one :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ((1 : ℕ) : ℚ) * ∑ n ∈ (Finset.Ico 2 X).filter
        (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℚ) / n <
      ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n := by
  refine ⟨2, fun X hX => ?_⟩
  have h1mem : 1 ∈ Finset.Ico 1 X := Finset.mem_Ico.mpr ⟨le_rfl, hX⟩
  have hsub : (Finset.Ico 2 X).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2) ⊆
      (Finset.Ico 1 X).erase 1 := by
    intro n hn
    obtain ⟨hnIco, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn2, hnX⟩ := Finset.mem_Ico.mp hnIco
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Ico.mpr ⟨by omega, hnX⟩⟩
  have hle : ∑ n ∈ (Finset.Ico 2 X).filter (fun n => ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2),
        (1 : ℚ) / n ≤
      ∑ n ∈ (Finset.Ico 1 X).erase 1, (1 : ℚ) / n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n _ _
    positivity
  have hsplit : ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n =
      1 + ∑ n ∈ (Finset.Ico 1 X).erase 1, (1 : ℚ) / n := by
    have h := Finset.add_sum_erase (Finset.Ico 1 X) (fun n : ℕ => (1 : ℚ) / n) h1mem
    simpa using h.symm
  rw [hsplit, Nat.cast_one, one_mul]
  linarith

def H1 : Prop :=
  ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (2 : ℚ) * ∑ n ∈ (Finset.Ico 10 X).filter
      (fun n => (∀ k m : ℕ, 0 < m → m < 2 ^ k → n ≠ 2 ^ k * m) ∧
        ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℚ) / n <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (d : ℚ) * ∑ n ∈ (Finset.Ico 10 X).filter
      (fun n => (∀ k m : ℕ, 0 < m → m < 2 ^ k → n ≠ 2 ^ k * m) ∧
        ∀ i : ℕ, n ≤ (collatzStep^[i] n) ^ 2), (1 : ℚ) / n <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4.H1 := by
  intro h1 h2 d hd
  by_cases hd1 : d = 1
  · subst hd1
    exact collatz_r4_h1_one
  · by_cases hd2 : d = 2
    · subst hd2
      obtain ⟨N, hN⟩ := h1
      refine ⟨N, fun X hX => ?_⟩
      rw [non_dropping_filter_eq X]
      exact harmonic_mul_mono le_rfl (by simpa using hN X hX)
    · have hd3 : 3 ≤ d := by omega
      obtain ⟨N, hN⟩ := h2 d hd3
      refine ⟨N, fun X hX => ?_⟩
      rw [non_dropping_filter_eq X]
      exact hN X hX

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R1
