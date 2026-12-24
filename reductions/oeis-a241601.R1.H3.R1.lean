import OMAReductions.R_oeis_a241601_R1
import Mathlib

/-!
  Threshold split for H3 of oeis-a241601.R1 at B = 11.
  For every B ≤ 11, n = 12 satisfies B < 12 and A246006 12 = |(bernoulli 12).num| = 691,
  which is prime and ≥ 14 = 12 + 2, so p = 691 is the unique prime ≥ 14 dividing A246006 12.
  The leftover is every B > 11.
-/

namespace OMA.R_oeis_a241601_R1_H3_R1

open OMA.S_oeis_a241601

private lemma bernoulli_rec (n : ℕ) (hn : n ≠ 0) :
    (∑ k ∈ Finset.range (n + 1), ((n.choose (n - k) : ℚ) / (n - k + 1 : ℕ)) * bernoulli k) = 0 := by
  have h := bernoulli_spec' n
  rw [if_neg hn, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => ((a + b).choose b : ℚ) / (b + 1) * bernoulli a)] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hadd : k + (n - k) = n := by omega
  rw [hadd]; push_cast; rfl

private lemma bernoulli_odd_zero (n : ℕ) (ho : Odd n) (h1 : 1 < n) : bernoulli n = 0 :=
  bernoulli_eq_zero_of_odd ho h1

private lemma bernoulli_4 : bernoulli 4 = -1 / 30 := by
  have h := bernoulli_rec 4 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_6 : bernoulli 6 = 1 / 42 := by
  have h := bernoulli_rec 6 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_8 : bernoulli 8 = -1 / 30 := by
  have h := bernoulli_rec 8 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_zero 7 ⟨3, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5, bernoulli_6, h7] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_10 : bernoulli 10 = 5 / 66 := by
  have h := bernoulli_rec 10 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_zero 7 ⟨3, rfl⟩ (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_odd_zero 9 ⟨4, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5, bernoulli_6, h7,
    bernoulli_8, h9] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulli_12 : bernoulli 12 = -691 / 2730 := by
  have h := bernoulli_rec 12 (by norm_num)
  have h3 : bernoulli 3 = 0 := bernoulli_odd_zero 3 ⟨1, rfl⟩ (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_zero 5 ⟨2, rfl⟩ (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_zero 7 ⟨3, rfl⟩ (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_odd_zero 9 ⟨4, rfl⟩ (by norm_num)
  have h11 : bernoulli 11 = 0 := bernoulli_odd_zero 11 ⟨5, rfl⟩ (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_4, h5, bernoulli_6, h7,
    bernoulli_8, h9, bernoulli_10, h11] at h
  norm_num [Nat.choose] at h
  linarith

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 11 → ∃ n > B, ∃! p : ℕ, p.Prime ∧ n + 2 ≤ p ∧ p ∣ A246006 n

def H2 : Prop :=
  ∀ B : ℕ, 11 < B → ∃ n > B, ∃! p : ℕ, p.Prime ∧ n + 2 ≤ p ∧ p ∣ A246006 n

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨12, by omega, 691, ?_, ?_⟩
  · have hA : A246006 12 = 691 := by
      unfold A246006
      rw [if_pos (by decide : Even 12), bernoulli_12]
      norm_num
    rw [hA]
    exact ⟨by norm_num, by norm_num, dvd_rfl⟩
  · rintro p ⟨hp, _, hdvd⟩
    have hA : A246006 12 = 691 := by
      unfold A246006
      rw [if_pos (by decide : Even 12), bernoulli_12]
      norm_num
    rw [hA] at hdvd
    exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdvd

theorem main : H1 → H2 → OMA.R_oeis_a241601_R1.H3 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 11 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a241601_R1_H3_R1
