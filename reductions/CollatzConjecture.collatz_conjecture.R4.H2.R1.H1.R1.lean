-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1

/-! Reduce the missed-ray harmonic bound to the contribution of odd starting values. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1

open CollatzConjecture
open scoped Classical

def H1 : Prop :=
  ∀ (S : ℕ → Prop) (X : ℕ), (∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) →
    (∑ n ∈ (Finset.Ico 1 X).filter (fun n => S n), (1 : ℚ) / n) ≤
      (2 : ℚ) * ∑ m ∈ (Finset.Ico 1 X).filter (fun m => Odd m ∧ S m), (1 : ℚ) / m

def H2 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∃ X a : ℕ, N ≤ X ∧ 0 < a ∧
    (4 : ℚ) * ∑ m ∈ (Finset.Ico 1 X).filter
      (fun m => Odd m ∧ ¬ ∃ t k : ℕ, collatzStep^[t] m = 2 ^ k * a), (1 : ℚ) / m <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1.H1 := by
  intro h1 h2 N hN
  obtain ⟨X, a, hNX, ha, hbound⟩ := h2 N hN
  refine ⟨X, a, hNX, ha, ?_⟩
  let Q (n : ℕ) : Prop := ¬ ∃ t k : ℕ, collatzStep^[t] n = 2 ^ k * a
  have hclosed : ∀ n : ℕ, 1 ≤ n → Q (2 * n) → Q n := by
    intro n _ hmiss
    rintro ⟨t, k, hhit⟩
    have hstep : collatzStep (2 * n) = n := by
      rw [OMA.R_CollatzConjecture_collatz_conjecture_R4.collatzStep_even
        ⟨n, by omega⟩]
      omega
    apply hmiss
    exact ⟨t + 1, k, by rwa [Function.iterate_succ_apply, hstep]⟩
  have hsubset : (Finset.Ico 1 X).filter
      (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ Q n) ⊆
      @Finset.filter ℕ Q (fun n => Classical.propDecidable (Q n)) (Finset.Ico 1 X) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    exact (@Finset.mem_filter ℕ Q (fun m => Classical.propDecidable (Q m)) _ _).mpr
      ⟨hn'.1, hn'.2.2⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1 : ℚ) / n)
    hsubset (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
  have hfiber := h1 Q X hclosed
  change (4 : ℚ) * ∑ m ∈ (Finset.Ico 1 X).filter (fun m => Odd m ∧ Q m), (1 : ℚ) / m <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n at hbound
  change (2 : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
    (fun n => (∃ i : ℕ, (collatzStep^[i] n) ^ 2 < n) ∧ Q n), (1 : ℚ) / n <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n
  refine (mul_le_mul_of_nonneg_left (hle.trans hfiber) (by norm_num)).trans_lt ?_
  rw [← mul_assoc, show (2 : ℚ) * 2 = 4 by norm_num]
  convert hbound using 3
  · rfl
  · exact @Finset.filter_congr_decidable ℕ (Finset.Ico 1 X) (fun m => Odd m ∧ Q m) _ _

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1
