-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1

/-! Dyadic shell estimates for harmonic sums and normalized odd counts. -/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1_H1

open Classical

private lemma shell_sum_le_one (K : ℕ) :
    ∑ n ∈ Finset.Ico ((2 : ℕ) ^ K) (2 ^ (K + 1)), (1 : ℚ) / n ≤ 1 := by
  have hcard : (Finset.Ico ((2 : ℕ) ^ K) (2 ^ (K + 1)) : Finset ℕ).card = 2 ^ K := by
    rw [Nat.card_Ico, pow_succ]
    omega
  calc
    ∑ n ∈ Finset.Ico ((2 : ℕ) ^ K) (2 ^ (K + 1)), (1 : ℚ) / n ≤
        ∑ _n ∈ Finset.Ico ((2 : ℕ) ^ K) (2 ^ (K + 1)), (1 : ℚ) / 2 ^ K := by
      apply Finset.sum_le_sum
      intro n hn
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact_mod_cast (Finset.mem_Ico.mp hn).1
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast
      field_simp

private lemma shell_count_le_sum (S : ℕ → Prop) (K : ℕ) :
    (((Finset.Ico ((2 : ℕ) ^ K) (2 ^ (K + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
        (2 ^ K : ℚ) ≤
      2 * ∑ n ∈ (Finset.Ico ((2 : ℕ) ^ K) (2 ^ (K + 1))).filter S, (1 : ℚ) / n := by
  let shell : Finset ℕ := Finset.Ico ((2 : ℕ) ^ K) (2 ^ (K + 1))
  have hsubset : shell.filter (fun m => Odd m ∧ S m) ⊆ shell.filter S := by
    intro n hn
    obtain ⟨hn, _, hSn⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn, hSn⟩
  calc
    ((shell.filter (fun m => Odd m ∧ S m)).card : ℚ) / 2 ^ K ≤
        ((shell.filter S).card : ℚ) / 2 ^ K := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Finset.card_le_card hsubset
    _ = ∑ _n ∈ shell.filter S, (1 : ℚ) / 2 ^ K := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ n ∈ shell.filter S, 2 * ((1 : ℚ) / n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have hnpos : (0 : ℚ) < n := by
        exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) K).trans_le hnIco.1
      have hnle : (n : ℚ) ≤ 2 ^ K * 2 := by
        exact_mod_cast (show n ≤ 2 ^ K * 2 from by
          rw [← pow_succ]
          exact hnIco.2.le)
      rw [mul_one_div]
      apply (div_le_div_iff₀ (by positivity) hnpos).mpr
      simpa only [one_mul, mul_comm (2 : ℚ)] using hnle
    _ = _ := by rw [Finset.mul_sum]

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1_H1

open Classical in
open OMA.P_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H2_R1.H1 := by
  intro S K
  induction K with
  | zero => simp
  | succ K ih =>
    have hone : 1 ≤ (2 : ℕ) ^ K := Nat.one_le_pow K 2 (by decide)
    have hpow : (2 : ℕ) ^ K ≤ 2 ^ (K + 1) := by
      rw [pow_succ]
      omega
    constructor
    · rw [← Finset.sum_Ico_consecutive (fun n : ℕ => (1 : ℚ) / n) hone hpow]
      push_cast
      exact add_le_add ih.1 (shell_sum_le_one K)
    · have hdisj : Disjoint ((Finset.Ico (1 : ℕ) (2 ^ K)).filter S)
          ((Finset.Ico ((2 : ℕ) ^ K) (2 ^ (K + 1))).filter S) :=
        (Finset.Ico_disjoint_Ico_consecutive (1 : ℕ) (2 ^ K) (2 ^ (K + 1))).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.sum_range_succ, ← Finset.Ico_union_Ico_eq_Ico hone hpow,
        Finset.filter_union, Finset.sum_union hdisj, mul_add]
      exact add_le_add ih.2 (shell_count_le_sum S K)
