import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H2.R1 of step Erdos677.erdos_677.R2.H2.R1.H1.R1.H2
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-k5-v162
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677, length five: split ratios 3/2, 6, and 12 with proved small-`n` bounds

This reduction splits `Erdos677.erdos_677.R2.H2.R1.H1.R1.H2` (`2 P₅(m) ≠ 3 P₅(n) ∧
P₅(m) ≠ 6 P₅(n) ∧ P₅(m) ≠ 12 P₅(n)` for `m ≥ n + 5`) into three individual genus-2 curves with
proved lower bounds on `n`:

* `H1` (`R = 3/2`): `n ≥ 57` (`3 P₅(n) < 2 P₅(n + 5)` for all `n ≤ 56`).
* `H2` (`R = 6`):   `n ≥ 9`  (`6 P₅(n) < P₅(n + 5)` for all `n ≤ 8`).
* `H3` (`R = 12`):  `n ≥ 5`  (`12 P₅(n) < P₅(n + 5)` for all `n ≤ 4`).
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H2_R1

/-- Length 5, curve `R = 3/2` (`2 P₅(m) ≠ 3 P₅(n)`) with proved bound `n ≥ 57`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 57 ≤ n → n + 5 ≤ m →
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠
      3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

/-- Length 5, curve `R = 6` (`P₅(m) ≠ 6 P₅(n)`) with proved bound `n ≥ 9`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 9 ≤ n → n + 5 ≤ m →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠
      6 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

/-- Length 5, curve `R = 12` (`P₅(m) ≠ 12 P₅(n)`) with proved bound `n ≥ 5`. -/
def H3 : Prop :=
  ∀ m n : ℕ, 5 ≤ n → n + 5 ≤ m →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠
      12 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

lemma p5_small_32 (n : ℕ) (hn : n ≤ 56) :
    3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) <
      2 * ((n + 6) * (n + 7) * (n + 8) * (n + 9) * (n + 10)) := by
  interval_cases n <;> decide

lemma p5_small_6 (n : ℕ) (hn : n ≤ 8) :
    6 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) <
      (n + 6) * (n + 7) * (n + 8) * (n + 9) * (n + 10) := by
  interval_cases n <;> decide

lemma p5_small_12 (n : ℕ) (hn : n ≤ 4) :
    12 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) <
      (n + 6) * (n + 7) * (n + 8) * (n + 9) * (n + 10) := by
  interval_cases n <;> decide

lemma p5_mono_step {m n : ℕ} (h : n + 5 ≤ m) :
    (n + 6) * (n + 7) * (n + 8) * (n + 9) * (n + 10) ≤
      (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) := by
  have h1 : n + 6 ≤ m + 1 := by omega
  have h2 : n + 7 ≤ m + 2 := by omega
  have h3 : n + 8 ≤ m + 3 := by omega
  have h4 : n + 9 ≤ m + 4 := by omega
  have h5 : n + 10 ≤ m + 5 := by omega
  gcongr

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 m n hgap
  refine ⟨?_, ?_, ?_⟩
  · by_cases hn : 57 ≤ n
    · exact h1 m n hn hgap
    · have hs := p5_small_32 n (by omega)
      have hm := p5_mono_step hgap
      omega
  · by_cases hn : 9 ≤ n
    · exact h2 m n hn hgap
    · have hs := p5_small_6 n (by omega)
      have hm := p5_mono_step hgap
      omega
  · by_cases hn : 5 ≤ n
    · exact h3 m n hn hgap
    · have hs := p5_small_12 n (by omega)
      have hm := p5_mono_step hgap
      omega

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H2_R1
