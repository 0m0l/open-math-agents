import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H4.R1 of step Erdos677.erdos_677.R2.H2.R1.H1.R1.H4
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-k5-v162
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677, length five, ratio 4/3: small-`n` elimination and mod-4 split

This reduction strengthens `Erdos677.erdos_677.R2.H2.R1.H1.R1.H4` (`3 P₅(m) ≠ 4 P₅(n)` for
`m ≥ n + 5`) by proving `4 P₅(n) < 3 P₅(n + 5) ≤ 3 P₅(m)` for all `n ≤ 81`, and splitting the
remaining `n ≥ 82` case on `(n + 3) % 4 ∈ {1, 3}`:

* `H1`: `82 ≤ n`, `(n + 3) % 4 = 1`.
* `H2`: `82 ≤ n`, `(n + 3) % 4 = 3`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1

/-- Length 5, ratio `R = 4/3`, `(n + 3) % 4 = 1`, with proved bound `n ≥ 82`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 82 ≤ n → n + 5 ≤ m → (n + 3) % 4 = 1 → (n + 3) % 3 ≠ 0 →
    (m + 3) % 4 = 2 → (m + 3) % 3 = 0 →
    3 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠
      4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

/-- Length 5, ratio `R = 4/3`, `(n + 3) % 4 = 3`, with proved bound `n ≥ 82`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 82 ≤ n → n + 5 ≤ m → (n + 3) % 4 = 3 → (n + 3) % 3 ≠ 0 →
    (m + 3) % 4 = 2 → (m + 3) % 3 = 0 →
    3 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5)) ≠
      4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

lemma p5_small_43 (n : ℕ) (hn : n ≤ 81) :
    4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) <
      3 * ((n + 6) * (n + 7) * (n + 8) * (n + 9) * (n + 10)) := by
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

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1.H4 := by
  intro h1 h2 m n hgap hno hn3 hm4 hm3
  by_cases hn : 82 ≤ n
  · by_cases h41 : (n + 3) % 4 = 1
    · exact h1 m n hn hgap h41 hn3 hm4 hm3
    · exact h2 m n hn hgap (by omega) hn3 hm4 hm3
  · have hs := p5_small_43 n (by omega)
    have hm := p5_mono_step hgap
    omega

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H4_R1
