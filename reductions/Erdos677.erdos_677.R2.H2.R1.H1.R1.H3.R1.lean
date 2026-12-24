import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H1_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H1.R1.H3.R1 of step Erdos677.erdos_677.R2.H2.R1.H1.R1.H3
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-k5-v162
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677, length five, ratio 3: small-`n` elimination and parity split

This reduction strengthens `Erdos677.erdos_677.R2.H2.R1.H1.R1.H3` (`P₅(m) ≠ 3 P₅(n)` for
`m ≥ n + 5`) by proving `3 P₅(n) < P₅(n + 5) ≤ P₅(m)` for all `n ≤ 17`, and splitting the
remaining `n ≥ 18` case by the parity of `n + 3` and `m + 3`:

* `H1`: `18 ≤ n`, both `n + 3` and `m + 3` odd.
* `H2`: `18 ≤ n`, both `n + 3` and `m + 3` even with `(n + 3) % 4 = (m + 3) % 4`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1

/-- Length 5, ratio `R = 3`, both `n + 3` and `m + 3` odd, with proved bound `n ≥ 18`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 18 ≤ n → n + 5 ≤ m → (n + 3) % 3 = 0 → (m + 3) % 3 ≠ 0 →
    (n + 3) % 2 = 1 → (m + 3) % 2 = 1 →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠
      3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

/-- Length 5, ratio `R = 3`, both `n + 3` and `m + 3` even and congruent mod 4, with proved bound `n ≥ 18`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 18 ≤ n → n + 5 ≤ m → (n + 3) % 3 = 0 → (m + 3) % 3 ≠ 0 →
    (n + 3) % 2 = 0 → (n + 3) % 4 = (m + 3) % 4 →
    (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) ≠
      3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5))

lemma p5_small_3 (n : ℕ) (hn : n ≤ 17) :
    3 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) <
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

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1.H3 := by
  intro h1 h2 m n hgap hn3 hm3 hpar
  by_cases hn : 18 ≤ n
  · rcases hpar with ⟨hno, hmo⟩ | hmod4
    · exact h1 m n hn hgap hn3 hm3 hno hmo
    · by_cases hne : (n + 3) % 2 = 0
      · exact h2 m n hn hgap hn3 hm3 hne hmod4
      · exact h1 m n hn hgap hn3 hm3 (by omega) (by omega)
  · have hs := p5_small_3 n (by omega)
    have hm := p5_mono_step hgap
    omega

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H1_R1_H3_R1
