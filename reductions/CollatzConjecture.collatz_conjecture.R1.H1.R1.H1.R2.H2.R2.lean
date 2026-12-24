import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2

-- Credit: @ilakkmanoharan
-- Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
-- ORCID: 0009-0008-8073-5416. OpenAI Codex assisted with formalization.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/289150
-- The registered linear contraction target is by @aaddbda.

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2

open CollatzConjecture

/-- No seed in the lower residue half survives without descent at every finite horizon. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, ∀ n : ℕ, n ≤ N → 10000 ≤ n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127] : List ℕ) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ t : ℕ, 1 ≤ t → ¬ 3 ∣ collatzStep^[t] n) →
    ∃ t : ℕ, t ≤ k ∧ collatzStep^[t] n < n

/-- The same finite exhaustion in the upper residue half. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, ∀ n : ℕ, n ≤ N → 10000 ≤ n →
    n % 256 ∈ ([155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    (∀ B : ℕ, ∃ t : ℕ, B < collatzStep^[t] n) →
    (∀ t : ℕ, 1 ≤ t → ¬ 3 ∣ collatzStep^[t] n) →
    ∃ t : ℕ, t ≤ k ∧ collatzStep^[t] n < n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 n hn hres hmin hunbounded hcoprime
  have hsplit :
      n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127] : List ℕ) ∨
      n % 256 ∈ ([155, 159, 167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) := by
    simpa only [List.mem_append] using
      (show n % 256 ∈ (([27, 31, 47, 63, 71, 91, 103, 111, 127] : List ℕ) ++
        [155, 159, 167, 191, 207, 223, 231, 239, 251, 255]) from hres)
  rcases hsplit with hlow | hhigh
  · obtain ⟨_, hk⟩ := h1 n
    obtain ⟨t, _, hsmall⟩ := hk n le_rfl hn hlow hunbounded hcoprime
    exact (not_lt_of_ge (hmin t) hsmall).elim
  · obtain ⟨_, hk⟩ := h2 n
    obtain ⟨t, _, hsmall⟩ := hk n le_rfl hn hhigh hunbounded hcoprime
    exact (not_lt_of_ge (hmin t) hsmall).elim

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R2_H2_R2
