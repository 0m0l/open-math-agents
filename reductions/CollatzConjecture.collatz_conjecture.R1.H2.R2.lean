import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R2 of step CollatzConjecture.collatz_conjecture.R1.H2
-- Credit: @RAMPKORV
--
-- The cycle half is split into one encoding lemma and one arithmetic lemma.
--
-- H1 is the standard valuation-word encoding of a nontrivial positive cycle. For a cycle with
-- minimum n, list the halving exponents that follow its odd steps. The word bs collects the
-- internal exponents, and the closure identity 2^(sum bs + 1) * n = 3^(len bs + 1) * n + C
-- has a positive denominator D = 2^(sum bs + 1) - 3^(len bs + 1) that divides the numerator C.
-- This is a structural fact about every cycle. It does not assert that a cycle exists.
--
-- H2 is the pure arithmetic exclusion: no nonempty word of positive exponents with D > 0 has
-- D dividing C. This is the lone-1 exclusion in the library's terminology. It mentions no
-- trajectory and no cycle.
--
-- The two together exclude every nontrivial cycle, which is the target step.

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

open CollatzConjecture

def H1 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → collatzStep^[k] n = n → n ≠ 1 → n ≠ 2 → n ≠ 4 →
    ∃ bs : List ℕ,
      let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
      let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
      bs ≠ [] ∧ (∀ d ∈ bs, 1 ≤ d) ∧ 0 < D ∧ D ∣ C

def H2 : Prop :=
  ∀ bs : List ℕ,
    let D : ℤ := (2 : ℤ) ^ (bs.sum + 1) - (3 : ℤ) ^ (bs.length + 1)
    let C : ℤ := (List.foldr (fun b (p : ℕ × ℤ) => (p.1 + 1, (3 : ℤ) ^ p.1 + (2 : ℤ) ^ b * p.2)) ((0 : ℕ), (0 : ℤ)) (bs ++ [1])).2
    bs ≠ [] → (∀ d ∈ bs, 1 ≤ d) → 0 < D → ¬ D ∣ C

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1.H2 := by
  intro h1 h2 n k hn hk hcyc
  by_cases h : n = 1 ∨ n = 2 ∨ n = 4
  · exact h
  · push_neg at h
    obtain ⟨bs, hne, hge, hD, hdvd⟩ := h1 n k hn hk hcyc h.1 h.2.1 h.2.2
    exact absurd hdvd (h2 bs hne hge hD)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

-- retrigger v2
