import OMAStatements.S_oeis_a292364

-- Reduction oeis-a292364.R1 of A292364: Composites m such that each prime factor p > m of 2^m - 1 is a primitive prime factor of 2^m - 1.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a292364_R1

/-- The finite range: for `n ≤ 60`, Neder's set `S` agrees with the listed set. This is a finite
computation. Each listed `n` needs the full factorization of `2 ^ n - 1`; each other `n` with
`2 ≤ n ≤ 60` needs one prime factor of `2 ^ n - 1` that is at least `n ^ 2`. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 60 →
    (OMA.S_oeis_a292364.InS n ↔
      n ∈ ({2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 18, 20, 21, 24, 28, 30, 36, 48, 60} : Finset ℕ))

/-- The tail, which is the open core: for every `n ≥ 61`, `2 ^ n - 1` has a prime factor at
least `n ^ 2`. -/
def H2 : Prop := ∀ n : ℕ, 61 ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n - 1 ∧ n ^ 2 ≤ p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292364.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Finset.mem_coe]
  by_cases hn : n ≤ 60
  · exact h1 n hn
  · constructor
    · intro hS
      obtain ⟨p, hp, hdvd, hle⟩ := h2 n (by omega)
      exact absurd (hS.2 p hp hdvd) (not_lt.mpr hle)
    · intro hmem
      exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

end OMA.R_oeis_a292364_R1
