import OMAReductions.R_OeisA234694_conjecture_2_R1

-- Reduction OeisA234694.conjecture_2.R1.H2.R1 of step OeisA234694.conjecture_2.R1.H2
-- Credit: @Genovia35

/-!
# OeisA234694.conjecture_2.R1.H2: split off the finite band `3000 < n ≤ 5000`

* `H1`: every `3000 < n ≤ 5000` has a suitable `k`. This is a finite computation. A search finds
  witnesses with `p ≤ 48479` and `prime p + p + 1 ≤ 640307`, so the prime-table certificate of
  `proofs/OeisA234694.conjecture_2.R1.H1.lean` extends to it.
* `H2`: the open tail `n > 5000`.
-/

namespace OMA.R_OeisA234694_conjecture_2_R1_H2_R1

/-- The finite band `3000 < n ≤ 5000`. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → n ≤ 5000 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      let p := k + Nat.nth Nat.Prime (n - k - 1)
      p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) + p + 1)

/-- The open tail `n > 5000`. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧
      let p := k + Nat.nth Nat.Prime (n - k - 1)
      p.Prime ∧ Nat.Prime (Nat.nth Nat.Prime (p - 1) + p + 1)

theorem main : H1 → H2 → OMA.R_OeisA234694_conjecture_2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 5000 n with c | c
  · exact h2 n c
  · exact h1 n hn c

end OMA.R_OeisA234694_conjecture_2_R1_H2_R1
