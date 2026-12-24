import OMAStatements.S_oeis_a242483

/-!
Reduction oeis-a242483.R1 of A242483: the complement conjecture for A242482.

Why this split. With `A = n(n+1)/2`, `B = sigma n` and `C = antisigma n` one has
`A + B + C = n^2 + n`, because `B = s + n` and `C = n(n-1)/2 - s` for the sum `s` of the
proper divisors. Hence the three residues in `v n` add up to a multiple of `n` lying in
`[0, 3n-3]`, that is to `0`, `n` or `2n`, and `v n` is `0`, `1` or `2` (this is H1, and it
is provable). For even `n` the first residue is nonzero, since `n` does not divide
`n(n+1)/2`, so a vanishing `v n` has `n` odd; for odd `n` the `antisigma` residue vanishes
automatically and the remaining condition `n | sigma n` says that `n` is multiperfect.
So H2, `v n != 0` for `n >= 2`, is exactly the statement that there is no odd multiperfect
number (hence no odd perfect number), and it carries all the difficulty of the target.
-/

open OMA.S_oeis_a242483

namespace OMA.R_oeis_a242483_R1

/-- The residue bound: the three residues in `v` sum to a multiple of `n` in `[0, 3n-3]`,
so `v n` is at most `2`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → v n ≤ 2

/-- No vanishing: `v n` is never `0` for `n ≥ 2`, equivalently there is no odd multiperfect
number. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → v n ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242483.main := by
  intro h1 h2 n hn
  have hle : v n ≤ 2 := h1 n hn
  rcases Nat.lt_or_ge n 2 with hlt | hge
  · have hn1 : n = 1 := by omega
    subst hn1
    have h0 : v 1 = 0 := by decide
    rw [h0]
    simp
  · have hne : v n ≠ 0 := h2 n hge
    have hn1 : n ≠ 1 := by omega
    rw [not_or]
    constructor
    · rintro hv
      exact ⟨hn1, by omega⟩
    · rintro ⟨-, hv2⟩
      omega

end OMA.R_oeis_a242483_R1
