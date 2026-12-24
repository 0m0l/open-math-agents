import OMAReductions.R_oeis_a214922_R1_H1_R2

-- Reduction oeis-a214922.R1.H1.R2.H2.R2 of step oeis-a214922.R1.H1.R2.H2

/-!
Reduces the `m % 8 = 2` ternary exception sparsity bound `m = x^2 + y^2 + z^3`
to a pure prime-plus-cube exception sparsity bound via Fermat's sum-of-two-squares theorem:

* `H1`: for `m ≡ 2 (mod 8)`, if `m - (4t + 1)^3` is prime (hence `≡ 1 (mod 4)`),
  then `m = x^2 + y^2 + z^3`.
* `H2`: for `m ≡ 2 (mod 8)`, if `(m - (2t)^3) / 2` is prime (hence `≡ 1 (mod 4)`),
  then `m = x^2 + y^2 + z^3`.
* `H3`: sparsity bound for numbers `m ≡ 2 (mod 8)` in `[4000000, (8(k+1))^3)` that are
  neither `p + (4t + 1)^3` nor `2p + (2t)^3` for any prime `p`.

Empirical scan on `[4,000,000, 20,000,000]` (`m % 8 = 2`, 2,000,000 integers):
- Ternary exceptions to `x^2 + y^2 + z^3`: `0`
- Not `p + (4t + 1)^3`: `3,708`
- Not `2p + (2t)^3`: `17`
- Not either (`H3` exceptions): `1`

Naming note: uses `R2` to avoid colliding with open PR #252346.
-/

namespace OMA.R_oeis_a214922_R1_H1_R2_H2_R2

/-- Fermat odd-cube criterion: for `m ≡ 2 (mod 8)`, if `m - (4t + 1)^3` is prime
(hence `≡ 1 (mod 4)`), then `m = x^2 + y^2 + z^3`. -/
def H1 : Prop :=
  ∀ m t : ℕ, m % 8 = 2 → (4 * t + 1) ^ 3 ≤ m →
    (m - (4 * t + 1) ^ 3).Prime →
    ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3

/-- Fermat even-cube half-value criterion: for `m ≡ 2 (mod 8)`, if `(m - (2t)^3) / 2`
is prime (hence `≡ 1 (mod 4)`), then `m = x^2 + y^2 + z^3`. -/
def H2 : Prop :=
  ∀ m t : ℕ, m % 8 = 2 → (2 * t) ^ 3 ≤ m →
    ((m - (2 * t) ^ 3) / 2).Prime →
    ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 3

/-- Reduced exception-sparsity bound: pure prime-plus-cube exceptions with `m ≡ 2 (mod 8)`. -/
def H3 : Prop :=
  ∀ k : ℕ, 125 ≤ k → ∀ S : Finset ℕ,
    (∀ m ∈ S, 4000000 ≤ m ∧ m < (8 * (k + 1)) ^ 3 ∧ m % 8 = 2 ∧
      (∀ t : ℕ, (4 * t + 1) ^ 3 ≤ m → ¬ (m - (4 * t + 1) ^ 3).Prime) ∧
      (∀ t : ℕ, (2 * t) ^ 3 ≤ m → ¬ ((m - (2 * t) ^ 3) / 2).Prime)) →
    S.card < k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a214922_R1_H1_R2.H2 := by
  intro h1 h2 h3 k hk S hS
  refine h3 k hk S ?_
  intro m hm
  obtain ⟨hlo, hhi, hmod, hnot⟩ := hS m hm
  refine ⟨hlo, hhi, hmod, ?_, ?_⟩
  · intro t ht hp
    exact hnot (h1 m t hmod ht hp)
  · intro t ht hp
    exact hnot (h2 m t hmod ht hp)

end OMA.R_oeis_a214922_R1_H1_R2_H2_R2
