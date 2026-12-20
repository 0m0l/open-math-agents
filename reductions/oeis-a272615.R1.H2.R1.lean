import OMAReductions.R_oeis_a272615_R1

/-!
# Reduction of step `oeis-a272615.R1.H2`

`H2` says: for `1 ≤ b ≤ a` and `2 ^ a - 2 ^ b ≥ 241`, the number `2 ^ a - 2 ^ b` does not have
descending digits in *both* base 3 and base 4.

We split it along the two bases, isolating the part that is provable from the pinned library from
the part that is the genuine (open) S-unit statement:

* `H1` is the base-4 side, a complete characterisation:
  `2 ^ a - 2 ^ b` has descending base-4 digits exactly when `a` is even or `b = a - 1`.
  This is a finite digit-combinatorics statement (the base-4 expansion of `2 ^ a - 2 ^ b` is a
  block of `3`s with one leftover digit), and it is meant to be proved outright.
* `H2` is the base-3 side, the hard part: whenever `2 ^ a - 2 ^ b ≥ 241` has descending base-4
  digits (so that `H1` applies), its base-3 digits are *not* descending. Equivalently, no
  `2 ^ a - 2 ^ b ≥ 241` has descending digits in base 3 (matching the numerical evidence: the only
  pairs `(a, b)` with descending base-3 digits give `n ≤ 240`).

`main` assembles them into the step. All helper lemmas below are already proved (no `sorry`).
-/

namespace OMA.R_oeis_a272615_R1_H2_R1

open OMA.S_oeis_a272615

/-- Descending base-4 digits are exactly "`a` even, or `b = a - 1`". -/
def H1 : Prop :=
  ∀ a b : ℕ, b ≤ a →
    (DigitsDescending 4 (2 ^ a - 2 ^ b) ↔ Even a ∨ b = a - 1)

/-- The base-3 exclusion for the values that survive `H1`. -/
def H2 : Prop :=
  ∀ a b : ℕ, 1 ≤ b → b ≤ a → 241 ≤ 2 ^ a - 2 ^ b →
    (Even a ∨ b = a - 1) → ¬ DigitsDescending 3 (2 ^ a - 2 ^ b)

/-- Reversing a block of trailing zeros: `(0 :: ⋯ :: 0 ++ L).reverse = L.reverse ++ 0 ⋯ 0`. -/
lemma rev_replicate_append (k : ℕ) (L : List ℕ) :
    (List.replicate k 0 ++ L).reverse = L.reverse ++ List.replicate k 0 := by
  rw [List.reverse_append, List.reverse_replicate]

/-- Appending trailing base-4 zeros (`multiplying by `4 ^ k`) preserves descending digits. -/
lemma DigitsDescending_four_pow_mul (m k : ℕ) (hm : 0 < m)
    (h : DigitsDescending 4 m) : DigitsDescending 4 (4 ^ k * m) := by
  unfold DigitsDescending at *
  rw [Nat.digits_base_pow_mul (by decide) hm, rev_replicate_append, List.pairwise_append]
  refine ⟨h, ?_, ?_⟩
  · exact List.pairwise_replicate_of_refl
  · intro x hx y hy
    simp only [List.mem_replicate] at hy
    omega

/-- `4 ^ k = 2 ^ (2 * k)`. -/
lemma four_pow (k : ℕ) : 4 ^ k = 2 ^ (2 * k) := by
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]

/-- Powers of four have descending base-4 digits (they are `1` followed by zeros). -/
lemma DigitsDescending_four_pow (j : ℕ) : DigitsDescending 4 (4 ^ j) := by
  have h := DigitsDescending_four_pow_mul 1 j (by norm_num) (by
    unfold DigitsDescending
    rw [Nat.digits_of_lt 4 1 (by norm_num) (by norm_num)]
    simp)
  simpa using h

/-- Even powers of two (`(2 ^ 2) ^ j = 4 ^ j`) have descending base-4 digits. -/
lemma DigitsDescending_two_pow_even (j : ℕ) : DigitsDescending 4 (2 ^ (2 * j)) := by
  rw [← four_pow]
  exact DigitsDescending_four_pow j

/-- Odd powers of two (`2 ^ (2j+1) = 4 ^ j * 2`, digits `2, 0, …, 0`) have descending base-4
digits. -/
lemma DigitsDescending_two_pow_odd (j : ℕ) : DigitsDescending 4 (2 ^ (2 * j + 1)) := by
  have h2 : 2 ^ (2 * j + 1) = 4 ^ j * 2 := by rw [pow_succ, ← four_pow]
  rw [h2]
  apply DigitsDescending_four_pow_mul 2 j (by norm_num)
  unfold DigitsDescending
  rw [Nat.digits_of_lt 4 2 (by norm_num) (by norm_num)]
  simp

theorem main : H1 → H2 → OMA.R_oeis_a272615_R1.H2 := by
  intro h1 h2 a b hb hba hge hdesc
  exact h2 a b hb hba hge ((h1 a b hba).mp hdesc.2) hdesc.1

end OMA.R_oeis_a272615_R1_H2_R1
