import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1
import Mathlib

/-!
# Erdős 11, step `Erdos11.erdos_11.variants.not_four_dvd.R1.H2`: the structural split

A **third** reduction of this step, complementary to R1 (split at `n = 1000`) and R2 (split at `n = 2·10⁷`),
which both divide by **size**. This one divides by **arithmetic structure**: whether `n - 1` is squarefree.

* `H1` — `n ≡ 2 (mod 4)` and `n - 1` squarefree. Then `k = n - 1`, `l = 0` is a witness outright, since
  `1 = 2⁰` and `n = (n - 1) + 1`.
* `H2` — `n ≡ 2 (mod 4)` and `n - 1` not squarefree. Then the power must be genuine: `l ≠ 0`, and in fact
  `l ≠ 1` because `n - 2` is divisible by `4` when `n ≡ 2 (mod 4)`, so `l ≥ 2`. This is where all the
  content lives.

Unlike R1/R2 this does not shrink the open range; it explains *why* some `n` are easy (the `l = 0` case) and
isolates the hard case, so it can be composed with either of them.
-/

-- Reduction Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R3 of step Erdos11.erdos_11.variants.not_four_dvd.R1.H2
-- Credit: @thread3d

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3

/-- Degenerate case: `n - 1` is already squarefree, so `l = 0` works. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 = 2 → Squarefree (n - 1) → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- Substantive case: `n - 1` is not squarefree, so a genuine power `2^l` with `l ≥ 2` is needed. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 2 → ¬ Squarefree (n - 1) → ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1.H2 := by
  intro h1 h2 n hn
  by_cases hsq : Squarefree (n - 1)
  · exact h1 n hn hsq
  · exact h2 n hn hsq

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3
