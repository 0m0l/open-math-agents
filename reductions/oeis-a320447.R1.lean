import OMAStatements.S_oeis_a320447
import Mathlib

/-!
# Reduction of OEIS A320447

`a320447Set` is the set of `n ≥ 3` such that `n - p` is prime for every prime
`p` with `n/2 ≤ p < n`. The conjecture is that this set is exactly `{5, 7, 10, 16, 36, 210}`.

The reduction splits the statement into

* `H1`: below `210` the set is exactly the six listed values. **This half is PROVED below**
  (`h1_proof`): it is a finite check over `n ∈ [3, 210]` for each of the non-terms, plus a
  finite check on the six candidates, both discharged by the kernel.
* `H2`: nothing above `210` is in the set. This is the open, unbounded part of the
  conjecture (OEIS reports a check to `10^8`), and it is left as a hypothesis.

The finite checks are stated with `Nat.Prime` directly, so the kernel uses the standard
`Decidable (Nat.Prime ·)` instance. That is fine here because every number tested is at
most `210`.

Honest scope: `H1` is not new mathematics, it is the machine-verified part of the
published search. `H2` is untouched here and nothing below is evidence for it.
-/

namespace OMA.R_oeis_a320447_R1

open OMA.S_oeis_a320447

lemma six_bridge (n : ℕ) : n ∈ ({5, 7, 10, 16, 36, 210} : Finset ℕ) ↔
    n ∈ ({5, 7, 10, 16, 36, 210} : Set ℕ) := by
  simp

lemma six_bounds : ∀ n ∈ ({5, 7, 10, 16, 36, 210} : Finset ℕ), 3 ≤ n ∧ n ≤ 210 := by
  decide

-- Every `n` in [3, 210] outside the six values admits a prime `p` with n/2 <= p < n and
-- `n - p` composite.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
lemma fail_check :
    ∀ n : ℕ, n ∈ Finset.Icc 3 210 → n ∉ ({5, 7, 10, 16, 36, 210} : Finset ℕ) →
      ∃ p ∈ Finset.Icc 2 n, p < n ∧ n ≤ 2 * p ∧ Nat.Prime p ∧ ¬ Nat.Prime (n - p) := by
  decide +kernel

-- Each of the six values satisfies the defining condition.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
lemma pass_check :
    ∀ n ∈ ({5, 7, 10, 16, 36, 210} : Finset ℕ),
      ∀ p ∈ Finset.range 211, Nat.Prime p → n ≤ 2 * p → p < n → Nat.Prime (n - p) := by
  decide +kernel

/-- Below `210` the set is the six listed values. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 210 → (n ∈ a320447Set ↔ n ∈ ({5, 7, 10, 16, 36, 210} : Set ℕ))

/-- Above `210` nothing is in the set: the open part of the conjecture. -/
def H2 : Prop := ∀ n : ℕ, 210 < n → n ∉ a320447Set

/-- `H1`, proved by the two kernel checks. -/
theorem h1_proof : H1 := by
  intro n hn
  constructor
  · intro hmem
    by_contra hnot
    have hn3 : 3 ≤ n := hmem.1
    have hI : n ∈ Finset.Icc 3 210 := Finset.mem_Icc.mpr ⟨hn3, hn⟩
    have hnf : n ∉ ({5, 7, 10, 16, 36, 210} : Finset ℕ) := fun h => hnot ((six_bridge n).mp h)
    obtain ⟨p, hpI, hplt, hle, hpp, hnp⟩ := fail_check n hI hnf
    exact hnp (hmem.2 p hpp hle hplt)
  · intro hsix
    have hsf : n ∈ ({5, 7, 10, 16, 36, 210} : Finset ℕ) := (six_bridge n).mpr hsix
    obtain ⟨h3, _⟩ := six_bounds n hsf
    refine ⟨h3, ?_⟩
    intro p hpp hle hplt
    have hr : p ∈ Finset.range 211 := by
      simp only [Finset.mem_range]; omega
    exact pass_check n hsf p hr hpp hle hplt

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a320447.main := by
  intro h1 h2
  ext n
  constructor
  · intro hmem
    by_cases hn : n ≤ 210
    · exact (h1 n hn).mp hmem
    · exact absurd hmem (h2 n (by omega))
  · intro hsix
    have hsf : n ∈ ({5, 7, 10, 16, 36, 210} : Finset ℕ) := (six_bridge n).mpr hsix
    obtain ⟨_, h210⟩ := six_bounds n hsf
    exact (h1 n h210).mpr hsix

end OMA.R_oeis_a320447_R1
