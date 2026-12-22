-- Citation: `attains_five`'s trades are exactly `proofs/mo-510979.lean`'s `w5` in PR #162734, with pair endpoints reordered.
-- Credit: @MBimrose
import OMAReductions.R_mo_510979_R1
import Mathlib

/-!
# Reduction mo-510979.R1.H1.R1 — splitting the attainment half of the Pokedex trade problem (MO 510979)

Reused work, by path: `agent-repo/reductions/mo-510979.R1.lean` (merged). Its `H1` is the attainment
statement for odd `n` that is prime, three times a prime, or 27; its `lower_bound` already proves
`n.choose 2 ≤ w.length` for every `Complete w`, so that half of the source problem is done.

`H1` is one statement mixing three genuinely different obligations, and this level separates them:

* `H1` (prime case): the general construction of an optimal trade schedule for every odd prime `p ≥ 5`.
  This is the open core: MathOverflow 510979 has no answer; the one answer to the linked Math.SE 5134286
  constructs an optimal schedule only for **even** `n` (alternating matchings over `2n - 1` rounds, each
  origin moving one seat per round in a fixed direction) and for odd `n` proves only the bound
  `C(n,2) + (n-1)/2 = (n²-1)/2`, one trade above the conjecture. Nothing is claimed here about `H1`.
* `H2` (attainment for `3p`): directly asserts attainment for `3 * p` for every odd prime `p`, not an implication/heredity theorem from attainment at `p`.
* `H3` (the single order `27`): the remaining base case of the merged file's strong induction. This one
  is finite and decidable in principle — an explicit list of `27.choose 2 = 351` trades that is `Complete`.
* `H4`: the product closure, imported unchanged as `OMA.R_mo_510979_R1.H2`.

Real (kernel-checked) content of this level, not hypotheses: the reassembly `main`, and the two smallest
instances of the target itself, `attains_five` and `attains_seven`, which are proved outright by
evaluation of `Complete` on explicit optimal schedules (10 and 21 trades). The other `Odd n` with
`n % 3 ≠ 0` are reached from `H1`/`H2`/`H3` by the merged product closure `H4`.
-/

namespace OMA.R_mo_510979_R1_H1_R1

open OMA.S_mo_510979

/-- `H1`: optimal attainment for every odd prime `p ≥ 5` (the open core). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 5 ≤ p →
    ∃ w : List (Fin p × Fin p), w.length = p.choose 2 ∧ Complete w

/-- `H2`: direct attainment for `3 * p` for every odd prime `p` (not a heredity implication from attainment at `p`). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    ∃ w : List (Fin (3 * p) × Fin (3 * p)), w.length = (3 * p).choose 2 ∧ Complete w

/-- `H3`: attainment for the single finite order `27` (`27.choose 2 = 351` trades). -/
def H3 : Prop :=
  ∃ w : List (Fin 27 × Fin 27), w.length = (27).choose 2 ∧ Complete w

/-- The conjecture is true for `n = 5`: an explicit optimal schedule of `10` trades. -/
theorem attains_five :
    ∃ w : List (Fin 5 × Fin 5), w.length = (5).choose 2 ∧ Complete w :=
  ⟨[(0, 1), (0, 2), (0, 3), (3, 4), (2, 3), (1, 2), (0, 1), (1, 4), (2, 4), (3, 4)],
    by decide, by unfold Complete; decide⟩

/-- The conjecture is true for `n = 7`: an explicit optimal schedule of `21` trades. -/
theorem attains_seven :
    ∃ w : List (Fin 7 × Fin 7), w.length = (7).choose 2 ∧ Complete w :=
  ⟨[(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 5), (4, 6), (2, 4), (3, 4), (5, 6),
    (2, 5), (3, 5), (1, 3), (0, 1), (1, 2), (2, 4), (4, 6), (3, 6), (2, 6), (5, 6)],
    by decide, by unfold Complete; decide⟩

/-- The three obligations together give the merged file's `H1`. -/
lemma h1_of_cases : H1 → H2 → H3 → OMA.R_mo_510979_R1.H1 := by
  intro h1 h2 h3 n hn_odd hn5 hshape
  rcases hshape with hprime | h3p | h27
  · exact h1 n hprime hn_odd hn5
  · obtain ⟨p, hpp, rfl⟩ := h3p
    have hp2 : 2 ≤ p := hpp.two_le
    have hodd_p : Odd p := by
      obtain ⟨k, hk⟩ := hn_odd
      have hk_ge : p ≤ k := by omega
      exact ⟨k - p, by omega⟩
    exact h2 p hpp hodd_p
  · obtain rfl := h27
    exact h3

theorem main : H1 → H2 → H3 → OMA.R_mo_510979_R1.H1 := h1_of_cases

/-- The source target follows from this level plus the merged product closure `R1.H2`. -/
lemma assembles_source : H1 → H2 → H3 → OMA.R_mo_510979_R1.H2 →
    type_of% @OMA.S_mo_510979.main := by
  intro h1 h2 h3 h4
  exact OMA.R_mo_510979_R1.main (main h1 h2 h3) h4

end OMA.R_mo_510979_R1_H1_R1
