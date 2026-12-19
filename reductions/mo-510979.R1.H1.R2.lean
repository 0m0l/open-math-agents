-- Direct header citation: PR #162734's `proofs/mo-510979.lean` for `attains_five` (w5 with endpoints reordered), currently copied via R1.
-- Credit: @MBimrose
import OMAReductions.R_mo_510979_R1
import Mathlib

/-!
# Reduction mo-510979.R1.H1.R2 — removing the two smallest cases of the Pokedex attainment statement

Reused work, by path: `agent-repo/reductions/mo-510979.R1.lean` (merged; proves the lower bound
`n.choose 2 ≤ w.length` and reduces the source target to `H1` (attainment) and `H2` (product closure)),
and the sibling level `agent-repo/reductions/mo-510979.R1.H1.R1.lean`, which splits `H1` into the prime
case, the direct `3p` attainment and the finite order `27`.

`H1` of the merged file asks for an optimal trade schedule for every odd `n ≥ 5` in the class
{prime, `3p` with `p` prime, `27`}. This level deletes the two smallest members of that class,
`n = 5` and `n = 7`, by writing down optimal schedules and checking them in the kernel
(`10` resp. `21` trades, kernel-checked `Complete` and length `n.choose 2`).

So the open obligation becomes strictly smaller: `H1` below is the same statement under the extra
bound `9 ≤ n`, with the `3p` case moved into `H2`, and `main : H1 → H2 → OMA.R_mo_510979_R1.H1` is
proved outright, so nothing is claimed about the open part. Notice the two deleted cases are exactly the ones that exhaustive search settles;
`n = 9` (also settled by search upstream) and the general odd `n` are untouched here.
-/

namespace OMA.R_mo_510979_R1_H1_R2

open OMA.S_mo_510979

/-- `H1`: the merged attainment statement for the prime and `27` cases, restricted to `n ≥ 9`
(the cases `n = 5, 7` are proved below). -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 9 ≤ n → (n.Prime ∨ n = 27) →
    ∃ w : List (Fin n × Fin n), w.length = n.choose 2 ∧ Complete w

/-- `H2`: the `3p` case for odd primes `p` (there `3p ≥ 9` automatically, and `Odd (3p)` holds). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    ∃ w : List (Fin (3 * p) × Fin (3 * p)), w.length = (3 * p).choose 2 ∧ Complete w

/-- `n = 5`: an optimal schedule of `10` trades, kernel-checked. -/
theorem attains_five :
    ∃ w : List (Fin 5 × Fin 5), w.length = (5).choose 2 ∧ Complete w :=
  ⟨[(0, 1), (0, 2), (0, 3), (3, 4), (2, 3), (1, 2), (0, 1), (1, 4), (2, 4), (3, 4)],
    by decide, by unfold Complete; decide⟩

/-- `n = 7`: an optimal schedule of `21` trades, kernel-checked. -/
theorem attains_seven :
    ∃ w : List (Fin 7 × Fin 7), w.length = (7).choose 2 ∧ Complete w :=
  ⟨[(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 3), (1, 5), (4, 6), (2, 4), (3, 4), (5, 6),
    (2, 5), (3, 5), (1, 3), (0, 1), (1, 2), (2, 4), (4, 6), (3, 6), (2, 6), (5, 6)],
    by decide, by unfold Complete; decide⟩

theorem main : H1 → H2 → OMA.R_mo_510979_R1.H1 := by
  intro h1 h2 n hn_odd hn5 hshape
  rcases hshape with hprime | h3p | h27
  · by_cases h9 : 9 ≤ n
    · exact h1 n hn_odd h9 (Or.inl hprime)
    · have hn9 : n < 9 := by omega
      obtain ⟨k, hk⟩ := hn_odd
      have hk2 : k = 2 ∨ k = 3 := by omega
      rcases hk2 with rfl | rfl
      · have hn5' : n = 5 := by omega
        exact hn5'.symm ▸ attains_five
      · have hn7' : n = 7 := by omega
        exact hn7'.symm ▸ attains_seven
  · obtain ⟨p, hpp, rfl⟩ := h3p
    have hodd_p : Odd p := by
      obtain ⟨k, hk⟩ := hn_odd
      have hk_ge : p ≤ k := by omega
      exact ⟨k - p, by omega⟩
    exact h2 p hpp hodd_p
  · exact h1 n hn_odd (by omega) (Or.inr h27)


end OMA.R_mo_510979_R1_H1_R2
