import OMAStatements.S_oeis_a392329

-- Builds on reductions/oeis-a392329.R1.lean and reductions/oeis-a392329.R1.H1.R1.lean (lefttosolve main):
-- the `smallReach` kernel table and the pigeonhole-bridge idiom are taken from
-- reductions/oeis-a392329.R1.H1.R1.lean; this file generalises that bridge from prime starts to *all* positive starts by
-- factoring the hypothesis through boundedness of orbits and the cycle-to-[1,47] condition.

/-!
Reduction oeis-a392329.R2 of A392329 (iterating `x -> gpf(6x+1)` reaches 13 or 47).

The work of `oeis-a392329.R1` shows that only the "rising" steps matter, and the two remaining
steps there (H1: `6x+1` prime, H2: `6x+1 = 5 * prime`) are both Collatz-type hard cores that
assert, for the rising starts, exactly the target. This reduction separates the target from the
arithmetic of those families altogether:

* `H1` says every orbit is bounded (no divergent orbit);
* `H2` says every *cycle* that occurs meets the interval `[1, 47]`.

Those two are purely dynamical statements about `g`, and they imply the target: a bounded orbit
has a repeated value (pigeonhole), `H2` then places some later iterate in `[1, 47]`, and the
`decide +kernel` table `smallReach` finishes every start in `[1, 47]` (23 steps or fewer).

Credit: @MBimrose
-/

namespace OMA.R_oeis_a392329_R2

open OMA.S_oeis_a392329

/-- No divergent orbit: every orbit of `g` is bounded. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ k : ℕ, g^[k] n ≤ B

/-- Every cycle of `g` reachable from a positive integer meets the interval from 1 to 47. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i j : ℕ, i < j → g^[i] n = g^[j] n →
    ∃ t : ℕ, i ≤ t ∧ t < j ∧ 0 < g^[t] n ∧ g^[t] n ≤ 47

/-- Every start in `[1, 47]` reaches 13 or 47 in at most 22 steps (kernel computation). -/
private theorem smallReach :
    ∀ p : Fin 48, 0 < p.val →
      ∃ k : Fin 23, g^[k.val] p.val = 13 ∨ g^[k.val] p.val = 47 := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392329.main := by
  intro hbounded hcycles n hpos
  obtain ⟨B, hB⟩ := hbounded n hpos
  obtain ⟨i, j, hij, heq⟩ := (Set.finite_Iic B).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => g^[k] n) hB
  obtain ⟨t, -, -, htpos, htbound⟩ := hcycles n hpos i j hij heq
  obtain ⟨k, hk⟩ := smallReach ⟨_, Nat.lt_succ_of_le htbound⟩ htpos
  exact ⟨k.val + t, by
    rw [Function.iterate_add_apply]
    exact hk⟩

end OMA.R_oeis_a392329_R2
