import Mathlib

/-!
# MathOverflow 181515: Parity of Paley graph clique numbers

Source: https://mathoverflow.net/questions/181515
Question by Wolfgang (CC BY-SA 3.0).
Credit: @xmx-114514

This states the question of whether the proportion described in the final paragraph has a limit.
The proportion uses the first n primes congruent to 1 modulo 4, ordered by size. For each such
prime it counts the parity of the maximum clique size. The value of the limit is unspecified.
-/

namespace OMA.S_mo_181515

open scoped Topology

/-- For a prime p congruent to 1 modulo 4, the Paley graph has vertex set ZMod p.
Distinct vertices are adjacent when their difference is a square. -/
noncomputable def cliqueNumber (p : ℕ) (hp : 0 < p) : ℕ := by
  classical
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let candidates : Finset (Finset (ZMod p)) := (Finset.univ : Finset (ZMod p)).powerset
  let cliques := candidates.filter fun (vertices : Finset (ZMod p)) =>
    (vertices : Set (ZMod p)).Pairwise fun x y => IsSquare (x - y)
  exact cliques.sup Finset.card

/-- The index starts at zero. -/
noncomputable def paleyPrime (i : ℕ) : ℕ :=
  Nat.nth (fun p => p.Prime ∧ p % 4 = 1) i

/-- Of the first n primes congruent to 1 modulo 4, the proportion whose
Paley graph has even clique number. -/
noncomputable def evenCliqueProportion (n : ℕ) : ℝ := by
  classical
  exact (((Finset.range n).filter fun i =>
    if hp : 0 < paleyPrime i then Even (cliqueNumber (paleyPrime i) hp) else False).card : ℝ) / n

theorem main : ∃ limit : ℝ,
    Filter.Tendsto evenCliqueProportion Filter.atTop (𝓝 limit) := by
  sorry

end OMA.S_mo_181515
