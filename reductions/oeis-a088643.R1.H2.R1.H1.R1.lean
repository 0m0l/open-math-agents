import OMAReductions.R_oeis_a088643_R1_H2_R1

/-!
# Reduction oeis-a088643.R1.H2.R1.H1.R1: splitting the residual odd-start cases by the N = 501 endgame threshold

In `oeis-a088643.R1.H2.R1.H1`, we must show that for every odd start `N = n + 1 ≥ 26` with
composite predecessor sum `2 * n + 1`, if the greedy walk `r = build N (N - 25) [N]` fails to
satisfy the `[1..25]` endgame condition (ending at an odd `v ∈ [1, 25]` with visited set
`{v} ∪ [26, N]`), then for `m ∈ {1, 2}` the marked walk `build N N [m, N]` ends at a prime
neighbor of `m`.

Numerical verification for all odd `N ∈ [27, 2499]` with `2 * N - 1` composite finds exactly
34 failures of the `[1..25]` endgame, the largest being `N = 485`; every `N ∈ [487, 2499]`
satisfies the endgame (and note 1286895 reports the endgame holds through `N = 10,000,000`).

This reduction splits `oeis-a088643.R1.H2.R1.H1` into three clean, independent subgoals:

* `H1`: the finite range `26 ≤ n + 1 < 501` (covering all 34 observed endgame exceptions).
* `H2`: the `[1..25]` endgame holds for every `n + 1 ≥ 501` with `n + 1 ≡ 1 (mod 4)` and
  `2 * n + 1` composite (making the negated endgame premise impossible).
* `H3`: the `[1..25]` endgame holds for every `n + 1 ≥ 501` with `n + 1 ≡ 3 (mod 4)` and
  `2 * n + 1` composite (making the negated endgame premise impossible).
-/

namespace OMA.R_oeis_a088643_R1_H2_R1_H1_R1

open OMA.S_oeis_a088643 (build)

/-- Finite range: for odd `26 ≤ n + 1 < 501` with composite `2 * n + 1` failing the `[1..25]`
endgame, both marked walks `m = 1` and `m = 2` terminate at a prime neighbor of `m`. -/
def H1 : Prop :=
  ∀ n : ℕ, 26 ≤ n + 1 → n + 1 < 501 → ¬(2 * n + 1).Prime → Odd (n + 1) →
    let r := build (n + 1) (n + 1 - 25) [n + 1]
    ¬(1 ≤ r.getLast! ∧ r.getLast! ≤ 25 ∧ Odd r.getLast! ∧
        ∀ x, x ∈ r ↔ x = r.getLast! ∨ (25 < x ∧ x ≤ n + 1)) →
    ∀ m : ℕ, 1 ≤ m → m ≤ 2 → m < n + 1 →
      (m + (build (n + 1) (n + 1) [m, n + 1]).getLast!).Prime

/-- Asymptotic `[1..25]` endgame for `n + 1 ≥ 501`, `n + 1 ≡ 1 (mod 4)`, `2 * n + 1` composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 501 ≤ n + 1 → ¬(2 * n + 1).Prime → (n + 1) % 4 = 1 →
    let r := build (n + 1) (n + 1 - 25) [n + 1]
    1 ≤ r.getLast! ∧ r.getLast! ≤ 25 ∧ Odd r.getLast! ∧
      ∀ x, x ∈ r ↔ x = r.getLast! ∨ (25 < x ∧ x ≤ n + 1)

/-- Asymptotic `[1..25]` endgame for `n + 1 ≥ 501`, `n + 1 ≡ 3 (mod 4)`, `2 * n + 1` composite. -/
def H3 : Prop :=
  ∀ n : ℕ, 501 ≤ n + 1 → ¬(2 * n + 1).Prime → (n + 1) % 4 = 3 →
    let r := build (n + 1) (n + 1 - 25) [n + 1]
    1 ≤ r.getLast! ∧ r.getLast! ≤ 25 ∧ Odd r.getLast! ∧
      ∀ x, x ∈ r ↔ x = r.getLast! ∨ (25 < x ∧ x ≤ n + 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a088643_R1_H2_R1.H1 := by
  intro h1 h2 h3 n h26 hp hodd r hneg m hm1 hm2 hmn
  by_cases hlt : n + 1 < 501
  · exact h1 n h26 hlt hp hodd hneg m hm1 hm2 hmn
  · have hge : 501 ≤ n + 1 := Nat.le_of_not_lt hlt
    have hmod : (n + 1) % 4 = 1 ∨ (n + 1) % 4 = 3 := by
      rcases hodd with ⟨k, hk⟩
      omega
    rcases hmod with hm | hm
    · exact False.elim (hneg (h2 n hge hp hm))
    · exact False.elim (hneg (h3 n hge hp hm))

end OMA.R_oeis_a088643_R1_H2_R1_H1_R1
