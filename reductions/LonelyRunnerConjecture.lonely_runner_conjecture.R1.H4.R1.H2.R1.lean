import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2
-- Credit: @Pampasgras

/-!
# The integer frontier of the Lonely Runner Conjecture, split by the number of runners

The step asks, for every `k ≥ 8` moving runners, for a rational lonely time `a / q` for each
primitive, bounded, non-lacunary integer speed tuple containing a multiple of `k + 1`.
The literature settles the first cases one at a time, each by its own computer search:

* `k = 8` (nine runners): Rosenfeld, arXiv:2512.01912; Trakulthongchai, arXiv:2511.22427;
* `k = 9` (ten runners): Trakulthongchai, arXiv:2511.22427;
* `k = 10` (eleven runners): Sungkawichai and Trakulthongchai, arXiv:2604.23906.

This reduction separates these three published theorems from the remaining range `k ≥ 11`
(of which `k = 11, 12` are also in arXiv:2604.23906 and `k ≥ 13` is open), so that each case
can be formalized on its own. Each case below is the statement of the step at that `k`, with
the numerals evaluated.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1

-- Nine runners (k = 8).
def H1 : Prop :=
  ∀ (w : Fin 8 → ℕ),
    (∀ i : Fin 8, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin 8, 9 ∣ w i) →
    (∃ i j : Fin 8, i.val + 1 = j.val ∧ j.val + 1 < 8 ∧ 7 * w j < 16 * w i) →
    (∀ i : Fin 8, w i ≤ 8 ^ 16) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q

-- Ten runners (k = 9).
def H2 : Prop :=
  ∀ (w : Fin 9 → ℕ),
    (∀ i : Fin 9, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin 9, 10 ∣ w i) →
    (∃ i j : Fin 9, i.val + 1 = j.val ∧ j.val + 1 < 9 ∧ 8 * w j < 18 * w i) →
    (∀ i : Fin 9, w i ≤ 9 ^ 18) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin 9, q ≤ 10 * ((a * w i) % q) ∧ 10 * ((a * w i) % q) ≤ 9 * q

-- Eleven runners (k = 10).
def H3 : Prop :=
  ∀ (w : Fin 10 → ℕ),
    (∀ i : Fin 10, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin 10, 11 ∣ w i) →
    (∃ i j : Fin 10, i.val + 1 = j.val ∧ j.val + 1 < 10 ∧ 9 * w j < 20 * w i) →
    (∀ i : Fin 10, w i ≤ 10 ^ 20) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin 10, q ≤ 11 * ((a * w i) % q) ∧ 11 * ((a * w i) % q) ≤ 10 * q

-- Twelve or more runners (k ≥ 11).
def H4 : Prop :=
  ∀ (k : ℕ), 11 ≤ k → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    (∀ i : Fin k, w i ≤ k ^ (2 * k)) →
    ∃ q a : ℕ, 1 ≤ q ∧ a < q ∧
      ∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q

theorem main : H1 → H2 → H3 → H4 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 k hk w hpos hmono hgcd hdvd hlac hbdd
  rcases Nat.lt_or_ge k 11 with hlt | hge
  · have hk' : k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases hk' with rfl | rfl | rfl
    · exact h1 w hpos hmono hgcd hdvd hlac hbdd
    · exact h2 w hpos hmono hgcd hdvd hlac hbdd
    · exact h3 w hpos hmono hgcd hdvd hlac hbdd
  · exact h4 k hge w hpos hmono hgcd hdvd hlac hbdd

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1
