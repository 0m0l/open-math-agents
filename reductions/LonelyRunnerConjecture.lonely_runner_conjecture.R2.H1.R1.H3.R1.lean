import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3
-- Credit: @Oceanswave

/-!
# Rational-Time `UnitAddCircle` Elimination, Even-Speed Cap & Linear Speed-Sum Bound for 9- and 10-Runner Lonely Runner

Reduces `OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1.H3` (the 9-runner `k = 8`
and 10-runner `k = 9` bounded zonotopal Lonely Runner regimes) into a provable structural bridge
plus two separate purely discrete integer rational-time search problems:

* `H1`: **Rational-Time `UnitAddCircle` Bridge, Even-Speed Cap & Linear Speed-Sum Bound** —
  1. For any `k : ℕ`, `w : Fin k → ℕ`, and rational time `t = a / q` (`0 < q`), if every residue
     `r_i = (a * w i) % q` satisfies `q ≤ (k + 1) * r_i ≤ k * q`, then `t ≥ 0` satisfies
     `dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (k + 1)` for all `i : Fin k`.
  2. For `2 ≤ k`, the `(k - 1)`-subset coprimality hypothesis forces at most `k - 2` speeds to be
     even.
  3. For `2 ≤ k` and positive speeds `w`, separating singleton subsets from the `2^k - 1 - k`
     non-singleton nonempty subsets (each with positive gcd) gives
     `∑ i, w i + (2 ^ k - 1 - k) ≤ ∑ S ∈ Finset.univ.powerset.erase ∅, S.gcd w`.
* `H2`: **Discrete 9-Runner (`k = 8`) Rational-Time Core (`q ≤ 24` Sieved)** — eliminates `ℝ`,
  `UnitAddCircle`, and `dist`, equips `w : Fin 8 → ℕ` with the even-speed cap `≤ 6`, the explicit
  linear sum bound `∑ i, w i + 247 ≤ 36 ^ 7`, and all small-denominator covering constraints
  `1 ≤ q ≤ 24`.
* `H3`: **Discrete 10-Runner (`k = 9`) Rational-Time Core (`q ≤ 24` Sieved)** — eliminates `ℝ`,
  `UnitAddCircle`, and `dist`, equips `w : Fin 9 → ℕ` with the even-speed cap `≤ 7`, the explicit
  linear sum bound `∑ i, w i + 502 ≤ 45 ^ 8`, and all small-denominator covering constraints
  `1 ≤ q ≤ 24`.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1

/-- Rational-time `UnitAddCircle` bridge, `(k - 2)` even-speed multiplicity cap from
`(k - 1)`-subset coprimality, and explicit linear speed-sum lower bound on the powerset GCD sum. -/
def H1 : Prop :=
  (∀ (k : ℕ) (w : Fin k → ℕ) (a q : ℕ), 0 < q →
    (∀ i : Fin k, q ≤ (k + 1) * ((a * w i) % q) ∧ (k + 1) * ((a * w i) % q) ≤ k * q) →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)) ∧
  (∀ (k : ℕ), 2 ≤ k → ∀ (w : Fin k → ℕ),
    (∀ i₀ : Fin k, (Finset.univ.erase i₀).gcd w = 1) →
    (Finset.univ.filter fun i : Fin k => 2 ∣ w i).card ≤ k - 2) ∧
  (∀ (k : ℕ), 2 ≤ k → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    (∑ i : Fin k, w i) + (2 ^ k - 1 - k) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, S.gcd w)

/-- Purely discrete 9-runner (`k = 8`) rational-time core equipped with the even-speed cap `≤ 6`,
explicit linear speed-sum bound `∑ i, w i + 247 ≤ 36 ^ 7`, and `1 ≤ q ≤ 24` covering sieve. -/
def H2 : Prop :=
  ∀ (w : Fin 8 → ℕ),
    (∀ i : Fin 8, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 8, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 9 → ∃ i : Fin 8, j ∣ w i) →
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 8 => q ∣ w i)).card ≤ 5) →
    (∀ q : ℕ, Nat.Prime q → 7 ≤ q → (Finset.univ.filter (fun i : Fin 8 => q ∣ w i)).card ≤ 4) →
    (∃ i j : Fin 8, i.val + 1 = j.val ∧ j.val + 1 < 8 ∧ 7 * w j < 16 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 8)).powerset.erase ∅, S.gcd w) ≤ 36 ^ 7 →
    (Finset.univ.filter fun i : Fin 8 => 2 ∣ w i).card ≤ 6 →
    (∑ i : Fin 8, w i) + 247 ≤ 36 ^ 7 →
    (∀ q : ℕ, 1 ≤ q → q ≤ 24 → ∀ a : ℕ,
      ∃ i : Fin 8, 9 * ((a * w i) % q) < q ∨ 8 * q < 9 * ((a * w i) % q)) →
    ∃ a q : ℕ, 0 < q ∧ ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q

/-- Purely discrete 10-runner (`k = 9`) rational-time core equipped with the even-speed cap `≤ 7`,
explicit linear speed-sum bound `∑ i, w i + 502 ≤ 45 ^ 8`, and `1 ≤ q ≤ 24` covering sieve. -/
def H3 : Prop :=
  ∀ (w : Fin 9 → ℕ),
    (∀ i : Fin 9, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∀ i₀ : Fin 9, (Finset.univ.erase i₀).gcd w = 1) →
    (∀ j : ℕ, 2 ≤ j → j ≤ 10 → ∃ i : Fin 9, j ∣ w i) →
    (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 9 => q ∣ w i)).card ≤ 6) →
    (∀ q : ℕ, Nat.Prime q → 7 ≤ q → (Finset.univ.filter (fun i : Fin 9 => q ∣ w i)).card ≤ 5) →
    (∃ i j : Fin 9, i.val + 1 = j.val ∧ j.val + 1 < 9 ∧ 8 * w j < 18 * w i) →
    (∑ S ∈ (Finset.univ : Finset (Fin 9)).powerset.erase ∅, S.gcd w) ≤ 45 ^ 8 →
    (Finset.univ.filter fun i : Fin 9 => 2 ∣ w i).card ≤ 7 →
    (∑ i : Fin 9, w i) + 502 ≤ 45 ^ 8 →
    (∀ q : ℕ, 1 ≤ q → q ≤ 24 → ∀ a : ℕ,
      ∃ i : Fin 9, 10 * ((a * w i) % q) < q ∨ 9 * q < 10 * ((a * w i) % q)) →
    ∃ a q : ℕ, 0 < q ∧ ∀ i : Fin 9, q ≤ 10 * ((a * w i) % q) ∧ 10 * ((a * w i) % q) ≤ 9 * q

theorem main : H1 → H2 → H3 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1.H3 := by
  intro h1 h2 h3 k hk8 hk9 w hpos hmono hgcd herase hdvd hq3 hq7 hlac hsum
  obtain ⟨hrat, heven, hlin⟩ := h1
  rcases (by omega : k = 8 ∨ k = 9) with rfl | rfl
  · by_cases hsmall : ∃ q : ℕ, 1 ≤ q ∧ q ≤ 24 ∧ ∃ a : ℕ,
        ∀ i : Fin 8, q ≤ 9 * ((a * w i) % q) ∧ 9 * ((a * w i) % q) ≤ 8 * q
    · obtain ⟨q, hq1, _, a, ha⟩ := hsmall
      exact hrat 8 w a q (by omega) ha
    · have hcov : ∀ q : ℕ, 1 ≤ q → q ≤ 24 → ∀ a : ℕ,
          ∃ i : Fin 8, 9 * ((a * w i) % q) < q ∨ 8 * q < 9 * ((a * w i) % q) := by
        intro q hq1 hq24 a
        by_contra hno
        apply hsmall
        refine ⟨q, hq1, hq24, a, fun i => ?_⟩
        by_contra hbad
        apply hno
        exact ⟨i, by omega⟩
      have hcap : (Finset.univ.filter fun i : Fin 8 => 2 ∣ w i).card ≤ 6 :=
        heven 8 (by decide) w herase
      have hch : (Nat.choose (8 + 1) 2) ^ (8 - 1) = 36 ^ 7 := by
        rw [show Nat.choose (8 + 1) 2 = 36 by decide]
      rw [hch] at hsum
      have hbd : (∑ i : Fin 8, w i) + 247 ≤ 36 ^ 7 := by
        have hstep := hlin 8 (by decide) w hpos
        have h247 : 2 ^ 8 - 1 - 8 = 247 := by norm_num
        omega
      obtain ⟨a, q, hq, ha⟩ := h2 w hpos hmono hgcd herase hdvd hq3 hq7 hlac hsum hcap hbd hcov
      exact hrat 8 w a q hq ha
  · by_cases hsmall : ∃ q : ℕ, 1 ≤ q ∧ q ≤ 24 ∧ ∃ a : ℕ,
        ∀ i : Fin 9, q ≤ 10 * ((a * w i) % q) ∧ 10 * ((a * w i) % q) ≤ 9 * q
    · obtain ⟨q, hq1, _, a, ha⟩ := hsmall
      exact hrat 9 w a q (by omega) ha
    · have hcov : ∀ q : ℕ, 1 ≤ q → q ≤ 24 → ∀ a : ℕ,
          ∃ i : Fin 9, 10 * ((a * w i) % q) < q ∨ 9 * q < 10 * ((a * w i) % q) := by
        intro q hq1 hq24 a
        by_contra hno
        apply hsmall
        refine ⟨q, hq1, hq24, a, fun i => ?_⟩
        by_contra hbad
        apply hno
        exact ⟨i, by omega⟩
      have hcap : (Finset.univ.filter fun i : Fin 9 => 2 ∣ w i).card ≤ 7 :=
        heven 9 (by decide) w herase
      have hch : (Nat.choose (9 + 1) 2) ^ (9 - 1) = 45 ^ 8 := by
        rw [show Nat.choose (9 + 1) 2 = 45 by decide]
      rw [hch] at hsum
      have hbd : (∑ i : Fin 9, w i) + 502 ≤ 45 ^ 8 := by
        have hstep := hlin 9 (by decide) w hpos
        have h502 : 2 ^ 9 - 1 - 9 = 502 := by norm_num
        omega
      obtain ⟨a, q, hq, ha⟩ := h3 w hpos hmono hgcd herase hdvd hq3 hq7 hlac hsum hcap hbd hcov
      exact hrat 9 w a q hq ha

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1
