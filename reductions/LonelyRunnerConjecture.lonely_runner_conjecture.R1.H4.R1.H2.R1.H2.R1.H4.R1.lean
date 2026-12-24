import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H2.R1.H4.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H2.R1.H4
-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1.lean (sieve statements)

/-!
# The sieve mod `10 p` for the primes 293..379, in two groups

The step is one finite statement per prime. Its 11 primes need about 40 minutes of kernel time, more than one file may use, so they are
split into the two groups of the ten-runner reduction of the other branch.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1_H4_R1

/-- Prime sieve mod `10 * p` for the 6 primes 293..337: for every normalized residue pattern `a`
(`a 0 = 1`, monotone, at most `p / 2`) and every lift `y` with the divisor counts of a counterexample, some time
`s / (10 * p)` keeps all nine runners in the window `[1/10, 9/10]`. -/
def H1 : Prop :=
  ∀ p ∈ ({293, 307, 311, 313, 317, 337} : Finset ℕ),
    ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
    ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 9, 10 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 9,
        p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p

/-- Prime sieve mod `10 * p` for the 5 primes 347..379: for every normalized residue pattern `a`
(`a 0 = 1`, monotone, at most `p / 2`) and every lift `y` with the divisor counts of a counterexample, some time
`s / (10 * p)` keeps all nine runners in the window `[1/10, 9/10]`. -/
def H2 : Prop :=
  ∀ p ∈ ({347, 349, 359, 367, 379} : Finset ℕ),
    ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
    ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 9, 10 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 9,
        p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact h1 _ (by decide)
    | exact h2 _ (by decide)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H2_R1_H4_R1
