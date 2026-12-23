import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1

/-!
@tushargupta-hy developed the special-leaf sieve. @tharunekam computed the four
exact intervals, for @VestigeClub's reduction of Khai-Hoan Nguyen-Dang's counterexample.
-/

open Finset ArithmeticFunction

namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1

/-- Value of the first clipped special-leaf sum. -/
def H1 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 4718592 = (-385654186178 : ℤ)

/-- Change of the clipped special-leaf sum across the next interval. -/
def H2 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 26214400 = part 4718592 + (-407963511100 : ℤ)

/-- Change of the clipped special-leaf sum across the next interval. -/
def H3 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 226492416 = part 26214400 + (-541386292571 : ℤ)

/-- Contribution from the third clipping point through the full special-leaf sum. -/
def H4 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  let inner : ℕ → ℤ := fun p =>
    ∑ j ∈ (Icc 1 31110).filter
        (fun j => Squarefree j ∧ ∀ q ∈ j.primeFactors, p < q ∧ q < 31110 + 1),
      if 31110 < j * p then
        moebius j * (((Icc 1 (30110134441897 / (j * p))).filter
          (fun t => ∀ m < p, 2 ≤ m → ¬ m ∣ t)).card : ℤ)
      else 0
  (∑ p ∈ (Ico 17 2343).filter Nat.Prime, inner p) = part 226492416 + (-77019792477 : ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (31110 / p + 1) (31110 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((30110134441897 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 2343).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  let inner : ℕ → ℤ := fun p =>
    ∑ j ∈ (Icc 1 31110).filter
        (fun j => Squarefree j ∧ ∀ q ∈ j.primeFactors, p < q ∧ q < 31110 + 1),
      if 31110 < j * p then
        moebius j * (((Icc 1 (30110134441897 / (j * p))).filter
          (fun t => ∀ m < p, 2 ≤ m → ¬ m ∣ t)).card : ℤ)
      else 0
  change part 4718592 = (-385654186178 : ℤ) at h1
  change part 26214400 = part 4718592 + (-407963511100 : ℤ) at h2
  change part 226492416 = part 26214400 + (-541386292571 : ℤ) at h3
  change (∑ p ∈ (Ico 17 2343).filter Nat.Prime, inner p) = part 226492416 + (-77019792477 : ℤ) at h4
  change (∑ p ∈ (Ico 17 2343).filter Nat.Prime, inner p) % 70368744177663 = 68956720395337
  rw [h4, h3, h2, h1] <;> decide

end OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1
