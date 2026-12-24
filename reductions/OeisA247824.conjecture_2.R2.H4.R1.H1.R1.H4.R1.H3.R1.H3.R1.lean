import OMAReductions.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1

/-!
@tushargupta-hy developed the special-leaf sieve. @tharunekam computed the four
exact intervals, for @VestigeClub's reduction of Khai-Hoan Nguyen-Dang's counterexample.
-/

open Finset ArithmeticFunction

namespace OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1

/-- Value of the first clipped special-leaf sum. -/
def H1 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (22301 / p + 1) (22301 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((11092009835083 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 1825).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 2686976 = (-145653356864 : ℤ)

/-- Change of the clipped special-leaf sum across the next interval. -/
def H2 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (22301 / p + 1) (22301 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((11092009835083 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 1825).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 9043968 = part 2686976 + (-107354603489 : ℤ)

/-- Change of the clipped special-leaf sum across the next interval. -/
def H3 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (22301 / p + 1) (22301 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((11092009835083 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 1825).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  part 62914560 = part 9043968 + (-196139578515 : ℤ)

/-- Contribution from the third clipping point through the full special-leaf sum. -/
def H4 : Prop :=
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (22301 / p + 1) (22301 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((11092009835083 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 1825).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  let inner : ℕ → ℤ := fun p =>
    ∑ j ∈ (Icc 1 22301).filter
        (fun j => Squarefree j ∧ ∀ q ∈ j.primeFactors, p < q ∧ q < 22301 + 1),
      if 22301 < j * p then
        moebius j * (((Icc 1 (11092009835083 / (j * p))).filter
          (fun t => ∀ m < p, 2 ≤ m → ¬ m ∣ t)).card : ℤ)
      else 0
  (∑ p ∈ (Ico 17 1825).filter Nat.Prime, inner p) = part 62914560 + (-79344971941 : ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  let part : ℕ → ℤ := fun a =>
    let signed : ℕ → ℤ → ℕ := fun p z =>
      ∑ j ∈ (Ico (22301 / p + 1) (22301 + 1)).filter
          (fun j => (Squarefree j ∧ moebius j = z) ∧ ∀ q ∈ j.primeFactors, p < q),
        ((range (min ((11092009835083 / p / j + 1) / 2) a)).filter
          (fun i => ∀ m < p, 2 ≤ m → ¬ m ∣ (2 * i + 1))).card
    ∑ p ∈ (Ico 17 1825).filter Nat.Prime, ((signed p 1 : ℤ) - signed p (-1))
  let inner : ℕ → ℤ := fun p =>
    ∑ j ∈ (Icc 1 22301).filter
        (fun j => Squarefree j ∧ ∀ q ∈ j.primeFactors, p < q ∧ q < 22301 + 1),
      if 22301 < j * p then
        moebius j * (((Icc 1 (11092009835083 / (j * p))).filter
          (fun t => ∀ m < p, 2 ≤ m → ¬ m ∣ t)).card : ℤ)
      else 0
  change part 2686976 = (-145653356864 : ℤ) at h1
  change part 9043968 = part 2686976 + (-107354603489 : ℤ) at h2
  change part 62914560 = part 9043968 + (-196139578515 : ℤ) at h3
  change (∑ p ∈ (Ico 17 1825).filter Nat.Prime, inner p) = part 62914560 + (-79344971941 : ℤ) at h4
  change (∑ p ∈ (Ico 17 1825).filter Nat.Prime, inner p) % 70368744177663 = 69840251666854
  rw [h4, h3, h2, h1] <;> decide

end OMA.R_OeisA247824_conjecture_2_R2_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
