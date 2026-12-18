import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1

/-! Standalone local Goldbach H1 proof material. -/

section
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3
open Finset ArithmeticFunction
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    D < 1048576 →
      1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
def H2 : Prop :=
  ∀ x : ℝ, 11815 ≤ x →
    |∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) / (d : ℝ)| ≤ 0.03 / Real.log x
def H3 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    1048576 ≤ D →
    (∀ x : ℝ, 11815 ≤ x → x ≤ D →
      |∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ) / (d : ℝ)| ≤ 0.03 / Real.log x) →
    1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 := by
  intro small scalar transfer n hn he
  by_cases lo : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < 1048576
  · exact small n hn he lo
  · exact transfer n hn he (by omega) (fun x hx _ => scalar x hx)
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3
end
