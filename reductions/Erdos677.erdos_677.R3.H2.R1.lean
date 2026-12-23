import OMAReductions.R_Erdos677_erdos_677_R3

-- Reduction Erdos677.erdos_677.R3.H2.R1 of step Erdos677.erdos_677.R3.H2
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-tier1-v3
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (defect-ratio form, `¬ a ∣ b`): split by length `k`

This reduction splits `Erdos677.erdos_677.R3.H2` into the three small fixed lengths
`k = 3`, `k = 4`, `k = 5` and the uniform tail `k ≥ 6`, preserving all definitions and hypotheses.
-/

namespace OMA.R_Erdos677_erdos_677_R3_H2_R1

open Finset

/-- Length `k = 3` case. -/
def H1 : Prop :=
  ∀ d r : ℕ, 3 ≤ d →
    let t := lcmInterval 0 2
    let a := ∏ i ∈ range 3, (r + i + 1).gcd (lcmInterval 0 i)
    let b := ∏ i ∈ range 3, ((r + d) % t + i + 1).gcd (lcmInterval 0 i)
    let u := Nat.findGreatest (fun x : ℕ => b * x ^ 3 ≤ a * (x + d) ^ 3) (b * 3 * d / (b - a)) - 1
    let n := u - ((u - r) % t)
    r < t → a < b → ¬ a ∣ b → n % t = r → u + 1 < n + 3 →
      a * (n + d + 1).ascFactorial 3 ≠ b * (n + 1).ascFactorial 3

/-- Length `k = 4` case. -/
def H2 : Prop :=
  ∀ d r : ℕ, 4 ≤ d →
    let t := lcmInterval 0 3
    let a := ∏ i ∈ range 4, (r + i + 1).gcd (lcmInterval 0 i)
    let b := ∏ i ∈ range 4, ((r + d) % t + i + 1).gcd (lcmInterval 0 i)
    let u := Nat.findGreatest (fun x : ℕ => b * x ^ 4 ≤ a * (x + d) ^ 4) (b * 4 * d / (b - a)) - 1
    let n := u - ((u - r) % t)
    r < t → a < b → ¬ a ∣ b → n % t = r → u + 1 < n + 4 →
      a * (n + d + 1).ascFactorial 4 ≠ b * (n + 1).ascFactorial 4

/-- Length `k = 5` case. -/
def H3 : Prop :=
  ∀ d r : ℕ, 5 ≤ d →
    let t := lcmInterval 0 4
    let a := ∏ i ∈ range 5, (r + i + 1).gcd (lcmInterval 0 i)
    let b := ∏ i ∈ range 5, ((r + d) % t + i + 1).gcd (lcmInterval 0 i)
    let u := Nat.findGreatest (fun x : ℕ => b * x ^ 5 ≤ a * (x + d) ^ 5) (b * 5 * d / (b - a)) - 1
    let n := u - ((u - r) % t)
    r < t → a < b → ¬ a ∣ b → n % t = r → u + 1 < n + 5 →
      a * (n + d + 1).ascFactorial 5 ≠ b * (n + 1).ascFactorial 5

/-- Uniform tail `k ≥ 6`. -/
def H4 : Prop :=
  ∀ k d r : ℕ, 6 ≤ k → k ≤ d →
    let t := lcmInterval 0 (k - 1)
    let a := ∏ i ∈ range k, (r + i + 1).gcd (lcmInterval 0 i)
    let b := ∏ i ∈ range k, ((r + d) % t + i + 1).gcd (lcmInterval 0 i)
    let u := Nat.findGreatest (fun x : ℕ => b * x ^ k ≤ a * (x + d) ^ k) (b * k * d / (b - a)) - 1
    let n := u - ((u - r) % t)
    r < t → a < b → ¬ a ∣ b → n % t = r → u + 1 < n + k →
      a * (n + d + 1).ascFactorial k ≠ b * (n + 1).ascFactorial k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R3.H2 := by
  intro h1 h2 h3 h4 k d r hk hd t a b u n hr hab hdiv hmod hu
  by_cases h3' : k = 3
  · subst h3'; exact h1 d r hd hr hab hdiv hmod hu
  · by_cases h4' : k = 4
    · subst h4'; exact h2 d r hd hr hab hdiv hmod hu
    · by_cases h5' : k = 5
      · subst h5'; exact h3 d r hd hr hab hdiv hmod hu
      · exact h4 k d r (by omega) hd hr hab hdiv hmod hu

end OMA.R_Erdos677_erdos_677_R3_H2_R1
