import FormalConjectures.GreensOpenProblems.«87»

/-! Split Green 87 asymptotic into p 0 ≤ 1 (H1) and 1 < p 0 (H2). -/
namespace OMA.R_Green87_green_87_asymptotic_R1

open Green87 Filter Asymptotics
open scoped Topology

def H1 : Prop :=
  ∀ p : ℕ → ℝ, p 0 ≤ 1 → (∀ k, Tendsto (fun n ↦ i n k) atTop (𝓝 (p k))) →
    ∃ C : ℝ, 0 < C ∧
      p ~[atTop] fun k : ℕ ↦ C * (k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ))

def H2 : Prop :=
  ∀ p : ℕ → ℝ, 1 < p 0 → (∀ k, Tendsto (fun n ↦ i n k) atTop (𝓝 (p k))) →
    ∃ C : ℝ, 0 < C ∧
      p ~[atTop] fun k : ℕ ↦ C * (k : ℝ) ^ (-δ) * (Real.log k) ^ (-(3 / 2 : ℝ))

theorem main : H1 → H2 → type_of% @Green87.green_87.asymptotic := by
  intro h1 h2 p hp
  rcases le_or_gt (p 0) 1 with hle | hgt
  · exact h1 p hle hp
  · exact h2 p hgt hp

end OMA.R_Green87_green_87_asymptotic_R1
