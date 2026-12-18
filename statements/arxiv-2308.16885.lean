import Mathlib

/-! James Davies, “Chromatic number of spacetime”, Conjecture 6 (version 3).
https://arxiv.org/html/2308.16885v3#S1
Credit: @JohnnyHBomb -/

namespace OMA.S_arxiv_2308_16885

/-- Upper density in the centered integer squares of radius R. -/
noncomputable def upperDensity (A : Set (ℤ × ℤ)) : ℝ :=
  Filter.limsup (fun R : ℕ =>
    let side := Finset.Icc (-(R : ℤ)) (R : ℤ)
    (((A ∩ (side.product side : Set (ℤ × ℤ))).ncard : ℝ) / (2 * (R : ℝ) + 1)^2))
    Filter.atTop

theorem main : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧
    ∀ A : Set (ℤ × ℤ), ε < upperDensity A →
      ∃ p ∈ A, ∃ q ∈ A, (p.1 - q.1)^2 - (p.2 - q.2)^2 = (d : ℤ)^2 := by
  sorry

end OMA.S_arxiv_2308_16885
