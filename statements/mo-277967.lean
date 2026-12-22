import Mathlib

/-!
# A power-of-n bound for the first zero of a sine sum

Source: https://mathoverflow.net/questions/277967
Credit: @MBMMurad

For a₁, ..., aₙ ∈ [0, 1] and ω₁, ..., ωₙ > 0 with a₁ = ω₁ = 1, let T be the first t > 0 with
f(t) = ∑ aᵢ sin(ωᵢ t) = 0, and let Zₙ be the supremum of T over all such parameters. The asker
asks for the rough asymptotics of Zₙ, "e.g., can we find an upper bound which is a power of n?";
the post gives Zₙ ≥ cn, and a comment says the asker believes Zₙ grows linearly. We state the
positive answer to the explicit question: Zₙ ≤ C·n^p for some constants C, p.

Conventions: the n + 1 ≥ 1 terms are indexed by `Fin (n + 1)`, the normalized term being index 0.
"T ≤ bound" is stated as: f has a zero in (0, bound]. This avoids defining T and Zₙ (a zero always
exists for these sums, but that is not assumed here).
-/

namespace OMA.S_mo_277967

/-- `f(t) = ∑ aᵢ sin(ωᵢ t)`. -/
noncomputable def sineSum {n : ℕ} (a ω : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, a i * Real.sin (ω i * t)

/-- aᵢ ∈ [0, 1], ωᵢ > 0, and a₁ = ω₁ = 1 (index 0 here). -/
def Normalized {n : ℕ} (a ω : Fin (n + 1) → ℝ) : Prop :=
  a 0 = 1 ∧ ω 0 = 1 ∧ (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ ∀ i, 0 < ω i

/-- Some C, p bound the first positive zero of every normalized sum with n + 1 terms by
C (n + 1)^p. -/
theorem main : ∃ C p : ℝ, 0 < C ∧
    ∀ n : ℕ, ∀ a ω : Fin (n + 1) → ℝ, Normalized a ω →
      ∃ t : ℝ, 0 < t ∧ t ≤ C * ((n + 1 : ℕ) : ℝ) ^ p ∧ sineSum a ω t = 0 := by
  sorry

end OMA.S_mo_277967
