import Mathlib

/-!
# Fractional parts and Behrend's construction

Source: https://mathoverflow.net/questions/443137
Credit: Sudharsan Rajendiran

For θ in the torus T^D = ℝ^D / ℤ^D let ‖x‖ be the smallest δ ≥ 0 with x ∈ [-δ, δ]^D + ℤ^D, i.e. the
maximum over the coordinates of the distance to the nearest integer. Put
F_θ(N) = #{n ∈ {1, …, N} : ‖nθ‖ < 1/4}, δ_θ(N) = min_{1 ≤ n ≤ N} ‖nθ‖,
σ_D(N) = max_θ √(δ_θ(N)) F_θ(N) and σ(N) = max_D σ_D(N)/D.
The asker states that it would be very nice to show σ(N) ≤ N exp(-c √(log N)) for some absolute
constant c > 0 (and believes the stronger bound for every σ_D(N) also holds). We state the bound
for σ(N), which is the question's stated target.

Formalisation conventions: θ ranges over `Fin D → ℝ` (all quantities are ℤ^D-periodic, so this is the
same as ranging over the torus); ‖x‖ is the supremum over coordinates j of |x j - round (x j)|; the
maxima are written as suprema (all terms are bounded by N); D ranges over the positive integers,
written as D + 1 with D : ℕ.
-/

namespace OMA.S_mo_443137

/-- The sup-distance of x ∈ ℝ^D to the lattice ℤ^D. -/
noncomputable def torusNorm {D : ℕ} (x : Fin D → ℝ) : ℝ :=
  ⨆ j : Fin D, |x j - (round (x j) : ℝ)|

open Classical in
/-- F_θ(N): the number of n in {1, …, N} with ‖nθ‖ < 1/4. -/
noncomputable def bigF {D : ℕ} (θ : Fin D → ℝ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n : ℕ => torusNorm (fun j => (n : ℝ) * θ j) < 1 / 4)).card

/-- δ_θ(N): the minimum of ‖nθ‖ over n in {1, …, N}. -/
noncomputable def smallDelta {D : ℕ} (θ : Fin D → ℝ) (N : ℕ) : ℝ :=
  ⨅ n : {n : ℕ // n ∈ Finset.Icc 1 N}, torusNorm (fun j => ((n : ℕ) : ℝ) * θ j)

/-- σ_D(N) = max over θ of √(δ_θ(N)) F_θ(N). -/
noncomputable def sigmaD (D N : ℕ) : ℝ :=
  ⨆ θ : Fin D → ℝ, Real.sqrt (smallDelta θ N) * (bigF θ N : ℝ)

/-- σ(N) = max over D ≥ 1 of σ_D(N) / D. -/
noncomputable def sigma (N : ℕ) : ℝ :=
  ⨆ D : ℕ, sigmaD (D + 1) N / ((D + 1 : ℕ) : ℝ)

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      sigma N ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log N)) := by
  sorry

end OMA.S_mo_443137
