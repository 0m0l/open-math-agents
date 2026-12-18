import Mathlib

/-!
Source: https://mathoverflow.net/questions/160383

Formalizes the two explicit growth-rate claims and the existence assertion
for the two example families in question 3. For fixed positive parameters
A and λ, and each θ in [0,1], let k be the nearest integer to nθ, with ties
rounded up. The normalized log of the k-th intrinsic volume converges to
H(θ) + θ log(2A) for the cube of side 2A, and to
H(θ) + (θ/2) log(2πeλ) + ((1-θ)/2) log(1-θ) for the Euclidean ball of
radius √(λn). Here H is binary entropy with 0 log 0 interpreted as zero.

The definitions use the closed forms of the intrinsic volumes for these
two families in the Steiner normalization. For the cube the coefficient
is (n choose k) times the side length to the power k. For a ball of radius
r the parallel volume is κₙ(r+t)ⁿ, so the intrinsic volume is its
t^(n-k) coefficient divided by κ_(n-k), where κ is the unit ball volume.
-/

namespace OMA.S_mo_160383

noncomputable def index (n : ℕ) (θ : ℝ) : ℕ :=
  ⌊(n : ℝ) * θ + 1 / 2⌋₊

noncomputable def entropy (θ : ℝ) : ℝ :=
  -θ * Real.log θ - (1 - θ) * Real.log (1 - θ)

noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  (Real.sqrt Real.pi) ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

noncomputable def cubeVolume (A : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (2 * A) ^ k

noncomputable def ballVolume (lam : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (unitBallVolume n / unitBallVolume (n - k)) *
    (Real.sqrt (lam * n)) ^ k

theorem main : ∀ A lam θ : ℝ, 0 < A → 0 < lam → 0 ≤ θ → θ ≤ 1 →
    Filter.Tendsto (fun n : ℕ => Real.log (cubeVolume A n (index n θ)) / n)
      Filter.atTop (nhds (entropy θ + θ * Real.log (2 * A))) ∧
    Filter.Tendsto (fun n : ℕ => Real.log (ballVolume lam n (index n θ)) / n)
      Filter.atTop (nhds (entropy θ + θ / 2 * Real.log (2 * Real.pi * Real.exp 1 * lam) +
        (1 - θ) / 2 * Real.log (1 - θ))) := by
  sorry

end OMA.S_mo_160383
