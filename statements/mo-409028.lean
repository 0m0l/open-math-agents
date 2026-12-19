import Mathlib

/-!
# Trigonometry and plane geometry

Source: https://mathoverflow.net/questions/409028
Credit: @zarnab222-dev

The question recalls two conditional trigonometric identities: with
f_3 = sum over odd n >= 3 of (-1)^((n-3)/2) (n-1) sum over |A| = n of prod_{i in A} sin(theta_i)
times the cosine factors of the indices outside A, and f_2 the same with even n >= 2 and weight
(-1)^((n-2)/2) n, If sum_i theta_i = half-circle then f_3 = (1/2) sum_i sin(2 theta_i) (area),
and f_2 = sum_i sin^2(theta_i) (what?). Stated here: both identities, for every finite number N
of angles theta_0, ..., theta_(N-1) with sum pi. The factor over the indices outside A is read as
the product of their cosines: the source says each term has finitely many sine factors and
cofinitely many cosine factors (a literal sum would make the n = N term vanish and the identity
false already for N = 3).
-/

namespace OMA.S_mo_409028

/-- `prod_{i in A} sin(θ i) * prod_{i not in A} cos(θ i)`. -/
noncomputable def P {N : ℕ} (θ : Fin N → ℝ) (A : Finset (Fin N)) : ℝ :=
  (∏ i ∈ A, Real.sin (θ i)) * ∏ i ∈ Aᶜ, Real.cos (θ i)

/-- The function `f_3` of the question. -/
noncomputable def f3 {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun A => Odd A.card ∧ 3 ≤ A.card),
    (-1 : ℝ) ^ ((A.card - 3) / 2) * ((A.card : ℝ) - 1) * P θ A

/-- The function `f_2` of the question. -/
noncomputable def f2 {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun A => Even A.card ∧ 2 ≤ A.card),
    (-1 : ℝ) ^ ((A.card - 2) / 2) * (A.card : ℝ) * P θ A

theorem main : ∀ (N : ℕ) (θ : Fin N → ℝ), ∑ i, θ i = Real.pi →
    f3 θ = (1 / 2) * ∑ i, Real.sin (2 * θ i) ∧ f2 θ = ∑ i, Real.sin (θ i) ^ 2 := by
  sorry

end OMA.S_mo_409028
