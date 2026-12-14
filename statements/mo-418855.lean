import Mathlib

/-!
# Stability of successive minima on the space of unimodular lattices
Source: https://mathoverflow.net/questions/418855

The asker wants to know whether `|λ_i(gℤ^d) - λ_i(hℤ^d)| ≤ C_d dist(gΓ,hΓ)` or the logarithmic version
`|log λ_i(gℤ^d) - log λ_i(hℤ^d)| ≤ C_d dist(gΓ,hΓ)` holds, for `g, h ∈ SL_d(ℝ)`, `Γ = SL_d(ℤ)`.

The Riemannian distance on the manifold `G/Γ` is induced by a right-invariant Riemannian metric on `G`,
`dist(gΓ,hΓ) = inf_γ d(g, hγ) = inf_γ |g (hγ)⁻¹|`.  For such a metric `|x| ≥ c_d * log max(‖x‖, ‖x⁻¹‖)`
(operator norms), so it dominates (up to the constant) the explicit quantity `rho` below:
`rho g h = inf_γ log max(‖g (hγ)⁻¹‖, ‖(g (hγ)⁻¹)⁻¹‖)`.

`succMin d L i` is the `i`-th successive minimum of a lattice `L` in Euclidean space (infimum of the radii of balls
centred at the origin containing `i` linearly independent lattice vectors).

Claim.  (1) The logarithmic inequality holds with constant `1` against `rho`, for every `i` and every `d`.
(2) The non-logarithmic inequality is false: for `i = d` the difference `|λ_d(g) - λ_d(h)|` is not bounded by
any constant times `rho` (even though `rho` stays bounded along the family), because `λ_d` is unbounded in the cusp.
-/

namespace OMA.S_mo_418855

open Matrix

/-- The lattice `g ℤ^d` inside Euclidean space `ℝ^d`. -/
def lattice (d : ℕ) (g : Matrix (Fin d) (Fin d) ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ n : Fin d → ℤ, x = WithLp.toLp 2 (g.mulVec (fun j => (n j : ℝ)))}

/-- The `i`-th successive minimum of a set `L`: the infimum of the radii `r` such that the closed ball of
radius `r` about the origin contains `i` linearly independent vectors of `L`. -/
noncomputable def succMin (d : ℕ) (L : Set (EuclideanSpace ℝ (Fin d))) (i : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin i → EuclideanSpace ℝ (Fin d),
    (∀ j, v j ∈ L) ∧ LinearIndependent ℝ v ∧ ∀ j, ‖v j‖ ≤ r}

/-- `log max(‖x‖, ‖x⁻¹‖)` with the operator norm for the Euclidean norm. -/
noncomputable def distortion (d : ℕ) (x : SpecialLinearGroup (Fin d) ℝ) : ℝ :=
  Real.log (max ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (x : Matrix (Fin d) (Fin d) ℝ)‖
    ‖toEuclideanCLM (n := Fin d) (𝕜 := ℝ) ((x⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)‖)

/-- The distance-like quantity `inf_{γ ∈ SL_d(ℤ)} log max(‖g (hγ)⁻¹‖, ‖(g (hγ)⁻¹)⁻¹‖)` between the points
`gΓ` and `hΓ` of `SL_d(ℝ)/SL_d(ℤ)`. -/
noncomputable def rho (d : ℕ) (g h : SpecialLinearGroup (Fin d) ℝ) : ℝ :=
  ⨅ γ : SpecialLinearGroup (Fin d) ℤ,
    distortion d (g * (h * SpecialLinearGroup.map (Int.castRingHom ℝ) γ)⁻¹)

theorem main :
    (∀ (d i : ℕ), 1 ≤ i → i ≤ d → ∀ g h : SpecialLinearGroup (Fin d) ℝ,
      |Real.log (succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) i)
        - Real.log (succMin d (lattice d (h : Matrix (Fin d) (Fin d) ℝ)) i)| ≤ rho d g h) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ C : ℝ, ∃ g h : SpecialLinearGroup (Fin d) ℝ,
      C * rho d g h < |succMin d (lattice d (g : Matrix (Fin d) (Fin d) ℝ)) d
        - succMin d (lattice d (h : Matrix (Fin d) (Fin d) ℝ)) d|) := by
  sorry

end OMA.S_mo_418855
