import Mathlib

/-!
# Domain of Friedrichs extension of -∂²_r + m r⁻² : L²(0, ∞) → L²(0, ∞)

Source: https://mathoverflow.net/questions/413854
Credit: @kent234535

Consider the differential operator `A = -∂²_r + m r⁻²` on `(0, ∞)` with `m ≥ -1/4`,
and let `t_+ = (1 + √(1 + 4m)) / 2`. Given `χ ∈ C^∞((0, ∞); [0, 1])` identically `1`
on `(0, 1]` and vanishing near infinity, the question asks to show there exists a sequence
`u_n ∈ C^∞_0(0, ∞)` such that
  `‖u_n - χ r^{t_+}‖_{L²}^2 + ⟨u_n - χ r^{t_+}, A(u_n - χ r^{t_+})⟩_{L²} → 0`
as `n → ∞`.
-/

namespace OMA.S_mo_413854

open MeasureTheory Filter

/-- The larger root `t_+ = (1 + √(1 + 4m)) / 2` of `t(t - 1) = m`. -/
noncomputable def tPlus (m : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * m)) / 2

/-- The differential operator `A v (r) = -v''(r) + m r⁻² v(r)` on `(0, ∞)`. -/
noncomputable def opA (m : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv v) r + m / r ^ 2 * v r

theorem main :
    ∀ (m : ℝ), -(1 / 4 : ℝ) ≤ m →
      ∀ (χ : ℝ → ℝ),
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ (Set.Ioi 0) →
        (∀ r ∈ Set.Ioi (0 : ℝ), χ r ∈ Set.Icc (0 : ℝ) 1) →
        (∀ r ∈ Set.Ioc (0 : ℝ) 1, χ r = 1) →
        (∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r → χ r = 0) →
        ∃ u : ℕ → ℝ → ℝ,
          (∀ n : ℕ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u n) (Set.Ioi 0)) ∧
          (∀ n : ℕ, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
            ∀ r ∈ Set.Ioi (0 : ℝ), (r < a ∨ b < r) → u n r = 0) ∧
          (∀ n : ℕ,
            let w := fun r => u n r - χ r * r ^ tPlus m
            IntegrableOn (fun r => w r ^ 2) (Set.Ioi 0) ∧
            IntegrableOn (fun r => w r * opA m w r) (Set.Ioi 0)) ∧
          Tendsto (fun n =>
            let w := fun r => u n r - χ r * r ^ tPlus m
            (∫ r in Set.Ioi (0 : ℝ), w r ^ 2) +
              ∫ r in Set.Ioi (0 : ℝ), w r * opA m w r)
            atTop (nhds 0) := by
  sorry

end OMA.S_mo_413854
