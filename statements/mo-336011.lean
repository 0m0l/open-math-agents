import Mathlib

open Set

namespace OMA.S_mo_336011

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def heightMin (h : ℝ → ℝ) (u v : ℝ) : ℝ :=
  sInf (h '' Icc u v)

/-- The pointwise formulas in Definition 3.4 of Lakshmibai, Littelmann and
Magyar, restricted to the branch where the respective root operator is defined.
In Littelmann's cutting description, the suffix minimum is constant on
height excursions that return to their starting level. On an increasing
piece selected for reflection it tracks the height itself. Subtracting
the increase times the root reflects that piece and translates the
subsequent pieces. The raising operator uses the decreasing prefix
minimum. Each formula is used only when its root operator is defined. -/
noncomputable def lower (c : V →ₗ[ℝ] ℝ) (α : V) (p : ℝ → V) (t : ℝ) : V :=
  p t - min 1 (heightMin (c ∘ p) t 1 - heightMin (c ∘ p) 0 1) • α

noncomputable def raise (c : V →ₗ[ℝ] ℝ) (α : V) (p : ℝ → V) (t : ℝ) : V :=
  p t + max 0 (1 + heightMin (c ∘ p) 0 1 - heightMin (c ∘ p) 0 t) • α

noncomputable def reflect (c : V →ₗ[ℝ] ℝ) (α : V) (z : ℤ) (p : ℝ → V) : ℝ → V :=
  if 0 ≤ z then (lower c α)^[z.natAbs] p else (raise c α)^[z.natAbs] p

noncomputable def correction (z : ℤ) (m future past : ℝ) : ℝ :=
  if 0 ≤ z then -min (z : ℝ) (future - m) else max 0 (-(z : ℝ) + m - past)

noncomputable def dogleg (lam μ : V) (t : ℝ) : V :=
  min 1 (2*t) • lam + max 0 (2*t - 1) • μ

noncomputable def dogHeight (a b t : ℝ) : ℝ :=
  min 1 (2*t) * a + max 0 (2*t - 1) * b

/-- On a dogleg one takes the minimum of the two interval endpoints and,
when the interval contains the bend, the height at the bend. -/
noncomputable def dogMin (a b u v : ℝ) : ℝ :=
  min (dogHeight a b u) (min (dogHeight a b v)
    (if u ≤ 1/2 ∧ 1/2 ≤ v then a else dogHeight a b v))

/-- For each simple root, the reflection of a general integral path is a
displacement parallel to that root, computed from the future or past minimum
of the original coroot height. Apply this formula in the order of the simple
reflections acting on the path to evaluate a Weyl group element. For the
two-segment path, every minimum is a minimum of explicit vertex heights.
The first clause also checks that every root-operator step used is defined. -/
theorem main :
    (∀ (c : V →ₗ[ℝ] ℝ) (α : V) (p : ℝ → V) (z : ℤ),
      c α = 2 → p 0 = 0 → Continuous (c ∘ p) → c (p 1) = (z : ℝ) →
      (∀ j : ℕ, j < z.natAbs →
        if 0 ≤ z then
          1 ≤ c (((lower c α)^[j] p) 1) -
            heightMin (c ∘ ((lower c α)^[j] p)) 0 1
        else heightMin (c ∘ ((raise c α)^[j] p)) 0 1 ≤ -1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        reflect c α z p t =
          p t + correction z (heightMin (c ∘ p) 0 1)
            (heightMin (c ∘ p) t 1) (heightMin (c ∘ p) 0 t) • α) ∧
    (∀ (c : V →ₗ[ℝ] ℝ) (α lam μ : V) (z : ℤ),
      c α = 2 → c lam + c μ = (z : ℝ) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        reflect c α z (dogleg lam μ) t =
          dogleg lam μ t + correction z (dogMin (c lam) (c μ) 0 1)
            (dogMin (c lam) (c μ) t 1) (dogMin (c lam) (c μ) 0 t) • α) := by
  sorry

end OMA.S_mo_336011
