import OMAStatements.S_mo_152929

-- Reduction mo-152929.R1 of On the multiplicative order of 2 mod primes II
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 for mo-152929 (positive and finite liminf of the density over the order)

Under the assumption that the natural density `density κ` of primes with order of `2` below
`κ p` exists for every `κ` in `(0, 1)`, the target asks two things about the liminf `α` of
`density κ / κ` as `κ` tends to `0` from above: it is positive, and it is finite. The two
claims are independent, so the target splits into them.

* H1: the liminf is finite (not `+∞`): the densities do not blow up too fast near `0`. This
  needs uniform control of the index distribution (known under GRH for Dedekind zeta functions).
* H2: the liminf is positive: the densities do not vanish too fast near `0`. This needs Chebotarev
  density for the Kummer fields `ℚ(ζ_d, 2 ^ (1/d))`.

The liminf is written out in both hypotheses; it is the same expression as in the target.
-/

namespace OMA.R_mo_152929_R1

open OMA.S_mo_152929 Filter

/-- Finiteness: the liminf of `density κ / κ` at `0⁺` is finite. -/
def H1 : Prop :=
  ∀ density : ℝ → ℝ,
    (∀ κ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (proportion κ) atTop (nhds (density κ))) →
    Filter.liminf (fun κ => ENNReal.ofReal (density κ / κ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) < ⊤

/-- Positivity: the liminf of `density κ / κ` at `0⁺` is strictly positive. -/
def H2 : Prop :=
  ∀ density : ℝ → ℝ,
    (∀ κ ∈ Set.Ioo (0 : ℝ) 1, Tendsto (proportion κ) atTop (nhds (density κ))) →
    0 < Filter.liminf (fun κ => ENNReal.ofReal (density κ / κ)) (nhdsWithin (0 : ℝ) (Set.Ioi 0))

theorem main : H1 → H2 → type_of% @OMA.S_mo_152929.main := by
  intro h1 h2 density hdensity
  exact ⟨h2 density hdensity, h1 density hdensity⟩

end OMA.R_mo_152929_R1
