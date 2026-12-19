import Mathlib

/-!
# Generic closedness of periodic Navier–Stokes trajectories

Source: https://mathoverflow.net/questions/157746

For the forced two-dimensional Navier–Stokes equations on a square torus,
the question asks whether the union of the sets of kT-periodic trajectories
is closed for generic pairs of force and base period T. The force and the
trajectories take values in the zero-mean solenoidal L² space. Genericity is
residual in the product of the L² and positive-real topologies. Closedness
is relative to the solution space with its compact-open topology.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_157746

open Filter MeasureTheory
open scoped BigOperators NNReal

abbrev Plane := Fin 2 → ℝ

/-- The measure on one period cell. -/
noncomputable def cell (L : ℝ) : Measure Plane :=
  volume.restrict (Set.Icc (0 : Plane) (fun _ ↦ L))

noncomputable abbrev State (L : ℝ) := Lp Plane 2 (cell L)

/-- A coordinate derivative of a scalar function on the covering plane. -/
noncomputable def coordDeriv (j : Fin 2) (g : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ g x (Pi.single j 1)

/-- Smooth periodic divergence-free fields of zero spatial mean. -/
def IsTestField (L : ℝ) (ψ : Plane → Plane) : Prop :=
  ContDiff ℝ ⊤ ψ ∧
  (∀ x j, ψ (x + Pi.single j L) = ψ x) ∧
  (∀ x, ∑ j : Fin 2, coordDeriv j (fun y ↦ ψ y j) x = 0) ∧
  (∫ x, ψ x ∂cell L) = 0

/-- The phase space obtained by closing the smooth solenoidal fields in L². -/
def Solenoidal (L : ℝ) : Set (State L) :=
  closure {v | ∃ ψ : Plane → Plane, IsTestField L ψ ∧
    ∃ h : MemLp ψ 2 (cell L), v = h.toLp ψ}

noncomputable abbrev Trajectory (L : ℝ) := C(ℝ≥0, State L)

/-- The integrated weak velocity equation, with pressure eliminated by testing
against smooth divergence-free fields. Both spatial derivatives on the viscous
term and the derivative on the quadratic flux are put on the test field. -/
def IsSolution {L : ℝ} (ν : ℝ) (f : State L) (u : Trajectory L) : Prop :=
  (∀ t, u t ∈ Solenoidal L) ∧
  ∀ (t : ℝ≥0) (ψ : Plane → Plane), IsTestField L ψ →
    (∫ x, ∑ i : Fin 2, ((u t) x i - (u 0) x i) * ψ x i ∂cell L) =
    ∫ s in (0 : ℝ)..(t : ℝ),
      ∫ x, ∑ i : Fin 2,
        (ν * (u s.toNNReal) x i * (∑ j : Fin 2, coordDeriv j (coordDeriv j (fun y ↦ ψ y i)) x) +
          (∑ j : Fin 2, (u s.toNNReal) x i * (u s.toNNReal) x j *
            coordDeriv j (fun y ↦ ψ y i) x) + f x i * ψ x i) ∂cell L

theorem main : ∀ L ν : ℝ, 0 < L → 0 < ν →
    {p : Solenoidal L × {T : ℝ≥0 // 0 < T} |
      IsClosed {u : {v : Trajectory L // IsSolution ν p.1.1 v} |
        ∃ k : ℕ, 0 < k ∧ ∀ t : ℝ≥0, u.1 (t + (k : ℝ≥0) * p.2.1) = u.1 t}} ∈
      residual (Solenoidal L × {T : ℝ≥0 // 0 < T}) := by
  sorry

end OMA.S_mo_157746
