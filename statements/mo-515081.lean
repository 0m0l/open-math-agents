import Mathlib

/-!
# Compressible blowup approaching forced incompressible blowup

Source: https://mathoverflow.net/questions/515081

This states a low-Mach formulation of the post's question. The
incompressible premise is the blowup from rest described in Theorem 1.1
of the cited manuscript. For the compressible equations we choose the
isothermal pressure law p = ρ/ε², constant shear viscosity, zero bulk
viscosity, and the same force. The velocity and density tend locally
uniformly to the incompressible velocity and unit density before blowup.
The finite terminal times tend to the incompressible blowup time.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_515081

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

abbrev Space := Fin 3 → ℝ
abbrev Spacetime := ℝ × Space

/-- The spacetime slab from rest up to a finite terminal time. -/
def slab (T : ℝ) : Set Spacetime := Set.Ico 0 T ×ˢ Set.univ

/-- A time derivative at fixed position. -/
noncomputable def dt (g : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  deriv (fun t ↦ g (t, z.2)) z.1

/-- A spatial coordinate derivative at fixed time. -/
noncomputable def dx (i : Fin 3) (g : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  fderiv ℝ (fun x ↦ g (z.1, x)) z.2 (Pi.single i 1)

/-- The scalar spatial Laplacian. -/
noncomputable def lap (g : Spacetime → ℝ) (z : Spacetime) : ℝ :=
  ∑ j : Fin 3, dx j (dx j g) z

/-- The spatial divergence of a spacetime vector field. -/
noncomputable def divergence (v : Spacetime → Space) (z : Spacetime) : ℝ :=
  ∑ j : Fin 3, dx j (fun w ↦ v w j) z

/-- The hypotheses and blowup conclusion of the cited incompressible example. -/
def IncompressibleExample (ν : ℝ) (f u : Spacetime → Space)
    (p : Spacetime → ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧ HasCompactSupport f ∧
  Function.support f ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ ∧
  ContDiffOn ℝ ⊤ u (slab 1) ∧ ContDiffOn ℝ ⊤ p (slab 1) ∧
  (∀ x, u (0, x) = 0) ∧
  (∀ z : Spacetime, 0 < z.1 → z.1 < 1 → divergence u z = 0 ∧
    ∀ i : Fin 3, dt (fun w ↦ u w i) z +
      (∑ j : Fin 3, u z j * dx j (fun w ↦ u w i) z) -
      ν * lap (fun w ↦ u w i) z + dx i p z = f z i) ∧
  (∃ E : ℝ, ∀ t ∈ Set.Ico (0 : ℝ) 1,
    (∫⁻ x, ENNReal.ofReal (∑ i : Fin 3, u (t, x) i ^ 2)) ≤ ENNReal.ofReal E) ∧
  ∃ K : Set Space, IsCompact K ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x ∉ K, u (t, x) = 0 ∧ p (t, x) = 0) ∧
    ∀ M δ : ℝ, 0 < δ → ∃ t ∈ Set.Ioo (max 0 (1 - δ)) 1, ∃ x ∈ K, M < ‖u (t, x)‖

/-- The continuity and conservative momentum equations for isothermal flow. -/
def CompressibleSolution (ν ε T : ℝ) (f v : Spacetime → Space)
    (ρ : Spacetime → ℝ) : Prop :=
  0 < T ∧ ContDiffOn ℝ 2 v (slab T) ∧ ContDiffOn ℝ 2 ρ (slab T) ∧
  (∀ z ∈ slab T, 0 ≤ ρ z) ∧
  ∀ z : Spacetime, 0 < z.1 → z.1 < T →
    dt ρ z + divergence (fun w ↦ ρ w • v w) z = 0 ∧
    ∀ i : Fin 3,
      dt (fun w ↦ ρ w * v w i) z +
        (∑ j : Fin 3, dx j (fun w ↦ ρ w * v w i * v w j) z) =
      -(dx i ρ z) / ε ^ 2 + ν * lap (fun w ↦ v w i) z +
        (ν / 3) * dx i (divergence v) z + f z i

/-- At the terminal time the velocity or density admits no C² extension. -/
def HasFiniteTimeBreakdown (T : ℝ) (v : Spacetime → Space) (ρ : Spacetime → ℝ) : Prop :=
  ¬ ∃ (δ : ℝ) (v' : Spacetime → Space) (ρ' : Spacetime → ℝ), 0 < δ ∧
    ContDiffOn ℝ 2 v' (slab (T + δ)) ∧ ContDiffOn ℝ 2 ρ' (slab (T + δ)) ∧
    Set.EqOn v' v (slab T) ∧ Set.EqOn ρ' ρ (slab T)

theorem main : ∀ (ν : ℝ) (f u : Spacetime → Space) (p : Spacetime → ℝ), 0 < ν →
    IncompressibleExample ν f u p →
    ∃ (T : ℕ → ℝ) (v : ℕ → Spacetime → Space) (ρ : ℕ → Spacetime → ℝ),
      (∀ n : ℕ, CompressibleSolution ν (1 / ((n : ℝ) + 1)) (T n) f (v n) (ρ n) ∧
        HasFiniteTimeBreakdown (T n) (v n) (ρ n)) ∧
      Tendsto T atTop (𝓝 1) ∧
      ∀ K : Set Spacetime, IsCompact K → K ⊆ slab 1 →
        ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
          K ⊆ slab (T n) ∧ ∀ z ∈ K, ‖v n z - u z‖ + |ρ n z - 1| < η := by
  sorry

end OMA.S_mo_515081
