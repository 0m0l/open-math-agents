import Mathlib

/-!
# Floer Equation on `ℝ × [0, 1]`: Boundary Accumulation Topology and Unique Continuation

Source: https://mathoverflow.net/q/410523 (question body).

The question notes that for two solutions `u, v : ℝ × S¹ → M` of Floer's equation
`∂_s u + J(u)(∂_t u + ∇H_t(u)) = 0`, if the coincidence set `{u = v}` is not discrete then
`u = v` (by Carleman's similarity principle). On the strip `ℝ × [0, 1]` with Lagrangian
boundary conditions `u(ℝ × {0}) ⊂ L₀`, `u(ℝ × {1}) ⊂ L₁`, continuity extends uniqueness
from `ℝ × (0, 1)` to `ℝ × [0, 1]` when `{u = v} ∩ (ℝ × (0, 1))` is not discrete, and the
question worries about the example `C = {0} ∪ {1 / n : n ≥ 1}`, which is not discrete in
`[0, 1]` yet IS discrete in `(0, 1)`.

This statement formalizes the exact topological, symplectic-algebraic, and holomorphic
unique-continuation facts:
1. Exact topology of the question's boundary-accumulation example
   `C := {0} ∪ {1 / (n + 1 : ℝ) | n : ℕ}`:
   - `C ⊆ Set.Icc (0 : ℝ) 1` and `IsClosed C`;
   - `C` is NOT discrete (`¬ DiscreteTopology C`, since `1 / (n + 1) → 0 ∈ C`);
   - `C ∩ Set.Ioo (0 : ℝ) 1` IS discrete (`DiscreteTopology {x : ℝ // x ∈ C ∩ Set.Ioo 0 1}`);
   - Similarly, on the closed strip `ℝ × [0, 1]`, the closed set `Z := {0} × C` is not
     discrete, while `Z ∩ (ℝ × (0, 1))` IS discrete.
2. Standard symplectic complex structure `J = ![![0, -1], ![1, 0]]` on `ℝ²` and Floer
   energy-area identity:
   - `J * J = -1`, `J.transpose = -J`, and `ω(v, w) := v 0 * w 1 - v 1 * w 0 = ⟨J v, w⟩`;
   - For all vectors `us, ut : Fin 2 → ℝ`,
     `‖us + J ut‖² = ‖us‖² + ‖ut‖² - 2 ω(us, ut)`;
   - In particular, whenever `us + J ut = 0` (the linearized Floer / Cauchy-Riemann
     equation `∂_s u + J ∂_t u = 0`), we have `us 0 = ut 1`, `us 1 = -ut 0`, and
     `‖us‖² + ‖ut‖² = 2 ω(us, ut)`.
3. Unique continuation on the open strip `S° = {z : ℂ | 0 < z.im ∧ z.im < 1}` and closure
   extension to `S = {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}`:
   if `u, v : ℂ → ℂ` are continuous on `S` and holomorphic (`DifferentiableOn ℂ · S°`)
   on `S°`, and the interior coincidence set `E = {z ∈ S° | u z = v z}` contains a limit
   point `z₀ ∈ S°` (`∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, u z = v z`), then `∀ z ∈ S, u z = v z`.
   Moreover, if `u, v` are holomorphic on a connected open neighborhood `Ω ⊇ S` (e.g.,
   real-analytic up to the boundary, or after Schwarz reflection across a Lagrangian boundary),
   then even a boundary accumulation point `z₀ ∈ S` (`∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, u z = v z`)
   forces `∀ z ∈ S, u z = v z`.
4. Note also that the `C¹` Cauchy-Riemann equations `∂_s p = ∂_t q`, `∂_s q = -∂_t p`
   imply complex differentiability (`DifferentiableAt ℂ`) of `s + t i ↦ p(s, t) + q(s, t) i`
   (linking the real Floer PDE `∂_s u + J ∂_t u = 0` directly to part 3).

The full nonlinear Carleman similarity principle with arbitrary Hamiltonian perturbations
`∇H_t` and general curved Lagrangian boundary conditions `(L₀, L₁)` is not formalized here.
Credit: @yhay81.
-/

namespace OMA.S_mo_410523

def stripOpen : Set ℂ := {z : ℂ | 0 < z.im ∧ z.im < 1}
def stripClosed : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}

def bdSet : Set ℝ := {0} ∪ Set.range (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))

def Jstd : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]

def sympForm (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

def normSq2 (v : Fin 2 → ℝ) : ℝ := (v 0) ^ 2 + (v 1) ^ 2

theorem main :
    (bdSet ⊆ Set.Icc (0 : ℝ) 1 ∧
     IsClosed bdSet ∧
     ¬ DiscreteTopology bdSet ∧
     DiscreteTopology {x : ℝ // x ∈ bdSet ∩ Set.Ioo 0 1} ∧
     let Z : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ p.2 ∈ bdSet}
     IsClosed Z ∧
     ¬ DiscreteTopology Z ∧
     DiscreteTopology {p : ℝ × ℝ // p ∈ Z ∧ p.2 ∈ Set.Ioo 0 1}) ∧
    (Jstd * Jstd = -1 ∧
     Jstd.transpose = -Jstd ∧
     (∀ v w : Fin 2 → ℝ, sympForm v w = (Jstd.mulVec v) 0 * w 0 + (Jstd.mulVec v) 1 * w 1) ∧
     (∀ us ut : Fin 2 → ℝ,
       normSq2 (us + Jstd.mulVec ut) = normSq2 us + normSq2 ut - 2 * sympForm us ut) ∧
     (∀ us ut : Fin 2 → ℝ,
       us + Jstd.mulVec ut = 0 →
       us 0 = ut 1 ∧ us 1 = -ut 0 ∧ normSq2 us + normSq2 ut = 2 * sympForm us ut)) ∧
    (∀ (u v : ℂ → ℂ),
      ContinuousOn u stripClosed → ContinuousOn v stripClosed →
      DifferentiableOn ℂ u stripOpen → DifferentiableOn ℂ v stripOpen →
      (∃ z₀ ∈ stripOpen, ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, u z = v z) →
      ∀ z ∈ stripClosed, u z = v z) ∧
    (∀ (Ω : Set ℂ) (u v : ℂ → ℂ),
      IsOpen Ω → IsPreconnected Ω → stripClosed ⊆ Ω →
      DifferentiableOn ℂ u Ω → DifferentiableOn ℂ v Ω →
      (∃ z₀ ∈ stripClosed, ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, u z = v z) →
      ∀ z ∈ stripClosed, u z = v z) ∧
    (∀ (p q : ℝ × ℝ → ℝ) (z : ℂ),
      ContDiffAt ℝ 1 p (z.re, z.im) → ContDiffAt ℝ 1 q (z.re, z.im) →
      let dp_s := deriv (fun s => p (s, z.im)) z.re
      let dp_t := deriv (fun t => p (z.re, t)) z.im
      let dq_s := deriv (fun s => q (s, z.im)) z.re
      let dq_t := deriv (fun t => q (z.re, t)) z.im
      (![dp_s, dq_s] + Jstd.mulVec ![dp_t, dq_t] = 0) →
      DifferentiableAt ℂ (fun w : ℂ => (p (w.re, w.im) : ℂ) + (q (w.re, w.im) : ℂ) * Complex.I) z) := by
  sorry

end OMA.S_mo_410523
