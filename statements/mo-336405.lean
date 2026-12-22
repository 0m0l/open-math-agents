import Mathlib

/-!
# Invariance under diffeomorphisms of the Hajlasz-Sobolev spaces

Source: https://mathoverflow.net/questions/336405
Credit: @marcusbuffett

Use the rank-two, step-two free Carnot group (the Heisenberg group).
On its central vertical line the Carnot distance, with a choice of
vertical coordinate scale, is the square root of the coordinate difference.
The measure has one atom at the origin and the other atoms on this line.
Every atom has positive mass, so the Hajłasz inequality outside a null set
must hold on every pair of atoms. A smooth Euclidean chart restricts to a
map differentiable at the origin along the vertical line.
-/

namespace OMA.S_mo_336405

/-- Square roots of the vertical coordinates of the atoms. -/
noncomputable def radius : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 / 2) ^ n

/-- Coordinates of the atoms on the center of the group. -/
noncomputable def height (n : ℕ) : ℝ := radius n ^ 2

/-- Mass one at the origin and geometrically decreasing masses elsewhere. -/
noncomputable def mass : ℕ → ℝ
  | 0 => 1
  | n + 1 => height (n + 1)

/-- Hajłasz (H^2_1) membership for the given atomic measure and pairwise distance. -/
def InHajlasz (d : ℕ → ℕ → ℝ) (f : ℕ → ℝ) : Prop :=
  Summable (fun n => mass n * f n ^ 2) ∧
    ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ Summable (fun n => mass n * g n ^ 2) ∧
      ∀ n m, |f n - f m| ≤ d n m * (g n + g m)

theorem main :
    InHajlasz (fun n m => Real.sqrt |height n - height m|) radius ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), DifferentiableAt ℝ γ 0 →
        ¬ InHajlasz (fun n m => dist (γ (height n)) (γ (height m))) radius := by
  sorry

end OMA.S_mo_336405
