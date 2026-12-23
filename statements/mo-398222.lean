import Mathlib

/-!
For the mixed initial and terminal heat system of MO 398222, smooth data
alone do not ensure existence or uniqueness. We use the spatial variational
form of homogeneous Neumann boundary conditions: integrate each diffusion
term against the gradient of an arbitrary smooth test on the closure.
Testing the smooth linear coupling f(y,p)=p, g(y,p)=-y at time π/2 gives
an obstruction even on balls in dimensions two and three.

Source: https://mathoverflow.net/questions/398222
Credit: @dzako.
-/

namespace OMA.S_mo_398222

open Real Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Field (n : ℕ) := ℝ → Space n → ℝ

noncomputable def moment {n : ℕ} (Ω : Set (Space n)) (u : Field n)
    (v : Space n → ℝ) (t : ℝ) := ∫ x in Ω, u t x * v x

noncomputable def energy {n : ℕ} (Ω : Set (Space n)) (u v : Space n → ℝ) :=
  ∫ x in Ω, ⟪gradient u x, gradient v x⟫

def NeumannSolution {n : ℕ} (Ω : Set (Space n)) (d T : ℝ)
    (f g : ℝ × ℝ → ℝ) (y₀ pT : Space n → ℝ) (y p : Field n) : Prop :=
  (∀ x ∈ Ω, y 0 x = y₀ x ∧ p T x = pT x) ∧
  (∀ t ∈ Icc 0 T, ContDiffOn ℝ 1 (y t) (closure Ω) ∧ ContDiffOn ℝ 1 (p t) (closure Ω)) ∧
  ∀ v : Space n → ℝ, ContDiff ℝ ∞ v →
    ContinuousOn (moment Ω y v) (Icc 0 T) ∧ ContinuousOn (moment Ω p v) (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T,
      HasDerivAt (moment Ω y v)
        ((∫ x in Ω, f (y t x,p t x) * v x) - d * energy Ω (y t) v) t ∧
      HasDerivAt (moment Ω p v)
        ((∫ x in Ω, g (y t x,p t x) * v x) + d * energy Ω (p t) v) t

theorem main : ∀ (n : ℕ) (_ : n = 2 ∨ n = 3) (Ω : Set (Space n)),
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → ∀ d : ℝ, 0 < d →
    let T := π/2
    let f : ℝ × ℝ → ℝ := Prod.snd
    let g : ℝ × ℝ → ℝ := fun q ↦ -q.1
    (¬ ∃ y p : Field n, NeumannSolution Ω d T f g (fun _ ↦ 0) (fun _ ↦ 1) y p) ∧
    (∀ A : ℝ, NeumannSolution Ω d T f g (fun _ ↦ 0) (fun _ ↦ 0)
      (fun t _ ↦ A * sin t) (fun t _ ↦ A * cos t)) := by
  sorry

end OMA.S_mo_398222
