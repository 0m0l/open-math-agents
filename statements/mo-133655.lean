import Mathlib

/-!
# Regularity of solution of nonlinear equation
Source: https://mathoverflow.net/questions/133655

The post asks whether the strict Hölder norm inequality on the nonlinear term implies
interior improvement of the fourth derivative's Hölder exponent. It does not. Take
`L = ∂₁⁴ + ∂₂⁴` on the Euclidean plane and a solution depending only on its first
coordinate, whose fourth derivative there is `3 + √|x₁|`. The three real inputs of
`N` are the pure first-coordinate derivatives of orders two through four. On this
solution all other components of those derivatives vanish. Equivalently the smooth
nonlinearity on the full derivative tensors reads these three coordinates. Subtracting
the fourth derivative from 3 gives a nonlinear term of strictly smaller Hölder norm
than `Lu` and gives a constant right hand side. The solution fails to be three-quarter
Hölder at the level of its fourth derivative. The mechanism: `N` cancels the `∂₁⁴` part of
`L`, so the full equation degenerates to `∂₂⁴u = 0`, and the constant 3 makes the `C^{0,γ}`
norm of `Lu` large. So the norm inequality does not stop the nonlinearity from destroying
ellipticity. There are no posted answers.
-/

namespace OMA.S_mo_133655

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def pureDerivative (m : ℕ) (u : Plane → ℝ) (x : Plane) (j : Fin 2) : ℝ :=
  iteratedFDeriv ℝ m u x (fun _ => EuclideanSpace.single j 1)

noncomputable def ellipticOperator (u : Plane → ℝ) (x : Plane) : ℝ :=
  pureDerivative 4 u x 0 + pureDerivative 4 u x 1

noncomputable def jetNonlinearity (N : ℝ × ℝ × ℝ → ℝ) (u : Plane → ℝ) (x : Plane) : ℝ :=
  N (pureDerivative 2 u x 0, pureDerivative 3 u x 0, pureDerivative 4 u x 0)

noncomputable def holderNorm (β : ℝ) (s : Set Plane) (g : Plane → ℝ) : ℝ :=
  sSup {r | ∃ x ∈ s, r = ‖g x‖} +
    sSup {r | ∃ x ∈ s, ∃ y ∈ s, r = ‖g x - g y‖ / dist x y ^ β}

def HolderRegular (β : NNReal) (s : Set Plane) (u : Plane → ℝ) : Prop :=
  ContDiffOn ℝ 4 u s ∧ ∃ C : NNReal, HolderOnWith C β (iteratedFDeriv ℝ 4 u) s

theorem main :
    (∀ ξ : Plane, (1 / 2 : ℝ) * ‖ξ‖ ^ 4 ≤ ξ 0 ^ 4 + ξ 1 ^ 4) ∧
    ∃ (v : ℝ → ℝ) (N : ℝ × ℝ × ℝ → ℝ) (f : Plane → ℝ),
      let γ : NNReal := ⟨1 / 2, by norm_num⟩
      let α : NNReal := ⟨3 / 4, by norm_num⟩
      let u : Plane → ℝ := v ∘ EuclideanSpace.proj 0
      let B₁ := Metric.ball (0 : Plane) 1
      let Bhalf := Metric.ball (0 : Plane) (1 / 2)
      γ < α ∧ α < 1 ∧
      (∀ z, ∃ r > 0, ∃ C : NNReal, HolderOnWith C α N (Metric.ball z r)) ∧
      (∃ C : NNReal, HolderOnWith C α f B₁) ∧
      HolderRegular γ B₁ u ∧
      (∀ x ∈ B₁, ellipticOperator u x + jetNonlinearity N u x = f x) ∧
      holderNorm γ B₁ (jetNonlinearity N u) < holderNorm γ B₁ (ellipticOperator u) ∧
      ¬ HolderRegular α Bhalf u := by
  sorry

end OMA.S_mo_133655
