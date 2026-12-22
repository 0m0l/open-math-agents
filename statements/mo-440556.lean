import Mathlib

/-!
# Non-uniqueness for a strongly elliptic non-divergence equation with u ∈ W^{1,n} ∩ W^{2,1}

Source: https://mathoverflow.net/questions/440556

Answer: no. In dimension n = 2 there are a strongly elliptic operator
L u = Σ a_ij ∂_ij u on the unit disk B, f = 0 ∈ L^q, a function v = 0 ∈ W^{2,p} with L v = f,
and a function u that is continuous on the closed disk, equal to v on the boundary circle,
in W^{1,2}(B) ∩ W^{2,1}(B), twice differentiable at every point of B except the origin
(so almost everywhere) with L u = f there, and yet u ≠ v.
-/

namespace OMA.S_mo_440556

/-- The open unit disk in the plane. -/
def unitDisk : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 < 1}

/-- The two coordinate directions of the plane. -/
def coordVec (i : Fin 2) : ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))] i

theorem main :
    ∃ (a : ℝ × ℝ → Fin 2 → Fin 2 → ℝ) (f u v : ℝ × ℝ → ℝ)
      (g : Fin 2 → ℝ × ℝ → ℝ) (h : Fin 2 → Fin 2 → ℝ × ℝ → ℝ),
      (∃ lam Lam : ℝ, 0 < lam ∧ ∀ x ∈ unitDisk,
        (∀ i j : Fin 2, a x i j = a x j i) ∧
        ∀ ξ : Fin 2 → ℝ,
          lam * ∑ i : Fin 2, ξ i ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, a x i j * ξ i * ξ j ∧
          ∑ i : Fin 2, ∑ j : Fin 2, a x i j * ξ i * ξ j ≤ Lam * ∑ i : Fin 2, ξ i ^ 2) ∧
      (∀ x, f x = 0) ∧
      (∀ x, v x = 0) ∧
      ContinuousOn u {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 ≤ 1} ∧
      (∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = 1 → u x = v x) ∧
      MeasureTheory.IntegrableOn (fun x => u x ^ 2) unitDisk ∧
      (∀ i : Fin 2, MeasureTheory.IntegrableOn (g i) unitDisk ∧
        MeasureTheory.IntegrableOn (fun x => g i x ^ 2) unitDisk) ∧
      (∀ i j : Fin 2, MeasureTheory.IntegrableOn (h i j) unitDisk) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ unitDisk → ∀ i : Fin 2,
          ∫ x in unitDisk, u x * fderiv ℝ φ x (coordVec i) = - ∫ x in unitDisk, g i x * φ x) ∧
      (∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ unitDisk → ∀ i j : Fin 2,
          ∫ x in unitDisk, g i x * fderiv ℝ φ x (coordVec j) = - ∫ x in unitDisk, h i j x * φ x) ∧
      (∀ x ∈ unitDisk, x ≠ 0 →
        ContDiffAt ℝ 2 u x ∧
        (∀ i j : Fin 2,
          h i j x = fderiv ℝ (fun y => fderiv ℝ u y (coordVec i)) x (coordVec j)) ∧
        ∑ i : Fin 2, ∑ j : Fin 2, a x i j * h i j x = f x) ∧
      ∃ x ∈ unitDisk, u x ≠ v x := by
  sorry

end OMA.S_mo_440556
