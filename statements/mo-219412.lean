import Mathlib

open Set MeasureTheory
open scoped NNReal

namespace OMA.S_mo_219412

abbrev Point := ℝ × ℝ

def openInterval : Set ℝ := Ioo 0 1

def square : Set Point := openInterval ×ˢ openInterval

def closedSquare : Set Point := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

noncomputable def dx (v : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun x : ℝ => v (x, p.2)) p.1

noncomputable def dy (v : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun y : ℝ => v (p.1, y)) p.2

/-- The two distributional first derivatives of an H¹ function on the square. -/
def WeakGradient (u ux uy : Point → ℝ) : Prop :=
  MemLp u 2 (volume.restrict square) ∧
  MemLp ux 2 (volume.restrict square) ∧
  MemLp uy 2 (volume.restrict square) ∧
  ∀ φ : Point → ℝ, ContDiff ℝ ⊤ φ → tsupport φ ⊆ square →
    (∫ p in square, u p * dx φ p + ux p * φ p) = 0 ∧
    (∫ p in square, u p * dy φ p + uy p * φ p) = 0

/-- The weak equation with zero Neumann data, tested by smooth functions
with unrestricted boundary values. -/
def NeumannSolution (a b : ℝ → ℝ) (f u : Point → ℝ) : Prop :=
  ∃ ux uy : Point → ℝ, WeakGradient u ux uy ∧
    IntegrableOn (fun p => a p.1 * ux p + b p.2 * uy p) square ∧
    ∀ φ : Point → ℝ, ContDiff ℝ ⊤ φ →
      (∫ p in square, ux p * dx φ p + uy p * dy φ p +
        (a p.1 * ux p + b p.2 * uy p + u p - f p) * φ p) = 0

/-- The Sobolev function has a twice continuously differentiable representative
on the closed square with uniformly Hölder second partial derivatives. -/
def HasRegularRepresentative (α : ℝ≥0) (u : Point → ℝ) : Prop :=
  ∃ v : Point → ℝ, v =ᵐ[volume.restrict square] u ∧ ContDiffOn ℝ 2 v closedSquare ∧
    ∃ K : ℝ≥0, HolderOnWith K α (dx (dx v)) square ∧
      HolderOnWith K α (dx (dy v)) square ∧
      HolderOnWith K α (dy (dx v)) square ∧
      HolderOnWith K α (dy (dy v)) square

theorem main :
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
      ∀ (a b : ℝ → ℝ) (f u : Point → ℝ),
        ContDiffOn ℝ ⊤ a openInterval → ContDiffOn ℝ ⊤ b openInterval →
        (∃ K : ℝ≥0, HolderOnWith K α f square) →
        NeumannSolution a b f u → HasRegularRepresentative α u := by sorry

end OMA.S_mo_219412
