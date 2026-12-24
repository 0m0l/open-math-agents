import Mathlib

open Matrix MeasureTheory Filter Set
noncomputable section
namespace OMA.S_mo_385777

abbrev Row (d : ℕ) := {x : Fin d → ℝ // x ⬝ᵥ x = 1}

/-- Spherical uniformity in terms of equal laws of all unit projections
(equivalently orthogonal invariance by Cramér-Wold). -/
def spherical {d : ℕ} (μ : Measure (Row d)) : Prop :=
  ∀ u v : Row d, μ.map (fun w => w.val ⬝ᵥ u.val) = μ.map (fun w => w.val ⬝ᵥ v.val)

def signs {n : ℕ} (y : Fin n → Bool) : Fin n → ℝ := fun i => if y i then 1 else -1

def design {n d : ℕ} (x : Fin n → Row d) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i => (x i).val

def gramSq {n d : ℕ} (x : Fin n → Row d) : ℝ :=
  ∑ i, ∑ j, ((x i).val ⬝ᵥ (x j).val)^2

def ridge {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (t : ℝ) :=
  Xᵀ *ᵥ ((X * Xᵀ + t • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ y)

/-- Simultaneous bound for the displayed resolvent at every positive parameter,
and for every least squares solution at zero, including singular Gram matrices. -/
def ridgeBound {n d : ℕ} (γ : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → (n : ℝ) / (128 * (γ + 4)^2 * (1 + t)^2) ≤
    ridge X y t ⬝ᵥ ridge X y t) ∧
  (∀ b : Fin d → ℝ, Xᵀ *ᵥ (X *ᵥ b) = Xᵀ *ᵥ y →
    (n : ℝ) / (128 * (γ + 4)^2) ≤ b ⬝ᵥ b)

/-- Average over uniform independent signs of the outer failure probability for iid rows. -/
def failProb (n d : ℕ) (γ : ℝ) (μ : Measure (Row d)) : ℝ :=
  (∑ y : Fin n → Bool, (Measure.pi fun _ : Fin n => μ).real
    {x | ¬ ridgeBound γ (design x) (signs y)}) / (Fintype.card (Fin n → Bool) : ℝ)

theorem main : ∀ (n d : ℕ → ℕ) (γ : ℝ), 0 < γ →
    Tendsto n atTop atTop → Tendsto d atTop atTop →
    Tendsto (fun k => (n k : ℝ) / d k) atTop (nhds γ) →
    ∀ (μ : ∀ k, Measure (Row (d k))), (∀ k, IsProbabilityMeasure (μ k)) →
    (∀ k, spherical (μ k)) →
    Tendsto (fun k => failProb (n k) (d k) γ (μ k)) atTop (nhds 0) := by sorry

end OMA.S_mo_385777
