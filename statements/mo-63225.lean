import Mathlib

/-!
# Eigenfunctions of a windowed Gaussian convolution
Source: https://mathoverflow.net/questions/63225
Credit: @seionwon

The intervals can differ. The one-dimensional nonzero eigenfunctions are
given by an infinite scalar moment matrix over their intersection and an
explicit power series on the output interval. The final part transfers
nonzero eigenfunctions on a multivariate box to its intersection with
the input box, for an arbitrary Gaussian precision factor.
All function identities on L² are almost everywhere.
-/
namespace OMA.S_mo_63225
open Set MeasureTheory
noncomputable section

def window {X : Type*} [MeasurableSpace X] (μ : Measure X) (k : X → X → ℝ)
    (A B : Set X) (f : X → ℝ) : X → ℝ :=
  B.indicator (fun y => ∫ x in A, k x y * f x ∂μ)

def bell (x : ℝ) := Real.exp (-x^2/2)
def kernel (x y : ℝ) := bell (x-y)

def growth (c : ℕ → ℝ) := ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ j, |c j| ≤ C*R^j

def series (c : ℕ → ℝ) (y : ℝ) :=
  ∑' j : ℕ, c j * y^j / j.factorial

def momentMatrix (J : Set ℝ) (i j : ℕ) : ℝ :=
  ∫ x in J, Real.exp (-x^2)*x^(i+j)

def extend (B : Set ℝ) (r : ℝ) (c : ℕ → ℝ) : ℝ → ℝ :=
  B.indicator (fun y => r⁻¹ * bell y * series c y)

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
def gauss {d : ℕ} (W : E d →L[ℝ] E d) (x y : E d) := Real.exp (-(‖W (x-y)‖^2)/2)

theorem main :
    (∀ a b s t r : ℝ, r ≠ 0 → ∀ f : ℝ → ℝ, MemLp f 2 volume →
      let A := Icc a b
      let B := Icc s t
      let J := A ∩ B
      (window volume kernel A B f =ᵐ[volume] fun y => r*f y) ↔
        ∃ c : ℕ → ℝ, growth c ∧
          (∀ i, HasSum (fun j => c j / j.factorial * momentMatrix J i j) (r*c i)) ∧
          f =ᵐ[volume] extend B r c) ∧
    (∀ d : ℕ, ∀ W : E d →L[ℝ] E d, ∀ A B : Set (E d), MeasurableSet A →
      MeasurableSet B → ∀ r : ℝ, r ≠ 0 → ∀ f : E d → ℝ, MemLp f 2 volume →
      let J := A ∩ B
      ((window volume (gauss W) A B f =ᵐ[volume] fun y => r*f y) ↔
        (window volume (gauss W) J J (J.indicator f) =ᵐ[volume] fun y => r*J.indicator f y) ∧
        (f =ᵐ[volume] fun y => r⁻¹ * window volume (gauss W) J B (J.indicator f) y)) ∧
      (volume J = 0 → window volume (gauss W) A B (window volume (gauss W) A B f)
        =ᵐ[volume] fun _ => 0)) := by
  sorry

end
end OMA.S_mo_63225
