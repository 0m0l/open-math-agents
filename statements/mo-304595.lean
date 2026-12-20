import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
The main question: X_n is aspherical. Take logarithms separately,
not the suggested difference projection. Use the affine K(π,1)
theorem of Paolini–Salvetti as the background theorem for complexified
affine reflection arrangements: z_i ± z_j = 2πi m are the D_n
hyperplanes after uniform dilation, D₃=A₃, D₂=A₁×A₁, and for n≤1
the arrangement is empty. The orbit space version gives the same
result upstairs by covering. Its contractible universal cover means
a map from any simply connected locally path connected parameter space
to this arrangement complement contracts there. This input concerns
additive affine arrangements only.

We identify the exponential preimage exactly, construct continuous
lifts coordinate by coordinate via covering homotopy, and descend the
whole nullhomotopy, retaining both inequalities at each time. Taking
the parameter space to be any sphere of dimension ≥2 gives vanishing
of higher homotopy groups.
-/
namespace OMA.S_mo_304595

def affine (n : ℕ) (z : Fin n → ℂ) :=
  ∀ i j, i ≠ j → ∀ m : ℤ, z i ≠ z j + m * (2 * Real.pi * Complex.I) ∧
    z i + z j ≠ m * (2 * Real.pi * Complex.I)

def toric (n : ℕ) (x : Fin n → ℂ) :=
  (∀ i, x i ≠ 0) ∧ ∀ i j, i ≠ j → x i ≠ x j ∧ x i * x j ≠ 1

def contracts {n : ℕ} (A : Type) [TopologicalSpace A] (s : (Fin n → ℂ) → Prop) :=
  ∀ f : A → Fin n → ℂ, Continuous f → (∀ x, s (f x)) →
    ∃ (H : unitInterval × A → Fin n → ℂ) (c : Fin n → ℂ),
      Continuous H ∧ (∀ x, H (0,x) = f x) ∧ (∀ x, H (1,x) = c) ∧
      ∀ p, s (H p)

theorem main :
    ∀ n : ℕ,
    (∀ (A : Type) [TopologicalSpace A] [SimplyConnectedSpace A]
      [LocallyPathConnectedSpace A], contracts A (affine n)) →
    ∀ (A : Type) [TopologicalSpace A] [SimplyConnectedSpace A]
      [LocallyPathConnectedSpace A], contracts A (toric n) := by
  sorry

end OMA.S_mo_304595
