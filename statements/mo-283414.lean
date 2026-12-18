import Mathlib

/-!
# Maximum principle for the parabolic complex Monge–Ampère equation

Source: https://mathoverflow.net/questions/283414
Credit: @dzako

L. F. Cavenaghi asks for the bound used by Huai-Dong Cao in
https://doi.org/10.1007/BF01389058 . The background Hermitian metric
and forcing are independent of time. The evolving Hermitian metric
is positive definite, as required for the parabolic equation.

In a holomorphic coordinate disk in direction v, four times the Hermitian
quadratic form of the complex Hessian equals the sum of the two second
real derivatives along the real and imaginary axes. The definition uses
ordinary second derivatives along precisely these disks in manifold
charts. Only their germ at zero matters. The time derivative at zero is
taken from the right. The supremum formula gives the requested maximum
bound for smooth solutions on a nonempty compact manifold.
-/

noncomputable section
namespace OMA.S_mo_283414
open Matrix Unitary
open scoped ComplexOrder MatrixOrder

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
end OMA.S_mo_283414
end

noncomputable section
namespace OMA.S_mo_283414
open Set Filter Matrix
open scoped Topology ComplexOrder

abbrev Vec (n : ℕ) := Fin n → ℂ

def quad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (v : Vec n) : ℝ :=
  (star v ⬝ᵥ (H *ᵥ v)).re
end OMA.S_mo_283414
end

noncomputable section
namespace OMA.S_mo_283414
open Set Filter Matrix
open scoped Topology

def ClassicalLevi {M : Type*} {n : ℕ} (disk : M → Vec n → ℂ → M)
    (u : M → ℝ) (x : M) (H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ v, let p := disk x v
       let a := fun t : ℝ => u (p t)
       let b := fun t : ℝ => u (p (Complex.I*t))
       ContDiffAt ℝ 2 a 0 ∧ ContDiffAt ℝ 2 b 0 ∧
         quad H v = (iteratedDeriv 2 a 0 + iteratedDeriv 2 b 0)/4
end OMA.S_mo_283414
end

noncomputable section
namespace OMA.S_mo_283414
open Set Filter Matrix
open scoped Topology Manifold ComplexOrder

def complexDisk {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Vec n) M]
    (x : M) (v : Vec n) (z : ℂ) : M :=
  (chartAt (Vec n) x).symm (chartAt (Vec n) x x + z • v)

structure Flow {M : Type*} [TopologicalSpace M] {n : ℕ} (disk : M → Vec n → ℂ → M)
    (g : M → Matrix (Fin n) (Fin n) ℂ) (f : M → ℝ) (T : ℝ) where
  value : ℝ → M → ℝ
  velocity : ℝ → M → ℝ
  levi : ℝ → M → Matrix (Fin n) (Fin n) ℂ
  continuous : ContinuousOn (fun p : ℝ × M => value p.1 p.2) (Ico 0 T ×ˢ univ)
  derivative : ∀ s ∈ Ico 0 T, ∀ x, HasDerivWithinAt (fun r => value r x) (velocity s x) (Ici 0) s
  second : ∀ s ∈ Ico 0 T, ∀ x, ClassicalLevi disk (value s) x (levi s x)
  positive : ∀ s ∈ Ico 0 T, ∀ x, (g x + levi s x).PosDef
  equation : ∀ s ∈ Ico 0 T, ∀ x, velocity s x =
    Real.log (g x + levi s x).det.re - Real.log (g x).det.re + f x
end OMA.S_mo_283414
end

noncomputable section
namespace OMA.S_mo_283414
open Set Filter
open scoped Topology Manifold ComplexOrder ContDiff


theorem main : ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (Vec n) M] [IsManifold 𝓘(ℂ, Vec n) ∞ M]
    (T : ℝ) (g : M → Mat n) (f : M → ℝ)
    (u : Flow (complexDisk (n:=n)) g f T)
    (hg : ∀ x, (g x).PosDef) (hf : Continuous f) (init : ∀ x, u.value 0 x=0),
    ∀ t∈Ico 0 T, (⨆ x, |u.velocity t x|) ≤ ⨆ x, |f x| := by
  sorry
end OMA.S_mo_283414
end
