import Mathlib

/-!
# The proposed rate can fail for a linear potential
Source: https://mathoverflow.net/questions/314852

The question asks whether the product of the forward and backward principal
Dirichlet eigenfunctions satisfies a large-deviation principle with rate equal
to the prescribed potential. For the weight x(1-x) and the potential x, the
product is symmetric under reflection about 1/2. The putative rate is not
symmetric, and its open lower and closed upper bounds are incompatible.

The assumptions are on the supplied positive eigenfunction families as in the
post. The first component in the eigenpair equations is the forward quantity
x(1-x)u, which is the quantity required to vanish at the endpoints. The real
integrals give the same two normalizations as in the post. Relative open and
closed test sets in (0,1) are encoded using intersections with ambient open
and closed subsets of ℝ. The logarithm of zero mass is minus infinity. The
post has no answers.
-/

namespace OMA.S_mo_314852

open Set MeasureTheory Filter
open scoped Topology

def weight (x : ℝ) : ℝ := x * (1-x)

def Dirichlet (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ ContDiffOn ℝ 2 f (Ioo 0 1) ∧ f 0 = 0 ∧ f 1 = 0

def eigenpair (κ lam : ℝ) (u v : ℝ → ℝ) : Prop :=
  let w := fun x => weight x * u x
  Dirichlet w ∧ Dirichlet v ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 < u x ∧ 0 < v x) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      -κ * deriv (deriv w) x - deriv w x = lam * u x ∧
      -κ * weight x * deriv (deriv v) x + weight x * deriv v x = lam * v x) ∧
    IntegrableOn u (Ioo 0 1) ∧ IntegrableOn (fun x => u x * v x) (Ioo 0 1) ∧
    (∫ x in Ioo (0 : ℝ) 1, u x) = 1 ∧ (∫ x in Ioo (0 : ℝ) 1, u x * v x) = 1

noncomputable def logMass (κ : ℝ) (u v : ℝ → ℝ) (s : Set ℝ) : EReal :=
  let m := ∫ x in s ∩ Ioo (0 : ℝ) 1, u x * v x
  if m = 0 then ⊥ else ((κ * Real.log m : ℝ) : EReal)

noncomputable def rateInf (s : Set ℝ) : EReal :=
  ⨅ x : {x : ℝ // x ∈ s ∩ Ioo 0 1}, (x.val : EReal)

def linearRateLDP (u v : ℝ → ℝ → ℝ) : Prop :=
  (∀ s : Set ℝ, IsOpen s → -rateInf s ≤ Filter.liminf (fun κ => logMass κ (u κ) (v κ) s) (𝓝[>] 0)) ∧
  (∀ s : Set ℝ, IsClosed s → Filter.limsup (fun κ => logMass κ (u κ) (v κ) s) (𝓝[>] 0) ≤ -rateInf s)

theorem main : ∀ (lam : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
    (∀ κ > 0, eigenpair κ (lam κ) (u κ) (v κ)) →
      ¬ linearRateLDP u v := by
  sorry

end OMA.S_mo_314852
