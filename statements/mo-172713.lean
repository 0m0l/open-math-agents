import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Curvature and failure of a developed geodesic polygon to close

Source: https://mathoverflow.net/questions/172713
Credit: question by Matthias Ludewig, proof by @siddsg7.

Use a based sweep F(s,t) from a reference loop (s = 0) to the polygon
(s = 1). Split the path direction into N strips, each rescaled to [0,1].
Identify the tangent spaces in each row with E = T_base M by parallel
transport along that row, starting with the same frame at the fixed base.
Thus D_t = ∂t and D_s = ∂s + A. The two velocity fields in this frame are
u = F_t and w = F_s. The torsion-free equation is D_s u = D_t w. The
curvature R(F_t,F_s) acts via [D_t,D_s], evaluated on constant sections.
These are pullback frame coordinates. The result applies even without
assuming the data come from an immersion or that the connection is metric.

On each closed strip use C¹ extensions of the fields and remaining developed
displacement. The latter is computed by integration, and has this regularity
for smooth strips. At the seams w and A agree. The field u can jump, as it
does at polygon corners. The condition on u at s = 1 says that each edge is
geodesic with the given transported velocity X and length ℓ, after rescaling.

The curvature integral uses the remaining developed displacement as weight.
Take the norm of the vector identity to get the requested magnitude. For a
based filling by a disk the reference loop is constant. Without a filling
the reference term matters even in flat geometry: on ℝ/ℤ the three positive
edges of length 1/3 close modulo the period yet develop to displacement 1.
The first identity is an alternative formula requiring no filling at all.
-/

namespace OMA.S_mo_172713
open Set MeasureTheory
noncomputable section
abbrev P := ℝ × ℝ
def square : Set P := Icc (0,0) (1,1)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def polygon (N : ℕ) (ℓ : ℕ → ℝ) (X : ℕ → E) : E :=
  ∑ i ∈ Finset.range N, ℓ i • X i

def Dt (Z : P → E) (z : P) := fderiv ℝ Z z (0,1)
def Ds (A : P → E →L[ℝ] E) (Z : P → E) (z : P) :=
  fderiv ℝ Z z (1,0) + A z (Z z)
def curvature (A : P → E →L[ℝ] E) (z : P) (v : E) :=
  Dt (Ds A (fun _ => v)) z - Ds A (Dt (fun _ => v)) z

def edge (u : P → E) (s : ℝ) := ∫ t in (0:ℝ)..1, u (s,t)
def development (N : ℕ) (u : ℕ → P → E) (s : ℝ) :=
  ∑ i ∈ Finset.range N, edge (u i) s
def remaining (N : ℕ) (u : ℕ → P → E) (i : ℕ) (z : P) :=
  (∫ t in z.2..1, u i (z.1,t)) + ∑ j ∈ Finset.Ico (i+1) N, edge (u j) z.1

structure Sweep (N : ℕ) (u w : ℕ → P → E) (A : ℕ → P → E →L[ℝ] E) : Prop where
  cu : ∀ i < N, ContDiff ℝ 1 (u i)
  cw : ∀ i < N, ContDiff ℝ 1 (w i)
  cA : ∀ i < N, ContDiff ℝ 1 (A i)
  cr : ∀ i < N, ContDiff ℝ 1 (remaining N u i)
  torsion : ∀ i < N, ∀ z ∈ square, Ds (A i) (u i) z = Dt (w i) z
  join : ∀ i, i+1 < N → ∀ s ∈ Icc (0:ℝ) 1,
    w i (s,1) = w (i+1) (s,0) ∧ A i (s,1) = A (i+1) (s,0)
  initial : ∀ s ∈ Icc (0:ℝ) 1, w 0 (s,0) = 0 ∧ A 0 (s,0) = 0
  final : ∀ i, i+1 = N → ∀ s ∈ Icc (0:ℝ) 1, w i (s,1) = 0

def surface (N : ℕ) (u : ℕ → P → E) (A : ℕ → P → E →L[ℝ] E) :=
  ∑ i ∈ Finset.range N, ∫ z in square, curvature (A i) z (remaining N u i z)

def Claim : Prop :=
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (N : ℕ) (ℓ : ℕ → ℝ) (X : ℕ → V), (∀ i < N, ‖X i‖ = 1) →
    2 * ‖polygon N ℓ X‖ ^ 2 +
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ℓ i * ℓ j * ‖X i - X j‖ ^ 2)
      = 2 * (∑ i ∈ Finset.range N, ℓ i) ^ 2) ∧
  (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (N : ℕ) (ℓ : ℕ → ℝ) (X : ℕ → V) (u w : ℕ → P → V) (A : ℕ → P → V →L[ℝ] V),
    Sweep N u w A →
    (∀ i < N, ∀ t ∈ Icc (0:ℝ) 1, u i (1,t) = ℓ i • X i) →
    polygon N ℓ X = development N u 0 - surface N u A ∧
    ((∀ i < N, ∀ t ∈ Icc (0:ℝ) 1, u i (0,t) = 0) →
      ‖polygon N ℓ X‖ = ‖surface N u A‖)) ∧
  (let v := polygon 3 (fun _ => 1/3) (fun _ => (1:ℝ))
   (v : AddCircle (1:ℝ)) = 0 ∧ v = 1)

end
theorem main : Claim := by
  sorry
end OMA.S_mo_172713
