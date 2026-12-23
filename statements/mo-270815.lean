import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.RingTheory.Smooth.Basic

/-!
# MO 270815. Top strata can miss smooth points

https://mathoverflow.net/questions/270815

The final question asks whether, independently of the pseudomanifold
stratification, the union of top strata must be exactly the algebraic
smooth locus. Take the affine complex line, and refine the one-stratum
filtration by making the origin a zero-dimensional stratum.

We exhibit the filtered local model explicitly. Away from the origin
the dense open stratum has its ordinary plane charts. A closed neighborhood
of the only lower stratum is the quotient of the compact circle times
[0,1], collapsing exactly the circle at height zero. Restricting to the
open ball gives the open cone chart. The punctured plane is the open
positive cylinder. The refinement is even Whitney: in the ambient plane
all upper tangent spaces are the entire plane, containing every limiting
secant and the lower tangent. Yet the coordinate algebra is smooth
everywhere and the top stratum excludes zero.
-/

open Metric Set Topology
namespace OMA.S_mo_270815

abbrev Link := sphere (0 : ℂ) 1
abbrev Cylinder := (↥Link) × Icc (0 : ℝ) 1
abbrev Disk := closedBall (0 : ℂ) 1
abbrev TopLayer : Set ℂ := {0}ᶜ

def ConeChart (p : Cylinder → ↥Disk) : Prop :=
  IsQuotientMap p ∧
  (∀ a, (p a).val = a.2.val • a.1.val) ∧
  (∀ a, (p a).val = 0 ↔ a.2.val = 0) ∧
  (∀ a b, p a = p b ↔ a = b ∨ (a.2.val = 0 ∧ b.2.val = 0))

theorem main :
    Algebra.Smooth ℂ (MvPolynomial Unit ℂ) ∧
    IsOpen TopLayer ∧ Dense TopLayer ∧ (0 : ℂ) ∉ TopLayer ∧
    IsCompact Link ∧ Disk ∈ 𝓝 (0 : ℂ) ∧
    Nonempty (↥TopLayer ≃ₜ (↥Link × Ioi (0 : ℝ))) ∧
    ∃ p : Cylinder → ↥Disk, ConeChart p := by
  sorry
end OMA.S_mo_270815
