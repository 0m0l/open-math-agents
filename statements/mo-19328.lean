import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Recognizing a single CW cell attachment

Source: https://mathoverflow.net/questions/19328 (Thomas Kragh)
Credit: @samuelkahessay

Use the characteristic map formulation in the author's remark. The open
cell can be reparametrized. Its characteristic map must take the entire
boundary into the old complex. Since the old complex is finite and the
ambient space is Hausdorff, the finite closed cover gives the weak topology.

The criterion uses only the open cell and the unique compatible uniformity
of the compact Hausdorff space. No control on the inverse at the boundary
is required. We use the sup norm disks of Mathlib's CW complexes.
-/

namespace OMA.S_mo_19328

open Metric Set Topology

abbrev InteriorDisk (n : ℕ) := ↥(ball (0 : Fin n → ℝ) 1)
abbrev Disk (n : ℕ) := ↥(closedBall (0 : Fin n → ℝ) 1)

def incl (n : ℕ) : InteriorDisk n → Disk n := inclusion ball_subset_closedBall

def Attaches {Y : Type*} [TopologicalSpace Y] (X : Set Y) (n : ℕ) : Prop :=
  ∃ (h : InteriorDisk n ≃ₜ ↥(Xᶜ)) (F : Disk n → Y), Continuous F ∧
    (∀ x, F (incl n x) = (h x : Y)) ∧
    ∀ z : Disk n, z.val ∈ sphere 0 1 → F z ∈ X

theorem main :
    ∀ (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (X : Set Y) [CWComplex X] [CWComplex.Finite X] (n : ℕ),
      (∀ m, n ≤ m → IsEmpty (RelCWComplex.cell X m)) →
      (0 < n → Nonempty (RelCWComplex.cell X (n - 1))) →
      IsOpen Xᶜ → Nonempty (InteriorDisk n ≃ₜ ↥(Xᶜ)) →
      (Attaches X n ↔ ∃ h : InteriorDisk n ≃ₜ ↥(Xᶜ),
        @UniformContinuous _ Y _ uniformSpaceOfCompactR1 (Subtype.val ∘ h)) := by
  sorry

end OMA.S_mo_19328
