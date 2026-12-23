import Mathlib

/-!
# The space of holomorphic maps on a plane domain, and its conformal locus

Source: https://mathoverflow.net/questions/53360
Credit: @pankajarm

The question. For an open set U, do the holomorphic maps U → ℂ, with the
compact-open topology, carry a manifold structure (the update suggests a
Fréchet one), and what can be said about the subset A of conformal maps, those
with nowhere vanishing derivative? The asker believes A is closed and asks
whether A contains affine subspaces modelled on spaces of holomorphic maps
(whether conformal plus holomorphic stays conformal).

The answer formalized here.
* For every open U ⊆ ℂ the holomorphic maps form a closed complex subspace of
  the continuous maps with the compact-open topology, and this subspace is a
  Fréchet space: a complete metrizable locally convex topological vector
  space. So it is a Fréchet manifold with a single global chart, and every
  tangent space is the space itself.
* For U open and connected (and nonempty), the conformal locus is nonempty
  but NOT closed: the maps z ↦ z / (n + 1) are conformal and tend to 0.
* For U open and connected, a whole complex affine line f + ℂ g through a
  conformal map f stays conformal exactly when g is constant. So the only
  affine subspaces inside the conformal locus are translates by constants.

Reading choices. U is an open subset of ℂ (a domain of the Riemann sphere
avoiding ∞; the answer for domains through ∞ is the same after a Möbius
change of variable, which we do not formalize). A continuous map on U is
holomorphic when its extension by zero to ℂ is complex differentiable at every
point of U; conformal means holomorphic with nowhere vanishing derivative, as
in the question. Part 2 of the question (varying domains) asks for no
specific topology and is not formalized.
-/

namespace OMA.S_mo_53360

open TopologicalSpace

/-- A continuous map on `U`, extended by zero to the whole plane. -/
noncomputable def planeExt {U : Set ℂ} (f : C(U, ℂ)) : ℂ → ℂ :=
  Function.extend Subtype.val f 0

/-- The complex subspace of continuous maps on `U` that are holomorphic on `U`. -/
noncomputable def HolMaps (U : Set ℂ) : Submodule ℂ C(U, ℂ) where
  carrier := {f | ∀ z : U, DifferentiableAt ℂ (planeExt f) z}
  zero_mem' := by
    intro z
    have h : planeExt (0 : C(U, ℂ)) = 0 := by
      funext w
      by_cases hw : ∃ x : U, x.1 = w
      · obtain ⟨x, rfl⟩ := hw
        simp [planeExt]
      · simp [planeExt, Function.extend_apply' _ _ _ hw]
    rw [h]
    exact differentiableAt_const 0
  add_mem' := by
    intro f g hf hg z
    have h : planeExt (f + g) = planeExt f + planeExt g := by
      funext w
      by_cases hw : ∃ x : U, x.1 = w
      · obtain ⟨x, rfl⟩ := hw
        simp [planeExt]
      · simp [planeExt, Function.extend_apply' _ _ _ hw]
    rw [h]
    exact (hf z).add (hg z)
  smul_mem' := by
    intro a f hf z
    have h : planeExt (a • f) = a • planeExt f := by
      funext w
      by_cases hw : ∃ x : U, x.1 = w
      · obtain ⟨x, rfl⟩ := hw
        simp [planeExt]
      · simp [planeExt, Function.extend_apply' _ _ _ hw]
    rw [h]
    exact (hf z).const_smul a

/-- The conformal locus: holomorphic maps whose derivative vanishes nowhere on `U`. -/
def ConformalLocus (U : Set ℂ) : Set (HolMaps U) :=
  {f | ∀ z : U, deriv (planeExt (f : C(U, ℂ))) z ≠ 0}

theorem main :
    ∀ U : Set ℂ, IsOpen U →
      (IsClosed (HolMaps U : Set C(U, ℂ)) ∧
        CompleteSpace (HolMaps U) ∧ MetrizableSpace (HolMaps U) ∧
        IsTopologicalAddGroup (HolMaps U) ∧ ContinuousSMul ℂ (HolMaps U) ∧
        LocallyConvexSpace ℝ ((HolMaps U).restrictScalars ℝ)) ∧
      (IsConnected U →
        (ConformalLocus U).Nonempty ∧ ¬ IsClosed (ConformalLocus U) ∧
        ∀ f ∈ ConformalLocus U, ∀ g : HolMaps U,
          ((∀ a : ℂ, f + a • g ∈ ConformalLocus U) ↔
            ∃ c : ℂ, (g : C(U, ℂ)) = ContinuousMap.const U c)) := by
  sorry

end OMA.S_mo_53360
