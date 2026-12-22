import Mathlib

/-!
# Holonomic sections generate the jet bundle over the smooth functions

Source: https://mathoverflow.net/questions/323552
Asked by user126256. Credit: @evnsnclr.
Resolution in Bertram Arnold's comment:
https://mathoverflow.net/questions/323552#comment-807228

For a smooth vector bundle over a smooth manifold and any nonnegative order,
every smooth section of its jet bundle is a finite sum of jet prolongations
of global smooth sections multiplied by global smooth real-valued functions.

The opening sentence's vector bundle over M with a kth jet bundle is read in
the usual real smooth category, with finite-dimensional Hausdorff second-countable
manifolds without boundary and finite-rank smooth real vector bundles. This is
the setting of the comment's local reduction to a trivial bundle over Euclidean
space. Compactness and connectedness are unrestricted. The explicit inclusion
of zero in the opening sentence is represented by Lean's natural numbers.

Jet coordinates are the unnormalized iterated derivatives from order zero
through order k in the base charts and bundle trivializations. At each base
point, one common local smooth representative in all available coordinates
expresses jet compatibility. Smoothness of a jet section is smoothness of its
coordinate arrays as the base point varies. The module generation in the
question is expressed by the finite-sum criterion, with scalar multiplication
on each jet fiber.

Not stated here: The Hamiltonian-vector-field analogy and the suggested
tubular-neighborhood approach are motivation for the jet generation question.

Controls run in exact rational arithmetic: for the trivial real line bundle
over the real line at orders 0, 1, and 2, the derivatives of the monomials
through the given order were weighted to reconstruct the jet array with
entries x² + 1, 2x − 3, and x + 4, truncated at that order. The reconstruction
matched all prescribed coordinates at x = −2, 0, and 3/2. At positive orders
the prescribed first derivative differs from the derivative of the value
coordinate, so these tests included nonholonomic jet data.
-/

namespace OMA.S_mo_323552

open Bundle
open scoped Manifold BigOperators ContDiff

variable (H : Type*) {M : Type*} (F : Type*)
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : M → Type*) [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

/-- The overlap of the base chart at a and the bundle trivialization at b. -/
def jetDomain (a b : M) : Set M :=
  (extChartAt 𝓘(ℝ, H) a).source ∩ (trivializationAt F V b).baseSet

/-- The ambient space for the derivative of order m in bundle coordinates. -/
abbrev JetDerivative (m : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ H) F

/-- A section of the local Taylor-coordinate spaces, before compatibility and smoothness. -/
abbrev JetCoordinates (k : ℕ) :=
  ∀ a b : M, jetDomain H F V a b → (m : Fin (k + 1)) → JetDerivative H F m.val

/-- The Taylor-coordinate array of a section in the indicated charts. -/
noncomputable def jetProlongation (k : ℕ) (s : ∀ x, V x) : JetCoordinates H F V k :=
  fun a b x m ↦
    let c := extChartAt 𝓘(ℝ, H) a
    let e := trivializationAt F V b
    iteratedFDeriv ℝ m.val
      (fun z ↦ (e (TotalSpace.mk' F (c.symm z) (s (c.symm z)))).2) (c x.val)

/-- Compatible Taylor-coordinate arrays that vary smoothly over the base. -/
def IsSmoothJetSection {k : ℕ} (σ : JetCoordinates H F V k) : Prop :=
  (∀ x : M, ∃ (U : Set M) (s : ∀ y, V y),
    IsOpen U ∧ x ∈ U ∧
    ContMDiffOn 𝓘(ℝ, H) (𝓘(ℝ, H).prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F y (s y)) U ∧
    ∀ (a b : M) (hx : x ∈ jetDomain H F V a b) (m : Fin (k + 1)),
      σ a b ⟨x, hx⟩ m = jetProlongation H F V k s a b ⟨x, hx⟩ m) ∧
  (∀ (a b : M) (m : Fin (k + 1)),
    ∃ g : M → JetDerivative H F m.val,
      ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, JetDerivative H F m.val) ∞ g (jetDomain H F V a b) ∧
      ∀ x : jetDomain H F V a b, g x.val = σ a b x m)

theorem main :
    ∀ [FiniteDimensional ℝ H] [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, H) ∞ M] [FiniteDimensional ℝ F]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, H)]
    (k : ℕ) (σ : JetCoordinates H F V k), IsSmoothJetSection H F V σ →
    ∃ (N : ℕ) (f : Fin N → C^∞⟮𝓘(ℝ, H), M; 𝓘(ℝ), ℝ⟯)
      (s : Fin N → Cₛ^∞⟮𝓘(ℝ, H); F, V⟯),
      ∀ (a b : M) (x : jetDomain H F V a b) (m : Fin (k + 1)),
        σ a b x m = ∑ i : Fin N, f i x.val • jetProlongation H F V k (s i) a b x m := by
  sorry

end OMA.S_mo_323552
