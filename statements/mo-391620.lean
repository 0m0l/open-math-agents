import Mathlib

/-!
# Global action-angle coordinates for regular Lagrangian torus fibrations

Source: https://mathoverflow.net/questions/391620

The question asks for a criterion, or obstructions, for the existence of global
real-valued actions and torus-valued angles. The reply in the comments points to
Duistermaat's theory. We state the angle obstruction in its local-chart form.
Once the actions give the base as an open set `B ⊆ ℝⁿ`, choose a cover by local
canonical action-angle charts over these same actions. Global canonical angles
exist exactly when the differences on overlaps are a coboundary of closed
angle shifts. This is the zero-class test for the Lagrangian obstruction in
these coordinates. We also give an obstruction to the action part: a nonempty
compact base of positive dimension cannot be a single real action chart.

The inputs are the local action-angle charts, as supplied by the local
action-angle theorem for regular Lagrangian torus fibrations. The base projection
in each chart is the action projection. The chart model describes compatibility
with the symplectic form directly: with the actions fixed, a fiber-preserving
canonical change of angles is translation by a locally lifted closed one-form
`∑ᵢ sᵢ(a) daᵢ`. Closedness is symmetry of the derivative of the lift. In the
criterion the lift is local, so angles are taken modulo `ℤ` in each coordinate.
This formulation tests the angle obstruction over a specified action chart.
-/

namespace OMA.S_mo_391620

abbrev Actions (n : ℕ) := Fin n → ℝ
abbrev Angles (n : ℕ) := Fin n → AddCircle (1 : ℝ)

/-- A torus-valued shift represented locally by a smooth closed one-form. -/
def IsClosedShift {n : ℕ} {B : Set (Actions n)} {U : Set B} (s : U → Angles n) : Prop :=
  Continuous s ∧ ∀ b : U,
    ∃ (f : Actions n → Actions n) (D : Actions n →L[ℝ] Actions n),
      ContDiffAt ℝ ⊤ f b.val.val ∧ HasFDerivAt f D b.val.val ∧
      (∀ i j : Fin n, D (Pi.single j 1) i = D (Pi.single i 1) j) ∧
      ∀ᶠ a in nhds b.val.val, ∀ (ha : a ∈ B) (hU : (⟨a, ha⟩ : B) ∈ U) (i : Fin n),
        (f a i : AddCircle (1 : ℝ)) = s ⟨⟨a, ha⟩, hU⟩ i

/-- Local action-angle charts expressed over one common set of actions. -/
structure ActionAngleAtlas {n : ℕ} {B : Set (Actions n)} {M : Type} [TopologicalSpace M]
    (π : M → B) (ι : Type) where
  patch : ι → Set B
  isOpen_patch : ∀ i, IsOpen (patch i)
  cover : ∀ b : B, ∃ i, b ∈ patch i
  chart : ∀ i, (π ⁻¹' patch i : Set M) ≃ₜ (patch i × Angles n)
  chart_base : ∀ i (x : (π ⁻¹' patch i : Set M)), (chart i x).1.val = π x.val

/-- The overlap differences are canceled by one closed shift on each patch. -/
def HasCoboundary {n : ℕ} {B : Set (Actions n)} {M ι : Type} [TopologicalSpace M]
    {π : M → B} (A : ActionAngleAtlas π ι) : Prop :=
  ∃ s : ∀ i, A.patch i → Angles n, (∀ i, IsClosedShift (s i)) ∧
    ∀ (i j : ι) (x : M) (hi : π x ∈ A.patch i) (hj : π x ∈ A.patch j),
      (A.chart i ⟨x, hi⟩).2 - s i ⟨π x, hi⟩ =
        (A.chart j ⟨x, hj⟩).2 - s j ⟨π x, hj⟩

/-- A global product chart over the actions, canonical in every local chart. -/
def HasGlobalAngles {n : ℕ} {B : Set (Actions n)} {M ι : Type} [TopologicalSpace M]
    {π : M → B} (A : ActionAngleAtlas π ι) : Prop :=
  ∃ e : M ≃ₜ (B × Angles n), (∀ x, (e x).1 = π x) ∧
    ∀ i, ∃ s : A.patch i → Angles n, IsClosedShift s ∧
      ∀ (x : M) (hi : π x ∈ A.patch i),
        (e x).2 = (A.chart i ⟨x, hi⟩).2 - s ⟨π x, hi⟩

theorem main :
    (∀ {n : ℕ} {B : Set (Actions n)} {M ι : Type} [TopologicalSpace M]
      {π : M → B}, IsOpen B → Continuous π → ∀ A : ActionAngleAtlas π ι,
        HasGlobalAngles A ↔ HasCoboundary A) ∧
    (∀ {n : ℕ} (hn : 0 < n) {B : Set (Actions n)},
      IsOpen B → B.Nonempty → ¬ CompactSpace B) := by
  sorry

end OMA.S_mo_391620
