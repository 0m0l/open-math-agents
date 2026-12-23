import Mathlib

open CategoryTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace OMA.S_mo_76868

universe u v w

/-- The real coordinate space of an $n$-dimensional smooth manifold. -/
abbrev Model (n : ℕ) := Fin n → ℝ
abbrev ModelCorners (n : ℕ) := 𝓘(ℝ, Model n)

/-- A finite-dimensional Hausdorff, second-countable smooth real manifold without boundary. -/
structure SmoothManifold where
  carrier : Type u
  dim : ℕ
  topology : TopologicalSpace carrier
  hausdorff : @T2Space carrier topology
  countable : @SecondCountableTopology carrier topology
  atlas : @ChartedSpace (Model dim) inferInstance carrier topology
  smooth : letI := topology; letI := atlas; IsManifold (ModelCorners dim) ∞ carrier

instance : CoeSort SmoothManifold (Type u) := ⟨SmoothManifold.carrier⟩
instance (X : SmoothManifold) : TopologicalSpace X := X.topology
instance (X : SmoothManifold) : T2Space X := X.hausdorff
instance (X : SmoothManifold) : SecondCountableTopology X := X.countable
instance (X : SmoothManifold) : ChartedSpace (Model X.dim) X := X.atlas
instance (X : SmoothManifold) : IsManifold (ModelCorners X.dim) ∞ X := X.smooth

abbrev SmoothManifold.Map (X Y : SmoothManifold) := C^∞⟮ModelCorners X.dim, X; ModelCorners Y.dim, Y⟯

instance : Category SmoothManifold where
  Hom := SmoothManifold.Map
  id X := ContMDiffMap.id
  comp f g := g.comp f

instance {X Y : SmoothManifold} : CoeFun (X ⟶ Y) (fun _ => X → Y) :=
  ⟨fun f => (f : X.Map Y).val⟩

/-- There is no equivalence between the category of smooth manifolds and the opposite
of the category of commutative monoid objects in an additive symmetric monoidal category.
See https://mathoverflow.net/questions/76868. -/
theorem main :
    ∀ (C : Type v) [Category.{w} C] [Preadditive C] [Limits.HasFiniteBiproducts C]
      [MonoidalCategory C] [SymmetricCategory C],
      ¬ Nonempty (SmoothManifold.{0} ≌ (CommMon C)ᵒᵖ) := by
  sorry

end OMA.S_mo_76868
