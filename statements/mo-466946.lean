import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# Nontrivial topological homotopy-ribbon self-concordances of knots

Source: https://mathoverflow.net/questions/466946
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We state the topological version from the discussion. There is a locally flat
homotopy-ribbon concordance from an oriented knot to itself whose annulus is not
ambiently isotopic to the product annulus relative to both boundary spheres. The
annulus parametrization restricts to the same knot parametrization at both ends.
-/

namespace OMA.S_mo_466946

open scoped unitInterval

abbrev Circle := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
abbrev ThreeSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
abbrev Cylinder := ThreeSphere × I

/-- An endpoint of the concordance parameter interval. -/
def IsEnd (t : I) : Prop := t = 0 ∨ t = 1

/-- A chart of pairs in open neighborhoods of a point and its model. -/
def HasPairChart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set X) (x : X) (B : Set Y) (y : Y) : Prop :=
  ∃ (U : Set X) (V : Set Y) (hx : x ∈ U) (hy : y ∈ V),
    IsOpen U ∧ IsOpen V ∧
    ∃ h : U ≃ₜ V, h ⟨x, hx⟩ = ⟨y, hy⟩ ∧
      ∀ p : U, p.val ∈ A ↔ (h p).val ∈ B

/-- A locally flat knot in the three-sphere. -/
def IsKnot (k : Circle → ThreeSphere) : Prop :=
  Topology.IsEmbedding k ∧
  ∀ x ∈ Set.range k,
    HasPairChart (Set.range k) x {u : Fin 3 → ℝ | u 1 = 0 ∧ u 2 = 0} (0 : Fin 3 → ℝ)

abbrev HalfSpace := {u : Fin 4 → ℝ // 0 ≤ u 3}

/-- Local flatness of the annulus, with a half-space chart at the boundary. -/
def IsLocallyFlatAnnulus (k : Circle → ThreeSphere) (A : Set Cylinder) : Prop :=
  (∃ f : Circle × I → Cylinder, Topology.IsEmbedding f ∧ Set.range f = A ∧
    (∀ x t, IsEnd t → f (x, t) = (k x, t)) ∧
    (∀ q, IsEnd (f q).2 ↔ IsEnd q.2)) ∧
  ∀ q ∈ A,
    (IsEnd q.2 →
      HasPairChart A q {u : HalfSpace | u.val 1 = 0 ∧ u.val 2 = 0}
        (⟨0, le_rfl⟩ : HalfSpace)) ∧
    (¬ IsEnd q.2 →
      HasPairChart A q {u : Fin 4 → ℝ | u 1 = 0 ∧ u 2 = 0} (0 : Fin 4 → ℝ))

/-- The inclusion from a knot complement at an endpoint into the annulus complement. -/
def endInclusion {K : Set ThreeSphere} {A : Set Cylinder} (t : I)
    (h : ∀ x : ThreeSphere, (x, t) ∈ A ↔ x ∈ K) : C(↑Kᶜ, ↑Aᶜ) where
  toFun x := ⟨(x.val, t), fun hx => x.property ((h x.val).mp hx)⟩
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _

/-- The two endpoint inclusions induce an injection and a surjection, respectively. -/
def IsHomotopyRibbon (K : Set ThreeSphere) (A : Set Cylinder) : Prop :=
  ∃ (h₀ : ∀ x : ThreeSphere, (x, (0 : I)) ∈ A ↔ x ∈ K)
    (h₁ : ∀ x : ThreeSphere, (x, (1 : I)) ∈ A ↔ x ∈ K)
    (x₀ x₁ : ↑Kᶜ),
    Function.Injective (FundamentalGroup.map (endInclusion 0 h₀) x₀) ∧
      Function.Surjective (FundamentalGroup.map (endInclusion 1 h₁) x₁)

/-- A time-preserving homeomorphism of the cylinder times the isotopy interval
gives an ambient isotopy. It starts at the identity and fixes both end spheres. -/
def IsProductUpToIsotopy (K : Set ThreeSphere) (A : Set Cylinder) : Prop :=
  ∃ H : (I × Cylinder) ≃ₜ (I × Cylinder),
    (∀ t q, (H (t, q)).1 = t) ∧
    (∀ q : Cylinder, H (0, q) = (0, q)) ∧
    (∀ t (q : Cylinder), IsEnd q.2 → H (t, q) = (t, q)) ∧
    (fun q : Cylinder => (H (1, q)).2) '' A = K ×ˢ (Set.univ : Set I)

theorem main :
    ∃ (k : Circle → ThreeSphere) (A : Set Cylinder),
      IsKnot k ∧ IsLocallyFlatAnnulus k A ∧ IsHomotopyRibbon (Set.range k) A ∧
        ¬ IsProductUpToIsotopy (Set.range k) A := by
  sorry

end OMA.S_mo_466946
