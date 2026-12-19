import Mathlib

/-!
Source: https://mathoverflow.net/questions/150123

Does every absolute cohomology theory with a Mayer–Vietoris property on
finite-dimensional countable CW complexes extend, uniquely up to isomorphism,
to an additive cohomology theory on all CW complexes? Does the same hold for
integer-graded equivariant cohomology of (G)-CW complexes for every compact
Lie group (G)?

An absolute theory here consists of homotopy-invariant contravariant functors
on spaces, with natural connecting maps giving the Mayer–Vietoris long exact
sequence. This uses the Mayer–Vietoris formulation in the question. In
particular, it imposes no separate empty-space normalization or additivity
axiom on the input. Additivity of the extension means the canonical
restriction map for a disjoint union is an isomorphism onto the product.
Countability means countably many cells (orbit cells in the equivariant case).
All continuous maps, equivariant in the equivariant case, are allowed.
-/

namespace OMA.S_mo_150123

open CategoryTheory CategoryTheory.Limits Opposite Topology Set Metric
open scoped Manifold ContDiff

structure Geometry (C : Type*) [Category C] where
  space : C ⥤ TopCat.{0}
  homotopic : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y) → Prop
  cover : Square C → Prop

def underlyingCover {C : Type*} [Category C] (U : C ⥤ TopCat.{0})
    (subcomplexCover : ∀ X : C, Set (U.obj X) → Set (U.obj X) → Prop)
    (s : Square C) : Prop :=
  let a := Set.range (U.map s.f₂₄)
  let b := Set.range (U.map s.f₃₄)
  IsEmbedding (U.map s.f₁₂) ∧ IsEmbedding (U.map s.f₁₃) ∧
    IsEmbedding (U.map s.f₂₄) ∧ IsEmbedding (U.map s.f₃₄) ∧
    Set.range (U.map (s.f₁₂ ≫ s.f₂₄)) = a ∩ b ∧
    (interior a ∪ interior b = univ ∨ (a ∪ b = univ ∧ subcomplexCover s.X₄ a b))

def ordinarySubcomplexCover (X : TopCat.{0}) (A B : Set X) : Prop :=
  ∃ c : CWComplex (univ : Set X),
    letI := c
    ∃ A' B' : CWComplex.Subcomplex (univ : Set X),
      (A' : Set X) = A ∧ (B' : Set X) = B

def ordinary : Geometry TopCat.{0} where
  space := 𝟭 _
  homotopic f g := Nonempty (TopCat.Homotopy f g)
  cover := underlyingCover (𝟭 _) ordinarySubcomplexCover

def cw : ObjectProperty TopCat.{0} :=
  fun X => T2Space X ∧ Nonempty (CWComplex (univ : Set X))

def smallCW : ObjectProperty TopCat.{0} := fun X =>
  T2Space X ∧ ∃ c : CWComplex (univ : Set X),
    Countable (Σ n, c.cell n) ∧ ∃ N : ℕ, ∀ n ≥ N, IsEmpty (c.cell n)

def smallCW_le_cw : smallCW ≤ cw := by
  rintro X ⟨hX, c, _, _⟩
  exact ⟨hX, ⟨c⟩⟩

abbrev GSpace (G : Type) [Group G] := Action TopCat.{0} G

/-- Characteristic maps of orbit cells. Their restrictions to the open disks
are embeddings. The weak topology and the boundary condition give the
skeletal attachment of these cells. -/
structure EquivariantCW {G : Type} [Group G] [TopologicalSpace G] (X : GSpace G) where
  cell : ℕ → Type
  stab : ∀ n, cell n → Subgroup G
  stab_closed : ∀ n i, IsClosed (stab n i : Set G)
  char : ∀ n (i : cell n), ((G ⧸ stab n i) × (Fin n → ℝ)) → X.V
  equivariant : ∀ n i (g h : G) (v : Fin n → ℝ), v ∈ closedBall 0 1 →
    char n i (QuotientGroup.mk (g * h), v) =
      (TopCat.Hom.hom (X.ρ g)) (char n i (QuotientGroup.mk h, v))
  continuousOn_char : ∀ n i, ContinuousOn (char n i) (univ ×ˢ closedBall 0 1)
  embedding_char : ∀ n i, IsEmbedding ((univ ×ˢ ball 0 1).domRestrict (char n i))
  disjoint_cells : (univ : Set (Σ n, cell n)).PairwiseDisjoint
    (fun p => char p.1 p.2 '' (univ ×ˢ ball 0 1))
  boundary : ∀ n i, char n i '' (univ ×ˢ sphere 0 1) ⊆
    ⋃ m, ⋃ (_ : m < n), ⋃ j : cell m, char m j '' (univ ×ˢ ball 0 1)
  covers : (⋃ n, ⋃ i : cell n, char n i '' (univ ×ˢ ball 0 1)) = univ
  weak_topology : ∀ S : Set X.V,
    (∀ n i, IsClosed (S ∩ char n i '' (univ ×ˢ closedBall 0 1))) → IsClosed S

def EquivariantCW.IsSubcomplex {G : Type} [Group G] [TopologicalSpace G]
    {X : GSpace G} (c : EquivariantCW X) (A : Set X.V) : Prop :=
  IsClosed A ∧ ∃ I : ∀ n, Set (c.cell n),
    (⋃ n, ⋃ i : I n, c.char n i.1 '' (univ ×ˢ ball 0 1)) = A

def equivariantSubcomplexCover {G : Type} [Group G] [TopologicalSpace G]
    (X : GSpace G) (A B : Set X.V) : Prop :=
  ∃ c : EquivariantCW X, c.IsSubcomplex A ∧ c.IsSubcomplex B

def equivariant {G : Type} [Group G] [TopologicalSpace G] : Geometry (GSpace G) where
  space := Action.forget _ _
  homotopic {X Y} f g :=
    ∃ H : TopCat.Homotopy f.hom g.hom,
      ∀ (a : G) (t : unitInterval) (x : X.V), H (t, (TopCat.Hom.hom (X.ρ a)) x) = (TopCat.Hom.hom (Y.ρ a)) (H (t, x))
  cover := underlyingCover (Action.forget _ _) equivariantSubcomplexCover

def continuousAction {G : Type} [Group G] [TopologicalSpace G]
    (X : GSpace G) : Prop :=
  Continuous (fun p : G × X.V => (TopCat.Hom.hom (X.ρ p.1)) p.2)

def gcw {G : Type} [Group G] [TopologicalSpace G] : ObjectProperty (GSpace G) :=
  fun X => T2Space X.V ∧ continuousAction X ∧ Nonempty (EquivariantCW X)

def smallGCW {G : Type} [Group G] [TopologicalSpace G] : ObjectProperty (GSpace G) :=
  fun X => T2Space X.V ∧ continuousAction X ∧ ∃ c : EquivariantCW X,
    Countable (Σ n, c.cell n) ∧ ∃ N : ℕ, ∀ n ≥ N, IsEmpty (c.cell n)

def smallGCW_le_gcw {G : Type} [Group G] [TopologicalSpace G] :
    (smallGCW (G := G)) ≤ gcw := by
  rintro X ⟨hX, hact, c, _, _⟩
  exact ⟨hX, hact, ⟨c⟩⟩

section Theory

variable {C : Type*} [Category C] (D : Geometry C) (P Q : ObjectProperty C)

abbrev Admissible (s : Square P.FullSubcategory) : Prop := D.cover (s.map P.ι)

variable {D P Q}

def restrictPair (H : P.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{0})
    (s : Square P.FullSubcategory) :
    H.obj (op s.X₄) → H.obj (op s.X₂) × H.obj (op s.X₃) :=
  fun x => (H.map s.f₂₄.op x, H.map s.f₃₄.op x)

def difference (H : P.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{0})
    (s : Square P.FullSubcategory) :
    H.obj (op s.X₂) × H.obj (op s.X₃) → H.obj (op s.X₁) :=
  fun x => H.map s.f₁₂.op x.1 - H.map s.f₁₃.op x.2

structure AbsoluteTheory (D : Geometry C) (P : ObjectProperty C) where
  H : ℤ → P.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{0}
  homotopy : ∀ n {X Y : P.FullSubcategory} (f g : X ⟶ Y),
    D.homotopic (P.ι.map f) (P.ι.map g) → (H n).map f.op = (H n).map g.op
  boundary : ∀ (s : Square P.FullSubcategory), Admissible D P s → ∀ n : ℤ,
    (H n).obj (op s.X₁) ⟶ (H (n + 1)).obj (op s.X₄)
  naturality : ∀ {s t : Square P.FullSubcategory}
      (hs : Admissible D P s) (ht : Admissible D P t) (f : s ⟶ t) n,
    (H n).map f.τ₁.op ≫ boundary s hs n =
      boundary t ht n ≫ (H (n + 1)).map f.τ₄.op
  exact_pair : ∀ (s : Square P.FullSubcategory), Admissible D P s → ∀ n,
    Function.Exact (restrictPair (H n) s) (difference (H n) s)
  exact_intersection : ∀ (s : Square P.FullSubcategory) (hs : Admissible D P s) n,
    Function.Exact (difference (H n) s) (boundary s hs n)
  exact_union : ∀ (s : Square P.FullSubcategory) (hs : Admissible D P s) n,
    Function.Exact (boundary s hs n) (restrictPair (H (n + 1)) s)

def AbsoluteTheory.Additive (E : AbsoluteTheory D P) : Prop :=
  ∀ (ι : Type) (X : ι → P.FullSubcategory) (Y : P.FullSubcategory)
      (j : ∀ i, X i ⟶ Y),
    Nonempty (IsColimit (Cofan.mk ((P.ι ⋙ D.space).obj Y)
      (fun i => (P.ι ⋙ D.space).map (j i)))) →
    ∀ n : ℤ, Function.Bijective (fun x : (E.H n).obj (op Y) => fun i =>
      (E.H n).map (j i).op x)

abbrev includeFull (h : P ≤ Q) : P.FullSubcategory ⥤ Q.FullSubcategory :=
  ObjectProperty.ιOfLE h

def includeCover (h : P ≤ Q) {s : Square P.FullSubcategory} (hs : Admissible D P s) :
    Admissible D Q (s.map (includeFull h)) := hs

/-- An isomorphism to the restriction of a theory, preserving the connecting
maps. Equality of the predicates is allowed, giving an isomorphism of theories. -/
structure RestrictionIso (h : P ≤ Q) (F : AbsoluteTheory D P) (E : AbsoluteTheory D Q) where
  iso : ∀ n : ℤ, F.H n ≅ (includeFull h).op ⋙ E.H n
  boundary : ∀ (s : Square P.FullSubcategory) (hs : Admissible D P s) n,
    F.boundary s hs n ≫ (iso (n + 1)).hom.app (op s.X₄) =
      (iso n).hom.app (op s.X₁) ≫ E.boundary (s.map (includeFull h)) (includeCover h hs) n

def ExtensionProperty (D : Geometry C) (h : P ≤ Q) : Prop :=
  ∀ F : AbsoluteTheory D P, ∃ E : AbsoluteTheory D Q,
    E.Additive ∧ Nonempty (RestrictionIso h F E) ∧
      ∀ E' : AbsoluteTheory D Q, E'.Additive → Nonempty (RestrictionIso h F E') →
        Nonempty (RestrictionIso (le_refl Q) E E')

end Theory

def EquivariantExtension : Prop :=
  ∀ (d : ℕ) (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G],
    ExtensionProperty (equivariant (G := G)) smallGCW_le_gcw

theorem main : ExtensionProperty ordinary smallCW_le_cw ∧ EquivariantExtension := by
  sorry

end OMA.S_mo_150123
