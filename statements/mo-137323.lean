import Mathlib

namespace OMA.S_mo_137323

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- The sections over an open in the inverse image, viewed as a module over the base open. -/
noncomputable def relativeSections (f : X ⟶ Y) (U : Y.Opens)
    (V : Set.Iic (f ⁻¹ᵁ U)) (M : X.Modules) : ModuleCat.{u} Γ(Y, U) :=
  (ModuleCat.restrictScalars (f.appLE U V.1 V.2).hom).obj (M.val.obj (op V.1))

/-- Restriction of sections on the opens contained in the inverse image. -/
noncomputable def relativePresheaf (f : X ⟶ Y) (U : Y.Opens) :
    X.Modules ⥤ ((Set.Iic (f ⁻¹ᵁ U))ᵒᵖ ⥤ ModuleCat.{u} Γ(Y, U)) where
  obj M :=
    { obj V := relativeSections f U V.unop M
      map := fun {V W} j ↦
        let ι : op V.unop.1 ⟶ op W.unop.1 := (homOfLE j.unop.le).op
        let restriction : relativeSections f U V.unop M →ₗ[Γ(Y, U)]
            relativeSections f U W.unop M :=
          { toFun := M.val.map ι
            map_add' := (M.val.map ι).hom.map_add
            map_smul' := fun r s ↦ by
              have h := M.val.map_smul ι ((f.appLE U V.unop.1 V.unop.2) r) s
              have hr := congrArg (fun a : Γ(Y, U) ⟶ Γ(X, W.unop.1) ↦ a r)
                (f.appLE_map V.unop.2 ι)
              let z : M.val.obj (op W.unop.1) := (M.val.map ι) s
              have hs := congrArg (fun a : Γ(X, W.unop.1) ↦
                @SMul.smul (X.ringCatSheaf.obj.obj (op W.unop.1)) (M.val.obj (op W.unop.1))
                  inferInstance a z) hr
              exact h.trans hs }
        ModuleCat.ofHom (X := relativeSections f U V.unop M)
          (Y := relativeSections f U W.unop M) restriction
      map_id V := by
        ext s
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (M.val.map_id _)) s
      map_comp j l := by
        ext s
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (M.val.map_comp _ _)) s }
  map := fun {M N} a ↦
    { app V := (ModuleCat.restrictScalars (f.appLE U V.unop.1 V.unop.2).hom).map
        (a.val.app (op V.unop.1))
      naturality V W j := by
        ext s
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (a.val.naturality _)) s }
  map_id M := by ext V s; rfl
  map_comp a b := by ext V s; rfl

noncomputable instance (f : X ⟶ Y) (U : Y.Opens) :
    (relativePresheaf f U).PreservesZeroMorphisms where
  map_zero M N := by ext V s; rfl

/-- A finite affine cover of the inverse image of an affine open in the base. -/
structure AffineCoverOver (f : X ⟶ Y) (U : Y.Opens) where
  size : ℕ
  opens : Fin size → Set.Iic (f ⁻¹ᵁ U)
  affine : ∀ a, IsAffineOpen (opens a).1
  cover : (⨆ a, (opens a).1) = f ⁻¹ᵁ U

/-- On an affine open a coherent sheaf is associated to a finite module. -/
def Coherent (M : X.Modules) : Prop :=
  ∀ (V : X.Opens) (hV : IsAffineOpen V),
    ∃ N : ModuleCat.{u} Γ(X, V), Module.Finite Γ(X, V) N ∧
      Nonempty ((Scheme.Modules.restrictFunctor V.ι).obj M ≅
        (Scheme.Modules.pullback hV.isoSpec.hom).obj (tilde N))

/-- Relative flatness tested on affine opens of the source lying over affine opens of the base. -/
def FlatOver (f : X ⟶ Y) (M : X.Modules) : Prop :=
  ∀ (U : Y.Opens), IsAffineOpen U →
    ∀ (V : Set.Iic (f ⁻¹ᵁ U)), IsAffineOpen V.1 →
      Module.Flat Γ(Y, U) (relativeSections f U V M)

noncomputable instance {C : Type*} [Category C] [HasFiniteProducts C]
    {A : Type*} [Category A] [Preadditive A] [HasProducts.{0} A]
    {n : ℕ} (V : Fin n → C) : (cechComplexFunctor (A := A) V).PreservesZeroMorphisms where
  map_zero P Q := by
    ext i
    apply Pi.hom_ext
    intro a
    let E := (FormalCoproduct.mk (Fin n) V).cech.obj (op (SimplexCategory.mk i))
    let π := Pi.π (fun j : E.I ↦ Q.obj (op (E.obj j))) a
    change (Limits.Pi.map (fun j : E.I ↦ (0 : P ⟶ Q).app (op (E.obj j)))) ≫ π = 0 ≫ π
    dsimp only [π]
    simp

/-- A complex computing hypercohomology over the inverse image of the base open. -/
noncomputable def cechTotal (f : X ⟶ Y) (U : Y.Opens) (c : AffineCoverOver f U)
    (F : CochainComplex X.Modules ℤ) : CochainComplex (ModuleCat.{u} Γ(Y, U)) ℤ := by
  classical
  exact if IsAffineOpen (f ⁻¹ᵁ U) then
    let sections := relativePresheaf f U ⋙ (evaluation _ _).obj (op ⟨f ⁻¹ᵁ U, Set.mem_Iic.mpr le_rfl⟩)
    (sections.mapHomologicalComplex (ComplexShape.up ℤ)).obj F
  else
    let B := relativePresheaf f U ⋙ cechComplexFunctor c.opens ⋙
      ComplexShape.embeddingUpNat.extendFunctor _
    HomologicalComplex₂.total ((B.mapHomologicalComplex (ComplexShape.up ℤ)).obj F)
      (ComplexShape.up ℤ)

/-- The total Čech complex on the fiber, using termwise extension of scalars. -/
noncomputable def fiberComplex (f : X ⟶ Y) (U : Y.Opens) (y : Y) (hy : y ∈ U)
    (c : AffineCoverOver f U) (F : CochainComplex X.Modules ℤ) :
    CochainComplex (ModuleCat.{u} (Y.residueField y)) ℤ :=
  ((ModuleCat.extendScalars (Y.evaluation U y hy).hom).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (cechTotal f U c F)

/-- The comparison on cohomology induced by extension of scalars on cochains. -/
noncomputable def comparison {R S : Type u} [CommRing R] [CommRing S]
    (g : R →+* S) (K : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) :
    (ModuleCat.extendScalars g).obj (K.homology i) ⟶
      (((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology i := by
  let L := ((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let G := ModuleCat.restrictScalars g
  let unitMap : K ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L :=
    { f := fun j ↦ (ModuleCat.extendRestrictScalarsAdj g).unit.app (K.X j)
      comm' := fun j l _ ↦ (ModuleCat.extendRestrictScalarsAdj g).unit.naturality (K.d j l) |>.symm }
  exact (ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _ |>.symm
    (HomologicalComplex.homologyMap unitMap i ≫
      (ShortComplex.homologyFunctorIso G).hom.app
        ((HomologicalComplex.shortComplexFunctor _ _ i).obj L))

/--
Base change for complex of coherent sheaves

Source: https://mathoverflow.net/questions/137323
Asker: Libli
Credit: @evnsnclr

For a proper morphism of varieties over a field, consider a bounded complex of
coherent sheaves with relatively flat cohomology sheaves. If the degree-`i`
hypercohomology of the fiber complex has constant dimension, the question asks
whether the canonical base-change map in that degree is an isomorphism at every
point.

The sentence introducing a proper morphism of varieties over `k` uses the
convention that varieties are integral separated schemes of finite type over
`k`, and that the morphism commutes with the structure maps. The sentence
introducing the bounded complex uses cohomological grading by the integers.
Its terms are coherent, encoded on affine opens by finite modules since the
varieties are locally Noetherian. Relative flatness of the cohomology sheaves
is tested by flatness of their section modules on affine charts over affine
base opens.

The dimension sentence fixes one degree `i`, and the final formula ranges
over all scheme points with their own residue fields. The tensor in the
displayed formula is ordinary tensor. On the left this restricts the given
complex term by term to the fiber. The equality in the base-change formula
means that the canonical comparison is an isomorphism.

Over an affine neighborhood `U` of `y`, a finite affine cover of its inverse
image computes hypercohomology by the total Čech complex. When the inverse
image is affine, the complex of sections over that open computes the same
hypercohomology. Properness gives quasi-compactness and separatedness, so such
covers exist and their intersections are affine. Cohomology in degree `i` of
the total complex computes the sections of the corresponding derived direct
image cohomology sheaf over `U`, using quasi-coherence.
After tensoring the cochains with the residue field, the same cover computes
hypercohomology of the termwise restriction on the fiber. Tensor commutes
with the finite products in each Čech degree. The resulting fiber dimensions
are independent of the neighborhood and cover, so the constancy hypothesis
can use one choice at each point. The induced map on cohomology
after scalar extension is the comparison in the question.

Control with exact rational matrix ranks. For the identity of the affine
line, write `R = ℚ[t]` and `Q = R/(t)`. In degree zero start the complexes
`R → Q` (quotient) and `R → R → Q` (multiplication by `t` then quotient),
and take their direct sum. The only nonzero cohomology before specialization
is `tR` in degree zero. In the one-open Čech calculation, both fiber
dimensions were one at `t = 0, 1, -1, 2`. The comparison sends the generator
of the specialized `tR` to the specialization of the cycle `(t, 0)`, giving
rank zero at the origin and rank one at the three other tested points.
For any point away from the origin, `t` is invertible in the residue field
and the same rank-one calculation applies, including at the generic point.
-/
theorem main : ∀ (k : Type u) [Field k] (X Y : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsIntegral Y] [IsSeparated p] [IsSeparated q]
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] [CompactSpace X] [CompactSpace Y]
    (f : X ⟶ Y) (_over : f ≫ q = p) [IsProper f]
    (F : CochainComplex X.Modules ℤ)
    (_bounded : ∃ a b : ℤ, ∀ j : ℤ, j < a ∨ b < j → IsZero (F.X j))
    (_coherent : ∀ j, Coherent (F.X j)) (_flat : ∀ j, FlatOver f (F.homology j))
    (i : ℤ)
    (_constant : ∃ d : Cardinal.{u},
      ∀ (y : Y), ∃ (U : Y.Opens) (hy : y ∈ U) (_ : IsAffineOpen U)
        (c : AffineCoverOver f U),
          Module.rank (Y.residueField y) ((fiberComplex f U y hy c F).homology i) = d),
    ∀ (y : Y) (U : Y.Opens) (hy : y ∈ U), IsAffineOpen U →
      ∀ c : AffineCoverOver f U,
        IsIso (comparison (Y.evaluation U y hy).hom (cechTotal f U c F) i) := by
  sorry

end OMA.S_mo_137323
