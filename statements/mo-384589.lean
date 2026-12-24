import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Data.PNat.Interval
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Topology.KrullDimension

/-!
# Coherent sheaves and space-filling curves

Source: https://mathoverflow.net/questions/384589

Let `X` be a smooth variety over a finite field of prime characteristic `p` (of dimension at least
`2`, the nontrivial range of Katz's space-filling curves). Suppose that for each `i ≥ 1`, `C_i` is
a smooth closed curve in `X` passing through all `𝔽_{p^i}`-points of `X`, and let
`Z_i = ⋃_{j=1}^i C_j` be the resulting increasing sequence of reduced closed subschemes
`Z_1 ⊆ Z_2 ⊆ ⋯` of `X` with transition closed immersions `ι_i : Z_i ↪ Z_{i+1}`. Since `X` and all
`Z_i` are Noetherian schemes, an `𝒪`-module is coherent precisely when it is quasi-coherent and of
finite type. Let `M_X = Coh(X)` be the category of coherent sheaves on `X`, and let `lim_i M_{Z_i}`
be the 2-categorical inverse limit of `Coh(Z_i)` along the pullback functors `ι_i*`. The question
asks whether there is any chance that `lim_i M_{Z_i}` and `M_X` are equivalent categories.
-/

namespace OMA.S_mo_384589

open AlgebraicGeometry CategoryTheory

/-- The base scheme `Spec 𝔽_p` for a prime `p`. -/
noncomputable def baseSpec (p : ℕ) [Fact p.Prime] : Scheme.{0} :=
  Spec (CommRingCat.of (ZMod p))

/-- The test scheme `Spec 𝔽_{p^i}` for a prime `p` and `i ≥ 1`. -/
noncomputable def extSpec (p : ℕ) [Fact p.Prime] (i : ℕ+) : Scheme.{0} :=
  Spec (CommRingCat.of (GaloisField p (i : ℕ)))

/-- The structure morphism `Spec 𝔽_{p^i} ⟶ Spec 𝔽_p`. -/
noncomputable def extToBase (p : ℕ) [Fact p.Prime] (i : ℕ+) : extSpec p i ⟶ baseSpec p :=
  Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (GaloisField p (i : ℕ))))

/-- A sequence `(C_i)_{i ≥ 1}` of smooth closed space-filling curves in a variety `X` of
characteristic `p`: each `C_i` is an integral closed subscheme of `X` of dimension `1`, smooth over
`Spec 𝔽_p`, through which every `𝔽_{p^i}`-point of `X` factors. -/
structure SpaceFillingCurves {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} (π : X ⟶ baseSpec p) where
  /-- The `i`-th curve `C_i` for `i ≥ 1`. -/
  curve : ℕ+ → Scheme.{0}
  /-- The closed immersion `C_i ↪ X`. -/
  emb : ∀ i : ℕ+, curve i ⟶ X
  /-- Each `C_i ↪ X` is a closed immersion. -/
  closedImmersion : ∀ i : ℕ+, IsClosedImmersion (emb i)
  /-- Each `C_i` is smooth over `Spec 𝔽_p`. -/
  smooth : ∀ i : ℕ+, Smooth (emb i ≫ π)
  /-- Each `C_i` is integral. -/
  integral : ∀ i : ℕ+, IsIntegral (curve i)
  /-- Each `C_i` has Krull dimension `1`. -/
  krullDim : ∀ i : ℕ+, topologicalKrullDim (curve i) = 1
  /-- Each `C_i` contains every `𝔽_{p^i}`-point of `X`. -/
  fills : ∀ (i : ℕ+) (x : extSpec p i ⟶ X), x ≫ π = extToBase p i →
    ∃ y : extSpec p i ⟶ curve i, y ≫ emb i = x

/-- The closed subset `⋃_{1 ≤ j ≤ i} C_j` of `X`. -/
def SpaceFillingCurves.unionClosed {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} {π : X ⟶ baseSpec p}
    (C : SpaceFillingCurves π) (i : ℕ+) : TopologicalSpace.Closeds X :=
  Finset.sup (Finset.Icc 1 i) fun j => (C.emb j).ker.support

/-- The reduced closed subscheme `Z_i = ⋃_{1 ≤ j ≤ i} C_j` of `X`. -/
noncomputable def SpaceFillingCurves.unionSubscheme {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} (C : SpaceFillingCurves π) (i : ℕ+) : Scheme.{0} :=
  (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed i)).subscheme

/-- The transition closed immersion `Z_i ↪ Z_{i+1}`. -/
noncomputable def SpaceFillingCurves.unionStep {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} (C : SpaceFillingCurves π) (i : ℕ+) :
    C.unionSubscheme i ⟶ C.unionSubscheme (i + 1) :=
  Scheme.IdealSheafData.inclusion (Scheme.IdealSheafData.vanishingIdeal_antimono
    (Finset.sup_mono (Finset.Icc_subset_Icc_right (Nat.le_succ (i : ℕ)))))

/-- Coherent `𝒪_Y`-modules on a (Noetherian) scheme `Y`: quasi-coherent sheaves of modules of
finite type. -/
def isCoherent (Y : Scheme.{0}) : ObjectProperty Y.Modules :=
  fun M => SheafOfModules.IsQuasicoherent.{0} M ∧ SheafOfModules.IsFiniteType.{0} M

/-- The category `M_Y = Coh(Y)` of coherent `𝒪_Y`-modules on `Y`. -/
abbrev Coh (Y : Scheme.{0}) : Type 1 :=
  (isCoherent Y).FullSubcategory

/-- Objects of the 2-categorical inverse limit `lim_i M_{Z_i}` along pullback by the transition
morphisms `ι_i : Z_i ⟶ Z_{i+1}`: families `F_i ∈ Coh(Z_i)` equipped with coherent transition
isomorphisms `ι_i*(F_{i+1}) ≅ F_i`. -/
structure CohLimit (Z : ℕ+ → Scheme.{0}) (ι : ∀ i : ℕ+, Z i ⟶ Z (i + 1)) : Type 1 where
  /-- The coherent sheaf `F_i` on `Z_i`. -/
  sheaf : ∀ i : ℕ+, Coh (Z i)
  /-- The transition isomorphism `ι_i*(F_{i+1}) ≅ F_i` of `𝒪_{Z_i}`-modules. -/
  iso : ∀ i : ℕ+, (Scheme.Modules.pullback (ι i)).obj (sheaf (i + 1)).obj ≅ (sheaf i).obj

/-- Category structure on `lim_i M_{Z_i}`, with morphisms given by families of morphisms
`f_i : F_i ⟶ G_i` in `Coh(Z_i)` commuting with the transition isomorphisms. -/
noncomputable instance instCategoryCohLimit (Z : ℕ+ → Scheme.{0})
    (ι : ∀ i : ℕ+, Z i ⟶ Z (i + 1)) : Category.{0} (CohLimit Z ι) where
  Hom F G :=
    { f : ∀ i : ℕ+, F.sheaf i ⟶ G.sheaf i //
      ∀ i : ℕ+,
        (Scheme.Modules.pullback (ι i)).map (f (i + 1)).hom ≫ (G.iso i).hom =
          (F.iso i).hom ≫ (f i).hom }
  id F :=
    ⟨fun i => 𝟙 (F.sheaf i), fun i =>
      (congrArg (· ≫ (F.iso i).hom)
        ((Scheme.Modules.pullback (ι i)).map_id (F.sheaf (i + 1)).obj)).trans
        ((Category.id_comp (F.iso i).hom).trans (Category.comp_id (F.iso i).hom).symm)⟩
  comp f g :=
    ⟨fun i => f.1 i ≫ g.1 i, fun i =>
      (congrArg (· ≫ (CohLimit.iso _ i).hom)
        ((Scheme.Modules.pullback (ι i)).map_comp (f.1 (i + 1)).hom (g.1 (i + 1)).hom)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (g.2 i)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ (g.1 i).hom) (f.2 i)).trans (Category.assoc _ _ _)))))⟩
  id_comp _ := Subtype.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Subtype.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Subtype.ext (funext fun _ => Category.assoc _ _ _)

/-- Existence of a smooth variety `X` of dimension at least `2` in prime characteristic `p` and a
sequence of smooth closed space-filling curves `(C_i)_{i ≥ 1}` in `X` such that `lim_i M_{Z_i}` is
equivalent to `M_X`, where `Z_i = ⋃_{j=1}^i C_j`. -/
theorem main :
    ∃ (p : ℕ) (_ : Fact p.Prime) (X : Scheme.{0}) (π : X ⟶ baseSpec p)
      (_ : Smooth π) (_ : IsSeparated π) (_ : CompactSpace X) (_ : IsIntegral X)
      (_ : 2 ≤ topologicalKrullDim X) (C : SpaceFillingCurves π),
      Nonempty (CohLimit C.unionSubscheme C.unionStep ≌ Coh X) := by
  sorry

end OMA.S_mo_384589
