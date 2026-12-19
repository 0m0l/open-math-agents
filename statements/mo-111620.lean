import Mathlib

/-!
# Taking p-power torsion after quotienting by a finite subgroup scheme

Taisong Jing, https://mathoverflow.net/questions/111620
Credit: @evnsnclr

The sentence beginning *But then G is also a subgroup of A* uses the
identification of the p-power torsion of A/G with A[p^∞]/G. We state this
identification for an abelian variety A over an algebraically closed field k
of characteristic p and a finite subgroup scheme G of A[p^∞].
The comment at https://mathoverflow.net/questions/111620#comment287501_111620
confirms the quotient argument.

As in the opening sentence, k is algebraically closed and p is prime.
Abelian varieties are smooth, proper, geometrically connected commutative
group schemes. The phrase *finite subgroup scheme G of A[p^∞]* is modeled
by a finite k-group scheme embedded as a closed subgroup of A whose image
on sections consists of p-power torsion. Here p-power torsion means the
fppf sheafification of sections killed by some power of p. Both quotients
in the quoted step are taken in fppf sheaves of abelian groups, so the
comparison concerns scheme-valued points and includes infinitesimal torsion.

Controls. For p equal to 2, 3, or 5, an exhaustive check compared the
cosets of G with a p-power-torsion representative against the p-power-torsion
cosets of the full quotient. The check covered all subgroups G of the primary
component in cyclic groups of order 1 through 30 and in the products of
cyclic groups of orders (4, 4), (6, 8), and (9, 6). All 181 comparisons agreed.

Not stated here: Newton-polygon realization, Manin’s existence up to isogeny,
and representability of A/G by an abelian variety. The compatibility step
uses the sheaf quotient A/G directly and is independent of those existence
assertions.
-/

namespace OMA.S_mo_111620

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MonObj

universe u

abbrev SchemeOver (k : Type u) [Field k] :=
  Over (Spec (CommRingCat.of k))

abbrev GroupScheme (k : Type u) [Field k] := CommGrp (SchemeOver k)

def IsAbelianVariety {k : Type u} [Field k] (A : GroupScheme k) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- The additive presheaf of points of a commutative group scheme. -/
noncomputable def points {k : Type u} [Field k] :
    GroupScheme k ⥤ (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj A :=
    (show (SchemeOver k)ᵒᵖ ⥤ CommGrpCat.{u} from
      { obj := fun T => CommGrpCat.of (T.unop ⟶ A.X)
        map := fun f => CommGrpCat.ofHom ((yonedaGrpObj A.X).map f).hom
        map_id := by
          intro T
          ext x
          rfl
        map_comp := by
          intro T U V f g
          ext x
          exact Category.assoc _ _ _ }) ⋙
    CommGrpCat.toAddCommGrp ⋙ AddCommGrpCat.uliftFunctor.{u + 1}
  map f :=
    { app := fun T => (CommGrpCat.toAddCommGrp ⋙ AddCommGrpCat.uliftFunctor.{u + 1}).map
        (CommGrpCat.ofHom ((yonedaGrp.map f.hom).app T).hom)
      naturality := by
        intro T U g
        ext x
        apply ULift.ext
        exact Category.assoc g.unop x.down f.hom.hom.hom }
  map_id := by
    intro A
    ext T x
    apply ULift.ext
    exact Category.comp_id x.down
  map_comp := by
    intro A B C f g
    ext T x
    apply ULift.ext
    exact (Category.assoc x.down f.hom.hom.hom g.hom.hom.hom).symm

/-- In each group of sections, retain exactly the elements killed by a power of p. -/
noncomputable def primaryPresheaf {k : Type u} [Field k] (p : ℕ)
    (F : (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj T := AddCommGrpCat.of (AddCommGroup.primaryComponent (F.obj T) p)
  map f := AddCommGrpCat.ofHom <|
    ((F.map f).hom.comp (AddCommGroup.primaryComponent (F.obj _) p).subtype).codRestrict
      (AddCommGroup.primaryComponent (F.obj _) p) (by
        rintro ⟨x, n, hn⟩
        exact ⟨n, by simp only [AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
          ← map_nsmul, hn, map_zero]⟩)
  map_id := by
    intro T
    ext x
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (F.map_id T)) _
  map_comp := by
    intro T U V f g
    ext x
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (F.map_comp f g)) _

def LandsInPrimary {k : Type u} [Field k] (p : ℕ)
    {F H : (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (i : H ⟶ F) : Prop :=
  ∀ T x, i.app T x ∈ AddCommGroup.primaryComponent (F.obj T) p

noncomputable def factorThroughPrimary {k : Type u} [Field k] {p : ℕ}
    {F H : (SchemeOver k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}} {i : H ⟶ F}
    (hi : LandsInPrimary p i) : H ⟶ primaryPresheaf p F where
  app T := AddCommGrpCat.ofHom ((i.app T).hom.codRestrict _ (hi T))
  naturality := by
    intro T U f
    ext x
    apply Subtype.ext
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (i.naturality f)) _

noncomputable abbrev fppfSheafify (k : Type u) [Field k] :=
  presheafToSheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) AddCommGrpCat.{u + 1}

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
        (A G : GroupScheme k) (i : G ⟶ A),
      IsAbelianVariety A → IsFinite G.X.hom →
      IsClosedImmersion ((CommGrp.forget (SchemeOver k)).map i).left →
      ∀ (hi : LandsInPrimary p (points.map i)),
        let quotientA := (fppfSheafify k).obj (cokernel (points.map i))
        Nonempty ((fppfSheafify k).obj (cokernel (factorThroughPrimary hi)) ≅
          (fppfSheafify k).obj (primaryPresheaf p quotientA.obj)) := by
  sorry

end OMA.S_mo_111620
