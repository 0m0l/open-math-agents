import Mathlib

/-!
# Coherent sheaves and Mitchell's embedding theorem

Source: https://mathoverflow.net/questions/173530
Credit: @samuelkahessay

The requested full subcategory description admits an explicit ring
built from the open sets and local functions of the scheme. Use the
unital free ring on inclusions U ⟶ V labelled by functions on U.
The generator sends a family of sections to one supported at U, by
restricting its V-coordinate and multiplying by the label. We do not
need to impose the relations between these operators in the free ring.

This works for *all* module sheaves, hence also for the full subcategories
of coherent or quasi-coherent ones. We ask for an additive fully faithful
embedding, as in the question's full subcategory formulation. We make no
claim that sections on arbitrary opens preserve all epimorphisms.
Concerning reconstruction, we give a local result for the marked action:
compressing the represented ring to an open recovers exactly the scalars
of that open. We do not assert reconstruction from the abstract free ring.
-/

namespace OMA.S_mo_173530

open CategoryTheory AlgebraicGeometry
open scoped Classical

universe u

/-- One generator for each open inclusion and local scalar. -/
abbrev Label (X : Scheme.{u}) :=
  Σ U V : X.Opens, (U ⟶ V) × Γ(X, U)

abbrev R (X : Scheme.{u}) := FreeRing (Label X)

variable {X : Scheme.{u}}

/-- Independent coordinates, without a compatibility condition. -/
abbrev Families (M : X.Modules) := ∀ U : X.Opens, Γ(M, U)

noncomputable def put (M : X.Modules) (U : X.Opens) (x : Γ(M, U)) : Families M :=
  Pi.single (M := fun V : X.Opens => ↥Γ(M, V)) U x

noncomputable def entry (M : X.Modules) (g : Label X) : AddMonoid.End (Families M) :=
  AddMonoidHom.mk' (fun x => put M g.1
    (g.2.2.2 • M.presheaf.map g.2.2.1.op (x g.2.1))) (by
      intro x y
      simp only [Pi.add_apply, map_add, smul_add, put, Pi.single_add])

noncomputable def act (M : X.Modules) : R X →+* AddMonoid.End (Families M) :=
  FreeRing.lift (entry M)

noncomputable def view (M : X.Modules) : ModuleCat.{u} (R X) :=
  letI := Module.compHom (Families M) (act M)
  ModuleCat.of (R X) (Families M)

def Corner (U : X.Opens) (r : R X) (a : Γ(X, U)) : Prop :=
  ∀ (M : X.Modules) (x : Γ(M, U)), act M r (put M U x) U = a • x

theorem main : ∀ X : Scheme.{u},
    (∃ F : X.Modules ⥤ ModuleCat.{u} (R X),
      F.Full ∧ F.Faithful ∧ F.Additive ∧
      ∃ e : ∀ M, F.obj M ≅ view M, ∀ (M N : X.Modules) (f : M ⟶ N)
        (x : Families M) (U : X.Opens),
        ((e M).inv ≫ F.map f ≫ (e N).hom).hom x U = f.app U (x U)) ∧
    (∀ U : X.Opens, (∀ r : R X, ∃! a : Γ(X, U), Corner U r a) ∧
      ∀ a : Γ(X, U), ∃ r : R X, Corner U r a) := by
  sorry

end OMA.S_mo_173530
