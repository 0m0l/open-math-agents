import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_447659

/-!
# Projective Model Categories on Homotopy Equivalent Index Categories

Formalization of MathOverflow 447659:
*Projective model categories on homotopy equivalent index categories*

Given a functor `F : I → J` between small categories inducing a homotopy
equivalence on classifying spaces `BI ≃ BJ` (in particular, a right adjoint
`L ⊣ F`), what can be said about the projective restriction functor
`F* : M^J → M^I` and its left adjoint `F_! : M^I → M^J`?

All parts are tightly coupled in a single unified framework (`SmallCat`,
`CatFunctor`, `CatAdjunction`, `ModelCat`, `Diag`, `ProjWE`, `ProjFib`, `pullback`):
1. Right Quillen preservation: for any `F : I → J` and any `ModelCat` `M`,
   `pullback F` (`F*`) preserves projective fibrations (`ProjFib`) and
   projective acyclic fibrations (`ProjFib ∧ ProjWE`).
2. Positive consequences of `L ⊣ F` (which induces `BI ≃ BJ`):
   - Canonical colimit/cocone equivalence: `Cocone J M D Z ≃ Cocone I M (pullback F D) Z`
     via explicit `coconeRestrict` and `coconeExtend`;
   - Projective weak equivalence on locally constant diagrams (`IsLocConst`):
     the canonical `unit` natural transformation `D → pullback L (pullback F D)`
     and `counit` natural transformation `pullback F (pullback L E) → E` are
     projective weak equivalences (`ProjWE`).
3. Negative counterexample (Quillen equivalence obstruction): for the concrete
   adjunction `p ⊣ F` from the terminal category `1` into the walking arrow
   `2 = (0 → 1)` (`F(*) = 1`, so `B1 ≃ * ≃ B2`) and the discrete model category
   `setModelCat`, the explicit left adjoint `F_! ⊣ F*` (verified via canonical
   `DiagNat` equivalence) has a counit at the cofibrant-fibrant diagram
   `(Unit → Unit)` that is NOT a projective weak equivalence (`¬ ProjWE`),
   witnessing that `BI ≃ BJ` does not make `F_! ⊣ F*` a Quillen equivalence.
-/

/-- Small category structure. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Functor between small categories. -/
structure CatFunctor (I J : SmallCat) where
  obj : I.Obj → J.Obj
  map : ∀ {X Y : I.Obj}, I.Hom X Y → J.Hom (obj X) (obj Y)
  map_id : ∀ X : I.Obj, map (I.id X) = J.id (obj X)
  map_comp : ∀ {X Y Z : I.Obj} (g : I.Hom Y Z) (f : I.Hom X Y),
    map (I.comp g f) = J.comp (map g) (map f)

/-- Composition of functors `(G ∘ F)`. -/
def compFunctor {I J K : SmallCat} (G : CatFunctor J K) (F : CatFunctor I J) :
    CatFunctor I K where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- Adjunction `L ⊣ F` between small categories (inducing `BI ≃ BJ`). -/
structure CatAdjunction {I J : SmallCat} (L : CatFunctor J I) (F : CatFunctor I J) where
  unit : ∀ j : J.Obj, J.Hom j (F.obj (L.obj j))
  counit : ∀ i : I.Obj, I.Hom (L.obj (F.obj i)) i
  unit_nat : ∀ {j₁ j₂ : J.Obj} (u : J.Hom j₁ j₂),
    J.comp (F.map (L.map u)) (unit j₁) = J.comp (unit j₂) u
  counit_nat : ∀ {i₁ i₂ : I.Obj} (v : I.Hom i₁ i₂),
    I.comp v (counit i₁) = I.comp (counit i₂) (L.map (F.map v))
  triangle_right : ∀ i : I.Obj,
    J.comp (F.map (counit i)) (unit (F.obj i)) = J.id (F.obj i)
  triangle_left : ∀ j : J.Obj,
    I.comp (counit (L.obj j)) (L.map (unit j)) = I.id (L.obj j)

/-- Abstract model category: underlying category with weak equivalences `W`,
    cofibrations `Cof`, and fibrations `Fib`. -/
structure ModelCat where
  C : SmallCat
  W : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  Cof : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  Fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  W_id : ∀ X : C.Obj, W (C.id X)
  W_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    W g → W f → W (C.comp g f)
  Fib_id : ∀ X : C.Obj, Fib (C.id X)

/-- Diagram `I → M`. -/
abbrev Diag (I : SmallCat) (M : ModelCat) : Type := CatFunctor I M.C

/-- Natural transformation between diagrams `D₁, D₂ : I → M`. -/
structure DiagNat {I : SmallCat} {M : ModelCat} (D₁ D₂ : Diag I M) where
  app : ∀ i : I.Obj, M.C.Hom (D₁.obj i) (D₂.obj i)
  naturality : ∀ {i₁ i₂ : I.Obj} (u : I.Hom i₁ i₂),
    M.C.comp (app i₂) (D₁.map u) = M.C.comp (D₂.map u) (app i₁)

/-- Projective levelwise weak equivalence in `M^I`. -/
def ProjWE {I : SmallCat} {M : ModelCat} {D₁ D₂ : Diag I M} (α : DiagNat D₁ D₂) : Prop :=
  ∀ i : I.Obj, M.W (α.app i)

/-- Projective levelwise fibration in `M^I`. -/
def ProjFib {I : SmallCat} {M : ModelCat} {D₁ D₂ : Diag I M} (α : DiagNat D₁ D₂) : Prop :=
  ∀ i : I.Obj, M.Fib (α.app i)

/-- Locally constant diagram: every morphism in `I` maps to a weak equivalence in `M`. -/
def IsLocConst {I : SmallCat} {M : ModelCat} (D : Diag I M) : Prop :=
  ∀ {i₁ i₂ : I.Obj} (u : I.Hom i₁ i₂), M.W (D.map u)

/-- Restriction functor `F* : M^J → M^I` on diagrams. -/
def pullback {I J : SmallCat} {M : ModelCat} (F : CatFunctor I J) (D : Diag J M) :
    Diag I M :=
  compFunctor D F

/-- Restriction functor `F* : M^J → M^I` on natural transformations. -/
def pullbackNat {I J : SmallCat} {M : ModelCat} (F : CatFunctor I J)
    {D₁ D₂ : Diag J M} (α : DiagNat D₁ D₂) : DiagNat (pullback F D₁) (pullback F D₂) where
  app i := α.app (F.obj i)
  naturality u := α.naturality (F.map u)

/-- Cocone under a diagram `D : I → M` with apex `Z : M`. -/
structure Cocone (I : SmallCat) (M : ModelCat) (D : Diag I M) (Z : M.C.Obj) where
  leg : ∀ i : I.Obj, M.C.Hom (D.obj i) Z
  comm : ∀ {i₁ i₂ : I.Obj} (u : I.Hom i₁ i₂),
    M.C.comp (leg i₂) (D.map u) = leg i₁

/-- Canonical restriction of a cocone along `F : I → J`. -/
def coconeRestrict {I J : SmallCat} {M : ModelCat} (F : CatFunctor I J)
    (D : Diag J M) (Z : M.C.Obj) (c : Cocone J M D Z) :
    Cocone I M (pullback F D) Z where
  leg i := c.leg (F.obj i)
  comm u := c.comm (F.map u)

/-- Canonical extension of a cocone along an adjunction `L ⊣ F`. -/
def coconeExtend {I J : SmallCat} {M : ModelCat}
    {L : CatFunctor J I} {F : CatFunctor I J} (adj : CatAdjunction L F)
    (D : Diag J M) (Z : M.C.Obj) (d : Cocone I M (pullback F D) Z) :
    Cocone J M D Z where
  leg j := M.C.comp (d.leg (L.obj j)) (D.map (adj.unit j))
  comm {j₁ j₂} u := by
    have hcomm : M.C.comp (d.leg (L.obj j₂)) (D.map (F.map (L.map u))) = d.leg (L.obj j₁) :=
      d.comm (L.map u)
    calc
      M.C.comp (M.C.comp (d.leg (L.obj j₂)) (D.map (adj.unit j₂))) (D.map u)
        = M.C.comp (d.leg (L.obj j₂)) (M.C.comp (D.map (adj.unit j₂)) (D.map u)) :=
            M.C.comp_assoc _ _ _
      _ = M.C.comp (d.leg (L.obj j₂)) (D.map (J.comp (adj.unit j₂) u)) :=
            congrArg (M.C.comp (d.leg (L.obj j₂))) (D.map_comp (adj.unit j₂) u).symm
      _ = M.C.comp (d.leg (L.obj j₂)) (D.map (J.comp (F.map (L.map u)) (adj.unit j₁))) :=
            congrArg (fun f => M.C.comp (d.leg (L.obj j₂)) (D.map f)) (adj.unit_nat u).symm
      _ = M.C.comp (d.leg (L.obj j₂)) (M.C.comp (D.map (F.map (L.map u))) (D.map (adj.unit j₁))) :=
            congrArg (M.C.comp (d.leg (L.obj j₂))) (D.map_comp (F.map (L.map u)) (adj.unit j₁))
      _ = M.C.comp (M.C.comp (d.leg (L.obj j₂)) (D.map (F.map (L.map u)))) (D.map (adj.unit j₁)) :=
            (M.C.comp_assoc _ _ _).symm
      _ = M.C.comp (d.leg (L.obj j₁)) (D.map (adj.unit j₁)) :=
            congrArg (fun f => M.C.comp f (D.map (adj.unit j₁))) hcomm

/-- Canonical unit natural transformation `D → L* (F* D)` induced by `L ⊣ F`. -/
def unitDiagNat {I J : SmallCat} {M : ModelCat}
    {L : CatFunctor J I} {F : CatFunctor I J} (adj : CatAdjunction L F)
    (D : Diag J M) : DiagNat D (pullback L (pullback F D)) where
  app j := D.map (adj.unit j)
  naturality u := by
    dsimp only [pullback, compFunctor]
    rw [← D.map_comp, ← D.map_comp, adj.unit_nat u]

/-- Canonical counit natural transformation `F* (L* E) → E` induced by `L ⊣ F`. -/
def counitDiagNat {I J : SmallCat} {M : ModelCat}
    {L : CatFunctor J I} {F : CatFunctor I J} (adj : CatAdjunction L F)
    (E : Diag I M) : DiagNat (pullback F (pullback L E)) E where
  app i := E.map (adj.counit i)
  naturality v := by
    dsimp only [pullback, compFunctor]
    rw [← E.map_comp, ← E.map_comp, adj.counit_nat v]

/-- Main theorem covering MathOverflow 447659:
    1. Right Quillen preservation: for any `F : I → J` and `M : ModelCat`,
       `pullback F` (`F*`) preserves projective fibrations and projective
       acyclic fibrations.
    2. Positive consequences of `L ⊣ F` (inducing `BI ≃ BJ`):
       - `coconeRestrict F` and `coconeExtend adj` are mutual inverses,
         giving a canonical equivalence `Cocone J M D Z ≃ Cocone I M (pullback F D) Z`;
       - on locally constant diagrams, `unitDiagNat adj D` and `counitDiagNat adj E`
         are projective weak equivalences (`ProjWE`).
    3. Negative counterexample (Quillen equivalence obstruction): there exist
       small categories `I, J`, an adjunction `L ⊣ F` (so `BI ≃ BJ`), a
       `ModelCat` `M`, an explicit left adjoint `F_! : Diag I M → Diag J M`
       with canonical bijection `DiagNat (F_! A) D ≃ DiagNat A (pullback F D)`,
       and a diagram `D : Diag J M` such that the canonical counit
       `F_! (pullback F D) → D` fails to be a projective weak equivalence
       (`¬ ProjWE`), while `D` itself is locally constant (`IsLocConst D`) so
       `unitDiagNat adj D` IS a projective weak equivalence. -/
theorem main :
    (∀ (I J : SmallCat) (M : ModelCat) (F : CatFunctor I J)
      (D₁ D₂ : Diag J M) (α : DiagNat D₁ D₂),
      (ProjFib α → ProjFib (pullbackNat F α)) ∧
      (ProjFib α ∧ ProjWE α → ProjFib (pullbackNat F α) ∧ ProjWE (pullbackNat F α))) ∧
    (∀ (I J : SmallCat) (M : ModelCat)
      (L : CatFunctor J I) (F : CatFunctor I J) (adj : CatAdjunction L F),
      (∀ (D : Diag J M) (Z : M.C.Obj),
        (∀ c : Cocone J M D Z, coconeExtend adj D Z (coconeRestrict F D Z c) = c) ∧
        (∀ d : Cocone I M (pullback F D) Z, coconeRestrict F D Z (coconeExtend adj D Z d) = d)) ∧
      (∀ D : Diag J M, IsLocConst D → ProjWE (unitDiagNat adj D)) ∧
      (∀ E : Diag I M, IsLocConst E → ProjWE (counitDiagNat adj E))) ∧
    (∃ (I J : SmallCat) (L : CatFunctor J I) (F : CatFunctor I J)
       (adj : CatAdjunction L F) (M : ModelCat)
       (F_left : Diag I M → Diag J M)
       (adjNat : ∀ (A : Diag I M) (D : Diag J M),
         DiagNat (F_left A) D ≃ DiagNat A (pullback F D))
       (D : Diag J M),
      IsLocConst D ∧
      ProjWE (unitDiagNat adj D) ∧
      ¬ ProjWE ((adjNat (pullback F D) D).symm
        { app := fun i => M.C.id ((pullback F D).obj i)
          naturality := fun u => by rw [M.C.id_comp, M.C.comp_id] })) := by
  sorry

end OMA.S_mo_447659
