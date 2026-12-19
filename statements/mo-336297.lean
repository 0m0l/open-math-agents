import Mathlib

namespace OMA.S_mo_336297

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Limits.FormalCoproduct

universe u

variable {X : Type u} [TopologicalSpace X]

def OpenCover (X : Type u) [TopologicalSpace X] :=
  { S : Set (Opens X) // ∀ x : X, ∃ U ∈ S, x ∈ U }

def coverFamily (S : OpenCover X) : FormalCoproduct.{u} (Opens X) :=
  FormalCoproduct.mk _ (fun U : S.val => U.val)

/-- A cover maps to its cosimplicial group of sections. A refinement induces
restriction from the coarser cover to the finer cover. -/
noncomputable def cechSections (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (FormalCoproduct.{u} (Opens X))ᵒᵖ ⥤ CosimplicialObject AddCommGrpCat.{u} where
  obj S := S.unop.cech.rightOp ⋙ (evalOp (Opens X) AddCommGrpCat.{u}).obj P
  map f := Functor.whiskerRight ((cechFunctor.map f.unop).rightOp) _

noncomputable abbrev coverHomologyDiagram
    (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :=
  (inducedFunctor (coverFamily (X := X))).op ⋙ cechSections P ⋙
    AlgebraicTopology.alternatingCofaceMapComplex _ ⋙
    HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n

/-- Čech cohomology uses the colimit of cover cohomologies along refinements. -/
noncomputable def cechCohomology
    (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) : AddCommGrpCat.{u} :=
  colimit (coverHomologyDiagram P n)

noncomputable abbrev sheafCohomology
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (n : ℕ) : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (CategoryTheory.Sheaf.H F n : Type u)

abbrev Presh (X : Type u) [TopologicalSpace X] :=
  (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}

abbrev AbSheaf (X : Type u) [TopologicalSpace X] :=
  CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

noncomputable abbrev coverComplex (P : Presh X) (S : OpenCover X) :
    CochainComplex AddCommGrpCat.{u} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj
    ((cechSections P).obj (Opposite.op (coverFamily S)))

noncomputable def cechClass (P : Presh X) (S : OpenCover X) (n : ℕ)
    (c : (coverComplex P S).cycles n) : cechCohomology P n :=
  colimit.ι (coverHomologyDiagram P n) (Opposite.op S)
    ((coverComplex P S).homologyπ n c)

noncomputable abbrev intersections (S : OpenCover X) (n : ℕ) :=
  (coverFamily S).cech.obj (Opposite.op (SimplexCategory.mk n))

noncomputable def onCover {P Q : Presh X}
    (f : ∀ U : (Opens X)ᵒᵖ, P.obj U ⟶ Q.obj U)
    (S : OpenCover X) (n : ℕ) : (coverComplex P S).X n ⟶ (coverComplex Q S).X n :=
  CategoryTheory.Limits.Pi.map fun k : (intersections S n).I ↦
    f (Opposite.op ((intersections S n).obj k))

noncomputable def restrictGlobal (P : Presh X) (S : OpenCover X) :
    P.obj (Opposite.op (⊤ : Opens X)) ⟶ (coverComplex P S).X 0 :=
  Pi.lift fun k : (intersections S 0).I ↦
    P.map (homOfLE (le_top : (intersections S 0).obj k ≤ ⊤)).op

noncomputable def coverComponent (P : Presh X) (S : OpenCover X) (n : ℕ)
    (k : (intersections S n).I) :
    (coverComplex P S).X n ⟶ P.obj (Opposite.op ((intersections S n).obj k)) :=
  Pi.π _ k

noncomputable abbrev firstQuotient (F : AbSheaf X) := cokernel (Injective.ι F)

noncomputable def injectiveExtension (F : AbSheaf X) :
    Abelian.Ext.{u} (firstQuotient F) F 1 :=
  ShortComplex.ShortExact.extClass
    (S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _))
    { exact := ShortComplex.exact_cokernel _ }

noncomputable def globalClass (F : AbSheaf X)
    (r : (firstQuotient (firstQuotient F)).obj.obj (Opposite.op (⊤ : Opens X))) :
    sheafCohomology F 2 :=
  let e := CategoryTheory.Sheaf.H.equiv₀ (firstQuotient (firstQuotient F))
    (isTerminalTop : IsTerminal (⊤ : Opens X))
  ((e.symm r).comp (injectiveExtension (firstQuotient F)) (rfl : 0 + 1 = 1)).comp
    (injectiveExtension F) (rfl : 1 + 1 = 2)

noncomputable def sectionHom (G : AbSheaf X) (U : (Opens X)ᵒᵖ) :
    (G.obj.obj U : Type u) ≃
      ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        ((yoneda.obj U.unop) ⋙ AddCommGrpCat.free) ⟶ G) :=
  (yonedaEquiv (X := U.unop) (F := G.obj ⋙ forget AddCommGrpCat.{u})).symm.trans <|
    ((AddCommGrpCat.adj.whiskerRight (Opens X)ᵒᵖ).homEquiv (yoneda.obj U.unop) G.obj).symm.trans <|
      ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).homEquiv _ _).symm

noncomputable def localClass (F : AbSheaf X) (U : (Opens X)ᵒᵖ)
    (q : (firstQuotient F).obj.obj U) :
    (CategoryTheory.Sheaf.cohomologyPresheaf F 1).obj U :=
  (Abelian.Ext.mk₀ (sectionHom (firstQuotient F) U q)).comp
    (injectiveExtension F) (rfl : 0 + 1 = 1)

def GlobalLift (F : AbSheaf X) (S : OpenCover X)
    (r : (firstQuotient (firstQuotient F)).obj.obj (Opposite.op (⊤ : Opens X)))
    (j : (coverComplex (Injective.under (firstQuotient F)).obj S).X 0)
    (q : (coverComplex (firstQuotient F).obj S).X 1) : Prop :=
  onCover (cokernel.π (Injective.ι (firstQuotient F))).hom.app S 0 j =
    restrictGlobal (firstQuotient (firstQuotient F)).obj S r ∧
  (coverComplex (Injective.under (firstQuotient F)).obj S).d 0 1 j =
    onCover (Injective.ι (firstQuotient F)).hom.app S 1 q

def CechComparisonGraph (F : AbSheaf X)
    (x : cechCohomology F.obj 2) (y : sheafCohomology F 2) : Prop :=
  ∃ (S : OpenCover X) (c : (coverComplex F.obj S).cycles 2)
    (r : (firstQuotient (firstQuotient F)).obj.obj (Opposite.op (⊤ : Opens X)))
    (j : (coverComplex (Injective.under (firstQuotient F)).obj S).X 0)
    (a : (coverComplex (Injective.under F).obj S).X 1),
    cechClass F.obj S 2 c = x ∧ globalClass F r = y ∧
    GlobalLift F S r j (onCover (cokernel.π (Injective.ι F)).hom.app S 1 a) ∧
    (coverComplex (Injective.under F).obj S).d 1 2 a =
      onCover (Injective.ι F).hom.app S 2 ((coverComplex F.obj S).iCycles 2 c)

def CechEdgeGraph (F : AbSheaf X)
    (y : sheafCohomology F 2)
    (z : cechCohomology (CategoryTheory.Sheaf.cohomologyPresheaf F 1) 1) : Prop :=
  ∃ (S : OpenCover X)
    (r : (firstQuotient (firstQuotient F)).obj.obj (Opposite.op (⊤ : Opens X)))
    (j : (coverComplex (Injective.under (firstQuotient F)).obj S).X 0)
    (q : (coverComplex (firstQuotient F).obj S).X 1)
    (b : (coverComplex (CategoryTheory.Sheaf.cohomologyPresheaf F 1) S).cycles 1),
    globalClass F r = y ∧ GlobalLift F S r j q ∧
    (∀ k : (intersections S 1).I,
      coverComponent (CategoryTheory.Sheaf.cohomologyPresheaf F 1) S 1 k
          ((coverComplex (CategoryTheory.Sheaf.cohomologyPresheaf F 1) S).iCycles 1 b) =
        localClass F _ (coverComponent (firstQuotient F).obj S 1 k q)) ∧
    cechClass (CategoryTheory.Sheaf.cohomologyPresheaf F 1) S 1 b = z

/--
https://mathoverflow.net/questions/336297, asked by mathcourse.

For every topological space and sheaf of abelian groups on it, does there exist
a short exact sequence from degree-two Čech cohomology into degree-two sheaf
cohomology and onto the degree-one Čech cohomology of the presheaf of local
degree-one sheaf cohomology, using the maps from the spectral sequence?
The quantifiers come from the sentence asking whether the short exact sequence
exists for an arbitrary topological space and sheaf. The preceding sentence
says the sequence results from the Čech-to-derived-functor spectral sequence.
Its coefficient presheaf assigns to each open set its first sheaf cohomology
group. The notation for Čech cohomology of the space in that
display uses the colimit over open covers. Covers are indexed by their sets of
members, since removing repetitions gives refinement maps in both directions.
The cover complex uses the alternating differential on all ordered tuples.

The graphs specify the two maps by dimension shifting along
F ↪ I ↠ Q and Q ↪ J ↠ R, with I and J injective. A global section of R
represents a degree-two class by the two connecting homomorphisms in order.
Lift the section to a degree-zero J cochain on a cover. Its Čech differential
comes from a degree-one Q cocycle. For the left arrow this cocycle is the
image of an I cochain whose differential is the given F cocycle. For the
right arrow take the local connecting classes of the Q cocycle and pass to
Čech cohomology. The signs use the displayed cochain lifting equations and
the Yoneda extension classes of the two short exact sequences.

As a numerical control, take the face poset of the tetrahedron boundary cut
along one edge, with the empty face adjoined and downsets declared open.
Use the sheaf with stalk ℤ/2 at the empty face and zero elsewhere. Over ℤ/2,
the finite-poset cochain matrices give dimension zero for global degree-two
sheaf cohomology. The four principal triangle opens refine every cover.
Their ordered-tuple Čech matrices give dimensions zero and one for the left
and right groups, respectively. The right group comes from the pair of
triangles whose common nonempty faces are two vertices.

Not stated here: why the sequence is short exact in Grothendieck’s specific
example, the follow-up question in the comments.
-/
theorem main : ∀ (X : Type u) [TopologicalSpace X]
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}),
    ∃ (i : cechCohomology F.obj 2 ⟶ sheafCohomology F 2)
      (p : sheafCohomology F 2 ⟶
        cechCohomology (CategoryTheory.Sheaf.cohomologyPresheaf F 1) 1),
      (∀ x y, i x = y ↔ CechComparisonGraph F x y) ∧
        (∀ y z, p y = z ↔ CechEdgeGraph F y z) ∧
        Function.Injective i ∧ Function.Surjective p ∧
        (∀ y, p y = 0 ↔ ∃ x, i x = y) := by
  sorry

end OMA.S_mo_336297
