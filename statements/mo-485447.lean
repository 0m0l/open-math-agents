import Mathlib

/-!
# Can Hochschild homology control K theory?

Source: https://mathoverflow.net/questions/485447
Credit: @qadmium
Conventions: Gorchinskiy and Orlov, arXiv:1209.6183, Definition 1.8. Smooth projective over a field. Model the derived category by K-injective complexes with bounded coherent cohomology. Use the DG endomorphisms of a classical generator (Kuznetsov, arXiv:0904.4330, Definition 4.4 and derived Morita invariance). On tensors of length n+1 the total differential is the graded Hochschild boundary plus (-1)^n times the internal differential.
-/

namespace OMA.S_mo_485447

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex.HomComplex
open scoped Classical

noncomputable section

abbrev Space (k : Type) [Field k] := Over (Spec (CommRingCat.of k))

variable {k : Type} [Field k]

def projectiveSpace (k : Type) [Field k] (n : ℕ) : Space k :=
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  Over.mk (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k ↥(A 0))))

abbrev Ambient (X : Space k) := HomotopyCategory X.left.Modules (ComplexShape.up ℤ)

def Db (X : Space k) : ObjectProperty (Ambient X) := fun F =>
  CochainComplex.IsKInjective F.as ∧
    (∀ i, SheafOfModules.IsFinitePresentation
      (F.as.homology i : SheafOfModules X.left.ringCatSheaf)) ∧
    {i : ℤ | ¬ IsZero (F.as.homology i)}.Finite

variable {X : Space k}

def Thick (A : ObjectProperty (Ambient X)) : Prop :=
  A.IsTriangulated ∧ A.IsStableUnderRetracts ∧ A.IsClosedUnderIsomorphisms

def Admissible (A : ObjectProperty (Ambient X)) : Prop :=
  Thick A ∧ ∃ h : A ≤ Db X, (ObjectProperty.ιOfLE h).IsLeftAdjoint ∧
    (ObjectProperty.ιOfLE h).IsRightAdjoint

def Generates (A : ObjectProperty (Ambient X)) (G : Ambient X) : Prop :=
  A G ∧ ∀ B : ObjectProperty (Ambient X), Thick B → B G → A ≤ B

def kRelations (A : ObjectProperty (Ambient X)) :
    AddSubgroup (FreeAbelianGroup A.FullSubcategory) :=
  AddSubgroup.closure {z |
    (∃ P Q : A.FullSubcategory, Nonempty (P.obj ≅ Q.obj) ∧
      z = FreeAbelianGroup.of P - FreeAbelianGroup.of Q) ∨
    ∃ T : Triangle (Ambient X), T ∈ distTriang (Ambient X) ∧
      ∃ (h₁ : A T.obj₁) (h₂ : A T.obj₂) (h₃ : A T.obj₃),
        z = FreeAbelianGroup.of ⟨T.obj₂, h₂⟩ - FreeAbelianGroup.of ⟨T.obj₁, h₁⟩ -
          FreeAbelianGroup.of ⟨T.obj₃, h₃⟩}

abbrev KZero (A : ObjectProperty (Ambient X)) :=
  FreeAbelianGroup A.FullSubcategory ⧸ kRelations A

abbrev Endomorphism (G : Ambient X) (d : ℤ) := Cochain G.as G.as d

def Scaled {G : Ambient X} {d : ℤ} (r : k) (f g : Endomorphism G d) : Prop :=
  ∀ (i j : ℤ) (h : i + d = j) (U : X.left.Opens) (x : Γ(G.as.X i, U)),
    (g.v i j h).app U x =
      X.hom.appLE ⊤ U (by simp) ((Scheme.ΓSpecIso (.of k)).inv r) •
        (f.v i j h).app U x

abbrev Factor (G : Ambient X) := Σ d : ℤ, Endomorphism G d

variable {G : Ambient X}

def multiply (a b : Factor G) : Factor G :=
  ⟨b.1 + a.1, b.2.comp a.2 rfl⟩

def differential (a : Factor G) : Factor G :=
  ⟨a.1 + 1, δ a.1 (a.1 + 1) a.2⟩

abbrev Chains (G : Ambient X) := (Factor G × List (Factor G)) →₀ k

def tensor : List (Factor G) → Chains G
  | [] => 0
  | a :: l => Finsupp.single (a, l) 1

def tensorRelations (G : Ambient X) : Submodule k (Chains G) :=
  Submodule.span k {z |
    ∃ (l t : List (Factor G)) (d : ℤ) (f g : Endomorphism G d),
      let put := fun u : Endomorphism G d => tensor (l ++ ⟨d, u⟩ :: t)
      z = put (f + g) - put f - put g ∨
        ∃ r : k, Scaled r f g ∧ z = put g - r • put f}

def degree (l : List (Factor G)) : ℤ := (l.map Sigma.fst).sum

def sign (d : ℤ) : k := if Even d then 1 else -1

def barBoundary (w : Factor G × List (Factor G)) : Chains G :=
  let xs := w.1 :: w.2
  let n : ℤ := w.2.length
  let internal := (xs.zipIdx.map fun (a, i) =>
    sign (k := k) (n + degree (xs.take i)) •
      tensor (xs.take i ++ differential a :: xs.drop (i + 1))).sum
  let adjacent := ((xs.zip w.2).zipIdx.map fun ((a, b), i) =>
    sign (k := k) i • tensor (xs.take i ++ multiply a b :: xs.drop (i + 2))).sum
  let cyclic := match w.2.getLast? with
    | none => 0
    | some a =>
      sign (k := k) (n + a.1 * degree xs.dropLast) • tensor (multiply a w.1 :: w.2.dropLast)
  internal + adjacent + cyclic

def HochschildVanishes (G : Ambient X) : Prop :=
  let D := Finsupp.linearCombination k (barBoundary (G := G))
  ∀ z : Chains G, D z ∈ tensorRelations G → ∃ y : Chains G, z - D y ∈ tensorRelations G

theorem main :
    ∃ (K : Type) (_ : Field K) (Y : Space K), Smooth Y.hom ∧
      (∃ (n : ℕ) (i : Y ⟶ projectiveSpace K n), IsClosedImmersion i.left) ∧
      ∃ (A : ObjectProperty (Ambient Y)) (E : Ambient Y),
        Admissible A ∧ Generates A E ∧ HochschildVanishes E ∧ Infinite (KZero A) := by
  sorry

end

end OMA.S_mo_485447
