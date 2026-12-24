import Mathlib

/-!
# Iterated extensions of quotients of vector bundles

Source: https://mathoverflow.net/questions/159648
Credit: @qadmium
Conventions: Stacks Project, Tags 01XY (Lemma 30.9.1), 01CA and 01JD. On a Noetherian scheme, finite presentation is equivalent to coherence. Tensor products represent bilinear sheaf maps. The intersection is taken inside coherent sheaves, so the locally free generators have finite rank. No separatedness hypothesis is imposed; the plane with doubled origin is included.
-/

namespace OMA.S_mo_159648

open AlgebraicGeometry CategoryTheory

universe u

variable {X : Scheme.{u}}

abbrev Coherent (F : X.Modules) : Prop :=
  SheafOfModules.IsFinitePresentation F

abbrev Pairing (A B C : X.Modules) :=
  ∀ U : X.Opens, Γ(A, U) →ₗ[Γ(X, U)] Γ(B, U) →ₗ[Γ(X, U)] Γ(C, U)

def Compatible {A B C : X.Modules} (p : Pairing A B C) : Prop :=
  ∀ (U V : X.Opens) (i : V ≤ U) (x : Γ(A, U)) (y : Γ(B, U)),
    C.presheaf.map (homOfLE i).op (p U x y) =
      p V (A.presheaf.map (homOfLE i).op x) (B.presheaf.map (homOfLE i).op y)

def IsSheafTensor (A B T : X.Modules) : Prop :=
  ∃ p : Pairing A B T, Compatible p ∧
    ∀ (C : X.Modules) (q : Pairing A B C), Compatible q →
      ∃! f : T ⟶ C, ∀ (U : X.Opens) (x : Γ(A, U)) (y : Γ(B, U)),
        f.app U (p U x y) = q U x y

def Admissible (S : Set X.Modules) : Prop :=
  (∀ A ∈ S, Coherent A) ∧
  (∀ A : X.Modules, Coherent A →
    SheafOfModules.IsLocallyFree.{u, u, u} (R := X.ringCatSheaf) A → A ∈ S) ∧
  (∀ A ∈ S, ∀ B ∈ S, ∀ T, IsSheafTensor A B T → T ∈ S) ∧
  (∀ B ∈ S, ∀ (C : X.Modules) (f : B ⟶ C), Coherent C → Epi f → C ∈ S) ∧
  (∀ e : ShortComplex X.Modules, e.ShortExact → e.X₁ ∈ S → e.X₃ ∈ S → e.X₂ ∈ S)

def Generated (X : Scheme.{u}) : Set X.Modules :=
  {F | ∀ S : Set X.Modules, Admissible S → F ∈ S}

theorem main :
    ∀ (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X],
      Generated X = {F : X.Modules | Coherent F} := by
  sorry

end OMA.S_mo_159648
