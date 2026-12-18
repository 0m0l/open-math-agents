import Mathlib

/-!
# Equivariant model structure on groupoids
Source: https://mathoverflow.net/questions/196354

The question asks whether fixed point functors for the natural model
structure on groupoids satisfy the cellularity condition. The answer is
no: the fixed points of a pushout along a free-orbit copy of an
object-injective functor need not be a pushout. The question page discusses
why the nerve does not immediately provide a proof.

Here the acting group and the subgroup taking fixed points are both cyclic
of order two. An action in mathlib is equivalent to the functor from the
one-object group category used in the question. The free-orbit action on a
groupoid is the disjoint union of two copies indexed by the group, with
left translation on the index. Injectivity on objects is the cofibration
condition in the natural groupoid model structure. Each fixed groupoid
comes with its universal map into the original one, and the four comparison
identities say that the second square consists of the induced maps.
-/

namespace OMA.S_mo_196354

open CategoryTheory CategoryTheory.Limits

abbrev C₂ := Multiplicative (ZMod 2)
abbrev Groupoids := Grpd.{0, 0}
abbrev Equivariant := Action Groupoids C₂

def translate (g : C₂) : Discrete C₂ ⥤ Discrete C₂ :=
  Discrete.functor fun i => Discrete.mk (g * i)

def freeOrbit (A : Groupoids) : Equivariant where
  V := Grpd.of (Discrete C₂ × A)
  ρ :=
    { toFun := fun g => (translate g).prod (𝟭 A)
      map_one' := by
        have h : translate 1 = 𝟭 (Discrete C₂) := by
          apply Discrete.functor_ext
          simp [translate]
        change (translate 1).prod (𝟭 A) = 𝟭 (Discrete C₂ × A)
        rw [h]
        rfl
      map_mul' := by
        intro g h
        have he : translate (g * h) = translate h ⋙ translate g := by
          apply Discrete.functor_ext
          simp [translate, mul_assoc]
        change (translate (g * h)).prod (𝟭 A) =
          (translate h).prod (𝟭 A) ⋙ (translate g).prod (𝟭 A)
        rw [he]
        rfl }

def freeOrbitMap {A B : Groupoids} (f : A ⟶ B) : freeOrbit A ⟶ freeOrbit B where
  hom := (𝟭 (Discrete C₂)).prod f
  comm := by
    intro g
    rfl

def IsFixedGroupoid (A : Equivariant) {F : Groupoids} (ι : F ⟶ A.V) : Prop :=
  (∀ g : C₂, ι ≫ A.ρ g = ι) ∧
    ∀ (T : Groupoids) (q : T ⟶ A.V), (∀ g : C₂, q ≫ A.ρ g = q) →
      ∃! l : T ⟶ F, l ≫ ι = q

theorem main :
    ∃ (A B : Groupoids) (f : A ⟶ B) (X P : Equivariant)
      (a : freeOrbit A ⟶ X) (b : freeOrbit B ⟶ P) (c : X ⟶ P),
      Function.Injective f.obj ∧ IsPushout (freeOrbitMap f) a b c ∧
      ∃ (FA FB FX FP : Groupoids)
        (ιA : FA ⟶ (freeOrbit A).V) (ιB : FB ⟶ (freeOrbit B).V)
        (ιX : FX ⟶ X.V) (ιP : FP ⟶ P.V)
        (f₀ : FA ⟶ FB) (a₀ : FA ⟶ FX) (b₀ : FB ⟶ FP) (c₀ : FX ⟶ FP),
        IsFixedGroupoid (freeOrbit A) ιA ∧ IsFixedGroupoid (freeOrbit B) ιB ∧
        IsFixedGroupoid X ιX ∧ IsFixedGroupoid P ιP ∧
        f₀ ≫ ιB = ιA ≫ (freeOrbitMap f).hom ∧ a₀ ≫ ιX = ιA ≫ a.hom ∧
        b₀ ≫ ιP = ιB ≫ b.hom ∧ c₀ ≫ ιP = ιX ≫ c.hom ∧
        ¬ IsPushout f₀ a₀ b₀ c₀ := by
  sorry

end OMA.S_mo_196354
