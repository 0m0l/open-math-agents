import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Completion of a category over a commutative ring

Source: https://mathoverflow.net/questions/500456

Given a commutative ring R, an ideal I of R, and an R-linear (R-Mod-enriched) category C,
the I-adic completion functor C_I(M) = lim_n M / I^n M is lax monoidal on R-Mod.
Consequently, applying C_I hom-wise to C defines an R-linear category C_{I,*} C with the
same objects and Hom(X, Y) = C_I(C.Hom X Y), together with a canonical R-linear completion
functor C → C_{I,*} C.
-/

namespace OMA.S_mo_500456

/-- An R-linear (R-Mod-enriched) category. -/
structure RLinearCategory (R : Type) [CommRing R] where
  Obj : Type
  Hom : Obj → Obj → Type
  [addCommGroup : ∀ X Y : Obj, AddCommGroup (Hom X Y)]
  [module : ∀ X Y : Obj, Module R (Hom X Y)]
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z →ₗ[R] Hom X Y →ₗ[R] Hom X Z
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

instance {R : Type} [CommRing R] (C : RLinearCategory R) (X Y : C.Obj) :
    AddCommGroup (C.Hom X Y) :=
  C.addCommGroup X Y

instance {R : Type} [CommRing R] (C : RLinearCategory R) (X Y : C.Obj) :
    Module R (C.Hom X Y) :=
  C.module X Y

/-- The n-th I-adic quotient M / I^n M. -/
abbrev AdicQuot (R : Type) [CommRing R] (I : Ideal R)
    (M : Type) [AddCommGroup M] [Module R M] (n : ℕ) :=
  M ⧸ (I ^ n • (⊤ : Submodule R M))

/-- The canonical transition map M / I^(n+1) M → M / I^n M. -/
def adicTransition {R : Type} [CommRing R] (I : Ideal R)
    {M : Type} [AddCommGroup M] [Module R M] (n : ℕ) :
    AdicQuot R I M (n + 1) →ₗ[R] AdicQuot R I M n :=
  Submodule.factor (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n)))

/-- The I-adic completion lim_n M / I^n M as an R-submodule of the product of quotients. -/
def AdicCompletion (R : Type) [CommRing R] (I : Ideal R)
    (M : Type) [AddCommGroup M] [Module R M] :
    Submodule R (∀ n : ℕ, AdicQuot R I M n) where
  carrier := {x | ∀ n : ℕ, adicTransition I n (x (n + 1)) = x n}
  add_mem' := fun hx hy n => by simp [hx n, hy n]
  zero_mem' := fun n => by simp
  smul_mem' := fun r x hx n => by simp [hx n]

/-- The canonical R-linear map M → lim_n M / I^n M. -/
def toAdicCompletion {R : Type} [CommRing R] (I : Ideal R)
    {M : Type} [AddCommGroup M] [Module R M] :
    M →ₗ[R] AdicCompletion R I M where
  toFun m := ⟨fun _ => Submodule.Quotient.mk m, fun _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Hom-wise I-adic completion of an R-linear category yields an R-linear category with a
canonical R-linear completion functor. -/
theorem main :
    ∀ (R : Type) [CommRing R] (I : Ideal R) (C : RLinearCategory R),
      ∃ (id' : ∀ X : C.Obj, AdicCompletion R I (C.Hom X X))
        (comp' : ∀ {X Y Z : C.Obj},
          AdicCompletion R I (C.Hom Y Z) →ₗ[R]
          AdicCompletion R I (C.Hom X Y) →ₗ[R]
          AdicCompletion R I (C.Hom X Z)),
        (∀ {X Y : C.Obj} (f : AdicCompletion R I (C.Hom X Y)), comp' f (id' X) = f) ∧
        (∀ {X Y : C.Obj} (f : AdicCompletion R I (C.Hom X Y)), comp' (id' Y) f = f) ∧
        (∀ {W X Y Z : C.Obj}
          (h : AdicCompletion R I (C.Hom Y Z))
          (g : AdicCompletion R I (C.Hom X Y))
          (f : AdicCompletion R I (C.Hom W X)),
          comp' (comp' h g) f = comp' h (comp' g f)) ∧
        (∀ X : C.Obj, toAdicCompletion I (C.id X) = id' X) ∧
        (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
          toAdicCompletion I (C.comp g f) =
            comp' (toAdicCompletion I g) (toAdicCompletion I f)) := by
  sorry

end OMA.S_mo_500456
