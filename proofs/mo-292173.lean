import OMAStatements.S_mo_292173
import Mathlib
open scoped BigOperators
namespace Local
variable {F : Type*} [Field F] {A B : Type*} [AddCommGroup A] [Module F A]
 [AddCommGroup B] [Module F B] [FiniteDimensional F A] [FiniteDimensional F B]
theorem cyclic (f : A →ₗ[F] B) (g : B →ₗ[F] A) :
 LinearMap.trace F A (g.comp f) = LinearMap.trace F B (f.comp g) := by
 exact?
theorem diagonal {X : Type*} [Fintype X] [DecidableEq X]
    {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
    (x y : X) (f : V y →ₗ[F] V x) :
    f.comp ((LinearMap.proj y).comp (LinearMap.single F V x)) =
      if h : y = x then
        f.comp (cast (congrArg (fun z => V x →ₗ[F] V z) h.symm)
          (LinearMap.id : V x →ₗ[F] V x)) else 0 := by
  split_ifs with h
  · subst y
    ext v
    simp
  · ext v
    simp [h, Ne.symm h]
end Local
theorem OMA.solution : type_of% @OMA.S_mo_292173.main := by
  intro F G X _ _ _ _ _ V _ _ _ g stalk T hT
  classical
  have decomp : T = ∑ x : X, (LinearMap.single F V x).comp ((LinearMap.proj x).comp T) := by
    ext s x
    simp
  rw [decomp, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Local.cyclic]
  have hb : ((LinearMap.proj x).comp T).comp (LinearMap.single F V x) =
      (stalk x).comp ((LinearMap.proj (g⁻¹ • x)).comp (LinearMap.single F V x)) := by
    ext v
    exact hT _ x
  rw [hb, Local.diagonal]
  split_ifs <;> simp
