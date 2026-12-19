import OMAStatements.S_mo_69497
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69497.main := by
  intro k A _ _ _ ε
  letI : Module A k := Module.compHom k ε.toRingHom
  intro I
  have hsm : ∀ (a : A) (x : k), a • x = ε a * x := fun a x => rfl
  have hk : ∀ (f : k →ₗ[A] A) (c x : k), f (c * x) = c • f x := by
    intro f c x
    have h1 : c * x = (algebraMap k A c) • x := by
      rw [hsm, AlgHom.commutes]; rfl
    rw [h1, map_smul, smul_eq_mul, Algebra.smul_def]
  have hmem : ∀ f : k →ₗ[A] A, f 1 ∈ I := by
    intro f a
    have h2 := f.map_smul a 1
    rw [hsm, smul_eq_mul, hk f (ε a) 1] at h2
    exact h2.symm
  let toF : (k →ₗ[A] A) →ₗ[k] I :=
    { toFun := fun f => ⟨f 1, hmem f⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  let inv : I → (k →ₗ[A] A) := fun b =>
    { toFun := fun x => x • (b : A)
      map_add' := fun x y => add_smul x y (b : A)
      map_smul' := fun a x => by
        have hb : a * (b : A) = ε a • (b : A) := b.2 a
        show (ε a * x) • (b : A) = a * (x • (b : A))
        rw [Algebra.mul_smul_comm, hb, smul_smul, mul_comm] }
  refine ⟨{ toF with
    invFun := inv
    left_inv := fun f => by
      apply LinearMap.ext
      intro x
      show x • f 1 = f x
      rw [← hk f x 1, mul_one]
    right_inv := fun b => by
      apply Subtype.ext
      show (1 : k) • (b : A) = b
      rw [one_smul] }, fun f => rfl⟩
