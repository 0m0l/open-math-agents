import OMAStatements.S_mo_234331
import Mathlib

open OMA.S_mo_234331

theorem OMA.solution : type_of% @OMA.S_mo_234331.main := by
  intro R _ L _ _ B hLeib
  refine ⟨?_, ?_⟩
  · let ρl : L → Module.End R (R × L) := fun x =>
      (LinearMap.inr R R L).comp ((B x).comp (LinearMap.snd R R L))
    let ρr : L → Module.End R (R × L) := fun x =>
      (LinearMap.inr R R L).comp ((LinearMap.toSpanSingleton R L x).comp (LinearMap.fst R R L))
    let Φf : F R L →ₐ[R] Module.End R (R × L) := FreeAlgebra.lift R (Sum.elim ρl ρr)
    have hΦl : ∀ x, Φf (l R x) = ρl x := fun x => FreeAlgebra.lift_ι_apply _ _
    have hΦr : ∀ x, Φf (r R x) = ρr x := fun x => FreeAlgebra.lift_ι_apply _ _
    have hrel : ∀ ⦃a b : F R L⦄, Rel B a b → Φf a = Φf b := by
      intro a b h
      cases h with
      | la x y =>
        rw [map_add, hΦl, hΦl, hΦl]
        refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [ρl]
      | ra x y =>
        rw [map_add, hΦr, hΦr, hΦr]
        refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [ρr, smul_add]
      | ls a x =>
        rw [map_smul, hΦl, hΦl]
        refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [ρl]
      | rs a x =>
        rw [map_smul, hΦr, hΦr]
        refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [ρr, smul_smul, mul_comm]
      | ll x y =>
        rw [map_sub, map_mul, map_mul, hΦl, hΦl, hΦl]
        refine LinearMap.ext fun v => Prod.ext ?_ ?_
        · simp [ρl]
        · simp only [ρl, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
            LinearMap.snd_apply, LinearMap.inr_apply]
          rw [hLeib x y v.2]
          simp
      | lr x y =>
        rw [map_sub, map_mul, map_mul, hΦl, hΦr, hΦr]
        refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [ρl, ρr]
      | rr x y =>
        rw [map_zero, map_mul, map_add, hΦl, hΦr, hΦr]
        refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [ρl, ρr]
    let Φ : U B →ₐ[R] Module.End R (R × L) := RingQuot.liftAlgHom R ⟨Φf, hrel⟩
    have hΦ : ∀ a, Φ (RingQuot.mkAlgHom R (Rel B) a) = Φf a := fun a =>
      RingQuot.liftAlgHom_mkAlgHom_apply R Φf hrel a
    let p : U B →ₗ[R] L :=
      (LinearMap.snd R R L).comp ((LinearMap.applyₗ ((1 : R), (0 : L))).comp Φ.toLinearMap)
    let i : L →ₗ[R] U B :=
      { toFun := rightGen B
        map_add' := fun x y => by
          unfold rightGen
          rw [← map_add]
          exact RingQuot.mkAlgHom_rel R (Rel.ra x y)
        map_smul' := fun a x => by
          unfold rightGen
          rw [RingHom.id_apply, ← map_smul]
          exact RingQuot.mkAlgHom_rel R (Rel.rs a x) }
    refine ⟨i, p, fun x => rfl, fun x => ?_, fun x y => ?_⟩
    · show (Φ (RingQuot.mkAlgHom R (Rel B) (r R x)) ((1 : R), (0 : L))).2 = x
      rw [hΦ, hΦr]
      simp [ρr]
    · show rightGen B (B x y) = leftGen B x * rightGen B y - rightGen B y * leftGen B x
      unfold rightGen leftGen
      rw [← map_mul, ← map_mul, ← map_sub]
      exact RingQuot.mkAlgHom_rel R (Rel.lr x y)
  · rintro ⟨x, hx⟩ ⟨j, hj, hjB⟩
    apply hx
    apply hj
    rw [hjB, sub_self, map_zero]
