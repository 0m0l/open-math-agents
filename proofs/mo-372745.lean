import OMAStatements.S_mo_372745
import Mathlib

open CategoryTheory TensorProduct OMA.S_mo_372745

namespace OMA_H_S

lemma homot (p q : SuperPoint) (f g : p ⟶ q) : SmoothHomotopic f g := by
  let a : SmoothFun := ⟨fun t => Real.smoothTransition (1 - 2 * t), by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t => Real.smoothTransition (1 - 2 * t))
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))⟩
  let b : SmoothFun := ⟨fun t => Real.smoothTransition (2 * t - 1), by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t => Real.smoothTransition (2 * t - 1))
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)⟩
  have hab : a * b = 0 := by
    apply Subtype.ext
    funext t
    change Real.smoothTransition (1 - 2 * t) * Real.smoothTransition (2 * t - 1) = 0
    rcases le_total t (1/2) with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (x := 2 * t - 1) (by linarith), mul_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (x := 1 - 2 * t) (by linarith), zero_mul]
  have hba : b * a = 0 := by rw [mul_comm, hab]
  let L : (Fin q.dim → ℝ) →ₗ[ℝ] SmoothFun ⊗[ℝ] ExtAlg p.dim :=
    (TensorProduct.mk ℝ SmoothFun (ExtAlg p.dim) a).comp (f.toAlgHom.toLinearMap.comp (ExteriorAlgebra.ι ℝ)) +
    (TensorProduct.mk ℝ SmoothFun (ExtAlg p.dim) b).comp (g.toAlgHom.toLinearMap.comp (ExteriorAlgebra.ι ℝ))
  have hL : ∀ v, L v = a ⊗ₜ[ℝ] f.toAlgHom (ExteriorAlgebra.ι ℝ v) + b ⊗ₜ[ℝ] g.toAlgHom (ExteriorAlgebra.ι ℝ v) :=
    fun v => rfl
  have sq : ∀ v, L v * L v = 0 := by
    intro v
    have hf : f.toAlgHom (ExteriorAlgebra.ι ℝ v) * f.toAlgHom (ExteriorAlgebra.ι ℝ v) = 0 := by
      rw [← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
    have hg : g.toAlgHom (ExteriorAlgebra.ι ℝ v) * g.toAlgHom (ExteriorAlgebra.ι ℝ v) = 0 := by
      rw [← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
    rw [hL]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, hf, hg, hab, hba, tmul_zero, zero_tmul, add_zero]
  refine ⟨ExteriorAlgebra.lift ℝ ⟨L, sq⟩, ?_, ?_, ?_⟩
  · have : (ExteriorAlgebra.lift ℝ ⟨L, sq⟩).comp (parity q.dim) =
        (parityCyl p.dim).comp (ExteriorAlgebra.lift ℝ ⟨L, sq⟩) := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      have hp : parity q.dim (ExteriorAlgebra.ι ℝ v) = -ExteriorAlgebra.ι ℝ v := by
        simp [parity]
      have hf := f.map_parity (ExteriorAlgebra.ι ℝ v)
      have hg := g.map_parity (ExteriorAlgebra.ι ℝ v)
      rw [hp, map_neg] at hf hg
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, hp, map_neg,
        ExteriorAlgebra.lift_ι_apply, hL, parityCyl, map_add, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, ← hf, ← hg, tmul_neg]
      -- close
      abel
    intro x
    exact DFunLike.congr_fun this x
  · have : (evalCyl p.dim 0).comp (ExteriorAlgebra.lift ℝ ⟨L, sq⟩) = f.toAlgHom := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      have ha : a.1 0 = 1 := by
        change Real.smoothTransition (1 - 2 * 0) = 1
        exact Real.smoothTransition.one_of_one_le (by norm_num)
      have hb : b.1 0 = 0 := by
        change Real.smoothTransition (2 * 0 - 1) = 0
        exact Real.smoothTransition.zero_of_nonpos (by norm_num)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        ExteriorAlgebra.lift_ι_apply, hL, map_add, evalCyl, Algebra.TensorProduct.lift_tmul]
      change algebraMap ℝ (ExtAlg p.dim) (a.1 0) * _ + algebraMap ℝ (ExtAlg p.dim) (b.1 0) * _ = _
      rw [ha, hb]
      simp
    intro x
    exact DFunLike.congr_fun this x
  · have : (evalCyl p.dim 1).comp (ExteriorAlgebra.lift ℝ ⟨L, sq⟩) = g.toAlgHom := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      have ha : a.1 1 = 0 := by
        change Real.smoothTransition (1 - 2 * 1) = 0
        exact Real.smoothTransition.zero_of_nonpos (by norm_num)
      have hb : b.1 1 = 1 := by
        change Real.smoothTransition (2 * 1 - 1) = 1
        exact Real.smoothTransition.one_of_one_le (by norm_num)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        ExteriorAlgebra.lift_ι_apply, hL, map_add, evalCyl, Algebra.TensorProduct.lift_tmul]
      change algebraMap ℝ (ExtAlg p.dim) (a.1 1) * _ + algebraMap ℝ (ExtAlg p.dim) (b.1 1) * _ = _
      rw [ha, hb]
      simp
    intro x
    exact DFunLike.congr_fun this x

lemma hom_eq {p q : SuperPoint} (f g : p ⟶ q) (h : f.toAlgHom = g.toAlgHom) : f = g := by
  change SuperPointHom p q at f g
  cases f
  cases g
  cases h
  rfl

noncomputable def z (p q : SuperPoint) : p ⟶ q :=
  ⟨(Algebra.ofId ℝ (ExtAlg p.dim)).comp
    (ExteriorAlgebra.lift ℝ ⟨(0 : (Fin q.dim → ℝ) →ₗ[ℝ] ℝ), fun v => by simp⟩), by
    intro x
    have : (ExteriorAlgebra.lift ℝ ⟨(0 : (Fin q.dim → ℝ) →ₗ[ℝ] ℝ), fun v => by simp⟩).comp (parity q.dim) =
        ExteriorAlgebra.lift ℝ ⟨(0 : (Fin q.dim → ℝ) →ₗ[ℝ] ℝ), fun v => by simp⟩ := by
      apply ExteriorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      simp [parity]
    have h2 := DFunLike.congr_fun this x
    rw [AlgHom.comp_apply] at h2
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h2]
    exact ((parity p.dim).commutes _).symm⟩

lemma zero0 : CategoryTheory.Limits.IsZero (⟨0⟩ : SuperPoint) := by
  have v0 : ∀ v : Fin 0 → ℝ, v = 0 := fun v => Subsingleton.elim _ _
  constructor
  · intro Y
    refine ⟨⟨⟨z _ _⟩, fun f => ?_⟩⟩
    apply hom_eq
    have key : ∀ h : (⟨0⟩ : SuperPoint) ⟶ Y, ∀ v, h.toAlgHom (ExteriorAlgebra.ι ℝ v) = 0 := by
      intro h v
      have hp : parity Y.dim (ExteriorAlgebra.ι ℝ v) = -ExteriorAlgebra.ι ℝ v := by
        simp [parity]
      have hid : parity 0 = AlgHom.id ℝ (ExtAlg 0) := by
        apply ExteriorAlgebra.hom_ext
        apply LinearMap.ext
        intro w
        rw [v0 w, map_zero, map_zero]
      have h1 := h.map_parity (ExteriorAlgebra.ι ℝ v)
      change _ = parity 0 _ at h1
      rw [hp, map_neg, hid, AlgHom.id_apply] at h1
      have h2 : (2 : ℝ) • h.toAlgHom (ExteriorAlgebra.ι ℝ v) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change f.toAlgHom (ExteriorAlgebra.ι ℝ v) = (z _ _).toAlgHom (ExteriorAlgebra.ι ℝ v)
    rw [key, key]
  · intro Y
    refine ⟨⟨⟨z _ _⟩, fun f => ?_⟩⟩
    apply hom_eq
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    change f.toAlgHom (ExteriorAlgebra.ι ℝ v) = (z _ _).toAlgHom (ExteriorAlgebra.ι ℝ v)
    rw [v0 v, map_zero, map_zero, map_zero]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_372745.main := by
  intro C _ F
  refine ⟨OMA_H_S.zero0, OMA_H_S.homot, fun hF => ?_⟩
  have iso : ∀ (p q : SuperPoint) (f : p ⟶ q), IsIso (F.map f.op) := by
    intro p q f
    refine ⟨F.map (OMA_H_S.z q p).op, ?_, ?_⟩
    · rw [← F.map_comp, ← op_comp, hF _ _ _ (𝟙 q) (OMA_H_S.homot _ _ _ _), op_id, F.map_id]
    · rw [← F.map_comp, ← op_comp, hF _ _ _ (𝟙 p) (OMA_H_S.homot _ _ _ _), op_id, F.map_id]
  refine ⟨iso, ⟨?_⟩⟩
  have t : ∀ X : SuperPoint, IsIso (F.map (OMA_H_S.z X ⟨0⟩).op) := fun X => iso _ _ _
  refine NatIso.ofComponents (fun X => (asIso (F.map (OMA_H_S.z X.unop ⟨0⟩).op)).symm) ?_
  intro X Y g
  have e : OMA_H_S.z Y.unop ⟨0⟩ = g.unop ≫ OMA_H_S.z X.unop ⟨0⟩ :=
    OMA_H_S.zero0.eq_of_tgt _ _
  have e2 : F.map (OMA_H_S.z Y.unop ⟨0⟩).op = F.map (OMA_H_S.z X.unop ⟨0⟩).op ≫ F.map g := by
    rw [e, op_comp, F.map_comp, Quiver.Hom.op_unop]
  simp only [Iso.symm_hom, asIso_inv, Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
  rw [IsIso.comp_inv_eq, e2, IsIso.inv_hom_id_assoc]
