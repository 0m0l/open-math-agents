import OMAStatements.S_mo_372745
import Mathlib

open CategoryTheory TensorProduct OMA.S_mo_372745

namespace OMA_mo_372745_proof

private lemma hom_ext {p q : SuperPoint} {f g : SuperPointHom p q}
    (h : ∀ x, f.toAlgHom x = g.toAlgHom x) : f = g := by
  cases f; cases g
  congr
  exact AlgHom.ext h

private lemma parity_ι (q : ℕ) (v : Fin q → ℝ) :
    parity q (ExteriorAlgebra.ι ℝ v) = -(ExteriorAlgebra.ι ℝ v) := by
  simp [parity]

private lemma ext_algHom_ext {q : ℕ} {A : Type*} [Semiring A] [Algebra ℝ A]
    {f g : ExtAlg q →ₐ[ℝ] A}
    (h : ∀ v : Fin q → ℝ, f (ExteriorAlgebra.ι ℝ v) = g (ExteriorAlgebra.ι ℝ v)) :
    f = g :=
  ExteriorAlgebra.hom_ext (LinearMap.ext h)

private lemma odd_mul_comm_neg {q : ℕ} {a b : ExtAlg q}
    (ha : parity q a = -a) (hb : parity q b = -b) :
    a * b + b * a = 0 := by
  have hgen : ∀ (v : Fin q → ℝ) (y : ExtAlg q),
      ExteriorAlgebra.ι ℝ v * y = parity q y * ExteriorAlgebra.ι ℝ v := by
    intro v y
    let S : Subalgebra ℝ (ExtAlg q) :=
      { carrier := {y | ExteriorAlgebra.ι ℝ v * y = parity q y * ExteriorAlgebra.ι ℝ v}
        mul_mem' := fun {y₁ y₂} h₁ h₂ => by
          change ExteriorAlgebra.ι ℝ v * (y₁ * y₂) = parity q (y₁ * y₂) * ExteriorAlgebra.ι ℝ v
          rw [map_mul, ← mul_assoc (ExteriorAlgebra.ι ℝ v), h₁, mul_assoc, h₂]
          simp only [mul_assoc]
        one_mem' := by simp
        add_mem' := fun {y₁ y₂} h₁ h₂ => by
          change ExteriorAlgebra.ι ℝ v * (y₁ + y₂) = parity q (y₁ + y₂) * ExteriorAlgebra.ι ℝ v
          rw [mul_add, h₁, h₂, map_add, add_mul]
        zero_mem' := by simp
        algebraMap_mem' := fun r => by
          change ExteriorAlgebra.ι ℝ v * algebraMap ℝ _ r =
            parity q (algebraMap ℝ _ r) * ExteriorAlgebra.ι ℝ v
          rw [AlgHom.commutes, Algebra.commutes] }
    have hmem : ∀ z : ExtAlg q, z ∈ S := by
      intro z
      induction z using ExteriorAlgebra.induction with
      | algebraMap r => exact S.algebraMap_mem r
      | ι w =>
        change ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ w =
          parity q (ExteriorAlgebra.ι ℝ w) * ExteriorAlgebra.ι ℝ v
        rw [parity_ι, neg_mul]
        have hsq : ExteriorAlgebra.ι ℝ (v + w) * ExteriorAlgebra.ι ℝ (v + w) = 0 :=
          ExteriorAlgebra.ι_sq_zero (v + w)
        rw [map_add, add_mul, mul_add, mul_add,
          ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
        exact eq_neg_of_add_eq_zero_left hsq
      | mul z₁ z₂ h₁ h₂ => exact S.mul_mem h₁ h₂
      | add z₁ z₂ h₁ h₂ => exact S.add_mem h₁ h₂
    exact hmem y
  let T : Subalgebra ℝ (ExtAlg q) :=
    { carrier := {x | x * b = b * parity q x}
      mul_mem' := fun {x₁ x₂} h₁ h₂ => by
        change (x₁ * x₂) * b = b * parity q (x₁ * x₂)
        rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc, map_mul]
      one_mem' := by simp
      add_mem' := fun {x₁ x₂} h₁ h₂ => by
        change (x₁ + x₂) * b = b * parity q (x₁ + x₂)
        rw [add_mul, h₁, h₂, map_add, mul_add]
      zero_mem' := by simp
      algebraMap_mem' := fun r => by
        change algebraMap ℝ _ r * b = b * parity q (algebraMap ℝ _ r)
        rw [AlgHom.commutes, Algebra.commutes] }
  have hmemT : ∀ z : ExtAlg q, z ∈ T := by
    intro z
    induction z using ExteriorAlgebra.induction with
    | algebraMap r => exact T.algebraMap_mem r
    | ι v =>
      change ExteriorAlgebra.ι ℝ v * b = b * parity q (ExteriorAlgebra.ι ℝ v)
      rw [parity_ι, mul_neg, hgen v b, hb, neg_mul]
    | mul z₁ z₂ h₁ h₂ => exact T.mul_mem h₁ h₂
    | add z₁ z₂ h₁ h₂ => exact T.add_mem h₁ h₂
  have h := hmemT a
  change a * b = b * parity q a at h
  rw [h, ha, mul_neg]
  abel

private lemma isZero_zero : CategoryTheory.Limits.IsZero (⟨0⟩ : SuperPoint) := by
  have h_to : ∀ p : SuperPoint, Nonempty (Unique (⟨0⟩ ⟶ p)) := by
    intro p
    let ιp : ExtAlg p.dim →ₐ[ℝ] ExtAlg 0 :=
      ExteriorAlgebra.lift ℝ ⟨0, fun _ => by simp⟩
    have hιp_par : ∀ x, ιp (parity p.dim x) = parity 0 (ιp x) := by
      intro x
      have hcomp : ιp.comp (parity p.dim) = (parity 0).comp ιp :=
        ext_algHom_ext fun v => by simp [ιp, parity]
      simpa using congrArg (fun f : ExtAlg p.dim →ₐ[ℝ] ExtAlg 0 => f x) hcomp
    refine ⟨⟨⟨⟨ιp, hιp_par⟩⟩, fun f => hom_ext fun x => ?_⟩⟩
    have hpar0 : ∀ y : ExtAlg 0, parity 0 y = y := by
      intro y
      have hcomp : parity 0 = AlgHom.id ℝ (ExtAlg 0) :=
        ext_algHom_ext fun v => by
          have hv : v = 0 := Subsingleton.elim v 0
          rw [hv, parity_ι, map_zero, neg_zero, AlgHom.id_apply]
      simpa using congrArg (fun g : ExtAlg 0 →ₐ[ℝ] ExtAlg 0 => g y) hcomp
    have hfeq : f.toAlgHom = ιp :=
      ext_algHom_ext fun v => by
        have h1 := f.map_parity (ExteriorAlgebra.ι ℝ v)
        rw [parity_ι, map_neg, hpar0] at h1
        have h2 : f.toAlgHom (ExteriorAlgebra.ι ℝ v) = 0 := by
          have : (2 : ℝ) • f.toAlgHom (ExteriorAlgebra.ι ℝ v) = 0 := by
            rw [two_smul]
            exact add_eq_zero_iff_neg_eq.mpr h1
          exact (smul_eq_zero.mp this).resolve_left (by norm_num)
        simpa [ιp] using h2
    exact congrArg (fun g : ExtAlg p.dim →ₐ[ℝ] ExtAlg 0 => g x) hfeq
  have h_from : ∀ p : SuperPoint, Nonempty (Unique (p ⟶ ⟨0⟩)) := by
    intro p
    let πp : ExtAlg 0 →ₐ[ℝ] ExtAlg p.dim :=
      ExteriorAlgebra.lift ℝ ⟨0, fun _ => by simp⟩
    have hπp_par : ∀ x, πp (parity 0 x) = parity p.dim (πp x) := by
      intro x
      have hcomp : πp.comp (parity 0) = (parity p.dim).comp πp :=
        ext_algHom_ext fun v => by
          have hv : v = 0 := Subsingleton.elim v 0
          simp [hv, πp, parity]
      simpa using congrArg (fun f : ExtAlg 0 →ₐ[ℝ] ExtAlg p.dim => f x) hcomp
    refine ⟨⟨⟨⟨πp, hπp_par⟩⟩, fun f => hom_ext fun x => ?_⟩⟩
    have hfeq : f.toAlgHom = πp :=
      ext_algHom_ext fun v => by
        have hv : v = 0 := Subsingleton.elim v 0
        simp [hv, πp]
    exact congrArg (fun g : ExtAlg 0 →ₐ[ℝ] ExtAlg p.dim => g x) hfeq
  exact ⟨fun p => h_to p, fun p => h_from p⟩

private lemma smoothHomotopic_all (p q : SuperPoint) (f g : p ⟶ q) :
    SmoothHomotopic f g := by
  let s0 : SmoothFun := ⟨fun t => 1 - t, by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => 1 - t)
    exact contDiff_const.sub contDiff_id⟩
  let s1 : SmoothFun := ⟨fun t => t, by
    change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t)
    exact contDiff_id⟩
  let lmap : (Fin q.dim → ℝ) →ₗ[ℝ] (SmoothFun ⊗[ℝ] ExtAlg p.dim) :=
    { toFun := fun v =>
        s0 ⊗ₜ[ℝ] f.toAlgHom (ExteriorAlgebra.ι ℝ v) +
        s1 ⊗ₜ[ℝ] g.toAlgHom (ExteriorAlgebra.ι ℝ v)
      map_add' := fun v w => by
        simp only [map_add, tmul_add]; abel
      map_smul' := fun r v => by
        simp only [map_smul, RingHom.id_apply, smul_add, tmul_smul] }
  have hsq : ∀ v, lmap v * lmap v = 0 := by
    intro v
    set a := f.toAlgHom (ExteriorAlgebra.ι ℝ v)
    set b := g.toAlgHom (ExteriorAlgebra.ι ℝ v)
    have ha : parity p.dim a = -a := by
      rw [← f.map_parity, parity_ι, map_neg]
    have hb : parity p.dim b = -b := by
      rw [← g.map_parity, parity_ι, map_neg]
    have haa : a * a = 0 := by
      rw [← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
    have hbb : b * b = 0 := by
      rw [← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]
    have hab : a * b + b * a = 0 := odd_mul_comm_neg ha hb
    change (s0 ⊗ₜ[ℝ] a + s1 ⊗ₜ[ℝ] b) * (s0 ⊗ₜ[ℝ] a + s1 ⊗ₜ[ℝ] b) = 0
    rw [add_mul, mul_add, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,
      haa, hbb, tmul_zero, tmul_zero, zero_add, add_zero,
      mul_comm s1 s0, ← tmul_add, hab, tmul_zero]
  let H : ExtAlg q.dim →ₐ[ℝ] SmoothFun ⊗[ℝ] ExtAlg p.dim :=
    ExteriorAlgebra.lift ℝ ⟨lmap, hsq⟩
  have hpar : ∀ x, H (parity q.dim x) = parityCyl p.dim (H x) := by
    intro x
    have hcomp : H.comp (parity q.dim) = (parityCyl p.dim).comp H := by
      apply ext_algHom_ext
      intro v
      have hf : parity p.dim (f.toAlgHom (ExteriorAlgebra.ι ℝ v)) =
          -(f.toAlgHom (ExteriorAlgebra.ι ℝ v)) := by
        rw [← f.map_parity, parity_ι, map_neg]
      have hg : parity p.dim (g.toAlgHom (ExteriorAlgebra.ι ℝ v)) =
          -(g.toAlgHom (ExteriorAlgebra.ι ℝ v)) := by
        rw [← g.map_parity, parity_ι, map_neg]
      simp only [AlgHom.comp_apply, H, ExteriorAlgebra.lift_ι_apply, lmap, LinearMap.coe_mk,
        AddHom.coe_mk, parity_ι, map_neg, map_add, parityCyl, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, hf, hg, tmul_neg]
      abel
    simpa using congrArg (fun k : ExtAlg q.dim →ₐ[ℝ] SmoothFun ⊗[ℝ] ExtAlg p.dim => k x) hcomp
  have hev0 : ∀ x, evalCyl p.dim 0 (H x) = f.toAlgHom x := by
    intro x
    have hcomp : (evalCyl p.dim 0).comp H = f.toAlgHom :=
      ext_algHom_ext fun v => by simp [H, lmap, evalCyl, s0, s1]
    simpa using congrArg (fun k : ExtAlg q.dim →ₐ[ℝ] ExtAlg p.dim => k x) hcomp
  have hev1 : ∀ x, evalCyl p.dim 1 (H x) = g.toAlgHom x := by
    intro x
    have hcomp : (evalCyl p.dim 1).comp H = g.toAlgHom :=
      ext_algHom_ext fun v => by simp [H, lmap, evalCyl, s0, s1]
    simpa using congrArg (fun k : ExtAlg q.dim →ₐ[ℝ] ExtAlg p.dim => k x) hcomp
  exact ⟨H, hpar, hev0, hev1⟩

end OMA_mo_372745_proof

theorem OMA.solution : type_of% @OMA.S_mo_372745.main := by
  intro C _ F
  refine ⟨OMA_mo_372745_proof.isZero_zero, OMA_mo_372745_proof.smoothHomotopic_all, ?_⟩
  intro hF
  have hz := OMA_mo_372745_proof.isZero_zero
  let π : ∀ p : SuperPoint, p ⟶ ⟨0⟩ := fun p => hz.from_ p
  let ι : ∀ p : SuperPoint, ⟨0⟩ ⟶ p := fun p => hz.to_ p
  have hiso_π : ∀ p : SuperPoint, IsIso (F.map (π p).op) := by
    intro p
    exact { out := ⟨F.map (ι p).op, by
      rw [← F.map_comp, ← op_comp]
      have h1 : ι p ≫ π p = 𝟙 ({ dim := 0 } : SuperPoint) := hz.eq_of_src _ _
      rw [h1, op_id, F.map_id], by
      rw [← F.map_comp, ← op_comp]
      have h2 : F.map (π p ≫ ι p).op = F.map (𝟙 p).op :=
        hF p p (π p ≫ ι p) (𝟙 p) (OMA_mo_372745_proof.smoothHomotopic_all _ _ _ _)
      simpa using h2⟩ }

  have hiso_all : ∀ (p q : SuperPoint) (f : p ⟶ q), IsIso (F.map f.op) := by
    intro p q f
    have hcomp : f ≫ π q = π p := hz.eq_of_tgt _ _
    have hFcomp : F.map (π q).op ≫ F.map f.op = F.map (π p).op := by
      rw [← F.map_comp, ← op_comp, hcomp]
    have : IsIso (F.map (π q).op) := hiso_π q
    have : IsIso (F.map (π p).op) := hiso_π p
    have heq : F.map f.op = inv (F.map (π q).op) ≫ F.map (π p).op := by
      rw [← hFcomp, IsIso.inv_hom_id_assoc]
    rw [heq]
    infer_instance
  refine ⟨hiso_all, ⟨?_⟩⟩
  refine NatIso.ofComponents (fun p => (@asIso _ _ _ _ (F.map (π p.unop).op) (hiso_π p.unop)).symm) ?_
  intro p q f
  dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id, Iso.symm_hom,
    asIso_inv]
  have hcomp : f.unop ≫ π p.unop = π q.unop := hz.eq_of_tgt _ _
  have hFcomp : F.map (π p.unop).op ≫ F.map f = F.map (π q.unop).op := by
    rw [← F.map_comp]
    exact congrArg F.map (Quiver.Hom.unop_inj hcomp)
  have : IsIso (F.map (π p.unop).op) := hiso_π p.unop
  have : IsIso (F.map (π q.unop).op) := hiso_π q.unop
  rw [Category.comp_id, ← cancel_epi (F.map (π p.unop).op), ← Category.assoc, hFcomp,
    IsIso.hom_inv_id, IsIso.hom_inv_id]
