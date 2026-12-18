import OMAStatements.S_mo_319596
import Mathlib

-- Problem: mo-319596
-- Upstream: https://mathoverflow.net/questions/319596
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_319596
open OMA.S_mo_319596

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

lemma descend (p : X →+ Y) (hp : Function.Surjective p) (g : X →+ Z)
    (h : ∀ x, p x = 0 → g x = 0) : ∃ s : Y →+ Z, ∀ x, s (p x) = g x := by
  obtain ⟨i, hi⟩ := hp.hasRightInverse
  let u : {g : X →+ Z // p.ker ≤ g.ker} := ⟨g, fun {x} hx => h x hx⟩
  exact ⟨p.liftOfRightInverse i hi u, p.liftOfRightInverse_comp_apply i hi u⟩

lemma injImage [Module ℚ X] (p : X →+ Y) (hp : Function.Surjective p) :
    Module.Injective ℤ Y := by
  obtain ⟨i, hi⟩ := hp.hasRightInverse
  let : DivisibleBy Y ℤ := {
    div := fun y n => p ((n : ℚ)⁻¹ • i y)
    div_zero := by simp
    div_cancel := by
      intro n y hn
      rw [← map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hn), one_smul, hi y] }
  exact (Module.Baer.of_divisible Y).injective

variable {A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]

lemma reps (B : Type) [AddCommGroup B] :
    ∃ r : Ext1Z B →+ (B →+ QModZ), ∀ x, QuotientAddGroup.mk' (pushQModZ B).range (r x) = x := by
  let D := (pushQModZ B).range
  let q := QuotientAddGroup.mk' D
  have : Module.Injective ℤ D :=
    injImage (pushQModZ B).rangeRestrict (pushQModZ B).rangeRestrict_surjective
  obtain ⟨t, ht⟩ := Module.Injective.out D.subtype.toIntLinearMap
    (fun _ _ h => Subtype.ext h) (LinearMap.id : D →ₗ[ℤ] D)
  let g := AddMonoidHom.id (B →+ QModZ) - D.subtype.comp t.toAddMonoidHom
  have hz : ∀ x, q x = 0 → g x = 0 := by
    intro x hx
    let d : D := ⟨x, (QuotientAddGroup.eq_zero_iff x).mp hx⟩
    change x - (t x).val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val (ht d)).symm
  obtain ⟨r, hr⟩ := descend q (QuotientAddGroup.mk'_surjective D) g hz
  refine ⟨r, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective D x
  change q (r (q y)) = q y
  rw [hr]
  change q (y - (t y).val) = q y
  rw [map_sub, show q (t y).val = 0 from (QuotientAddGroup.eq_zero_iff _).mpr (t y).property,
    sub_zero]

lemma extend (i : X →+ M) (p : M →+ (A →+ ℤ)) (h : IsShortExact i p)
    (u : X →+ (B →+ QModZ)) :
    ∃ v : M →+ (B →+ QModZ), ∀ x, v (i x) = u x := by
  have : Module.IsTorsionFree ℤ (A →+ ℤ) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro n f hf
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    ext a
    have e : n • f a = 0 := DFunLike.congr_fun hf a
    exact (mul_eq_zero.mp (by simpa using e : n * f a = 0)).resolve_left hn
  have hi := LinearMap.lTensor_injective_of_exact_of_flat p.toIntLinearMap h.2.1
    i.toIntLinearMap h.1 h.2.2 B
  have : Module.Injective ℤ QModZ :=
    injImage qToQModZ (QuotientAddGroup.mk'_surjective _)
  let c : (B →+ QModZ) →+ (B →ₗ[ℤ] QModZ) :=
    ⟨⟨fun f => f.toIntLinearMap, rfl⟩, fun _ _ => rfl⟩
  let d : (B →ₗ[ℤ] QModZ) →+ (B →+ QModZ) :=
    ⟨⟨fun f => f.toAddMonoidHom, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨w, hw⟩ := Module.Injective.out _ hi
    (TensorProduct.lift (c.comp u).toIntLinearMap.flip)
  refine ⟨d.comp (TensorProduct.curry w).flip.toAddMonoidHom, fun x => ?_⟩
  ext b
  have e := hw (TensorProduct.tmul ℤ b x)
  rw [LinearMap.lTensor_tmul, TensorProduct.lift.tmul] at e
  exact e

lemma splitting (i : Ext1Z B →+ M) (p : M →+ (A →+ ℤ)) (h : IsShortExact i p) :
    ∃ s : (A →+ ℤ) →+ M, ∀ φ, p (s φ) = φ := by
  obtain ⟨u, hu⟩ := reps B
  obtain ⟨v, hv⟩ := extend i p h u
  let t := (QuotientAddGroup.mk' (pushQModZ B).range).comp v
  let g := AddMonoidHom.id M - i.comp t
  have hz : ∀ x, p x = 0 → g x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := (h.2.2 x).mp hx
    change i y - i (QuotientAddGroup.mk' _ (v (i y))) = 0
    rw [hv, hu, sub_self]
  obtain ⟨s, hs⟩ := descend p h.2.1 g hz
  refine ⟨s, fun φ => ?_⟩
  obtain ⟨x, rfl⟩ := h.2.1 φ
  rw [hs]
  change p (x - i (t x)) = p x
  rw [map_sub, (h.2.2 _).mpr ⟨t x, rfl⟩, sub_zero]

lemma canonical (h : AndersonDualLES A B M) :
    ∃ (i : Ext1Z B →+ M) (p : M →+ (A →+ ℤ)),
      (∀ f, i (QuotientAddGroup.mk f) = h.delta f) ∧
      (∀ x a, ((p x a : ℤ) : ℚ) = h.alpha x a) ∧ IsShortExact i p := by
  let i := QuotientAddGroup.lift (pushQModZ B).range h.delta
    (fun {f} hf => (h.exact_delta f).mpr hf)
  have he : ∀ x a, ∃ n : ℤ, (n : ℚ) = h.alpha x a := by
    intro x a
    have e := (h.exact_push (h.alpha x)).mpr ⟨x, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff (N := (Int.castAddHom ℚ).range) _).mp
      (DFunLike.congr_fun e a)
  choose z hz using he
  let v (x : M) : A →+ ℤ := {
    toFun := z x
    map_zero' := by apply Int.cast_injective (α := ℚ); simp [hz]
    map_add' := by intros; apply Int.cast_injective (α := ℚ); simp [hz] }
  let p : M →+ (A →+ ℤ) := {
    toFun := v
    map_zero' := by
      ext a
      change z 0 a = 0
      apply Int.cast_injective (α := ℚ)
      simp [hz]
    map_add' := by
      intro x y
      ext a
      change z (x + y) a = z x a + z y a
      apply Int.cast_injective (α := ℚ)
      simp [hz] }
  refine ⟨i, p, fun _ => rfl, hz, ?_, ?_, ?_⟩
  · rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (pushQModZ B).range x
    exact (QuotientAddGroup.eq_zero_iff f).mpr ((h.exact_delta f).mp hx)
  · intro φ
    let g := (Int.castAddHom ℚ).comp φ
    have eg : pushQModZ A g = 0 := by
      ext a
      exact (QuotientAddGroup.eq_zero_iff (N := (Int.castAddHom ℚ).range) (g a)).mpr
        ⟨φ a, rfl⟩
    obtain ⟨x, hx⟩ := (h.exact_push g).mp eg
    refine ⟨x, ?_⟩
    ext a
    apply Int.cast_injective (α := ℚ)
    exact (hz x a).trans (DFunLike.congr_fun hx a)
  · intro x
    have ep : p x = 0 ↔ h.alpha x = 0 := by
      constructor
      · intro e
        ext a
        rw [← hz]
        change ((p x a : ℤ) : ℚ) = 0
        simp [e]
      · intro e
        ext a
        apply Int.cast_injective (α := ℚ)
        change (z x a : ℚ) = ((0 : ℤ) : ℚ)
        simp [hz, e]
    rw [ep, h.exact_alpha]
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨QuotientAddGroup.mk f, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective (pushQModZ B).range y
      exact ⟨f, rfl⟩

lemma nonzero : ∃ e : Ext1Z QModZ, e ≠ 0 := by
  refine ⟨QuotientAddGroup.mk (AddMonoidHom.id QModZ), fun he => ?_⟩
  obtain ⟨f, hf⟩ := (QuotientAddGroup.eq_zero_iff (N := (pushQModZ QModZ).range) _).mp he
  let x := qToQModZ (1 / 2)
  have hx : x + x = 0 := by
    unfold x
    rw [← map_add]
    exact (QuotientAddGroup.eq_zero_iff (N := (Int.castAddHom ℚ).range) _).mpr
      ⟨1, by norm_num⟩
  have hfx : f x = 0 := by
    have e := congrArg f hx
    rw [map_add, map_zero] at e
    linarith
  have e : qToQModZ (f x) = x := DFunLike.congr_fun hf x
  rw [hfx, map_zero] at e
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_zero_iff (N := (Int.castAddHom ℚ).range)
    (1 / 2 : ℚ)).mp e.symm
  change (n : ℚ) = 1 / 2 at hn
  have h1 : 0 < n := by exact_mod_cast (show (0 : ℚ) < n by linarith)
  have h2 : n < 1 := by exact_mod_cast (show (n : ℚ) < 1 by linarith)
  omega

lemma prodExact (B A : Type) [AddCommGroup B] [AddCommGroup A] :
    IsShortExact (AddMonoidHom.inl (Ext1Z B) (A →+ ℤ))
      (AddMonoidHom.snd (Ext1Z B) (A →+ ℤ)) := by
  refine ⟨fun _ _ h => congrArg Prod.fst h, fun y => ⟨(0, y), rfl⟩, ?_⟩
  rintro ⟨x, y⟩
  constructor
  · intro h
    exact ⟨x, Prod.ext rfl h.symm⟩
  · rintro ⟨z, hz⟩
    exact congrArg Prod.snd hz.symm

end OMA.Aux_mo_319596

open OMA.S_mo_319596 OMA.Aux_mo_319596 in
theorem OMA.solution : type_of% @OMA.S_mo_319596.main := by
  refine ⟨?_, fun _ _ _ _ _ _ i p h => splitting i p h, ?_⟩
  · intro A B I _ _ _ h
    obtain ⟨i, p, hi, hp, he⟩ := canonical h
    exact ⟨i, p, hi, hp, he, splitting i p he⟩
  · obtain ⟨e, he⟩ := nonzero
    let E := Ext1Z QModZ
    let H := ℤ →+ ℤ
    let i := AddMonoidHom.inl E H
    let p := AddMonoidHom.snd E H
    let f : E × H →+ E × H := {
      toFun := fun x => (x.2 1 • e, 0)
      map_zero' := by simp [H, E]
      map_add' := by intros; simp [H, E, add_smul] }
    refine ⟨ℤ, QModZ, E × H, ℤ, QModZ, E × H, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, i, p, i, p, 0, 0, f,
      prodExact _ _, prodExact _ _, ?_, ?_, ?_⟩
    · intro g
      change ((0 : ℤ) • e, (0 : H)) = i (QuotientAddGroup.mk' _ (g.comp 0))
      simp
    · intro x
      change (0 : H) = (p x).comp 0
      simp
    · intro s₁ s₂ h₁ _
      refine ⟨AddMonoidHom.id ℤ, fun h => he ?_⟩
      rw [AddMonoidHom.comp_zero, map_zero] at h
      have hx := congrArg Prod.fst h
      change (p (s₁ (AddMonoidHom.id ℤ))) 1 • e = 0 at hx
      rw [h₁] at hx
      change (1 : ℤ) • e = 0 at hx
      exact (one_smul ℤ e).symm.trans hx
