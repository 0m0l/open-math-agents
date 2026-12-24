import OMAStatements.S_mo_319596
import Mathlib

-- Problem: mo-319596
-- Upstream: https://mathoverflow.net/questions/319596
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_319596 QuotientAddGroup
open scoped TensorProduct

theorem split {A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] (i : Ext1Z B →+ M) (p : M →+ A →+ ℤ) (h : IsShortExact i p) : ∃ s : (A →+ ℤ) →+ M, ∀ φ, p (s φ) = φ := by
  let D := (pushQModZ B).range
  let : DivisibleBy (B →+ ℚ) ℤ := ⟨fun f n => (n : ℚ)⁻¹ • f, by simp, fun f h => by ext; simp [h]⟩
  let : DivisibleBy D ℤ := (pushQModZ B).rangeRestrict_surjective.divisibleBy _ fun _ _ => map_zsmul _ _ _
  let : DivisibleBy QModZ ℤ := (mk'_surjective _).divisibleBy _ fun _ _ => map_zsmul _ _ _
  have ⟨t, ht⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom D.subtype D.subtype_injective (.id D)
  have ⟨u, hu⟩ : ∃ u : Ext1Z B →+ B →+ QModZ, ∀ f : B →+ QModZ, (u f : Ext1Z B) = f :=
    ⟨lift D (.id _ - D.subtype.comp t) fun x h => by
      have := congr(($ht ⟨x, h⟩).1)
      simp at this
      simp [this], fun f => by simp [QuotientAddGroup.eq, D]⟩
  have : Module.IsTorsionFree ℤ (A →+ ℤ) := DFunLike.coe_injective.moduleIsTorsionFree _ fun _ _ => rfl
  have ⟨v, hv⟩ := (Module.Baer.of_divisible QModZ).extension_property_addMonoidHom (i.toIntLinearMap.lTensor B).toAddMonoidHom
    (LinearMap.lTensor_injective_of_exact_of_flat p.toIntLinearMap h.2.1 i.toIntLinearMap h.1 h.2.2 B) (TensorProduct.liftAddHom u.flip (by simp))
  let r : M →+ Ext1Z B := (mk' D).comp (.mk' (fun x => .mk' (fun b => v (b ⊗ₜ x)) (by simp [TensorProduct.add_tmul])) (by intros; ext; simp [TensorProduct.tmul_add]))
  have ⟨_, l, hl⟩ := ((Function.Exact.split_tfae' (f := i.toIntLinearMap) (g := p.toIntLinearMap) h.2.2).out 1 0 rfl rfl).1 ⟨h.2.1, r.toIntLinearMap, by
    ext ⟨x⟩
    refine .trans (congrArg mk ?_) (hu x)
    ext b
    exact congr($hv (b ⊗ₜ x))⟩
  exact ⟨l.toAddMonoidHom, fun φ => congr($hl φ)⟩

theorem OMA.solution : type_of% @OMA.S_mo_319596.main := by
  refine ⟨fun A B I _ _ _ h => ?_, @split, ?_⟩
  · choose z hz using show ∀ x a, ∃ n : ℤ, (n : ℚ) = h.alpha x a from fun x a => (eq_zero_iff (N := (Int.castAddHom ℚ).range) _).1 congr($((h.exact_push (h.alpha x)).2 ⟨x, rfl⟩) a)
    let p : I →+ A →+ ℤ := .mk' (fun x => .mk' (z x) fun a b => Int.cast_injective (α := ℚ) (by simp [hz])) fun x y => by
      ext a
      apply Int.cast_injective (α := ℚ)
      simp [hz]
    have he : IsShortExact (lift _ h.delta fun f hf => (h.exact_delta f).2 hf) p := by
      refine ⟨(injective_lift_iff _ _ _).2 ?_, fun φ => ?_, fun x => ?_⟩
      · ext f
        exact (h.exact_delta f).symm
      · have ⟨x, hx⟩ := (h.exact_push ((Int.castAddHom ℚ).comp φ)).1 (by ext a; exact (eq_zero_iff _).2 ⟨φ a, rfl⟩)
        refine ⟨x, ?_⟩
        ext a
        exact Int.cast_injective (α := ℚ) ((hz x a).trans congr($hx a))
      · have : p x = 0 ↔ h.alpha x = 0 := by simp [DFunLike.ext_iff, ← hz, p]
        rw [this, h.exact_alpha]
        exact ⟨fun ⟨f, h⟩ => ⟨(f : Ext1Z B), h⟩, by rintro ⟨⟨f⟩, h⟩; exact ⟨f, h⟩⟩
    exact ⟨_, p, fun _ => rfl, hz, he, split _ _ he⟩
  · let e : Ext1Z QModZ := mk (.id _)
    have he : e ≠ 0 := by
      rw [Ne, eq_zero_iff]
      rintro ⟨f, hf⟩
      have a := congr($hf (mk (1 / 2 : ℚ)))
      have b : 2 • (mk (1 / 2 : ℚ) : QModZ) = 0 := (eq_zero_iff _).2 ⟨1, by norm_num⟩
      have c := congr(f $b)
      simp at c
      have ⟨n, hn⟩ := (eq_zero_iff _).1 (a.symm.trans (by simp [pushQModZ, c]))
      simp at hn
      field_simp at hn
      norm_cast at hn
      omega
    have E : IsShortExact (.inl (Ext1Z QModZ) (ℤ →+ ℤ)) (.snd _ _) := ⟨fun _ _ h => congr($h.1), fun y => ⟨(0, y), rfl⟩, by simp [eq_comm]⟩
    exact ⟨ℤ, QModZ, _, ℤ, QModZ, _, _, _, _, _, _, _, _, _, _, _, 0, 0, .mk' (fun x => (x.2 1 • e, 0)) (by simp [add_smul]), E, E, by simp, by simp, fun s _ h _ => ⟨.id _, by simp [show (s (.id ℤ)).2 = .id ℤ from h _, he]⟩⟩
