import OMAStatements.S_mo_354488

open OMA.S_mo_354488

theorem OMA.solution : type_of% @OMA.S_mo_354488.main := by
  intro K _ _ V U W _ _ _ _ _ _ _ _ D E pull push a b t s attached
    hV hW hD hpp hpp' hED hDE hpull_eq ht_eq hs_eq hmod
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hkerE : E ≤ LinearMap.ker (D.mkQ.comp ((LinearMap.fst K V U).comp pull)) := by
    intro w hw
    simp [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hED w hw]
  have hkerD : D ≤ LinearMap.ker (E.mkQ.comp (push.comp (LinearMap.inl K V U))) := by
    intro v hv
    simp [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      hDE (v, 0) hv]
  let toF : (W ⧸ E) →ₗ[K] (V ⧸ D) :=
    E.liftQ (D.mkQ.comp ((LinearMap.fst K V U).comp pull)) hkerE
  let invF : (V ⧸ D) →ₗ[K] (W ⧸ E) :=
    (2 : K)⁻¹ • D.liftQ (E.mkQ.comp (push.comp (LinearMap.inl K V U))) hkerD
  have hto_mk : ∀ w : W, toF (E.mkQ w) = D.mkQ (pull w).1 := fun w => rfl
  have hinv_mk : ∀ v : V, invF (D.mkQ v) = (2 : K)⁻¹ • E.mkQ (push (v, 0)) := fun v => rfl
  have hright : toF.comp invF = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective D x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hinv_mk, map_smul, hto_mk, hpp']
    rw [show ((2 : K) • (v, (0 : U))).1 = (2 : K) • v from rfl, map_smul, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  have hleft : invF.comp toF = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective E y
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hto_mk, hinv_mk]
    have hdiff : E.mkQ (push ((pull w).1, 0)) = E.mkQ (push (pull w)) := by
      rw [← sub_eq_zero, ← map_sub, ← map_sub]
      have heq : ((pull w).1, (0 : U)) - pull w = (0, -(pull w).2) := by
        ext <;> simp
      rw [heq]
      exact (Submodule.Quotient.mk_eq_zero E).mpr (hDE (0, -(pull w).2) D.zero_mem)
    rw [hdiff, hpp w, map_smul, smul_smul, inv_mul_cancel₀ h2, one_smul]
  let i : (W ⧸ E) ≃ₗ[K] (V ⧸ D) := LinearEquiv.ofLinear toF invF hright hleft
  have hi_mk : ∀ w : W, i (E.mkQ w) = D.mkQ (pull w).1 := fun w => rfl
  have hi_eq : ∀ g x, i (s g x) = t g (i x) := by
    intro g x
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective E x
    rw [hs_eq, hi_mk, hpull_eq, ← ht_eq, hi_mk]
  have hVD : Module.finrank K (V ⧸ D) = 2 := by
    have h := Submodule.finrank_quotient_add_finrank D
    omega
  have hWE : Module.finrank K (W ⧸ E) = 2 := by
    rw [i.finrank_eq, hVD]
  have hE : Module.finrank K E = 20 := by
    have h := Submodule.finrank_quotient_add_finrank E
    omega
  refine ⟨hE, hVD, ⟨i, hi_mk, hi_eq⟩, ?_⟩
  obtain ⟨N, f, ρ, hN, hf, hatt, e, he⟩ := hmod hE
  refine ⟨N, f, ρ, hN, hf, hatt, e.trans i, fun g x => ?_⟩
  simp only [LinearEquiv.trans_apply, he, hi_eq]
