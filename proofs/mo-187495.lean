import OMAStatements.S_mo_187495

open LieAlgebra.SpecialLinear
open scoped TensorProduct

private abbrev sl2C := sl (Fin 2) ℂ
private noncomputable def slE : sl2C := single 0 1 (by decide) 1
private noncomputable def slF : sl2C := single 1 0 (by decide) 1
private noncomputable def slH : sl2C := singleSubSingle 0 1 1

private lemma sl2C_decomp (x : sl2C) :
    x = (x.val 0 0) • slH + (x.val 0 1) • slE + (x.val 1 0) • slF := by
  ext i j
  have htr : x.val 0 0 + x.val 1 1 = 0 := by
    simpa [Matrix.trace] using LinearMap.mem_ker.mp x.2
  have hx11 : x.val 1 1 = -x.val 0 0 := eq_neg_of_add_eq_zero_right htr
  fin_cases i <;> fin_cases j <;> simp [slH, slE, slF, hx11]

private lemma sl2C_hh_e : ⁅slH, slE⁆ = (2 : ℂ) • slE := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [slH, slE, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma sl2C_hh_f : ⁅slH, slF⁆ = -(2 : ℂ) • slF := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [slH, slF, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma sl2C_he_f : ⁅slE, slF⁆ = slH := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slH, slE, slF]

private lemma sl2C_isSimple : LieAlgebra.IsSimple ℂ sl2C := by
  refine ⟨?_, sl_non_abelian (Fin 2) ℂ (by decide)⟩
  intro I
  by_cases hI : I = ⊥
  · exact .inl hI
  · right
    rw [eq_top_iff]
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra! hall
      apply hI
      ext y
      simp
      exact ⟨fun hy => hall y hy, fun hy => hy ▸ I.zero_mem⟩
    have hx_eq := sl2C_decomp x
    have hy1 : ⁅slH, x⁆ ∈ I := I.lie_mem hxI
    have hy2 : ⁅slH, ⁅slH, x⁆⁆ ∈ I := I.lie_mem hy1
    have hy1_eq : ⁅slH, x⁆ = (2 * x.val 0 1) • slE - (2 * x.val 1 0) • slF := by
      conv_lhs => rw [hx_eq]
      simp [sl2C_hh_e, sl2C_hh_f, smul_smul]
      module
    have hy2_eq : ⁅slH, ⁅slH, x⁆⁆ = (4 * x.val 0 1) • slE + (4 * x.val 1 0) • slF := by
      rw [hy1_eq, lie_sub, lie_smul, lie_smul, sl2C_hh_e, sl2C_hh_f, neg_smul, smul_neg,
        smul_smul, smul_smul, sub_neg_eq_add]
      module
    have he_mem_scaled : (8 * x.val 0 1) • slE ∈ I := by
      have hsum : ⁅slH, ⁅slH, x⁆⁆ + (2 : ℂ) • ⁅slH, x⁆ ∈ I := I.add_mem hy2 (I.smul_mem 2 hy1)
      rwa [hy2_eq, hy1_eq, smul_sub, smul_smul, smul_smul,
        show (4 * x.val 0 1) • slE + (4 * x.val 1 0) • slF +
          ((2 * (2 * x.val 0 1)) • slE - (2 * (2 * x.val 1 0)) • slF) =
          (8 * x.val 0 1) • slE by module] at hsum
    have hf_mem_scaled : (8 * x.val 1 0) • slF ∈ I := by
      have hdiff : ⁅slH, ⁅slH, x⁆⁆ - (2 : ℂ) • ⁅slH, x⁆ ∈ I := I.sub_mem hy2 (I.smul_mem 2 hy1)
      rwa [hy2_eq, hy1_eq, smul_sub, smul_smul, smul_smul,
        show (4 * x.val 0 1) • slE + (4 * x.val 1 0) • slF -
          ((2 * (2 * x.val 0 1)) • slE - (2 * (2 * x.val 1 0)) • slF) =
          (8 * x.val 1 0) • slF by module] at hdiff
    have mk_e_of_h : slH ∈ I → slE ∈ I := fun hhI => by
      have m1 : ⁅slE, slH⁆ ∈ I := I.lie_mem hhI
      rw [← lie_skew, sl2C_hh_e] at m1
      simpa using I.neg_mem m1
    have mk_f_of_h : slH ∈ I → slF ∈ I := fun hhI => by
      have m1 : ⁅slF, slH⁆ ∈ I := I.lie_mem hhI
      rw [← lie_skew, sl2C_hh_f, neg_smul, neg_neg] at m1
      have m2 : (2 : ℂ)⁻¹ • ((2 : ℂ) • slF) ∈ I := I.smul_mem _ m1
      rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at m2
    have h_all : slE ∈ I ∧ slF ∈ I ∧ slH ∈ I := by
      by_cases hb : x.val 0 1 ≠ 0
      · have heI : slE ∈ I := by
          have m := I.smul_mem (8 * x.val 0 1)⁻¹ he_mem_scaled
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hb), one_smul] at m
        have hhI : slH ∈ I := by
          have m : ⁅slF, slE⁆ ∈ I := I.lie_mem heI
          rw [← lie_skew, sl2C_he_f] at m
          simpa using I.neg_mem m
        exact ⟨heI, mk_f_of_h hhI, hhI⟩
      · by_cases hc : x.val 1 0 ≠ 0
        · have hfI : slF ∈ I := by
            have m := I.smul_mem (8 * x.val 1 0)⁻¹ hf_mem_scaled
            rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc), one_smul] at m
          have hhI : slH ∈ I := by
            have m : ⁅slE, slF⁆ ∈ I := I.lie_mem hfI
            rwa [sl2C_he_f] at m
          exact ⟨mk_e_of_h hhI, hfI, hhI⟩
        · push Not at hb hc
          have ha : x.val 0 0 ≠ 0 := fun ha0 => hx0 (by rw [hx_eq, ha0, hb, hc]; simp)
          have haI : (x.val 0 0) • slH ∈ I := by
            rwa [hx_eq, hb, hc, zero_smul, zero_smul, add_zero, add_zero] at hxI
          have hhI : slH ∈ I := by
            have m := I.smul_mem (x.val 0 0)⁻¹ haI
            rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at m
          exact ⟨mk_e_of_h hhI, mk_f_of_h hhI, hhI⟩
    intro y _
    rw [sl2C_decomp y]
    exact I.add_mem (I.add_mem (I.smul_mem _ h_all.2.2) (I.smul_mem _ h_all.1))
      (I.smul_mem _ h_all.2.1)

private lemma hsub_inv {L M : Type} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (S : LieSubmodule ℂ L M) (y : S)
    (hy : ∀ x : L, ⁅x, (y : M)⁆ = 0) (x : L) : ⁅x, y⁆ = 0 :=
  Subtype.ext (by rw [LieSubmodule.coe_bracket]; exact hy x)

private noncomputable def sl2Casimir : sl2C ⊗[ℂ] sl2C :=
  slH ⊗ₜ[ℂ] slH + (2 : ℂ) • (slE ⊗ₜ[ℂ] slF) + (2 : ℂ) • (slF ⊗ₜ[ℂ] slE)

private lemma sl2Casimir_inv (x : sl2C) : ⁅x, sl2Casimir⁆ = 0 := by
  have hC_h : ⁅slH, sl2Casimir⁆ = 0 := by
    simp only [sl2Casimir, lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, sl2C_hh_e, sl2C_hh_f,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, neg_smul,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul]
    module
  have hC_e : ⁅slE, sl2Casimir⁆ = 0 := by
    have he_h : ⁅slE, slH⁆ = -(2 : ℂ) • slE := by rw [← lie_skew, sl2C_hh_e, neg_smul]
    simp only [sl2Casimir, lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, he_h, sl2C_he_f,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, neg_smul,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul]
    module
  have hC_f : ⁅slF, sl2Casimir⁆ = 0 := by
    have hf_h : ⁅slF, slH⁆ = (2 : ℂ) • slF := by rw [← lie_skew, sl2C_hh_f, neg_smul, neg_neg]
    have hf_e : ⁅slF, slE⁆ = -slH := by rw [← lie_skew, sl2C_he_f]
    simp only [sl2Casimir, lie_add, lie_smul, TensorProduct.LieModule.lie_tmul_right, lie_self,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, hf_h, hf_e,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul]
    module
  rw [sl2C_decomp x, add_lie, add_lie, smul_lie, smul_lie, smul_lie, hC_h, hC_e, hC_f]
  simp

private noncomputable def sl2Inl : sl2C →ₗ⁅ℂ,sl2C⁆ sl2C × sl2C :=
  { LinearMap.inl ℂ sl2C sl2C with map_lie' := fun {x _y} => Prod.ext rfl (lie_zero x).symm }

private noncomputable def sl2Inr : sl2C →ₗ⁅ℂ,sl2C⁆ sl2C × sl2C :=
  { LinearMap.inr ℂ sl2C sl2C with map_lie' := fun {x _y} => Prod.ext (lie_zero x).symm rfl }

private noncomputable def sl2Omega : (sl2C × sl2C) ⊗[ℂ] (sl2C × sl2C) :=
  TensorProduct.LieModule.map sl2Inl sl2Inr sl2Casimir -
    TensorProduct.LieModule.map sl2Inr sl2Inl sl2Casimir

private lemma sl2Omega_inv (x : sl2C) : ⁅x, sl2Omega⁆ = 0 := by
  simp [sl2Omega, ← LieModuleHom.map_lie, sl2Casimir_inv x]

private lemma sl2Omega_mem : sl2Omega ∈ OMA.S_mo_187495.skewSubmodule ℂ sl2C sl2C := by
  dsimp only [OMA.S_mo_187495.skewSubmodule]
  refine ⟨Submodule.sub_mem _ (Submodule.mem_sup_left ⟨sl2Casimir, ?_⟩)
    (Submodule.mem_sup_right ⟨sl2Casimir, ?_⟩), ?_⟩
  · simp [sl2Inl, sl2Inr]
  · simp [sl2Inl, sl2Inr]
  · show ((TensorProduct.comm ℂ (sl2C × sl2C) (sl2C × sl2C) : _ →ₗ[ℂ] _) sl2Omega + sl2Omega) = 0
    simp [sl2Omega, sl2Casimir]
    abel

private lemma sl2Omega_ne : sl2Omega ≠ 0 := by
  intro h0
  let l : sl2C →ₗ[ℂ] ℂ :=
    { toFun := fun z => z.val 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let l₁ : sl2C × sl2C →ₗ[ℂ] ℂ := l.comp (LinearMap.fst ℂ sl2C sl2C)
  let l₂ : sl2C × sl2C →ₗ[ℂ] ℂ := l.comp (LinearMap.snd ℂ sl2C sl2C)
  let evalAll : (sl2C × sl2C) ⊗[ℂ] (sl2C × sl2C) →ₗ[ℂ] ℂ := TensorProduct.lift (l₁.smulRight l₂)
  have heval_ir : ∀ a b : sl2C, evalAll (sl2Inl a ⊗ₜ[ℂ] sl2Inr b) = a.val 0 0 * b.val 0 0 := by
    intro a b
    simp [evalAll, l₁, l₂]
    rfl
  have heval_ri : ∀ a b : sl2C, evalAll (sl2Inr a ⊗ₜ[ℂ] sl2Inl b) = 0 := by
    intro a b
    simp [evalAll, l₁, l₂, l, sl2Inl, sl2Inr]
  have hevalω : evalAll sl2Omega = 1 := by
    simp [sl2Omega, sl2Casimir, heval_ir, heval_ri]
    simp [slH, slE, slF]
  rw [h0, map_zero] at hevalω
  norm_num at hevalω

private lemma lieSubmodule_span_finrank {L M : Type} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (v : M) (hv : v ≠ 0) (hinv : ∀ x : L, ⁅x, v⁆ = 0) :
    ∃ N : LieSubmodule ℂ L M, Module.finrank ℂ N = 1 := by
  refine ⟨{ Submodule.span ℂ {v} with
    lie_mem := fun {x y} hy => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [lie_smul, hinv x, smul_zero]
      exact Submodule.zero_mem _ }, ?_⟩
  change Module.finrank ℂ (Submodule.span ℂ {v}) = 1
  exact finrank_span_singleton hv

private lemma skewSubmodule_witness :
    ∃ M : LieSubmodule ℂ sl2C (OMA.S_mo_187495.skewSubmodule ℂ sl2C sl2C),
      Module.finrank ℂ M = 1 :=
  lieSubmodule_span_finrank ⟨sl2Omega, sl2Omega_mem⟩
    (fun h0 => sl2Omega_ne (congrArg Subtype.val h0))
    (hsub_inv (OMA.S_mo_187495.skewSubmodule ℂ sl2C sl2C) ⟨sl2Omega, sl2Omega_mem⟩ sl2Omega_inv)

theorem OMA.solution : type_of% @OMA.S_mo_187495.main := by
  have he_ne : slE ≠ 0 := by
    intro h0
    have := congrArg (fun z : sl2C => z.val 0 1) h0
    simp [slE] at this
  have hSimple : LieAlgebra.IsSimple ℂ sl2C := sl2C_isSimple
  have hNontriv : Nontrivial sl2C := ⟨⟨slE, 0, he_ne⟩⟩
  have hIrred : LieModule.IsIrreducible ℂ sl2C sl2C :=
    LieModule.IsIrreducible.mk fun N hN => (hSimple.eq_bot_or_eq_top N).resolve_left hN
  obtain ⟨M, hM_rank⟩ := skewSubmodule_witness
  exact ⟨ℂ, inferInstance, inferInstance, inferInstance,
    sl2C, inferInstance, inferInstance, inferInstance, hSimple,
    sl2C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hIrred,
    M, hM_rank⟩
