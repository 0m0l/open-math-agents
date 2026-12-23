import OMAStatements.S_mo_393036

namespace MO393036Proof

open OMA.S_mo_393036

private abbrev UI := unitInterval

/-! ### Part 1: Fundamental Group Utilities & Free Groups -/

private lemma continuous_complex_mk {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => (⟨f a, g a⟩ : ℂ) := by
  have h : (fun a => (⟨f a, g a⟩ : ℂ)) = fun a => (f a : ℂ) + (g a : ℂ) * Complex.I := by
    funext a; apply Complex.ext <;> simp
  rw [h]
  exact (Complex.continuous_ofReal.comp hf).add
    ((Complex.continuous_ofReal.comp hg).mul continuous_const)

private lemma homotopic_cast {X : Type*} [TopologicalSpace X] {x y x' y' : X}
    {p q : Path x y} (h : Path.Homotopic p q) (hx : x' = x) (hy : y' = y) :
    Path.Homotopic (p.cast hx hy) (q.cast hx hy) := by
  cases hx; cases hy; exact h

private def mkFG {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) :
    FundamentalGroup X x :=
  ⟦γ⟧

private theorem mkFG_refl {X : Type*} [TopologicalSpace X] (x : X) :
    mkFG (Path.refl x) = 1 := rfl

private theorem mkFG_trans {X : Type*} [TopologicalSpace X] {x : X} (p q : Path x x) :
    mkFG (p.trans q) = mkFG q * mkFG p := rfl

private theorem mkFG_eq_iff {X : Type*} [TopologicalSpace X] {x : X} (p q : Path x x) :
    mkFG p = mkFG q ↔ Path.Homotopic p q :=
  Quotient.eq

private theorem map_mkFG {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (γ : Path x x) :
    FundamentalGroup.map f x (mkFG γ) = mkFG (γ.map f.continuous) := rfl

private noncomputable def fundamentalGroup_mulEquiv_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := FundamentalGroup.map ⟨e, e.continuous⟩ x
  invFun := FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x)
  left_inv p := by
    refine Quotient.inductionOn' p fun γ => ?_
    change FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x)
      (mkFG (γ.map e.continuous)) = mkFG γ
    rw [FundamentalGroup.mapOfEq_apply]
    change ⟦((γ.map e.continuous).map e.symm.continuous).cast
      (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm⟧ = ⟦γ⟧
    apply Quotient.sound
    have h : ((γ.map e.continuous).map e.symm.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm = γ := by
      ext t
      simp
    rw [h]
  right_inv q := by
    refine Quotient.inductionOn' q fun γ => ?_
    change FundamentalGroup.map ⟨e, e.continuous⟩ x
      (FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x) (mkFG γ)) =
      mkFG γ
    rw [FundamentalGroup.mapOfEq_apply]
    change ⟦(((γ.map e.symm.continuous).cast
      (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm).map e.continuous)⟧ = ⟦γ⟧
    apply Quotient.sound
    have h : (((γ.map e.symm.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm).map e.continuous) = γ := by
      ext t
      simp
    rw [h]
  map_mul' := (FundamentalGroup.map ⟨e, e.continuous⟩ x).map_mul

private noncomputable def fundamentalGroup_prod_mulEquiv
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (x : A) (y : B) :
    FundamentalGroup (A × B) (x, y) ≃* FundamentalGroup A x × FundamentalGroup B y where
  toFun := (FundamentalGroup.map ContinuousMap.fst (x, y)).prod
    (FundamentalGroup.map ContinuousMap.snd (x, y))
  invFun p := Path.Homotopic.prod p.1 p.2
  left_inv p := Path.Homotopic.prod_projLeft_projRight p
  right_inv p := Prod.ext (Path.Homotopic.projLeft_prod p.1 p.2)
    (Path.Homotopic.projRight_prod p.1 p.2)
  map_mul' := ((FundamentalGroup.map ContinuousMap.fst (x, y)).prod
    (FundamentalGroup.map ContinuousMap.snd (x, y))).map_mul

private abbrev CStar := { z : ℂ // z ≠ 0 }

private def cstarOne : CStar := ⟨1, one_ne_zero⟩

private theorem simplyConnectedSpace_complex : SimplyConnectedSpace ℂ := by
  have hc : ContractibleSpace (Set.univ : Set ℂ) := convex_univ.contractibleSpace ⟨0, trivial⟩
  have hsc : SimplyConnectedSpace (Set.univ : Set ℂ) :=
    SimplyConnectedSpace.ofContractible (Set.univ : Set ℂ)
  exact (Homeomorph.Set.univ ℂ).symm.toHomotopyEquiv.simplyConnectedSpace

private noncomputable def zmultiplesEquivInt :
    AddSubgroup.zmultiples (2 * Real.pi * Complex.I) ≃+ ℤ := by
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  let e : ℤ →+ AddSubgroup.zmultiples (2 * Real.pi * Complex.I) :=
    { toFun := fun n => ⟨n • (2 * Real.pi * Complex.I), ⟨n, rfl⟩⟩
      map_zero' := Subtype.ext (zero_zsmul _)
      map_add' := fun m n => Subtype.ext (add_zsmul (2 * Real.pi * Complex.I) m n) }
  have hbij : Function.Bijective e := by
    refine ⟨fun m n h => ?_, fun z => ?_⟩
    · have hv := congrArg Subtype.val h
      simp only [e, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zsmul_eq_mul] at hv
      exact Int.cast_injective (mul_right_cancel₀ hc hv)
    · rcases z with ⟨x, n, rfl⟩
      exact ⟨n, rfl⟩
  exact (AddEquiv.ofBijective e hbij).symm

private noncomputable def fundamentalGroup_CStar :
    FundamentalGroup CStar cstarOne ≃* Multiplicative ℤ := by
  have : SimplyConnectedSpace ℂ := simplyConnectedSpace_complex
  let e0 := Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
    (x := cstarOne) ⟨(0 : ℂ), by simp [cstarOne]⟩
  let eOp : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi * Complex.I)))ᵐᵒᵖ ≃*
      Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (zmultiplesEquivInt (Multiplicative.toAdd x.unop))
      invFun := fun n => MulOpposite.op
        (Multiplicative.ofAdd (zmultiplesEquivInt.symm (Multiplicative.toAdd n)))
      left_inv := fun x => by simp
      right_inv := fun n => by simp
      map_mul' := fun x y => by
        simp only [MulOpposite.unop_mul, toAdd_mul, map_add, ofAdd_add]
        exact mul_comm _ _ }
  exact e0.trans eOp

private noncomputable def freeGroup_fin_one : Multiplicative ℤ ≃* FreeGroup (Fin 1) where
  toFun z := FreeGroup.of (0 : Fin 1) ^ (Multiplicative.toAdd z)
  invFun := FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)
  left_inv z := by
    simp only [map_zpow, FreeGroup.lift_apply_of]
    change Multiplicative.ofAdd (Multiplicative.toAdd z • (1 : ℤ)) = z
    simp
  right_inv w := by
    let f : Multiplicative ℤ →* FreeGroup (Fin 1) :=
      { toFun := fun z : Multiplicative ℤ => FreeGroup.of (0 : Fin 1) ^ (Multiplicative.toAdd z)
        map_one' := by simp
        map_mul' := fun x y => by simp [zpow_add] }
    have h : f.comp (FreeGroup.lift fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) =
        MonoidHom.id (FreeGroup (Fin 1)) := by
      apply FreeGroup.ext_hom
      intro i
      rw [Fin.eq_zero i]
      simp [f]
    exact DFunLike.congr_fun h w
  map_mul' x y := by simp [zpow_add]

/-! ### Part 2: Global Product Homeomorphism `quadricDomain a ≃ₜ CStar × YSet a` -/

private def VSet {k : ℕ} (a : Fin k → ℝ) : Set ℂ :=
  { u : ℂ | u ≠ 0 ∧ ∀ i : Fin k, u ≠ (a i : ℂ) }

private def YSet {k : ℕ} (a : Fin k → ℝ) : Set (Fin 3 → ℂ) :=
  { w : Fin 3 → ℂ | w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ∈ VSet a }

private theorem mem_quadricDomain_iff {k : ℕ} (a : Fin k → ℝ) (z : Fin 4 → ℂ) :
    z ∈ quadricDomain a ↔
      z 0 ≠ 0 ∧ (z 1 / z 0) ^ 2 + (z 2 / z 0) ^ 2 + (z 3 / z 0) ^ 2 ∈ VSet a := by
  have hsum : ∀ (hz0 : z 0 ≠ 0),
      (z 1 / z 0) ^ 2 + (z 2 / z 0) ^ 2 + (z 3 / z 0) ^ 2 =
        (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) / z 0 ^ 2 := fun hz0 => by
    field_simp [hz0]
  constructor
  · rintro ⟨hz, hU⟩
    have hz0 : z 0 ≠ 0 := (mul_ne_zero_iff.mp hz).1
    have hS : z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≠ 0 := (mul_ne_zero_iff.mp hz).2
    refine ⟨hz0, ?_, ?_⟩
    · rw [hsum hz0]
      exact div_ne_zero hS (pow_ne_zero 2 hz0)
    · intro i heq
      rw [hsum hz0] at heq
      have hmul : z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = (a i : ℂ) * z 0 ^ 2 :=
        (div_eq_iff (pow_ne_zero 2 hz0)).mp heq
      apply hU
      right
      refine ⟨i, ?_⟩
      unfold quadricMap
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨(Units.mk0 (z 0 ^ 2) (pow_ne_zero 2 hz0))⁻¹, ?_⟩
      ext j
      fin_cases j
      · simp [Units.smul_def, inv_mul_cancel₀ (pow_ne_zero 2 hz0)]
      · change (z 0 ^ 2)⁻¹ * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) = (a i : ℂ)
        rw [hmul]
        field_simp [pow_ne_zero 2 hz0]
  · rintro ⟨hz0, hSdiv, hne⟩
    rw [hsum hz0] at hSdiv
    have hS : z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≠ 0 := fun h0 => by
      simp [h0] at hSdiv
    have hz : z ∈ quadricOmega := mul_ne_zero hz0 hS
    refine ⟨hz, ?_⟩
    rintro (hpair | ⟨i, hi⟩)
    · rcases hpair with h10 | h01
      · unfold quadricMap at h10
        rw [Projectivization.mk_eq_mk_iff] at h10
        rcases h10 with ⟨c, hc⟩
        have h1 : (0 : ℂ) = z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
          simpa [Units.smul_def] using congrFun hc 1
        exact hS h1.symm
      · rw [Set.mem_singleton_iff] at h01
        unfold quadricMap at h01
        rw [Projectivization.mk_eq_mk_iff] at h01
        rcases h01 with ⟨c, hc⟩
        have h0 : (0 : ℂ) = z 0 ^ 2 := by
          simpa [Units.smul_def] using congrFun hc 0
        exact pow_ne_zero 2 hz0 h0.symm
    · unfold quadricMap at hi
      rw [Projectivization.mk_eq_mk_iff] at hi
      rcases hi with ⟨c, hc⟩
      have h0 : (c : ℂ) * z 0 ^ 2 = 1 := by
        simpa [Units.smul_def] using congrFun hc 0
      have h1' : (c : ℂ) * z 1 ^ 2 + (c : ℂ) * z 2 ^ 2 + (c : ℂ) * z 3 ^ 2 = (a i : ℂ) := by
        simpa [Units.smul_def] using congrFun hc 1
      have h1 : (c : ℂ) * (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) = (a i : ℂ) := by
        linear_combination h1'
      apply hne i
      rw [hsum hz0, ← mul_div_mul_left _ _ c.ne_zero, h1, h0, div_one]

private noncomputable def quadricDomainHomeo {k : ℕ} (a : Fin k → ℝ) :
    quadricDomain a ≃ₜ CStar × YSet a where
  toFun z :=
    let hz := (mem_quadricDomain_iff a z.1).mp z.2
    (⟨z.1 0, hz.1⟩, ⟨![z.1 1 / z.1 0, z.1 2 / z.1 0, z.1 3 / z.1 0], by
      simpa [YSet] using hz.2⟩)
  invFun p :=
    ⟨![p.1.1, p.1.1 * p.2.1 0, p.1.1 * p.2.1 1, p.1.1 * p.2.1 2], by
      rw [mem_quadricDomain_iff]
      refine ⟨p.1.2, ?_⟩
      have hval : (p.1.1 * p.2.1 0 / p.1.1) ^ 2 + (p.1.1 * p.2.1 1 / p.1.1) ^ 2 +
          (p.1.1 * p.2.1 2 / p.1.1) ^ 2 = p.2.1 0 ^ 2 + p.2.1 1 ^ 2 + p.2.1 2 ^ 2 := by
        simp [mul_div_cancel_left₀ _ p.1.2]
      change (p.1.1 * p.2.1 0 / p.1.1) ^ 2 + (p.1.1 * p.2.1 1 / p.1.1) ^ 2 +
          (p.1.1 * p.2.1 2 / p.1.1) ^ 2 ∈ VSet a
      rw [hval]
      exact p.2.2⟩
  left_inv z := by
    have hz0 : z.1 0 ≠ 0 := ((mem_quadricDomain_iff a z.1).mp z.2).1
    ext j
    fin_cases j
    · simp
    · simp [mul_div_cancel₀ _ hz0]
    · simp [mul_div_cancel₀ _ hz0]
    · simp [mul_div_cancel₀ _ hz0]
  right_inv p := by
    ext
    · simp
    · next j =>
      fin_cases j <;> simp [mul_div_cancel_left₀ _ p.1.2]
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact ((continuous_apply (0 : Fin 4)).comp continuous_subtype_val).subtype_mk _
    · refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun j => ?_
      have h0 : Continuous fun z : quadricDomain a => z.1 0 :=
        (continuous_apply (0 : Fin 4)).comp continuous_subtype_val
      have hne : ∀ z : quadricDomain a, z.1 0 ≠ 0 :=
        fun z => ((mem_quadricDomain_iff a z.1).mp z.2).1
      fin_cases j
      · exact ((continuous_apply (1 : Fin 4)).comp continuous_subtype_val).div h0 hne
      · exact ((continuous_apply (2 : Fin 4)).comp continuous_subtype_val).div h0 hne
      · exact ((continuous_apply (3 : Fin 4)).comp continuous_subtype_val).div h0 hne
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun j => ?_
    have hc : Continuous fun p : CStar × YSet a => p.1.1 :=
      continuous_subtype_val.comp continuous_fst
    fin_cases j
    · exact hc
    · exact hc.mul ((continuous_apply (0 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd))
    · exact hc.mul ((continuous_apply (1 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd))
    · exact hc.mul ((continuous_apply (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_snd))

/-! ### Part 3: 2-Chart Generation Lemma & Contractible-Intersection Seifert–van Kampen -/

private theorem simplyConnectedSpace_UI : SimplyConnectedSpace UI := by
  have hc : ContractibleSpace UI :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  exact SimplyConnectedSpace.ofContractible UI

private theorem simplyConnectedSpace_UI_prod : SimplyConnectedSpace (UI × UI) := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hconv : Convex ℝ S := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hc : ContractibleSpace S :=
    hconv.contractibleSpace ⟨(0, 0), Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩
  have hscS : SimplyConnectedSpace S := SimplyConnectedSpace.ofContractible S
  let e : UI × UI ≃ₜ S :=
    { toFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      invFun := fun q => (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
      left_inv := fun p => by ext <;> rfl
      right_inv := fun q => by ext <;> rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  exact e.toHomotopyEquiv.simplyConnectedSpace

private def segParam (a b t : UI) : UI :=
  ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) a.2.1) (mul_nonneg t.2.1 b.2.1),
    calc (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ)
        ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left a.2.2 (sub_nonneg.mpr t.2.2))
            (mul_le_mul_of_nonneg_left b.2.2 t.2.1)
      _ = 1 := by ring⟩

private lemma continuous_segParam (a b : UI) : Continuous (segParam a b) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

private lemma segParam_zero (a b : UI) : segParam a b 0 = a := by
  ext; simp [segParam]

private lemma segParam_one (a b : UI) : segParam a b 1 = b := by
  ext; simp [segParam]

private def idPath (a b : UI) : Path a b where
  toFun := segParam a b
  continuous_toFun := continuous_segParam a b
  source' := by ext; simp [segParam]
  target' := by ext; simp [segParam]

private def pathSeg {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y) (a b : UI) :
    Path (γ a) (γ b) :=
  (idPath a b).map γ.continuous

private lemma pathSeg_zero_one {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    (pathSeg γ 0 1).cast γ.source.symm γ.target.symm = γ := by
  ext t
  simp [pathSeg, idPath, segParam]

private lemma pathSeg_refl {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y) (a : UI) :
    pathSeg γ a a = Path.refl (γ a) := by
  ext t
  have h : segParam a a t = a := by ext; simp [segParam]; ring
  simp [pathSeg, idPath, h]

private lemma pathSeg_trans_homotopic {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (a b c : UI) :
    Path.Homotopic ((pathSeg γ a b).trans (pathSeg γ b c)) (pathSeg γ a c) := by
  have : SimplyConnectedSpace UI := simplyConnectedSpace_UI
  have hI : Path.Homotopic ((idPath a b).trans (idPath b c)) (idPath a c) :=
    SimplyConnectedSpace.paths_homotopic _ _
  simpa [pathSeg, Path.map_trans] using hI.map γ.toContinuousMap

private noncomputable def gridPt (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) : UI :=
  ⟨(i : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg N),
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hi)⟩

private lemma gridPt_zero (N : ℕ) (hN : 0 < N) : gridPt N hN 0 (Nat.zero_le N) = 0 := by
  ext; simp [gridPt]

private lemma gridPt_self (N : ℕ) (hN : 0 < N) : gridPt N hN N le_rfl = 1 := by
  ext; simp [gridPt, ne_of_gt (Nat.cast_pos.mpr hN)]

private lemma dist_segParam_gridPt {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k < N) (t : UI) :
    dist (segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t)
      (gridPt N hN k (le_of_lt hk)) ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Subtype.dist_eq, Real.dist_eq]
  have hval : (segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t : ℝ) -
      (gridPt N hN k (le_of_lt hk) : ℝ) = (t : ℝ) / (N : ℝ) := by
    simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
    field_simp [ne_of_gt hNpos]
    ring
  rw [hval, abs_of_nonneg (div_nonneg t.2.1 (le_of_lt hNpos))]
  exact div_le_div_of_nonneg_right t.2.2 (le_of_lt hNpos)

private lemma exists_subdiv_unitInterval {Z : Type*} [TopologicalSpace Z]
    {W₀ W₁ : Set Z} (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hcov : W₀ ∪ W₁ = Set.univ)
    (γ : C(UI, Z)) :
    ∃ (N : ℕ) (hN : 0 < N), ∀ (k : ℕ) (hk : k < N),
      (∀ t : UI, γ (segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t) ∈ W₀) ∨
      (∀ t : UI, γ (segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t) ∈ W₁) := by
  let c : Bool → Set UI := fun b => if b then γ ⁻¹' W₁ else γ ⁻¹' W₀
  have hc_open : ∀ b, IsOpen (c b) := by
    intro b; cases b
    · exact hW₀.preimage γ.continuous
    · exact hW₁.preimage γ.continuous
  have hc_cov : (Set.univ : Set UI) ⊆ ⋃ b, c b := by
    intro t _
    have hmem : γ t ∈ W₀ ∪ W₁ := by rw [hcov]; trivial
    rcases hmem with h0 | h1
    · exact Set.mem_iUnion.mpr ⟨false, h0⟩
    · exact Set.mem_iUnion.mpr ⟨true, h1⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc_open hc_cov
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  refine ⟨M + 1, Nat.succ_pos M, fun k hk => ?_⟩
  obtain ⟨b, hb⟩ := hleb (gridPt (M + 1) (Nat.succ_pos M) k (le_of_lt hk)) trivial
  cases b
  · left
    intro t
    have hd : dist (segParam (gridPt (M + 1) (Nat.succ_pos M) k (le_of_lt hk))
        (gridPt (M + 1) (Nat.succ_pos M) (k + 1) hk) t)
        (gridPt (M + 1) (Nat.succ_pos M) k (le_of_lt hk)) < δ :=
      lt_of_le_of_lt (dist_segParam_gridPt (Nat.succ_pos M) hk t) (by simpa using hM)
    exact hb hd
  · right
    intro t
    have hd : dist (segParam (gridPt (M + 1) (Nat.succ_pos M) k (le_of_lt hk))
        (gridPt (M + 1) (Nat.succ_pos M) (k + 1) hk) t)
        (gridPt (M + 1) (Nat.succ_pos M) k (le_of_lt hk)) < δ :=
      lt_of_le_of_lt (dist_segParam_gridPt (Nat.succ_pos M) hk t) (by simpa using hM)
    exact hb hd

private lemma exists_grid_unitInterval_prod {Z : Type*} [TopologicalSpace Z]
    {W₀ W₁ : Set Z} (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hcov : W₀ ∪ W₁ = Set.univ)
    (H : C(UI × UI, Z)) :
    ∃ (N : ℕ) (hN : 0 < N), ∀ (i : ℕ) (hi : i < N) (j : ℕ) (hj : j < N),
      (∀ p : UI × UI, H (segParam (gridPt N hN i (le_of_lt hi)) (gridPt N hN (i + 1) hi) p.1,
        segParam (gridPt N hN j (le_of_lt hj)) (gridPt N hN (j + 1) hj) p.2) ∈ W₀) ∨
      (∀ p : UI × UI, H (segParam (gridPt N hN i (le_of_lt hi)) (gridPt N hN (i + 1) hi) p.1,
        segParam (gridPt N hN j (le_of_lt hj)) (gridPt N hN (j + 1) hj) p.2) ∈ W₁) := by
  let c : Bool → Set (UI × UI) := fun b => if b then H ⁻¹' W₁ else H ⁻¹' W₀
  have hc_open : ∀ b, IsOpen (c b) := by
    intro b; cases b
    · exact hW₀.preimage H.continuous
    · exact hW₁.preimage H.continuous
  have hc_cov : (Set.univ : Set (UI × UI)) ⊆ ⋃ b, c b := by
    intro p _
    have hmem : H p ∈ W₀ ∪ W₁ := by rw [hcov]; trivial
    rcases hmem with h0 | h1
    · exact Set.mem_iUnion.mpr ⟨false, h0⟩
    · exact Set.mem_iUnion.mpr ⟨true, h1⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc_open hc_cov
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  refine ⟨M + 1, Nat.succ_pos M, fun i hi j hj => ?_⟩
  obtain ⟨b, hb⟩ := hleb (gridPt (M + 1) (Nat.succ_pos M) i (le_of_lt hi),
    gridPt (M + 1) (Nat.succ_pos M) j (le_of_lt hj)) trivial
  have hdist : ∀ p : UI × UI,
      dist (segParam (gridPt (M + 1) (Nat.succ_pos M) i (le_of_lt hi))
              (gridPt (M + 1) (Nat.succ_pos M) (i + 1) hi) p.1,
            segParam (gridPt (M + 1) (Nat.succ_pos M) j (le_of_lt hj))
              (gridPt (M + 1) (Nat.succ_pos M) (j + 1) hj) p.2)
           (gridPt (M + 1) (Nat.succ_pos M) i (le_of_lt hi),
            gridPt (M + 1) (Nat.succ_pos M) j (le_of_lt hj)) < δ := by
    intro p
    rw [Prod.dist_eq]
    exact max_lt
      (lt_of_le_of_lt (dist_segParam_gridPt (Nat.succ_pos M) hi p.1) (by simpa using hM))
      (lt_of_le_of_lt (dist_segParam_gridPt (Nat.succ_pos M) hj p.2) (by simpa using hM))
  cases b
  · left; intro p; exact hb (hdist p)
  · right; intro p; exact hb (hdist p)

private def liftPathSub {Z : Type*} [TopologicalSpace Z] {S : Set Z} {x y : Z}
    {hx : x ∈ S} {hy : y ∈ S} (σ : Path x y) (hσ : ∀ t, σ t ∈ S) :
    Path (⟨x, hx⟩ : S) ⟨y, hy⟩ where
  toFun t := ⟨σ t, hσ t⟩
  continuous_toFun := σ.continuous.subtype_mk hσ
  source' := Subtype.ext σ.source
  target' := Subtype.ext σ.target

private lemma liftPathSub_map_val {Z : Type*} [TopologicalSpace Z] {S : Set Z} {x y : Z}
    {hx : x ∈ S} {hy : y ∈ S} (σ : Path x y) (hσ : ∀ t, σ t ∈ S) :
    (liftPathSub (hx := hx) (hy := hy) σ hσ).map continuous_subtype_val = σ := by
  ext t; rfl

section TwoOpenCharts

variable {Z : Type*} [TopologicalSpace Z]
variable {W₀ W₁ : Set Z} {b₀ : Z}

private noncomputable def anchorPath
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁)) (x : Z) : Path b₀ x := by
  classical
  by_cases hxeq : x = b₀
  · exact hxeq ▸ Path.refl b₀
  · by_cases hx01 : x ∈ W₀ ∩ W₁
    · exact (hconn01.joinedIn b₀ hb₀ x hx01).somePath
    · by_cases hx0 : x ∈ W₀
      · exact (hconn₀.joinedIn b₀ hb₀.1 x hx0).somePath
      · have hx1 : x ∈ W₁ := by
          have : x ∈ W₀ ∪ W₁ := by rw [hcov]; trivial
          exact this.resolve_left hx0
        exact (hconn₁.joinedIn b₀ hb₀.2 x hx1).somePath

private lemma anchorPath_base
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁)) :
    anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 b₀ = Path.refl b₀ := by
  classical
  simp [anchorPath]

private lemma anchorPath_mem_left
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁)) {x : Z} (hx : x ∈ W₀) (t : UI) :
    anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 x t ∈ W₀ := by
  classical
  unfold anchorPath
  by_cases h1 : x = b₀
  · subst h1; simp [hb₀.1]
  · simp only [dif_neg h1]
    by_cases h2 : x ∈ W₀ ∩ W₁
    · simp only [dif_pos h2]
      exact ((hconn01.joinedIn b₀ hb₀ x h2).somePath_mem t).1
    · simp only [dif_neg h2, dif_pos hx]
      exact (hconn₀.joinedIn b₀ hb₀.1 x hx).somePath_mem t

private lemma anchorPath_mem_right
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁)) {x : Z} (hx : x ∈ W₁) (t : UI) :
    anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 x t ∈ W₁ := by
  classical
  unfold anchorPath
  by_cases h1 : x = b₀
  · subst h1; simp [hb₀.2]
  · simp only [dif_neg h1]
    by_cases h2 : x ∈ W₀ ∩ W₁
    · simp only [dif_pos h2]
      exact ((hconn01.joinedIn b₀ hb₀ x h2).somePath_mem t).2
    · have hx0 : x ∉ W₀ := fun h0 => h2 ⟨h0, hx⟩
      simp only [dif_neg h2, dif_neg hx0]
      exact (hconn₁.joinedIn b₀ hb₀.2 x hx).somePath_mem t

private lemma anchorPath_mem_inter
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁)) {x : Z} (hx : x ∈ W₀ ∩ W₁) (t : UI) :
    anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 x t ∈ W₀ ∩ W₁ :=
  ⟨anchorPath_mem_left hcov hb₀ hconn₀ hconn₁ hconn01 hx.1 t,
   anchorPath_mem_right hcov hb₀ hconn₀ hconn₁ hconn01 hx.2 t⟩

private noncomputable def closedLoopLeft
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    {x y : Z} (σ : Path x y) (hσ : ∀ t, σ t ∈ W₀) :
    Path (⟨b₀, hb₀.1⟩ : W₀) ⟨b₀, hb₀.1⟩ :=
  let α := anchorPath hcov hb₀ hconn₀ hconn₁ hconn01
  have hx : x ∈ W₀ := σ.source ▸ hσ 0
  have hy : y ∈ W₀ := σ.target ▸ hσ 1
  liftPathSub (hx := hb₀.1) (hy := hb₀.1) (((α x).trans σ).trans (α y).symm) (fun t => by
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact anchorPath_mem_left hcov hb₀ hconn₀ hconn₁ hconn01 hx _
    · exact hσ _
    · exact anchorPath_mem_left hcov hb₀ hconn₀ hconn₁ hconn01 hy _)

private noncomputable def closedLoopRight
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    {x y : Z} (σ : Path x y) (hσ : ∀ t, σ t ∈ W₁) :
    Path (⟨b₀, hb₀.2⟩ : W₁) ⟨b₀, hb₀.2⟩ :=
  let α := anchorPath hcov hb₀ hconn₀ hconn₁ hconn01
  have hx : x ∈ W₁ := σ.source ▸ hσ 0
  have hy : y ∈ W₁ := σ.target ▸ hσ 1
  liftPathSub (hx := hb₀.2) (hy := hb₀.2) (((α x).trans σ).trans (α y).symm) (fun t => by
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact anchorPath_mem_right hcov hb₀ hconn₀ hconn₁ hconn01 hx _
    · exact hσ _
    · exact anchorPath_mem_right hcov hb₀ hconn₀ hconn₁ hconn01 hy _)

private theorem fundamentalGroup_eq_sup_of_two_open
    (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁)) :
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.1⟩ : W₀)).range ⊔
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.2⟩ : W₁)).range = ⊤ := by
  let S : Subgroup (FundamentalGroup Z b₀) :=
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.1⟩ : W₀)).range ⊔
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.2⟩ : W₁)).range
  change S = ⊤
  rw [eq_top_iff]
  intro g _
  refine Quotient.inductionOn' g fun (γ : Path b₀ b₀) => ?_
  let α := anchorPath hcov hb₀ hconn₀ hconn₁ hconn01
  obtain ⟨N, hN, hsub⟩ := exists_subdiv_unitInterval hW₀ hW₁ hcov γ.toContinuousMap
  have hγ0 : b₀ = γ (gridPt N hN 0 (Nat.zero_le N)) := by
    rw [gridPt_zero]; exact γ.source.symm
  have hind : ∀ (k : ℕ) (hk : k ≤ N),
      mkFG (((pathSeg γ (gridPt N hN 0 (Nat.zero_le N)) (gridPt N hN k hk)).cast
        hγ0 rfl).trans (α (γ (gridPt N hN k hk))).symm) ∈ S := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : γ (gridPt N hN 0 (Nat.zero_le N)) = b₀ := hγ0.symm
      have heq : Path.Homotopic
          (((pathSeg γ (gridPt N hN 0 (Nat.zero_le N)) (gridPt N hN 0 (Nat.zero_le N))).cast
            hγ0 rfl).trans (α (γ (gridPt N hN 0 (Nat.zero_le N)))).symm)
          (Path.refl b₀) := by
        have hα0 : ∀ s, α (γ (gridPt N hN 0 (Nat.zero_le N))) s = b₀ := fun s => by
          have : α (γ (gridPt N hN 0 (Nat.zero_le N))) s =
              (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 b₀) s := by
            dsimp only [α]; rw [h0]
          rw [this, anchorPath_base]; rfl
        have hpath : ((pathSeg γ (gridPt N hN 0 (Nat.zero_le N))
            (gridPt N hN 0 (Nat.zero_le N))).cast hγ0 rfl).trans
            (α (γ (gridPt N hN 0 (Nat.zero_le N)))).symm =
            (Path.refl b₀).trans (Path.refl b₀).symm := by
          ext t
          simp only [Path.trans_apply, Path.cast_coe, pathSeg_refl, Path.refl_apply,
            Path.symm_apply]
          split_ifs
          · exact h0
          · exact hα0 _
        rw [hpath]
        exact Path.Homotopic.refl_trans _
      have hmk : mkFG _ = 1 := (mkFG_eq_iff _ _).mpr heq
      rw [hmk]
      exact S.one_mem
    | succ k ih =>
      intro hk
      have hklt : k < N := hk
      have hkle : k ≤ N := le_of_lt hklt
      let g0 := gridPt N hN 0 (Nat.zero_le N)
      let gk := gridPt N hN k hkle
      let gk1 := gridPt N hN (k + 1) hk
      let pk : Path b₀ (γ gk) := (pathSeg γ g0 gk).cast hγ0 rfl
      let pk1 : Path b₀ (γ gk1) := (pathSeg γ g0 gk1).cast hγ0 rfl
      let σ : Path (γ gk) (γ gk1) := pathSeg γ gk gk1
      let step : Path b₀ b₀ := ((α (γ gk)).trans σ).trans (α (γ gk1)).symm
      have hstep_mem : mkFG step ∈ S := by
        rcases hsub k hklt with h0 | h1
        · apply Subgroup.mem_sup_left
          refine ⟨mkFG (closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 σ h0), ?_⟩
          rw [map_mkFG]
          rfl
        · apply Subgroup.mem_sup_right
          refine ⟨mkFG (closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 σ h1), ?_⟩
          rw [map_mkFG]
          rfl
      have hhom : Path.Homotopic (pk1.trans (α (γ gk1)).symm)
          ((pk.trans (α (γ gk)).symm).trans step) := by
        have hseg : Path.Homotopic (pk.trans σ) pk1 := by
          have hs := pathSeg_trans_homotopic γ g0 gk gk1
          have hcast : pk.trans σ = ((pathSeg γ g0 gk).trans σ).cast hγ0 rfl := by
            ext t; simp [pk, Path.trans_apply]
          rw [hcast]
          exact homotopic_cast hs hγ0 rfl
        have h1 : Path.Homotopic ((pk.trans (α (γ gk)).symm).trans step)
            (((pk.trans ((α (γ gk)).symm.trans (α (γ gk)))).trans σ).trans (α (γ gk1)).symm) :=
          (Path.Homotopic.trans_assoc _ _ _).symm.trans
            (((Path.Homotopic.trans_assoc _ _ _).symm.hcomp (Path.Homotopic.refl _)).trans
              (((Path.Homotopic.trans_assoc _ _ _).hcomp (Path.Homotopic.refl _)).hcomp
                (Path.Homotopic.refl _)))
        have h2 : Path.Homotopic
            (((pk.trans ((α (γ gk)).symm.trans (α (γ gk)))).trans σ).trans (α (γ gk1)).symm)
            ((pk.trans σ).trans (α (γ gk1)).symm) := by
          refine ((Path.Homotopic.hcomp (Path.Homotopic.refl pk) (Path.Homotopic.symm_trans _)).trans
            (Path.Homotopic.trans_refl pk)).hcomp (Path.Homotopic.refl σ) |>.hcomp
            (Path.Homotopic.refl _)
        exact ((hseg.symm.hcomp (Path.Homotopic.refl _)).trans h2.symm).trans h1.symm
      have hmul : mkFG (pk1.trans (α (γ gk1)).symm) =
          mkFG step * mkFG (pk.trans (α (γ gk)).symm) := by
        rw [← mkFG_trans, mkFG_eq_iff]
        exact hhom
      change mkFG (pk1.trans (α (γ gk1)).symm) ∈ S
      rw [hmul]
      exact S.mul_mem hstep_mem (ih hkle)
  have hNmem := hind N le_rfl
  have hγ1 : γ (gridPt N hN N le_rfl) = b₀ := by rw [gridPt_self]; exact γ.target
  have hα1 : ∀ s, α (γ (gridPt N hN N le_rfl)) s = b₀ := fun s => by
    have : α (γ (gridPt N hN N le_rfl)) s = (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 b₀) s := by
      dsimp only [α]; rw [hγ1]
    rw [this, anchorPath_base]; rfl
  have hNhom : Path.Homotopic
      (((pathSeg γ (gridPt N hN 0 (Nat.zero_le N)) (gridPt N hN N le_rfl)).cast
        hγ0 rfl).trans (α (γ (gridPt N hN N le_rfl))).symm)
      γ := by
    have hcast : ((pathSeg γ (gridPt N hN 0 (Nat.zero_le N)) (gridPt N hN N le_rfl)).cast
        hγ0 rfl).trans (α (γ (gridPt N hN N le_rfl))).symm = γ.trans (Path.refl b₀).symm := by
      ext t
      simp only [Path.trans_apply, Path.cast_coe, Path.symm_apply]
      split_ifs
      · simp [pathSeg, idPath, segParam, gridPt_zero, gridPt_self]
      · exact hα1 _
    rw [hcast]
    exact Path.Homotopic.trans_refl γ
  have hmk : mkFG _ = mkFG γ := (mkFG_eq_iff _ _).mpr hNhom
  change mkFG γ ∈ S
  rw [← hmk]
  exact hNmem

private theorem simplyConnectedSpace_of_two_simplyConnected_open
    (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hsc₀ : SimplyConnectedSpace W₀) (hsc₁ : SimplyConnectedSpace W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁)) :
    SimplyConnectedSpace Z := by
  have hconn₀ : IsPathConnected W₀ :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hconn₁ : IsPathConnected W₁ :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hpcZ : PathConnectedSpace Z := by
    rw [pathConnectedSpace_iff_univ, ← hcov]
    refine ⟨b₀, Or.inl hb₀.1, fun y hy => ?_⟩
    rcases hy with hy0 | hy1
    · exact (hconn₀.joinedIn b₀ hb₀.1 y hy0).mono Set.subset_union_left
    · exact (hconn₁.joinedIn b₀ hb₀.2 y hy1).mono Set.subset_union_right
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpcZ, fun x γ => ?_⟩
  have htop := fundamentalGroup_eq_sup_of_two_open hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01
  have hbot₀ : (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.1⟩ : W₀)).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨p, rfl⟩
    have hp : p = 1 := by
      refine Quotient.inductionOn' p fun q => ?_
      exact (mkFG_eq_iff q (Path.refl _)).mpr (SimplyConnectedSpace.paths_homotopic _ _)
    rw [hp, map_one]; exact Subgroup.one_mem _
  have hbot₁ : (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.2⟩ : W₁)).range = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨p, rfl⟩
    have hp : p = 1 := by
      refine Quotient.inductionOn' p fun q => ?_
      exact (mkFG_eq_iff q (Path.refl _)).mpr (SimplyConnectedSpace.paths_homotopic _ _)
    rw [hp, map_one]; exact Subgroup.one_mem _
  rw [hbot₀, hbot₁, sup_idem] at htop
  have htriv : ∀ g : FundamentalGroup Z b₀, g = 1 := fun g => by
    have : g ∈ (⊥ : Subgroup (FundamentalGroup Z b₀)) := htop.symm ▸ Subgroup.mem_top g
    exact Subgroup.mem_bot.mp this
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := Z) x b₀
  have hgx : mkFG γ = 1 := e.injective (by rw [map_one]; exact htriv (e (mkFG γ)))
  exact (mkFG_eq_iff γ (Path.refl x)).mp hgx

private theorem monoidHom_eq_of_two_open {H : Type*} [Monoid H]
    (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    {Ψ₁ Ψ₂ : FundamentalGroup Z b₀ →* H}
    (h0 : Ψ₁.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.1⟩ : W₀)) =
          Ψ₂.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.1⟩ : W₀)))
    (h1 : Ψ₁.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.2⟩ : W₁)) =
          Ψ₂.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.2⟩ : W₁))) :
    Ψ₁ = Ψ₂ := by
  have htop := fundamentalGroup_eq_sup_of_two_open hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01
  ext g
  have hmem : g ∈
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.1⟩ : W₀)).range ⊔
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.2⟩ : W₁)).range := by
    rw [htop]; trivial
  have hsub :
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.1⟩ : W₀)).range ⊔
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.2⟩ : W₁)).range ≤
      MonoidHom.eqLocus Ψ₁ Ψ₂ := by
    refine sup_le ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact DFunLike.congr_fun h0 p
    · rintro _ ⟨p, rfl⟩
      exact DFunLike.congr_fun h1 p
  exact hsub hmem

section SVKLift

variable {H : Type*} [Monoid H]

private noncomputable def evalEdge
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} (σ : Path x y) : H := by
  classical
  exact if h0 : ∀ t, σ t ∈ W₀ then
    φ₀ (mkFG (closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 σ h0))
  else if h1 : ∀ t, σ t ∈ W₁ then
    φ₁ (mkFG (closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 σ h1))
  else 1

private lemma evalEdge_eq_left
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} (σ : Path x y) (hσ : ∀ t, σ t ∈ W₀) :
    evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ =
      φ₀ (mkFG (closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 σ hσ)) := by
  classical
  simp [evalEdge, hσ]

private lemma evalEdge_eq_right
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} (σ : Path x y) (hσ : ∀ t, σ t ∈ W₁) :
    evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ =
      φ₁ (mkFG (closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 σ hσ)) := by
  classical
  unfold evalEdge
  split_ifs with h0
  · let α := anchorPath hcov hb₀ hconn₀ hconn₁ hconn01
    have hx : x ∈ W₀ ∩ W₁ := ⟨σ.source ▸ h0 0, σ.source ▸ hσ 0⟩
    have hy : y ∈ W₀ ∩ W₁ := ⟨σ.target ▸ h0 1, σ.target ▸ hσ 1⟩
    let loop01 : Path (⟨b₀, hb₀⟩ : ↥(W₀ ∩ W₁)) ⟨b₀, hb₀⟩ :=
      liftPathSub (hx := hb₀) (hy := hb₀) (((α x).trans σ).trans (α y).symm) (fun t => by
        simp only [Path.trans_apply, Path.symm_apply]
        split_ifs
        · exact anchorPath_mem_inter hcov hb₀ hconn₀ hconn₁ hconn01 hx _
        · exact ⟨h0 _, hσ _⟩
        · exact anchorPath_mem_inter hcov hb₀ hconn₀ hconn₁ hconn01 hy _)
    have hnull01 : Path.Homotopic loop01 (Path.refl (⟨b₀, hb₀⟩ : ↥(W₀ ∩ W₁))) :=
      SimplyConnectedSpace.paths_homotopic _ _
    let inc0 : C(↥(W₀ ∩ W₁), W₀) :=
      ⟨fun p => ⟨p.1, p.2.1⟩, continuous_subtype_val.subtype_mk (fun p => p.2.1)⟩
    let inc1 : C(↥(W₀ ∩ W₁), W₁) :=
      ⟨fun p => ⟨p.1, p.2.2⟩, continuous_subtype_val.subtype_mk (fun p => p.2.2)⟩
    have hnull0 : mkFG (closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 σ h0) = 1 := by
      rw [← mkFG_refl, mkFG_eq_iff]
      have hmap : loop01.map inc0.continuous = closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 σ h0 := by
        ext t; rfl
      rw [← hmap]
      exact hnull01.map inc0
    have hnull1 : mkFG (closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 σ hσ) = 1 := by
      rw [← mkFG_refl, mkFG_eq_iff]
      have hmap : loop01.map inc1.continuous = closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 σ hσ := by
        ext t; rfl
      rw [← hmap]
      exact hnull01.map inc1
    rw [hnull0, hnull1, map_one, map_one]
  · rfl

private lemma evalEdge_refl
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H) (x : Z) :
    evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (Path.refl x) = 1 := by
  have hx : x ∈ W₀ ∪ W₁ := by rw [hcov]; trivial
  rcases hx with hx0 | hx1
  · rw [evalEdge_eq_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (Path.refl x) (fun _ => hx0)]
    have h1 : mkFG (closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 (Path.refl x) (fun _ => hx0)) = 1 := by
      rw [← mkFG_refl, mkFG_eq_iff]
      let a0 : Path (⟨b₀, hb₀.1⟩ : W₀) ⟨x, hx0⟩ :=
        liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 x)
          (anchorPath_mem_left hcov hb₀ hconn₀ hconn₁ hconn01 hx0)
      have heq : closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 (Path.refl x) (fun _ => hx0) =
          (a0.trans (Path.refl (⟨x, hx0⟩ : W₀))).trans a0.symm := by
        ext t; simp [closedLoopLeft, liftPathSub, a0, Path.trans_apply]; split_ifs <;> rfl
      rw [heq]
      exact ((Path.Homotopic.trans_refl a0).hcomp (Path.Homotopic.refl a0.symm)).trans
        (Path.Homotopic.trans_symm a0)
    rw [h1, map_one]
  · rw [evalEdge_eq_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ (Path.refl x) (fun _ => hx1)]
    have h1 : mkFG (closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 (Path.refl x) (fun _ => hx1)) = 1 := by
      rw [← mkFG_refl, mkFG_eq_iff]
      let a1 : Path (⟨b₀, hb₀.2⟩ : W₁) ⟨x, hx1⟩ :=
        liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 x)
          (anchorPath_mem_right hcov hb₀ hconn₀ hconn₁ hconn01 hx1)
      have heq : closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 (Path.refl x) (fun _ => hx1) =
          (a1.trans (Path.refl (⟨x, hx1⟩ : W₁))).trans a1.symm := by
        ext t; simp [closedLoopRight, liftPathSub, a1, Path.trans_apply]; split_ifs <;> rfl
      rw [heq]
      exact ((Path.Homotopic.trans_refl a1).hcomp (Path.Homotopic.refl a1.symm)).trans
        (Path.Homotopic.trans_symm a1)
    rw [h1, map_one]

private lemma evalEdge_homotopic_left
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} {σ₁ σ₂ : Path x y} (h1 : ∀ t, σ₁ t ∈ W₀) (h2 : ∀ t, σ₂ t ∈ W₀)
    (hhom : Path.Homotopic
      (liftPathSub (hx := σ₁.source ▸ h1 0) (hy := σ₁.target ▸ h1 1) σ₁ h1)
      (liftPathSub (hx := σ₁.source ▸ h1 0) (hy := σ₁.target ▸ h1 1) σ₂ h2)) :
    evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₁ =
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₂ := by
  rw [evalEdge_eq_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₁ h1,
      evalEdge_eq_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₂ h2]
  congr 1
  rw [mkFG_eq_iff]
  have hx : x ∈ W₀ := σ₁.source ▸ h1 0
  have hy : y ∈ W₀ := σ₁.target ▸ h1 1
  let ax : Path (⟨b₀, hb₀.1⟩ : W₀) ⟨x, hx⟩ :=
    liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 x)
      (anchorPath_mem_left hcov hb₀ hconn₀ hconn₁ hconn01 hx)
  let ay : Path (⟨b₀, hb₀.1⟩ : W₀) ⟨y, hy⟩ :=
    liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 y)
      (anchorPath_mem_left hcov hb₀ hconn₀ hconn₁ hconn01 hy)
  have e1 : closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 σ₁ h1 =
      (ax.trans (liftPathSub (hx := hx) (hy := hy) σ₁ h1)).trans ay.symm := by
    ext t; simp [closedLoopLeft, liftPathSub, ax, ay, Path.trans_apply]; split_ifs <;> rfl
  have e2 : closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 σ₂ h2 =
      (ax.trans (liftPathSub (hx := hx) (hy := hy) σ₂ h2)).trans ay.symm := by
    ext t; simp [closedLoopLeft, liftPathSub, ax, ay, Path.trans_apply]; split_ifs <;> rfl
  rw [e1, e2]
  exact ((Path.Homotopic.refl ax).hcomp hhom).hcomp (Path.Homotopic.refl ay.symm)

private lemma evalEdge_homotopic_right
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} {σ₁ σ₂ : Path x y} (h1 : ∀ t, σ₁ t ∈ W₁) (h2 : ∀ t, σ₂ t ∈ W₁)
    (hhom : Path.Homotopic
      (liftPathSub (hx := σ₁.source ▸ h1 0) (hy := σ₁.target ▸ h1 1) σ₁ h1)
      (liftPathSub (hx := σ₁.source ▸ h1 0) (hy := σ₁.target ▸ h1 1) σ₂ h2)) :
    evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₁ =
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₂ := by
  rw [evalEdge_eq_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ σ₁ h1,
      evalEdge_eq_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ σ₂ h2]
  congr 1
  rw [mkFG_eq_iff]
  have hx : x ∈ W₁ := σ₁.source ▸ h1 0
  have hy : y ∈ W₁ := σ₁.target ▸ h1 1
  let ax : Path (⟨b₀, hb₀.2⟩ : W₁) ⟨x, hx⟩ :=
    liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 x)
      (anchorPath_mem_right hcov hb₀ hconn₀ hconn₁ hconn01 hx)
  let ay : Path (⟨b₀, hb₀.2⟩ : W₁) ⟨y, hy⟩ :=
    liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 y)
      (anchorPath_mem_right hcov hb₀ hconn₀ hconn₁ hconn01 hy)
  have e1 : closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 σ₁ h1 =
      (ax.trans (liftPathSub (hx := hx) (hy := hy) σ₁ h1)).trans ay.symm := by
    ext t; simp [closedLoopRight, liftPathSub, ax, ay, Path.trans_apply]; split_ifs <;> rfl
  have e2 : closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 σ₂ h2 =
      (ax.trans (liftPathSub (hx := hx) (hy := hy) σ₂ h2)).trans ay.symm := by
    ext t; simp [closedLoopRight, liftPathSub, ax, ay, Path.trans_apply]; split_ifs <;> rfl
  rw [e1, e2]
  exact ((Path.Homotopic.refl ax).hcomp hhom).hcomp (Path.Homotopic.refl ay.symm)

private lemma closedLoop_trans_homotopic {S : Type*} [TopologicalSpace S] {b x y z : S}
    (ax : Path b x) (ay : Path b y) (az : Path b z) (p : Path x y) (q : Path y z) :
    Path.Homotopic ((ax.trans (p.trans q)).trans az.symm)
      (((ax.trans p).trans ay.symm).trans ((ay.trans q).trans az.symm)) := by
  have h1 : Path.Homotopic
      (((ax.trans p).trans ay.symm).trans ((ay.trans q).trans az.symm))
      ((((ax.trans p).trans (ay.symm.trans ay)).trans q).trans az.symm) :=
    (Path.Homotopic.trans_assoc _ _ _).symm.trans
      (((Path.Homotopic.trans_assoc _ _ _).symm.hcomp (Path.Homotopic.refl _)).trans
        (((Path.Homotopic.trans_assoc _ _ _).hcomp (Path.Homotopic.refl _)).hcomp
          (Path.Homotopic.refl _)))
  have h2 : Path.Homotopic
      ((((ax.trans p).trans (ay.symm.trans ay)).trans q).trans az.symm)
      (((ax.trans p).trans q).trans az.symm) := by
    exact (((Path.Homotopic.refl _).hcomp (Path.Homotopic.symm_trans ay)).trans
      (Path.Homotopic.trans_refl _)).hcomp (Path.Homotopic.refl q) |>.hcomp (Path.Homotopic.refl _)
  have h3 : Path.Homotopic (((ax.trans p).trans q).trans az.symm)
      ((ax.trans (p.trans q)).trans az.symm) :=
    (Path.Homotopic.trans_assoc ax p q).hcomp (Path.Homotopic.refl _)
  exact (h1.trans (h2.trans h3)).symm

private lemma evalEdge_trans_left
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y z : Z} (σ₁ : Path x y) (σ₂ : Path y z) (h1 : ∀ t, σ₁ t ∈ W₀) (h2 : ∀ t, σ₂ t ∈ W₀) :
    evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (σ₁.trans σ₂) =
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₂ *
        evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₁ := by
  have h12 : ∀ t, (σ₁.trans σ₂) t ∈ W₀ := fun t => by
    simp only [Path.trans_apply]; split_ifs; exact h1 _; exact h2 _
  rw [evalEdge_eq_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (σ₁.trans σ₂) h12,
      evalEdge_eq_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₁ h1,
      evalEdge_eq_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₂ h2,
      ← map_mul, ← mkFG_trans]
  congr 1
  rw [mkFG_eq_iff]
  have hx : x ∈ W₀ := σ₁.source ▸ h1 0
  have hy : y ∈ W₀ := σ₁.target ▸ h1 1
  have hz : z ∈ W₀ := σ₂.target ▸ h2 1
  let ax : Path (⟨b₀, hb₀.1⟩ : W₀) ⟨x, hx⟩ :=
    liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 x)
      (anchorPath_mem_left hcov hb₀ hconn₀ hconn₁ hconn01 hx)
  let ay : Path (⟨b₀, hb₀.1⟩ : W₀) ⟨y, hy⟩ :=
    liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 y)
      (anchorPath_mem_left hcov hb₀ hconn₀ hconn₁ hconn01 hy)
  let az : Path (⟨b₀, hb₀.1⟩ : W₀) ⟨z, hz⟩ :=
    liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 z)
      (anchorPath_mem_left hcov hb₀ hconn₀ hconn₁ hconn01 hz)
  let p := liftPathSub (hx := hx) (hy := hy) σ₁ h1
  let q := liftPathSub (hx := hy) (hy := hz) σ₂ h2
  have e12 : closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 (σ₁.trans σ₂) h12 =
      (ax.trans (p.trans q)).trans az.symm := by
    ext t; simp [closedLoopLeft, liftPathSub, ax, az, p, q, Path.trans_apply]; split_ifs <;> rfl
  have e1 : closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 σ₁ h1 =
      (ax.trans p).trans ay.symm := by
    ext t; simp [closedLoopLeft, liftPathSub, ax, ay, p, Path.trans_apply]; split_ifs <;> rfl
  have e2 : closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 σ₂ h2 =
      (ay.trans q).trans az.symm := by
    ext t; simp [closedLoopLeft, liftPathSub, ay, az, q, Path.trans_apply]; split_ifs <;> rfl
  rw [e12, e1, e2]
  exact closedLoop_trans_homotopic ax ay az p q

private lemma evalEdge_trans_right
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y z : Z} (σ₁ : Path x y) (σ₂ : Path y z) (h1 : ∀ t, σ₁ t ∈ W₁) (h2 : ∀ t, σ₂ t ∈ W₁) :
    evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (σ₁.trans σ₂) =
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₂ *
        evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ σ₁ := by
  have h12 : ∀ t, (σ₁.trans σ₂) t ∈ W₁ := fun t => by
    simp only [Path.trans_apply]; split_ifs; exact h1 _; exact h2 _
  rw [evalEdge_eq_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ (σ₁.trans σ₂) h12,
      evalEdge_eq_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ σ₁ h1,
      evalEdge_eq_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ σ₂ h2,
      ← map_mul, ← mkFG_trans]
  congr 1
  rw [mkFG_eq_iff]
  have hx : x ∈ W₁ := σ₁.source ▸ h1 0
  have hy : y ∈ W₁ := σ₁.target ▸ h1 1
  have hz : z ∈ W₁ := σ₂.target ▸ h2 1
  let ax : Path (⟨b₀, hb₀.2⟩ : W₁) ⟨x, hx⟩ :=
    liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 x)
      (anchorPath_mem_right hcov hb₀ hconn₀ hconn₁ hconn01 hx)
  let ay : Path (⟨b₀, hb₀.2⟩ : W₁) ⟨y, hy⟩ :=
    liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 y)
      (anchorPath_mem_right hcov hb₀ hconn₀ hconn₁ hconn01 hy)
  let az : Path (⟨b₀, hb₀.2⟩ : W₁) ⟨z, hz⟩ :=
    liftPathSub (anchorPath hcov hb₀ hconn₀ hconn₁ hconn01 z)
      (anchorPath_mem_right hcov hb₀ hconn₀ hconn₁ hconn01 hz)
  let p := liftPathSub (hx := hx) (hy := hy) σ₁ h1
  let q := liftPathSub (hx := hy) (hy := hz) σ₂ h2
  have e12 : closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 (σ₁.trans σ₂) h12 =
      (ax.trans (p.trans q)).trans az.symm := by
    ext t; simp [closedLoopRight, liftPathSub, ax, az, p, q, Path.trans_apply]; split_ifs <;> rfl
  have e1 : closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 σ₁ h1 =
      (ax.trans p).trans ay.symm := by
    ext t; simp [closedLoopRight, liftPathSub, ax, ay, p, Path.trans_apply]; split_ifs <;> rfl
  have e2 : closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 σ₂ h2 =
      (ay.trans q).trans az.symm := by
    ext t; simp [closedLoopRight, liftPathSub, ay, az, q, Path.trans_apply]; split_ifs <;> rfl
  rw [e12, e1, e2]
  exact closedLoop_trans_homotopic ax ay az p q

private lemma evalEdge_square
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    (F : C(UI × UI, Z))
    (hF : (∀ p, F p ∈ W₀) ∨ (∀ p, F p ∈ W₁)) :
    let bot : Path (F (0, 0)) (F (0, 1)) :=
      { toFun := fun t => F (0, t)
        continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
        source' := rfl
        target' := rfl }
    let top : Path (F (1, 0)) (F (1, 1)) :=
      { toFun := fun t => F (1, t)
        continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
        source' := rfl
        target' := rfl }
    let left : Path (F (0, 0)) (F (1, 0)) :=
      { toFun := fun s => F (s, 0)
        continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
        source' := rfl
        target' := rfl }
    let right : Path (F (0, 1)) (F (1, 1)) :=
      { toFun := fun s => F (s, 1)
        continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
        source' := rfl
        target' := rfl }
    evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ right *
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ bot =
    evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ top *
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ left := by
  intro bot top left right
  have : SimplyConnectedSpace (UI × UI) := simplyConnectedSpace_UI_prod
  let botI : Path ((0 : UI), (0 : UI)) (0, 1) :=
    { toFun := fun t => (0, t)
      continuous_toFun := continuous_const.prodMk continuous_id
      source' := rfl
      target' := rfl }
  let topI : Path ((1 : UI), (0 : UI)) (1, 1) :=
    { toFun := fun t => (1, t)
      continuous_toFun := continuous_const.prodMk continuous_id
      source' := rfl
      target' := rfl }
  let leftI : Path ((0 : UI), (0 : UI)) (1, 0) :=
    { toFun := fun s => (s, 0)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl
      target' := rfl }
  let rightI : Path ((0 : UI), (1 : UI)) (1, 1) :=
    { toFun := fun s => (s, 1)
      continuous_toFun := continuous_id.prodMk continuous_const
      source' := rfl
      target' := rfl }
  have hsqI : Path.Homotopic (botI.trans rightI) (leftI.trans topI) :=
    SimplyConnectedSpace.paths_homotopic _ _
  rcases hF with h0 | h1
  · rw [← evalEdge_trans_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ bot right
          (fun t => h0 (0, t)) (fun s => h0 (s, 1)),
        ← evalEdge_trans_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ left top
          (fun s => h0 (s, 0)) (fun t => h0 (1, t))]
    let F0 : C(UI × UI, W₀) := ⟨fun p => ⟨F p, h0 p⟩, F.continuous.subtype_mk h0⟩
    refine evalEdge_homotopic_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
      (fun t => by simp only [Path.trans_apply]; split_ifs; exact h0 _; exact h0 _)
      (fun t => by simp only [Path.trans_apply]; split_ifs; exact h0 _; exact h0 _) ?_
    have e1 : liftPathSub (hx := h0 (0, 0)) (hy := h0 (1, 1)) (bot.trans right)
        (fun t => by simp only [Path.trans_apply]; split_ifs; exact h0 _; exact h0 _) =
        (botI.trans rightI).map F0.continuous := by
      ext t; simp [liftPathSub, bot, right, botI, rightI, F0, Path.trans_apply]; split_ifs <;> rfl
    have e2 : liftPathSub (hx := h0 (0, 0)) (hy := h0 (1, 1)) (left.trans top)
        (fun t => by simp only [Path.trans_apply]; split_ifs; exact h0 _; exact h0 _) =
        (leftI.trans topI).map F0.continuous := by
      ext t; simp [liftPathSub, left, top, leftI, topI, F0, Path.trans_apply]; split_ifs <;> rfl
    rw [e1, e2]
    exact hsqI.map F0
  · rw [← evalEdge_trans_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ bot right
          (fun t => h1 (0, t)) (fun s => h1 (s, 1)),
        ← evalEdge_trans_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ left top
          (fun s => h1 (s, 0)) (fun t => h1 (1, t))]
    let F1 : C(UI × UI, W₁) := ⟨fun p => ⟨F p, h1 p⟩, F.continuous.subtype_mk h1⟩
    refine evalEdge_homotopic_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁
      (fun t => by simp only [Path.trans_apply]; split_ifs; exact h1 _; exact h1 _)
      (fun t => by simp only [Path.trans_apply]; split_ifs; exact h1 _; exact h1 _) ?_
    have e1 : liftPathSub (hx := h1 (0, 0)) (hy := h1 (1, 1)) (bot.trans right)
        (fun t => by simp only [Path.trans_apply]; split_ifs; exact h1 _; exact h1 _) =
        (botI.trans rightI).map F1.continuous := by
      ext t; simp [liftPathSub, bot, right, botI, rightI, F1, Path.trans_apply]; split_ifs <;> rfl
    have e2 : liftPathSub (hx := h1 (0, 0)) (hy := h1 (1, 1)) (left.trans top)
        (fun t => by simp only [Path.trans_apply]; split_ifs; exact h1 _; exact h1 _) =
        (leftI.trans topI).map F1.continuous := by
      ext t; simp [liftPathSub, left, top, leftI, topI, F1, Path.trans_apply]; split_ifs <;> rfl
    rw [e1, e2]
    exact hsqI.map F1

private def IsFine (W₀ W₁ : Set Z) {x y : Z} (γ : Path x y) (N : ℕ) (hN : 0 < N) : Prop :=
  ∀ (k : ℕ) (hk : k < N),
    (∀ t : UI, γ (segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t) ∈ W₀) ∨
    (∀ t : UI, γ (segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t) ∈ W₁)

private noncomputable def gridProdAux
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} (γ : Path x y) (N : ℕ) (hN : 0 < N) : ∀ (k : ℕ), k ≤ N → H
  | 0, _ => 1
  | k + 1, hk =>
    evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
      (pathSeg γ (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk)) *
    gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N hN k (le_of_lt hk)

private lemma gridProdAux_succ
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} (γ : Path x y) (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k + 1 ≤ N) :
    gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N hN (k + 1) hk =
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
        (pathSeg γ (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk)) *
      gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N hN k (le_of_lt hk) := rfl

private noncomputable def gridProd
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} (γ : Path x y) (N : ℕ) (hN : 0 < N) : H :=
  gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N hN N le_rfl

private lemma gridProd_congr_N
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} (γ : Path x y) {N₁ N₂ : ℕ} (hEq : N₁ = N₂) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N₁ hN₁ =
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N₂ hN₂ := by
  subst hEq; rfl

private lemma segParam_sub_mem {a b c d : UI} (hac : (a : ℝ) ≤ c) (hcd : (c : ℝ) ≤ d)
    (hdb : (d : ℝ) ≤ b) (t : UI) :
    ∃ s : UI, segParam a b s = segParam c d t := by
  by_cases hab : (a : ℝ) = b
  · have hca : (c : ℝ) = a := le_antisymm (by linarith) hac
    have hda : (d : ℝ) = a := le_antisymm (by linarith) (le_trans hac hcd)
    refine ⟨0, ?_⟩
    ext; simp [segParam, hab, hca, hda]; ring
  · have hlt : (a : ℝ) < b := lt_of_le_of_ne (le_trans hac (le_trans hcd hdb)) hab
    let x := (segParam c d t : ℝ)
    have hax : (a : ℝ) ≤ x := by
      have : (c : ℝ) ≤ x := by
        simp only [x, segParam]
        nlinarith [t.2.1, t.2.2]
      linarith
    have hxb : x ≤ (b : ℝ) := by
      have : x ≤ (d : ℝ) := by
        simp only [x, segParam]
        nlinarith [t.2.1, t.2.2]
      linarith
    let s : UI := ⟨(x - a) / (b - a),
      div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr (le_of_lt hlt)),
      (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hxb a)⟩
    refine ⟨s, ?_⟩
    ext
    simp only [segParam, s, x]
    have hne : (b : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    field_simp [hne]
    ring

private lemma gridPt_mul (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (k : ℕ) (hk : k ≤ N) :
    gridPt (N * M) (Nat.mul_pos hN hM) (k * M) (Nat.mul_le_mul_right M hk) = gridPt N hN k hk := by
  ext
  simp only [gridPt, Nat.cast_mul]
  exact mul_div_mul_right (k : ℝ) (N : ℝ) (ne_of_gt (Nat.cast_pos.mpr hM))

private lemma gridProd_mul_eq
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} (γ : Path x y) {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hfine : IsFine W₀ W₁ γ N hN) :
    gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ (N * M) (Nat.mul_pos hN hM) =
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N hN := by
  have hNM := Nat.mul_pos hN hM
  have haux : ∀ (k : ℕ) (hk : k ≤ N),
      gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ (N * M) hNM (k * M)
        (Nat.mul_le_mul_right M hk) =
      gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N hN k hk := by
    intro k
    induction k with
    | zero => intro _; simp [gridProdAux]
    | succ k ih =>
      intro hk
      have hklt : k < N := hk
      have hkle : k ≤ N := le_of_lt hklt
      have hstep : ∀ (j : ℕ) (hj : j ≤ M),
          gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ (N * M) hNM (k * M + j)
            (by nlinarith) =
          evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
            (pathSeg γ (gridPt (N * M) hNM (k * M) (Nat.mul_le_mul_right M hkle))
              (gridPt (N * M) hNM (k * M + j) (by nlinarith))) *
          gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ (N * M) hNM (k * M)
            (Nat.mul_le_mul_right M hkle) := by
        intro j
        induction j with
        | zero =>
          intro _
          simp only [Nat.add_zero, pathSeg_refl,
            evalEdge_refl hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁, one_mul]
        | succ j ihj =>
          intro hj
          have hjle : j ≤ M := Nat.le_of_succ_le hj
          have hbig := hfine k hklt
          have hsubMem : ∀ {a b : ℕ} (ha : k * M ≤ a) (hab : a ≤ b) (hb : b ≤ (k + 1) * M) (t : UI),
              ∃ s : UI,
                segParam (gridPt N hN k hkle) (gridPt N hN (k + 1) hk) s =
                segParam (gridPt (N * M) hNM a (by nlinarith))
                  (gridPt (N * M) hNM b (by nlinarith)) t := by
            intro a b ha hab hb t
            apply segParam_sub_mem
            · rw [← gridPt_mul N M hN hM k hkle]
              exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (Nat.cast_nonneg _)
            · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (Nat.cast_nonneg _)
            · rw [← gridPt_mul N M hN hM (k + 1) hk]
              exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)
          change gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ (N * M) hNM
              ((k * M + j) + 1) _ = _
          rw [gridProdAux_succ hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ (N * M) hNM (k * M + j),
              ihj hjle, ← mul_assoc]
          congr 1
          let ga := gridPt (N * M) hNM (k * M) (Nat.mul_le_mul_right M hkle)
          let gb := gridPt (N * M) hNM (k * M + j) (by nlinarith)
          let gc := gridPt (N * M) hNM (k * M + (j + 1)) (by nlinarith)
          let J : Set UI := Set.Icc (gridPt N hN k hkle) (gridPt N hN (k + 1) hk)
          have hJ_sc : SimplyConnectedSpace J := by
            have hconv : Convex ℝ (Set.Icc ((gridPt N hN k hkle : UI) : ℝ)
                (gridPt N hN (k + 1) hk : ℝ)) := convex_Icc _ _
            have hle : (gridPt N hN k hkle : ℝ) ≤ (gridPt N hN (k + 1) hk : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (Nat.cast_nonneg _)
            have hc : ContractibleSpace (Set.Icc ((gridPt N hN k hkle : UI) : ℝ)
                (gridPt N hN (k + 1) hk : ℝ)) :=
              hconv.contractibleSpace ⟨_, Set.left_mem_Icc.mpr hle⟩
            have hscIcc : SimplyConnectedSpace (Set.Icc ((gridPt N hN k hkle : UI) : ℝ)
                (gridPt N hN (k + 1) hk : ℝ)) := SimplyConnectedSpace.ofContractible _
            let he : J ≃ₜ Set.Icc ((gridPt N hN k hkle : UI) : ℝ)
                (gridPt N hN (k + 1) hk : ℝ) :=
              { toFun := fun p => ⟨p.1.1, p.2⟩
                invFun := fun q => ⟨⟨q.1, le_trans (gridPt N hN k hkle).2.1 q.2.1,
                  le_trans q.2.2 (gridPt N hN (k + 1) hk).2.2⟩, q.2⟩
                left_inv := fun p => by ext; rfl
                right_inv := fun q => by ext; rfl
                continuous_toFun :=
                  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
                continuous_invFun :=
                  (continuous_subtype_val.subtype_mk _).subtype_mk _ }
            exact he.toHomotopyEquiv.simplyConnectedSpace
          have hNMnn : (0 : ℝ) ≤ ((N * M : ℕ) : ℝ) := Nat.cast_nonneg _
          have hga : ga ∈ J := ⟨by rw [← gridPt_mul N M hN hM k hkle], by
            rw [← gridPt_mul N M hN hM (k + 1) hk]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by nlinarith)) hNMnn⟩
          have hgb : gb ∈ J := ⟨by
            rw [← gridPt_mul N M hN hM k hkle]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) hNMnn,
            by rw [← gridPt_mul N M hN hM (k + 1) hk]
               exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by nlinarith)) hNMnn⟩
          have hgc : gc ∈ J := ⟨by
            rw [← gridPt_mul N M hN hM k hkle]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) hNMnn,
            by rw [← gridPt_mul N M hN hM (k + 1) hk]
               exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by nlinarith)) hNMnn⟩
          have hsegJ : ∀ {u v : UI} (hu : u ∈ J) (hv : v ∈ J) (t : UI), segParam u v t ∈ J := by
            intro u v hu hv t
            have hu1 : (gridPt N hN k hkle : ℝ) ≤ (u : ℝ) := hu.1
            have hv1 : (gridPt N hN k hkle : ℝ) ≤ (v : ℝ) := hv.1
            have hu2 : (u : ℝ) ≤ (gridPt N hN (k + 1) hk : ℝ) := hu.2
            have hv2 : (v : ℝ) ≤ (gridPt N hN (k + 1) hk : ℝ) := hv.2
            constructor
            · change (gridPt N hN k hkle : ℝ) ≤ (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ)
              nlinarith [hu1, hv1, t.2.1, t.2.2]
            · change (1 - (t : ℝ)) * (u : ℝ) + (t : ℝ) * (v : ℝ) ≤ (gridPt N hN (k + 1) hk : ℝ)
              nlinarith [hu2, hv2, t.2.1, t.2.2]
          let p1 : Path (⟨ga, hga⟩ : J) ⟨gc, hgc⟩ :=
            (liftPathSub (hx := hga) (hy := hgb) (idPath ga gb) (hsegJ hga hgb)).trans
            (liftPathSub (hx := hgb) (hy := hgc) (idPath gb gc) (hsegJ hgb hgc))
          let p2 : Path (⟨ga, hga⟩ : J) ⟨gc, hgc⟩ :=
            liftPathSub (hx := hga) (hy := hgc) (idPath ga gc) (hsegJ hga hgc)
          have hpJ : Path.Homotopic p1 p2 :=
            SimplyConnectedSpace.paths_homotopic p1 p2
          change evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (pathSeg γ gb gc) *
              evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (pathSeg γ ga gb) =
            evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (pathSeg γ ga gc)
          rcases hbig with h0 | h1
          · have hab0 : ∀ t, pathSeg γ ga gb t ∈ W₀ := fun t => by
              obtain ⟨s, hs⟩ := hsubMem (a := k * M) (b := k * M + j) le_rfl (Nat.le_add_right _ _)
                (by nlinarith) t
              simpa [pathSeg, idPath, hs] using h0 s
            have hbc0 : ∀ t, pathSeg γ gb gc t ∈ W₀ := fun t => by
              obtain ⟨s, hs⟩ := hsubMem (a := k * M + j) (b := k * M + (j + 1))
                (Nat.le_add_right _ _) (by omega) (by nlinarith) t
              simpa [pathSeg, idPath, hs] using h0 s
            have hac0 : ∀ t, pathSeg γ ga gc t ∈ W₀ := fun t => by
              obtain ⟨s, hs⟩ := hsubMem (a := k * M) (b := k * M + (j + 1))
                le_rfl (Nat.le_add_right _ _) (by nlinarith) t
              simpa [pathSeg, idPath, hs] using h0 s
            rw [← evalEdge_trans_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
              (pathSeg γ ga gb) (pathSeg γ gb gc) hab0 hbc0]
            have htrans0 : ∀ t, ((pathSeg γ ga gb).trans (pathSeg γ gb gc)) t ∈ W₀ := fun t => by
              simp only [Path.trans_apply]; split_ifs; exact hab0 _; exact hbc0 _
            refine evalEdge_homotopic_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ htrans0 hac0 ?_
            have hJ_mem : ∀ p : J, γ p.1 ∈ W₀ := fun p => by
              obtain ⟨s, hs⟩ := segParam_sub_mem p.2.1 le_rfl p.2.2 0
              have hsp : segParam p.1 p.1 0 = p.1 := by ext; simp [segParam]
              rw [hsp] at hs
              simpa [hs] using h0 s
            let γJ : C(J, W₀) :=
              ⟨fun p => ⟨γ p.1, hJ_mem p⟩, (γ.continuous.comp continuous_subtype_val).subtype_mk _⟩
            have hp1 : p1.map γJ.continuous =
                liftPathSub (hx := (pathSeg γ ga gb).source ▸ hab0 0)
                  (hy := (pathSeg γ gb gc).target ▸ hbc0 1)
                  ((pathSeg γ ga gb).trans (pathSeg γ gb gc)) htrans0 := by
              ext t; simp [p1, liftPathSub, pathSeg, γJ, Path.trans_apply]; split_ifs <;> rfl
            have hp2 : p2.map γJ.continuous =
                liftPathSub (hx := (pathSeg γ ga gb).source ▸ hab0 0)
                  (hy := (pathSeg γ gb gc).target ▸ hbc0 1)
                  (pathSeg γ ga gc) hac0 := by
              ext t; rfl
            change Path.Homotopic (liftPathSub ((pathSeg γ ga gb).trans (pathSeg γ gb gc)) htrans0)
              (liftPathSub (pathSeg γ ga gc) hac0)
            rw [← hp1, ← hp2]
            exact hpJ.map γJ
          · have hab1 : ∀ t, pathSeg γ ga gb t ∈ W₁ := fun t => by
              obtain ⟨s, hs⟩ := hsubMem (a := k * M) (b := k * M + j) le_rfl (Nat.le_add_right _ _)
                (by nlinarith) t
              simpa [pathSeg, idPath, hs] using h1 s
            have hbc1 : ∀ t, pathSeg γ gb gc t ∈ W₁ := fun t => by
              obtain ⟨s, hs⟩ := hsubMem (a := k * M + j) (b := k * M + (j + 1))
                (Nat.le_add_right _ _) (by omega) (by nlinarith) t
              simpa [pathSeg, idPath, hs] using h1 s
            have hac1 : ∀ t, pathSeg γ ga gc t ∈ W₁ := fun t => by
              obtain ⟨s, hs⟩ := hsubMem (a := k * M) (b := k * M + (j + 1))
                le_rfl (Nat.le_add_right _ _) (by nlinarith) t
              simpa [pathSeg, idPath, hs] using h1 s
            rw [← evalEdge_trans_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁
              (pathSeg γ ga gb) (pathSeg γ gb gc) hab1 hbc1]
            have htrans1 : ∀ t, ((pathSeg γ ga gb).trans (pathSeg γ gb gc)) t ∈ W₁ := fun t => by
              simp only [Path.trans_apply]; split_ifs; exact hab1 _; exact hbc1 _
            refine evalEdge_homotopic_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ htrans1 hac1 ?_
            have hJ_mem : ∀ p : J, γ p.1 ∈ W₁ := fun p => by
              obtain ⟨s, hs⟩ := segParam_sub_mem p.2.1 le_rfl p.2.2 0
              have hsp : segParam p.1 p.1 0 = p.1 := by ext; simp [segParam]
              rw [hsp] at hs
              simpa [hs] using h1 s
            let γJ : C(J, W₁) :=
              ⟨fun p => ⟨γ p.1, hJ_mem p⟩, (γ.continuous.comp continuous_subtype_val).subtype_mk _⟩
            have hp1 : p1.map γJ.continuous =
                liftPathSub (hx := (pathSeg γ ga gb).source ▸ hab1 0)
                  (hy := (pathSeg γ gb gc).target ▸ hbc1 1)
                  ((pathSeg γ ga gb).trans (pathSeg γ gb gc)) htrans1 := by
              ext t; simp [p1, liftPathSub, pathSeg, γJ, Path.trans_apply]; split_ifs <;> rfl
            have hp2 : p2.map γJ.continuous =
                liftPathSub (hx := (pathSeg γ ga gb).source ▸ hab1 0)
                  (hy := (pathSeg γ gb gc).target ▸ hbc1 1)
                  (pathSeg γ ga gc) hac1 := by
              ext t; rfl
            change Path.Homotopic (liftPathSub ((pathSeg γ ga gb).trans (pathSeg γ gb gc)) htrans1)
              (liftPathSub (pathSeg γ ga gc) hac1)
            rw [← hp1, ← hp2]
            exact hpJ.map γJ
      have hMstep := hstep M le_rfl
      have hmul_eq : (k + 1) * M = k * M + M := by ring
      have he1 : gridPt (N * M) hNM (k * M) (Nat.mul_le_mul_right M hkle) = gridPt N hN k hkle :=
        gridPt_mul N M hN hM k hkle
      have he2 : gridPt (N * M) hNM (k * M + M) (by nlinarith) = gridPt N hN (k + 1) hk := by
        have := gridPt_mul N M hN hM (k + 1) hk
        simpa [hmul_eq] using this
      calc
        gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ (N * M) hNM ((k + 1) * M)
            (Nat.mul_le_mul_right M hk)
          = gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ (N * M) hNM (k * M + M)
              (by nlinarith) := by congr 1
        _ = evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
              (pathSeg γ (gridPt (N * M) hNM (k * M) (Nat.mul_le_mul_right M hkle))
                (gridPt (N * M) hNM (k * M + M) (by nlinarith))) *
            gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ (N * M) hNM (k * M)
              (Nat.mul_le_mul_right M hkle) := hMstep
        _ = evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
              (pathSeg γ (gridPt N hN k hkle) (gridPt N hN (k + 1) hk)) *
            gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N hN k hkle := by
          rw [ih hkle]
          congr 1
          have hcongr : ∀ {a a' b b' : UI} (ha : a = a') (hb : b = b'),
              evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (pathSeg γ a b) =
              evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (pathSeg γ a' b') := by
            intro a a' b b' ha hb; subst ha; subst hb; rfl
          exact hcongr he1 he2
  exact haux N le_rfl

private lemma gridProd_eq_of_isFine
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {x y : Z} (γ : Path x y) {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h1 : IsFine W₀ W₁ γ N₁ hN₁) (h2 : IsFine W₀ W₁ γ N₂ hN₂) :
    gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N₁ hN₁ =
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N₂ hN₂ := by
  have hc1 := gridProd_mul_eq hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ γ hN₁ hN₂ h1
  have hc2 := gridProd_mul_eq hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ γ hN₂ hN₁ h2
  have hcomm := gridProd_congr_N hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ
    (Nat.mul_comm N₁ N₂) (Nat.mul_pos hN₁ hN₂) (Nat.mul_pos hN₂ hN₁)
  exact hc1.symm.trans (hcomm.trans hc2)

private lemma gridProd_homotopic
    (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    {γ₀ γ₁ : Path b₀ b₀} (hF : Path.Homotopic γ₀ γ₁)
    {N₀ N₁ : ℕ} (hN₀ : 0 < N₀) (hN₁ : 0 < N₁)
    (hf₀ : IsFine W₀ W₁ γ₀ N₀ hN₀) (hf₁ : IsFine W₀ W₁ γ₁ N₁ hN₁) :
    gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ₀ N₀ hN₀ =
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ₁ N₁ hN₁ := by
  obtain ⟨F⟩ := hF
  obtain ⟨N, hN, hgrid⟩ := exists_grid_unitInterval_prod hW₀ hW₁ hcov F.toContinuousMap
  let row : ∀ (i : ℕ), i ≤ N → Path b₀ b₀ := fun i hi =>
    { toFun := fun t => F (gridPt N hN i hi, t)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      source' := (F.prop' (gridPt N hN i hi) 0 (Or.inl rfl)).trans γ₀.source
      target' := (F.prop' (gridPt N hN i hi) 1 (Or.inr rfl)).trans γ₀.target }
  have hrow0 : row 0 (Nat.zero_le N) = γ₀ := by
    ext t; simp [row, gridPt_zero, F.apply_zero]
  have hrowN : row N le_rfl = γ₁ := by
    ext t; simp [row, gridPt_self, F.apply_one]
  have hfine0 : IsFine W₀ W₁ γ₀ N hN := fun j hj => by
    rcases hgrid 0 hN j hj with h0 | h1
    · left; intro t
      have ht := h0 (0, t)
      have h00 : segParam (gridPt N hN 0 (le_of_lt hN)) (gridPt N hN 1 hN) 0 = 0 := by
        ext; simp [segParam, gridPt_zero]
      change F (segParam (gridPt N hN 0 (le_of_lt hN)) (gridPt N hN 1 hN) 0,
        segParam (gridPt N hN j (le_of_lt hj)) (gridPt N hN (j + 1) hj) t) ∈ W₀ at ht
      rw [h00, F.apply_zero] at ht
      exact ht
    · right; intro t
      have ht := h1 (0, t)
      have h00 : segParam (gridPt N hN 0 (le_of_lt hN)) (gridPt N hN 1 hN) 0 = 0 := by
        ext; simp [segParam, gridPt_zero]
      change F (segParam (gridPt N hN 0 (le_of_lt hN)) (gridPt N hN 1 hN) 0,
        segParam (gridPt N hN j (le_of_lt hj)) (gridPt N hN (j + 1) hj) t) ∈ W₁ at ht
      rw [h00, F.apply_zero] at ht
      exact ht
  have hfine1 : IsFine W₀ W₁ γ₁ N hN := fun j hj => by
    have hN1 : N - 1 < N := Nat.sub_lt hN zero_lt_one
    have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel hN
    rcases hgrid (N - 1) hN1 j hj with h0 | h1
    · left; intro t
      have ht := h0 (1, t)
      have h11 : segParam (gridPt N hN (N - 1) (le_of_lt hN1)) (gridPt N hN (N - 1 + 1) hN1) 1 = 1 := by
        ext; simp [segParam, gridPt, hsucc, ne_of_gt (Nat.cast_pos.mpr hN)]
      change F (segParam (gridPt N hN (N - 1) (le_of_lt hN1)) (gridPt N hN (N - 1 + 1) hN1) 1,
        segParam (gridPt N hN j (le_of_lt hj)) (gridPt N hN (j + 1) hj) t) ∈ W₀ at ht
      rw [h11, F.apply_one] at ht
      exact ht
    · right; intro t
      have ht := h1 (1, t)
      have h11 : segParam (gridPt N hN (N - 1) (le_of_lt hN1)) (gridPt N hN (N - 1 + 1) hN1) 1 = 1 := by
        ext; simp [segParam, gridPt, hsucc, ne_of_gt (Nat.cast_pos.mpr hN)]
      change F (segParam (gridPt N hN (N - 1) (le_of_lt hN1)) (gridPt N hN (N - 1 + 1) hN1) 1,
        segParam (gridPt N hN j (le_of_lt hj)) (gridPt N hN (j + 1) hj) t) ∈ W₁ at ht
      rw [h11, F.apply_one] at ht
      exact ht
  have hstepRow : ∀ (i : ℕ) (hi : i < N),
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row i (le_of_lt hi)) N hN =
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row (i + 1) hi) N hN := by
    intro i hi
    let vert : ∀ (j : ℕ) (hj : j ≤ N),
        Path (F (gridPt N hN i (le_of_lt hi), gridPt N hN j hj))
             (F (gridPt N hN (i + 1) hi, gridPt N hN j hj)) := fun j hj =>
      { toFun := fun s => F (segParam (gridPt N hN i (le_of_lt hi)) (gridPt N hN (i + 1) hi) s,
          gridPt N hN j hj)
        continuous_toFun := F.continuous.comp ((continuous_segParam _ _).prodMk continuous_const)
        source' := by simp [segParam]
        target' := by simp [segParam] }
    have hcast_eval : ∀ {x y x' y' : Z} (p : Path x y) (hx : x' = x) (hy : y' = y),
        evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (p.cast hx hy) =
        evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ p := by
      intro x y x' y' p hx hy; cases hx; cases hy; rfl
    have hinv : ∀ (j : ℕ) (hj : j ≤ N),
        evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (vert j hj) *
          gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row i (le_of_lt hi)) N hN j hj =
        gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row (i + 1) hi) N hN j hj *
          evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (vert 0 (Nat.zero_le N)) := by
      intro j
      induction j with
      | zero => intro _; simp [gridProdAux]
      | succ j ih =>
        intro hj
        have hjlt : j < N := hj
        have hjle : j ≤ N := le_of_lt hjlt
        let cell : C(UI × UI, Z) :=
          ⟨fun p => F (segParam (gridPt N hN i (le_of_lt hi)) (gridPt N hN (i + 1) hi) p.1,
              segParam (gridPt N hN j hjle) (gridPt N hN (j + 1) hj) p.2),
           F.continuous.comp (((continuous_segParam _ _).comp continuous_fst).prodMk
             ((continuous_segParam _ _).comp continuous_snd))⟩
        have hsq := evalEdge_square hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ cell (hgrid i hi j hjlt)
        have hbot_eq :
            ({ toFun := fun t => cell (0, t)
               continuous_toFun := cell.continuous.comp (continuous_const.prodMk continuous_id)
               source' := rfl
               target' := rfl } : Path (cell (0, 0)) (cell (0, 1))) =
            (pathSeg (row i (le_of_lt hi)) (gridPt N hN j hjle) (gridPt N hN (j + 1) hj)).cast
              (by simp [cell, row, segParam_zero])
              (by simp [cell, row, segParam_zero, segParam_one]) := by
          ext t; simp [cell, row, pathSeg, idPath, segParam_zero]
        have htop_eq :
            ({ toFun := fun t => cell (1, t)
               continuous_toFun := cell.continuous.comp (continuous_const.prodMk continuous_id)
               source' := rfl
               target' := rfl } : Path (cell (1, 0)) (cell (1, 1))) =
            (pathSeg (row (i + 1) hi) (gridPt N hN j hjle) (gridPt N hN (j + 1) hj)).cast
              (by simp [cell, row, segParam_zero, segParam_one])
              (by simp [cell, row, segParam_one]) := by
          ext t; simp [cell, row, pathSeg, idPath, segParam_one]
        have hleft_eq :
            ({ toFun := fun s => cell (s, 0)
               continuous_toFun := cell.continuous.comp (continuous_id.prodMk continuous_const)
               source' := rfl
               target' := rfl } : Path (cell (0, 0)) (cell (1, 0))) =
            (vert j hjle).cast
              (by simp [cell, segParam_zero])
              (by simp [cell, segParam_zero, segParam_one]) := by
          ext s; simp [cell, vert, segParam_zero]
        have hright_eq :
            ({ toFun := fun s => cell (s, 1)
               continuous_toFun := cell.continuous.comp (continuous_id.prodMk continuous_const)
               source' := rfl
               target' := rfl } : Path (cell (0, 1)) (cell (1, 1))) =
            (vert (j + 1) hj).cast
              (by simp [cell, segParam_zero, segParam_one])
              (by simp [cell, segParam_one]) := by
          ext s; simp [cell, vert, segParam_one]
        dsimp only at hsq
        rw [hbot_eq, htop_eq, hleft_eq, hright_eq,
            hcast_eval, hcast_eval, hcast_eval, hcast_eval] at hsq
        unfold gridProdAux
        calc
          evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (vert (j + 1) hj) *
            (evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
              (pathSeg (row i (le_of_lt hi)) (gridPt N hN j hjle) (gridPt N hN (j + 1) hj)) *
              gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row i (le_of_lt hi)) N hN j hjle)
            = (evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (vert (j + 1) hj) *
                evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
                  (pathSeg (row i (le_of_lt hi)) (gridPt N hN j hjle) (gridPt N hN (j + 1) hj))) *
              gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row i (le_of_lt hi)) N hN j hjle :=
            (mul_assoc _ _ _).symm
          _ = (evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
                (pathSeg (row (i + 1) hi) (gridPt N hN j hjle) (gridPt N hN (j + 1) hj)) *
                evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (vert j hjle)) *
              gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row i (le_of_lt hi)) N hN j hjle := by
            rw [hsq]
          _ = evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
                (pathSeg (row (i + 1) hi) (gridPt N hN j hjle) (gridPt N hN (j + 1) hj)) *
              (evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (vert j hjle) *
                gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row i (le_of_lt hi)) N hN j hjle) :=
            mul_assoc _ _ _
          _ = evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
                (pathSeg (row (i + 1) hi) (gridPt N hN j hjle) (gridPt N hN (j + 1) hj)) *
              (gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row (i + 1) hi) N hN j hjle *
                evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (vert 0 (Nat.zero_le N))) := by
            rw [ih hjle]
          _ = (evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
                (pathSeg (row (i + 1) hi) (gridPt N hN j hjle) (gridPt N hN (j + 1) hj)) *
                gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row (i + 1) hi) N hN j hjle) *
              evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (vert 0 (Nat.zero_le N)) :=
            (mul_assoc _ _ _).symm
    have hNinv := hinv N le_rfl
    have hv0 : vert 0 (Nat.zero_le N) = (Path.refl b₀).cast
        (by rw [gridPt_zero]; exact (F.prop' _ 0 (Or.inl rfl)).trans γ₀.source)
        (by rw [gridPt_zero]; exact (F.prop' _ 0 (Or.inl rfl)).trans γ₀.source) := by
      ext s
      simp only [vert, gridPt_zero, Path.cast_coe, Path.refl_apply]
      exact (F.prop' _ 0 (Or.inl rfl)).trans γ₀.source
    have hvN : vert N le_rfl = (Path.refl b₀).cast
        (by rw [gridPt_self]; exact (F.prop' _ 1 (Or.inr rfl)).trans γ₀.target)
        (by rw [gridPt_self]; exact (F.prop' _ 1 (Or.inr rfl)).trans γ₀.target) := by
      ext s
      simp only [vert, gridPt_self, Path.cast_coe, Path.refl_apply]
      exact (F.prop' _ 1 (Or.inr rfl)).trans γ₀.target
    rw [hv0, hvN, hcast_eval, hcast_eval,
        evalEdge_refl hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁, one_mul, mul_one] at hNinv
    exact hNinv
  have hall : ∀ (i : ℕ) (hi : i ≤ N),
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row 0 (Nat.zero_le N)) N hN =
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (row i hi) N hN := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; exact (ih (le_of_lt hi)).trans (hstepRow i hi)
  have hmid := hall N le_rfl
  rw [hrow0, hrowN] at hmid
  exact (gridProd_eq_of_isFine hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ γ₀ hN₀ hN hf₀ hfine0).trans
    (hmid.trans
      (gridProd_eq_of_isFine hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ γ₁ hN hN₁ hfine1 hf₁))

private lemma gridProd_trans_double
    (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H)
    (γ₁ γ₂ : Path b₀ b₀) {N : ℕ} (hN : 0 < N) :
    gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (γ₁.trans γ₂) (N + N) (Nat.add_pos_left hN N) =
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ₂ N hN *
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ₁ N hN := by
  have h2N : 0 < N + N := Nat.add_pos_left hN N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcast_eval : ∀ {x y x' y' : Z} (p : Path x y) (hx : x' = x) (hy : y' = y),
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (p.cast hx hy) =
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ p := by
    intro x y x' y' p hx hy; cases hx; cases hy; rfl
  have hfirst_seg : ∀ (k : ℕ) (hk : k < N),
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
        (pathSeg (γ₁.trans γ₂) (gridPt (N + N) h2N k (by omega)) (gridPt (N + N) h2N (k + 1) (by omega))) =
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
        (pathSeg γ₁ (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk)) := by
    intro k hk
    have hval : ∀ t : UI,
        (γ₁.trans γ₂) (segParam (gridPt (N + N) h2N k (by omega))
          (gridPt (N + N) h2N (k + 1) (by omega)) t) =
        γ₁ (segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t) := by
      intro t
      have hle : (segParam (gridPt (N + N) h2N k (by omega))
          (gridPt (N + N) h2N (k + 1) (by omega)) t : ℝ) ≤ 1 / 2 := by
        simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
        have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
        have h2 : (N : ℝ) + (N : ℝ) = 2 * (N : ℝ) := by ring
        rw [h2]
        have : (1 - (t : ℝ)) * ((k : ℝ) / (2 * (N : ℝ))) +
            (t : ℝ) * (((k : ℝ) + 1) / (2 * (N : ℝ))) =
            ((k : ℝ) + (t : ℝ)) / (2 * (N : ℝ)) := by field_simp [ne_of_gt hNpos]; ring
        rw [this, div_le_iff₀ (by positivity)]
        nlinarith [t.2.2]
      rw [Path.trans_apply, dif_pos hle]
      congr 1; ext
      simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
      field_simp [ne_of_gt hNpos]; ring
    have heq : pathSeg (γ₁.trans γ₂) (gridPt (N + N) h2N k (by omega))
        (gridPt (N + N) h2N (k + 1) (by omega)) =
        (pathSeg γ₁ (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk)).cast
          (by simpa [pathSeg, idPath, segParam] using hval 0)
          (by simpa [pathSeg, idPath, segParam] using hval 1) := by
      ext t; exact hval t
    rw [heq, hcast_eval]
  have hsecond_seg : ∀ (k : ℕ) (hk : k < N),
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
        (pathSeg (γ₁.trans γ₂) (gridPt (N + N) h2N (N + k) (by omega))
          (gridPt (N + N) h2N (N + k + 1) (by omega))) =
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁
        (pathSeg γ₂ (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk)) := by
    intro k hk
    have hval : ∀ t : UI,
        (γ₁.trans γ₂) (segParam (gridPt (N + N) h2N (N + k) (by omega))
          (gridPt (N + N) h2N (N + k + 1) (by omega)) t) =
        γ₂ (segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t) := by
      intro t
      have hge : (1 : ℝ) / 2 ≤ (segParam (gridPt (N + N) h2N (N + k) (by omega))
          (gridPt (N + N) h2N (N + k + 1) (by omega)) t : ℝ) := by
        simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
        have h2 : (N : ℝ) + (N : ℝ) = 2 * (N : ℝ) := by ring
        rw [h2]
        have : (1 - (t : ℝ)) * (((N : ℝ) + (k : ℝ)) / (2 * (N : ℝ))) +
            (t : ℝ) * (((N : ℝ) + (k : ℝ) + 1) / (2 * (N : ℝ))) =
            ((N : ℝ) + (k : ℝ) + (t : ℝ)) / (2 * (N : ℝ)) := by field_simp [ne_of_gt hNpos]; ring
        rw [this, le_div_iff₀ (by positivity)]
        nlinarith [t.2.1, Nat.cast_nonneg (α := ℝ) k]
      rw [Path.trans_apply]
      split_ifs with hle
      · have heqhalf : (segParam (gridPt (N + N) h2N (N + k) (by omega))
            (gridPt (N + N) h2N (N + k + 1) (by omega)) t : ℝ) = 1 / 2 := le_antisymm hle hge
        have harg1 : (⟨2 * (segParam (gridPt (N + N) h2N (N + k) (by omega))
            (gridPt (N + N) h2N (N + k + 1) (by omega)) t : ℝ), by linarith [t.2.1],
            by linarith⟩ : UI) = 1 := by ext; simp [heqhalf]
        have harg2 : segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t = 0 := by
          ext
          have hcalc : (segParam (gridPt (N + N) h2N (N + k) (by omega))
              (gridPt (N + N) h2N (N + k + 1) (by omega)) t : ℝ) =
              ((N : ℝ) + (k : ℝ) + (t : ℝ)) / (2 * (N : ℝ)) := by
            simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
            field_simp [ne_of_gt hNpos]; ring
          rw [hcalc] at heqhalf
          have hkt : (k : ℝ) + (t : ℝ) = 0 := by
            have := (div_eq_iff (by positivity : (2 * (N : ℝ)) ≠ 0)).mp heqhalf
            linarith
          simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
          have : (1 - (t : ℝ)) * ((k : ℝ) / (N : ℝ)) + (t : ℝ) * (((k : ℝ) + 1) / (N : ℝ)) =
              ((k : ℝ) + (t : ℝ)) / (N : ℝ) := by field_simp [ne_of_gt hNpos]; ring
          rw [this, hkt]; simp
        rw [harg1, harg2, γ₁.target, γ₂.source]
      · congr 1; ext
        simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
        field_simp [ne_of_gt hNpos]; ring
    have heq : pathSeg (γ₁.trans γ₂) (gridPt (N + N) h2N (N + k) (by omega))
        (gridPt (N + N) h2N (N + k + 1) (by omega)) =
        (pathSeg γ₂ (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk)).cast
          (by simpa [pathSeg, idPath, segParam] using hval 0)
          (by simpa [pathSeg, idPath, segParam] using hval 1) := by
      ext t; exact hval t
    rw [heq, hcast_eval]
  have h1 : ∀ (k : ℕ) (hk : k ≤ N),
      gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (γ₁.trans γ₂) (N + N) h2N k (by omega) =
      gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ₁ N hN k hk := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      unfold gridProdAux
      rw [hfirst_seg k hk, ih (le_of_lt hk)]
  have h2 : ∀ (k : ℕ) (hk : k ≤ N),
      gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (γ₁.trans γ₂) (N + N) h2N (N + k) (by omega) =
      gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ₂ N hN k hk *
      gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ₁ N hN N le_rfl := by
    intro k; induction k with
    | zero =>
      intro _
      simp only [Nat.add_zero, gridProdAux, one_mul]
      exact h1 N le_rfl
    | succ k ih =>
      intro hk
      change gridProdAux hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (γ₁.trans γ₂) (N + N) h2N
          ((N + k) + 1) _ = _
      rw [gridProdAux_succ hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (γ₁.trans γ₂) (N + N) h2N (N + k),
          gridProdAux_succ hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ₂ N hN k,
          hsecond_seg k hk, ih (le_of_lt hk), mul_assoc]
  exact h2 N le_rfl

private noncomputable def seifertVanKampen_lift
    (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H) :
    FundamentalGroup Z b₀ →* H := by
  let evalLoop : Path b₀ b₀ → H := fun γ =>
    let ex := exists_subdiv_unitInterval hW₀ hW₁ hcov γ.toContinuousMap
    gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ ex.choose ex.choose_spec.choose
  have heval_eq : ∀ (γ : Path b₀ b₀) {N : ℕ} (hN : 0 < N), IsFine W₀ W₁ γ N hN →
      evalLoop γ = gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ N hN := by
    intro γ N hN hf
    let ex := exists_subdiv_unitInterval hW₀ hW₁ hcov γ.toContinuousMap
    exact gridProd_eq_of_isFine hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ γ
      ex.choose_spec.choose hN ex.choose_spec.choose_spec hf
  let toFunQ : FundamentalGroup Z b₀ → H :=
    Quotient.lift evalLoop fun γ₀ γ₁ h => by
      let ex0 := exists_subdiv_unitInterval hW₀ hW₁ hcov γ₀.toContinuousMap
      let ex1 := exists_subdiv_unitInterval hW₀ hW₁ hcov γ₁.toContinuousMap
      exact gridProd_homotopic hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ h
        ex0.choose_spec.choose ex1.choose_spec.choose
        ex0.choose_spec.choose_spec ex1.choose_spec.choose_spec
  refine
    { toFun := toFunQ
      map_one' := by
        change evalLoop (Path.refl b₀) = 1
        have hf : IsFine W₀ W₁ (Path.refl b₀) 1 Nat.one_pos := fun k hk => by
          left; intro t; exact hb₀.1
        rw [heval_eq _ Nat.one_pos hf]
        have hseg : pathSeg (Path.refl b₀) (gridPt 1 Nat.one_pos 0 (Nat.zero_le 1))
            (gridPt 1 Nat.one_pos 1 le_rfl) = Path.refl b₀ := by
          ext t; rfl
        simp only [gridProd, gridProdAux, hseg, mul_one]
        exact evalEdge_refl hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ b₀
      map_mul' := fun p q => by
        refine Quotient.inductionOn₂' p q fun γ₁ γ₂ => ?_
        change evalLoop (γ₂.trans γ₁) = evalLoop γ₁ * evalLoop γ₂
        obtain ⟨N₁, hN₁, hf₁⟩ := exists_subdiv_unitInterval hW₀ hW₁ hcov γ₁.toContinuousMap
        obtain ⟨N₂, hN₂, hf₂⟩ := exists_subdiv_unitInterval hW₀ hW₁ hcov γ₂.toContinuousMap
        let N := N₁ * N₂
        have hN : 0 < N := Nat.mul_pos hN₁ hN₂
        have hf1' : IsFine W₀ W₁ γ₁ N hN := fun k hk => by
          have hk1 : k / N₂ < N₁ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hsub : ∀ t : UI, ∃ s : UI,
              segParam (gridPt N₁ hN₁ (k / N₂) (le_of_lt hk1))
                (gridPt N₁ hN₁ (k / N₂ + 1) hk1) s =
              segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t := fun t => by
            apply segParam_sub_mem
            · rw [← gridPt_mul N₁ N₂ hN₁ hN₂ (k / N₂) (le_of_lt hk1)]
              exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.div_mul_le_self k N₂))
                (Nat.cast_nonneg _)
            · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
                (Nat.cast_nonneg _)
            · rw [← gridPt_mul N₁ N₂ hN₁ hN₂ (k / N₂ + 1) hk1]
              have : k + 1 ≤ (k / N₂ + 1) * N₂ := by
                have hlt := Nat.lt_div_mul_add hN₂ (a := k)
                nlinarith
              exact div_le_div_of_nonneg_right (Nat.cast_le.mpr this) (Nat.cast_nonneg _)
          rcases hf₁ (k / N₂) hk1 with h0 | h1
          · left; intro t; obtain ⟨s, hs⟩ := hsub t; simpa [hs] using h0 s
          · right; intro t; obtain ⟨s, hs⟩ := hsub t; simpa [hs] using h1 s
        have hf2' : IsFine W₀ W₁ γ₂ N hN := fun k hk => by
          have hk2 : k / N₁ < N₂ := Nat.div_lt_of_lt_mul hk
          have hk2succ : (k / N₁ + 1) * N₁ ≤ N := by
            dsimp only [N]
            rw [Nat.mul_comm N₁ N₂]
            exact Nat.mul_le_mul_right N₁ hk2
          have hk2le : k / N₁ * N₁ ≤ N :=
            le_trans (Nat.mul_le_mul_right N₁ (Nat.le_succ _)) hk2succ
          have hsub : ∀ t : UI, ∃ s : UI,
              segParam (gridPt N₂ hN₂ (k / N₁) (le_of_lt hk2))
                (gridPt N₂ hN₂ (k / N₁ + 1) hk2) s =
              segParam (gridPt N hN k (le_of_lt hk)) (gridPt N hN (k + 1) hk) t := fun t => by
            apply segParam_sub_mem
            · have hmul : gridPt N hN (k / N₁ * N₁) hk2le =
                  gridPt N₂ hN₂ (k / N₁) (le_of_lt hk2) := by
                ext; simp only [gridPt, N, Nat.cast_mul]
                field_simp [ne_of_gt (Nat.cast_pos.mpr hN₁), ne_of_gt (Nat.cast_pos.mpr hN₂)]
              rw [← hmul]
              exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.div_mul_le_self k N₁))
                (Nat.cast_nonneg _)
            · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k))
                (Nat.cast_nonneg _)
            · have hmul : gridPt N hN ((k / N₁ + 1) * N₁) hk2succ =
                  gridPt N₂ hN₂ (k / N₁ + 1) hk2 := by
                ext; simp only [gridPt, N, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
                field_simp [ne_of_gt (Nat.cast_pos.mpr hN₁), ne_of_gt (Nat.cast_pos.mpr hN₂)]
              rw [← hmul]
              have : k + 1 ≤ (k / N₁ + 1) * N₁ := by
                have hlt := Nat.lt_div_mul_add hN₁ (a := k)
                nlinarith
              exact div_le_div_of_nonneg_right (Nat.cast_le.mpr this) (Nat.cast_nonneg _)
          rcases hf₂ (k / N₁) hk2 with h0 | h1
          · left; intro t; obtain ⟨s, hs⟩ := hsub t; simpa [hs] using h0 s
          · right; intro t; obtain ⟨s, hs⟩ := hsub t; simpa [hs] using h1 s
        have hf12 : IsFine W₀ W₁ (γ₂.trans γ₁) (N + N) (Nat.add_pos_left hN N) := fun k hk => by
          have h2N := Nat.add_pos_left hN N
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          by_cases hkN : k < N
          · have hval : ∀ t : UI,
                (γ₂.trans γ₁) (segParam (gridPt (N + N) h2N k (le_of_lt hk))
                  (gridPt (N + N) h2N (k + 1) hk) t) =
                γ₂ (segParam (gridPt N hN k (le_of_lt hkN)) (gridPt N hN (k + 1) hkN) t) := by
              intro t
              have hle : (segParam (gridPt (N + N) h2N k (le_of_lt hk))
                  (gridPt (N + N) h2N (k + 1) hk) t : ℝ) ≤ 1 / 2 := by
                simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
                have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
                have h2 : (N : ℝ) + (N : ℝ) = 2 * (N : ℝ) := by ring
                rw [h2]
                have : (1 - (t : ℝ)) * ((k : ℝ) / (2 * (N : ℝ))) +
                    (t : ℝ) * (((k : ℝ) + 1) / (2 * (N : ℝ))) =
                    ((k : ℝ) + (t : ℝ)) / (2 * (N : ℝ)) := by field_simp [ne_of_gt hNpos]; ring
                rw [this, div_le_iff₀ (by positivity)]
                nlinarith [t.2.2]
              rw [Path.trans_apply, dif_pos hle]
              congr 1; ext; simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
              field_simp [ne_of_gt hNpos]; ring
            rcases hf2' k hkN with h0 | h1
            · left; intro t; rw [hval t]; exact h0 t
            · right; intro t; rw [hval t]; exact h1 t
          · have hk' : k - N < N := by omega
            have hval : ∀ t : UI,
                (γ₂.trans γ₁) (segParam (gridPt (N + N) h2N k (le_of_lt hk))
                  (gridPt (N + N) h2N (k + 1) hk) t) =
                γ₁ (segParam (gridPt N hN (k - N) (le_of_lt hk'))
                  (gridPt N hN (k - N + 1) hk') t) := by
              intro t
              have hge : (1 : ℝ) / 2 ≤ (segParam (gridPt (N + N) h2N k (le_of_lt hk))
                  (gridPt (N + N) h2N (k + 1) hk) t : ℝ) := by
                simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
                have hkge : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_lt.mp hkN)
                have h2 : (N : ℝ) + (N : ℝ) = 2 * (N : ℝ) := by ring
                rw [h2]
                have : (1 - (t : ℝ)) * ((k : ℝ) / (2 * (N : ℝ))) +
                    (t : ℝ) * (((k : ℝ) + 1) / (2 * (N : ℝ))) =
                    ((k : ℝ) + (t : ℝ)) / (2 * (N : ℝ)) := by field_simp [ne_of_gt hNpos]; ring
                rw [this, le_div_iff₀ (by positivity)]
                nlinarith [t.2.1]
              rw [Path.trans_apply]
              split_ifs with hle
              · have heqhalf : (segParam (gridPt (N + N) h2N k (le_of_lt hk))
                    (gridPt (N + N) h2N (k + 1) hk) t : ℝ) = 1 / 2 := le_antisymm hle hge
                have harg1 : (⟨2 * (segParam (gridPt (N + N) h2N k (le_of_lt hk))
                    (gridPt (N + N) h2N (k + 1) hk) t : ℝ), by linarith [t.2.1],
                    by linarith⟩ : UI) = 1 := by ext; simp [heqhalf]
                have harg2 : segParam (gridPt N hN (k - N) (le_of_lt hk'))
                    (gridPt N hN (k - N + 1) hk') t = 0 := by
                  ext
                  have hcalc : (segParam (gridPt (N + N) h2N k (le_of_lt hk))
                      (gridPt (N + N) h2N (k + 1) hk) t : ℝ) =
                      ((k : ℝ) + (t : ℝ)) / (2 * (N : ℝ)) := by
                    simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one]
                    field_simp [ne_of_gt hNpos]; ring
                  rw [hcalc] at heqhalf
                  have hkt : (k : ℝ) + (t : ℝ) = (N : ℝ) := by
                    have := (div_eq_iff (by positivity : (2 * (N : ℝ)) ≠ 0)).mp heqhalf
                    linarith
                  have hksub : ((k - N : ℕ) : ℝ) = (k : ℝ) - (N : ℝ) :=
                    Nat.cast_sub (not_lt.mp hkN)
                  simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one, hksub]
                  have hnum : (k : ℝ) - (N : ℝ) + (t : ℝ) = 0 := by linarith [hkt]
                  have : (1 - (t : ℝ)) * (((k : ℝ) - (N : ℝ)) / (N : ℝ)) +
                      (t : ℝ) * (((k : ℝ) - (N : ℝ) + 1) / (N : ℝ)) =
                      ((k : ℝ) - (N : ℝ) + (t : ℝ)) / (N : ℝ) := by
                    field_simp [ne_of_gt hNpos]; ring
                  rw [this, hnum, zero_div]; rfl
                rw [harg1, harg2, γ₂.target, γ₁.source]
              · congr 1; ext
                have hksub : ((k - N : ℕ) : ℝ) = (k : ℝ) - (N : ℝ) :=
                  Nat.cast_sub (not_lt.mp hkN)
                simp only [segParam, gridPt, Nat.cast_add, Nat.cast_one, hksub]
                field_simp [ne_of_gt hNpos]; ring
            rcases hf1' (k - N) hk' with h0 | h1
            · left; intro t; rw [hval t]; exact h0 t
            · right; intro t; rw [hval t]; exact h1 t
        rw [heval_eq (γ₂.trans γ₁) (Nat.add_pos_left hN N) hf12,
            heval_eq γ₁ hN hf1', heval_eq γ₂ hN hf2']
        exact gridProd_trans_double hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ γ₂ γ₁ hN }

private lemma seifertVanKampen_lift_comp_left
    (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H) :
    (seifertVanKampen_lift hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁).comp
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.1⟩ : W₀)) = φ₀ := by
  ext p
  refine Quotient.inductionOn' p fun γ => ?_
  change (seifertVanKampen_lift hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁)
    (mkFG (γ.map continuous_subtype_val)) = φ₀ (mkFG γ)
  have hf : IsFine W₀ W₁ (γ.map continuous_subtype_val) 1 Nat.one_pos := fun k hk => by
    left; intro t; exact (γ _).2
  have heq : (seifertVanKampen_lift hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁)
      (mkFG (γ.map continuous_subtype_val)) =
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (γ.map continuous_subtype_val) 1 Nat.one_pos := by
    unfold seifertVanKampen_lift
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, mkFG]
    let ex := exists_subdiv_unitInterval hW₀ hW₁ hcov (γ.map continuous_subtype_val).toContinuousMap
    exact gridProd_eq_of_isFine hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁
      (γ.map continuous_subtype_val) ex.choose_spec.choose Nat.one_pos
      ex.choose_spec.choose_spec hf
  rw [heq]
  simp only [gridProd, gridProdAux, mul_one]
  have hseg : pathSeg (γ.map continuous_subtype_val)
      (gridPt 1 Nat.one_pos 0 (Nat.zero_le 1)) (gridPt 1 Nat.one_pos 1 le_rfl) =
      (γ.map continuous_subtype_val).cast
        (by rw [gridPt_zero]; exact (γ.map continuous_subtype_val).source)
        (by rw [gridPt_self]; exact (γ.map continuous_subtype_val).target) := by
    ext t; simp [pathSeg, idPath, segParam, gridPt_zero, gridPt_self]
  have hcast_eval : ∀ {x y x' y' : Z} (q : Path x y) (hx : x' = x) (hy : y' = y),
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (q.cast hx hy) =
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ q := by
    intro x y x' y' q hx hy; cases hx; cases hy; rfl
  rw [hseg, hcast_eval,
      evalEdge_eq_left hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (γ.map continuous_subtype_val)
        (fun t => (γ t).2)]
  congr 1
  rw [mkFG_eq_iff]
  have hcl : closedLoopLeft hcov hb₀ hconn₀ hconn₁ hconn01 (γ.map continuous_subtype_val)
      (fun t => (γ t).2) =
      ((Path.refl (⟨b₀, hb₀.1⟩ : W₀)).trans γ).trans (Path.refl (⟨b₀, hb₀.1⟩ : W₀)).symm := by
    ext t
    dsimp only [closedLoopLeft, liftPathSub, Path.coe_mk_mk]
    simp only [Path.trans_apply, Path.symm_apply, anchorPath_base, Path.refl_apply, Path.map_coe,
      Function.comp_apply]
    split_ifs <;> rfl
  rw [hcl]
  exact ((Path.Homotopic.refl_trans γ).hcomp (Path.Homotopic.refl _)).trans
    (Path.Homotopic.trans_refl γ)

private lemma seifertVanKampen_lift_comp_right
    (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    (φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* H)
    (φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* H) :
    (seifertVanKampen_lift hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁).comp
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨b₀, hb₀.2⟩ : W₁)) = φ₁ := by
  ext p
  refine Quotient.inductionOn' p fun γ => ?_
  change (seifertVanKampen_lift hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁)
    (mkFG (γ.map continuous_subtype_val)) = φ₁ (mkFG γ)
  have hf : IsFine W₀ W₁ (γ.map continuous_subtype_val) 1 Nat.one_pos := fun k hk => by
    right; intro t; exact (γ _).2
  have heq : (seifertVanKampen_lift hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁)
      (mkFG (γ.map continuous_subtype_val)) =
      gridProd hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (γ.map continuous_subtype_val) 1 Nat.one_pos := by
    unfold seifertVanKampen_lift
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, mkFG]
    let ex := exists_subdiv_unitInterval hW₀ hW₁ hcov (γ.map continuous_subtype_val).toContinuousMap
    exact gridProd_eq_of_isFine hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁
      (γ.map continuous_subtype_val) ex.choose_spec.choose Nat.one_pos
      ex.choose_spec.choose_spec hf
  rw [heq]
  simp only [gridProd, gridProdAux, mul_one]
  have hseg : pathSeg (γ.map continuous_subtype_val)
      (gridPt 1 Nat.one_pos 0 (Nat.zero_le 1)) (gridPt 1 Nat.one_pos 1 le_rfl) =
      (γ.map continuous_subtype_val).cast
        (by rw [gridPt_zero]; exact (γ.map continuous_subtype_val).source)
        (by rw [gridPt_self]; exact (γ.map continuous_subtype_val).target) := by
    ext t; simp [pathSeg, idPath, segParam, gridPt_zero, gridPt_self]
  have hcast_eval : ∀ {x y x' y' : Z} (q : Path x y) (hx : x' = x) (hy : y' = y),
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ (q.cast hx hy) =
      evalEdge hcov hb₀ hconn₀ hconn₁ hconn01 φ₀ φ₁ q := by
    intro x y x' y' q hx hy; cases hx; cases hy; rfl
  rw [hseg, hcast_eval,
      evalEdge_eq_right hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁ (γ.map continuous_subtype_val)
        (fun t => (γ t).2)]
  congr 1
  rw [mkFG_eq_iff]
  have hcl : closedLoopRight hcov hb₀ hconn₀ hconn₁ hconn01 (γ.map continuous_subtype_val)
      (fun t => (γ t).2) =
      ((Path.refl (⟨b₀, hb₀.2⟩ : W₁)).trans γ).trans (Path.refl (⟨b₀, hb₀.2⟩ : W₁)).symm := by
    ext t
    dsimp only [closedLoopRight, liftPathSub, Path.coe_mk_mk]
    simp only [Path.trans_apply, Path.symm_apply, anchorPath_base, Path.refl_apply, Path.map_coe,
      Function.comp_apply]
    split_ifs <;> rfl
  rw [hcl]
  exact ((Path.Homotopic.refl_trans γ).hcomp (Path.Homotopic.refl _)).trans
    (Path.Homotopic.trans_refl γ)

end SVKLift

private noncomputable def seifertVanKampen_freeGroup
    (hW₀ : IsOpen W₀) (hW₁ : IsOpen W₁) (hcov : W₀ ∪ W₁ = Set.univ) (hb₀ : b₀ ∈ W₀ ∩ W₁)
    (hconn₀ : IsPathConnected W₀) (hconn₁ : IsPathConnected W₁)
    (hconn01 : IsPathConnected (W₀ ∩ W₁))
    (hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁))
    {m : ℕ}
    (e₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ ≃* FreeGroup (Fin (m + 1)))
    (e₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ ≃* FreeGroup (Fin 1)) :
    FundamentalGroup Z b₀ ≃* FreeGroup (Fin (m + 2)) := by
  let i₀ : C(W₀, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let i₁ : C(W₁, Z) := ⟨Subtype.val, continuous_subtype_val⟩
  let φ₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ →* FreeGroup (Fin (m + 2)) :=
    (FreeGroup.lift fun j : Fin (m + 1) => FreeGroup.of j.castSucc).comp e₀.toMonoidHom
  let φ₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ →* FreeGroup (Fin (m + 2)) :=
    (FreeGroup.lift fun _ : Fin 1 => FreeGroup.of (Fin.last (m + 1))).comp e₁.toMonoidHom
  let toF : FundamentalGroup Z b₀ →* FreeGroup (Fin (m + 2)) :=
    seifertVanKampen_lift hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁
  let fromF : FreeGroup (Fin (m + 2)) →* FundamentalGroup Z b₀ :=
    FreeGroup.lift (Fin.lastCases
      (FundamentalGroup.map i₁ ⟨b₀, hb₀.2⟩ (e₁.symm (FreeGroup.of 0)))
      (fun j => FundamentalGroup.map i₀ ⟨b₀, hb₀.1⟩ (e₀.symm (FreeGroup.of j))))
  have hcomp0 : toF.comp (FundamentalGroup.map i₀ ⟨b₀, hb₀.1⟩) = φ₀ :=
    seifertVanKampen_lift_comp_left hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁
  have hcomp1 : toF.comp (FundamentalGroup.map i₁ ⟨b₀, hb₀.2⟩) = φ₁ :=
    seifertVanKampen_lift_comp_right hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 φ₀ φ₁
  have hright : toF.comp fromF = MonoidHom.id (FreeGroup (Fin (m + 2))) := by
    apply FreeGroup.ext_hom
    refine Fin.lastCases ?_ ?_
    · change toF (fromF (FreeGroup.of (Fin.last (m + 1)))) = FreeGroup.of (Fin.last (m + 1))
      have hfrom : fromF (FreeGroup.of (Fin.last (m + 1))) =
          FundamentalGroup.map i₁ ⟨b₀, hb₀.2⟩ (e₁.symm (FreeGroup.of 0)) := by
        simp [fromF]
      rw [hfrom]
      have h := DFunLike.congr_fun hcomp1 (e₁.symm (FreeGroup.of 0))
      simpa only [MonoidHom.comp_apply, φ₁, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, FreeGroup.lift_apply_of] using h
    · intro j
      change toF (fromF (FreeGroup.of j.castSucc)) = FreeGroup.of j.castSucc
      have hfrom : fromF (FreeGroup.of j.castSucc) =
          FundamentalGroup.map i₀ ⟨b₀, hb₀.1⟩ (e₀.symm (FreeGroup.of j)) := by
        simp [fromF]
      rw [hfrom]
      have h := DFunLike.congr_fun hcomp0 (e₀.symm (FreeGroup.of j))
      simpa only [MonoidHom.comp_apply, φ₀, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply, FreeGroup.lift_apply_of] using h
  have hleft : fromF.comp toF = MonoidHom.id (FundamentalGroup Z b₀) := by
    apply monoidHom_eq_of_two_open hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01
    · rw [MonoidHom.comp_assoc, hcomp0, MonoidHom.id_comp]
      have h : (fromF.comp (FreeGroup.lift fun j : Fin (m + 1) => FreeGroup.of j.castSucc)) =
          (FundamentalGroup.map i₀ ⟨b₀, hb₀.1⟩).comp e₀.symm.toMonoidHom := by
        apply FreeGroup.ext_hom
        intro j
        simp [fromF]
      ext x
      have hx := DFunLike.congr_fun h (e₀ x)
      simpa only [MonoidHom.comp_apply, φ₀, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply] using hx
    · rw [MonoidHom.comp_assoc, hcomp1, MonoidHom.id_comp]
      have h : (fromF.comp (FreeGroup.lift fun _ : Fin 1 => FreeGroup.of (Fin.last (m + 1)))) =
          (FundamentalGroup.map i₁ ⟨b₀, hb₀.2⟩).comp e₁.symm.toMonoidHom := by
        apply FreeGroup.ext_hom
        intro j
        rw [Fin.eq_zero j]
        simp [fromF]
      ext x
      have hx := DFunLike.congr_fun h (e₁ x)
      simpa only [MonoidHom.comp_apply, φ₁, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply] using hx
  exact
    { toFun := toF
      invFun := fromF
      left_inv := fun g => DFunLike.congr_fun hleft g
      right_inv := fun w => DFunLike.congr_fun hright w
      map_mul' := toF.map_mul }

end TwoOpenCharts

/-! ### Part 4: `π₁(S²) = 1`, `π₁(Q1) = 1`, `π₁(YSet a) ≃* π₁(VSet a)`, Path-Connectedness -/

private theorem pathConnectedSpace_CStar : PathConnectedSpace CStar := by
  refine ⟨⟨cstarOne⟩, fun z w => ?_⟩
  have hto1 : ∀ u : CStar, Joined cstarOne u := fun u => by
    refine ⟨{ toFun := fun t => ⟨Complex.exp ((t : ℝ) * Complex.log u.1), Complex.exp_ne_zero _⟩
              continuous_toFun := Continuous.subtype_mk
                (Complex.continuous_exp.comp
                  ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)) _
              source' := by ext; simp [cstarOne]
              target' := by ext; simp [Complex.exp_log u.2] }⟩
  exact (hto1 z).symm.trans (hto1 w)

private abbrev S2 := { x : Fin 3 → ℝ // x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 }

private theorem simplyConnectedSpace_S2 : SimplyConnectedSpace S2 := by
  let W₀ : Set S2 := { x : S2 | x.1 2 ≠ 1 }
  let W₁ : Set S2 := { x : S2 | x.1 2 ≠ -1 }
  have hW₀ : IsOpen W₀ :=
    isOpen_ne.preimage ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)
  have hW₁ : IsOpen W₁ :=
    isOpen_ne.preimage ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)
  have hcov : W₀ ∪ W₁ = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, W₀, W₁, Set.mem_ofPred_eq]
    by_cases h : x.1 2 = 1
    · right; linarith
    · left; exact h
  let b₀ : S2 := ⟨![1, 0, 0], by simp⟩
  have hb₀ : b₀ ∈ W₀ ∩ W₁ := ⟨by simp [W₀, b₀], by simp [W₁, b₀]⟩
  let stereo : W₀ ≃ₜ ℝ × ℝ :=
    { toFun := fun x => (x.1.1 0 / (1 - x.1.1 2), x.1.1 1 / (1 - x.1.1 2))
      invFun := fun p =>
        let D : ℝ := p.1 ^ 2 + p.2 ^ 2 + 1
        have hD : D ≠ 0 := by positivity
        ⟨⟨![2 * p.1 / D, 2 * p.2 / D, (p.1 ^ 2 + p.2 ^ 2 - 1) / D], by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          dsimp only [D]
          field_simp [hD]; ring⟩, by
          show (p.1 ^ 2 + p.2 ^ 2 - 1) / D ≠ 1
          intro heq
          have := (div_eq_iff hD).mp heq
          dsimp only [D] at this; linarith⟩
      left_inv := fun x => by
        have hne : 1 - x.1.1 2 ≠ 0 := sub_ne_zero.mpr x.2.symm
        have hx := x.1.2
        have hD : (x.1.1 0 / (1 - x.1.1 2)) ^ 2 + (x.1.1 1 / (1 - x.1.1 2)) ^ 2 + 1 =
            2 / (1 - x.1.1 2) := by
          field_simp [hne]; nlinarith [hx]
        apply Subtype.ext; apply Subtype.ext; ext j
        fin_cases j
        · show 2 * (x.1.1 0 / (1 - x.1.1 2)) /
              ((x.1.1 0 / (1 - x.1.1 2)) ^ 2 + (x.1.1 1 / (1 - x.1.1 2)) ^ 2 + 1) = x.1.1 0
          rw [hD]; field_simp [hne]
        · show 2 * (x.1.1 1 / (1 - x.1.1 2)) /
              ((x.1.1 0 / (1 - x.1.1 2)) ^ 2 + (x.1.1 1 / (1 - x.1.1 2)) ^ 2 + 1) = x.1.1 1
          rw [hD]; field_simp [hne]
        · show ((x.1.1 0 / (1 - x.1.1 2)) ^ 2 + (x.1.1 1 / (1 - x.1.1 2)) ^ 2 - 1) /
              ((x.1.1 0 / (1 - x.1.1 2)) ^ 2 + (x.1.1 1 / (1 - x.1.1 2)) ^ 2 + 1) = x.1.1 2
          have hnum : (x.1.1 0 / (1 - x.1.1 2)) ^ 2 + (x.1.1 1 / (1 - x.1.1 2)) ^ 2 - 1 =
              2 * x.1.1 2 / (1 - x.1.1 2) := by
            field_simp [hne]; nlinarith [hx]
          rw [hnum, hD]; field_simp [hne]
      right_inv := fun p => by
        let D : ℝ := p.1 ^ 2 + p.2 ^ 2 + 1
        have hD : D ≠ 0 := by positivity
        have h1sub : 1 - (p.1 ^ 2 + p.2 ^ 2 - 1) / D = 2 / D := by
          dsimp only [D]; field_simp [hD]; ring
        apply Prod.ext
        · show (2 * p.1 / D) / (1 - (p.1 ^ 2 + p.2 ^ 2 - 1) / D) = p.1
          rw [h1sub]; field_simp [hD]
        · show (2 * p.2 / D) / (1 - (p.1 ^ 2 + p.2 ^ 2 - 1) / D) = p.2
          rw [h1sub]; field_simp [hD]
      continuous_toFun := by
        have hx0 : Continuous fun x : W₀ => x.1.1 0 :=
          (continuous_apply (0 : Fin 3)).comp (continuous_subtype_val.comp continuous_subtype_val)
        have hx1 : Continuous fun x : W₀ => x.1.1 1 :=
          (continuous_apply (1 : Fin 3)).comp (continuous_subtype_val.comp continuous_subtype_val)
        have hden : Continuous fun x : W₀ => 1 - x.1.1 2 :=
          continuous_const.sub
            ((continuous_apply (2 : Fin 3)).comp (continuous_subtype_val.comp continuous_subtype_val))
        have hne : ∀ x : W₀, 1 - x.1.1 2 ≠ 0 := fun x => sub_ne_zero.mpr x.2.symm
        exact (hx0.div hden hne).prodMk (hx1.div hden hne)
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
        have hD : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 + 1 := by fun_prop
        have hne : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 + 1 ≠ 0 := fun p => by positivity
        fin_cases j
        · exact (continuous_const.mul continuous_fst).div hD hne
        · exact (continuous_const.mul continuous_snd).div hD hne
        · exact (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sub continuous_const).div hD hne }
  let flip : S2 ≃ₜ S2 :=
    { toFun := fun x => ⟨fun j => if j = 2 then -x.1 2 else x.1 j, by
        simpa [neg_sq] using x.2⟩
      invFun := fun x => ⟨fun j => if j = 2 then -x.1 2 else x.1 j, by
        simpa [neg_sq] using x.2⟩
      left_inv := fun x => by ext j; fin_cases j <;> simp
      right_inv := fun x => by ext j; fin_cases j <;> simp
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        fin_cases j
        · exact (continuous_apply (0 : Fin 3)).comp continuous_subtype_val
        · exact (continuous_apply (1 : Fin 3)).comp continuous_subtype_val
        · exact ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).neg
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        fin_cases j
        · exact (continuous_apply (0 : Fin 3)).comp continuous_subtype_val
        · exact (continuous_apply (1 : Fin 3)).comp continuous_subtype_val
        · exact ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).neg }
  let e10 : W₁ ≃ₜ W₀ :=
    { toFun := fun x => ⟨flip x.1, by
        show -x.1.1 2 ≠ 1
        intro h; exact x.2 (by linarith)⟩
      invFun := fun x => ⟨flip x.1, by
        show -x.1.1 2 ≠ -1
        intro h; exact x.2 (by linarith)⟩
      left_inv := fun x => Subtype.ext (flip.left_inv x.1)
      right_inv := fun x => Subtype.ext (flip.right_inv x.1)
      continuous_toFun := (flip.continuous.comp continuous_subtype_val).subtype_mk (fun x => by
        show -x.1.1 2 ≠ 1
        intro h; exact x.2 (by linarith))
      continuous_invFun := (flip.continuous.comp continuous_subtype_val).subtype_mk (fun x => by
        show -x.1.1 2 ≠ -1
        intro h; exact x.2 (by linarith)) }
  have hscR2 : SimplyConnectedSpace (ℝ × ℝ) := by
    have hc : ContractibleSpace (Set.univ : Set (ℝ × ℝ)) :=
      convex_univ.contractibleSpace ⟨(0, 0), trivial⟩
    have hscU : SimplyConnectedSpace (Set.univ : Set (ℝ × ℝ)) :=
      SimplyConnectedSpace.ofContractible _
    exact (Homeomorph.Set.univ (ℝ × ℝ)).symm.toHomotopyEquiv.simplyConnectedSpace
  have hsc₀ : SimplyConnectedSpace W₀ := stereo.toHomotopyEquiv.simplyConnectedSpace
  have hsc₁ : SimplyConnectedSpace W₁ := (e10.trans stereo).toHomotopyEquiv.simplyConnectedSpace
  have hconn01 : IsPathConnected (W₀ ∩ W₁) := by
    rw [isPathConnected_iff_pathConnectedSpace]
    have : PathConnectedSpace CStar := pathConnectedSpace_CStar
    let e01 : ↥(W₀ ∩ W₁) ≃ₜ CStar :=
      { toFun := fun x =>
          let p := stereo ⟨x.1, x.2.1⟩
          ⟨⟨p.1, p.2⟩, by
            intro h0
            have hp1 : p.1 = 0 := congrArg Complex.re h0
            have hp2 : p.2 = 0 := congrArg Complex.im h0
            have hne : 1 - x.1.1 2 ≠ 0 := sub_ne_zero.mpr x.2.1.symm
            have hx0 : x.1.1 0 = 0 := (div_eq_zero_iff.mp hp1).resolve_right hne
            have hx1 : x.1.1 1 = 0 := (div_eq_zero_iff.mp hp2).resolve_right hne
            have hx2sq : x.1.1 2 ^ 2 = 1 := by nlinarith [x.1.2, hx0, hx1]
            rcases sq_eq_one_iff.mp hx2sq with h1 | hm1
            · exact x.2.1 h1
            · exact x.2.2 hm1⟩
        invFun := fun z =>
          let w := stereo.symm (z.1.re, z.1.im)
          ⟨w.1, w.2, by
            show (z.1.re ^ 2 + z.1.im ^ 2 - 1) / (z.1.re ^ 2 + z.1.im ^ 2 + 1) ≠ -1
            have hD : z.1.re ^ 2 + z.1.im ^ 2 + 1 ≠ 0 := by positivity
            intro heq
            have h := (div_eq_iff hD).mp heq
            have hzero : z.1.re ^ 2 + z.1.im ^ 2 = 0 := by linarith
            have hr : z.1.re = 0 := by nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im]
            have hi : z.1.im = 0 := by nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im]
            exact z.2 (Complex.ext hr hi)⟩
        left_inv := fun x => by
          apply Subtype.ext
          show (stereo.symm (stereo ⟨x.1, x.2.1⟩)).1 = x.1
          exact congrArg Subtype.val (stereo.left_inv ⟨x.1, x.2.1⟩)
        right_inv := fun z => by
          apply Subtype.ext
          have := stereo.right_inv (z.1.re, z.1.im)
          apply Complex.ext
          · exact congrArg Prod.fst this
          · exact congrArg Prod.snd this
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have hs : Continuous fun x : ↥(W₀ ∩ W₁) => stereo ⟨x.1, x.2.1⟩ :=
            stereo.continuous.comp (continuous_subtype_val.subtype_mk fun x => x.2.1)
          exact continuous_complex_mk (continuous_fst.comp hs) (continuous_snd.comp hs)
        continuous_invFun := by
          have hs : Continuous fun z : CStar => stereo.symm (z.1.re, z.1.im) :=
            stereo.symm.continuous.comp
              ((Complex.continuous_re.comp continuous_subtype_val).prodMk
                (Complex.continuous_im.comp continuous_subtype_val))
          exact (continuous_subtype_val.comp hs).subtype_mk _ }
    exact e01.symm.surjective.pathConnectedSpace e01.symm.continuous
  exact simplyConnectedSpace_of_two_simplyConnected_open hW₀ hW₁ hcov hb₀ hsc₀ hsc₁ hconn01

private abbrev Q1 := { v : Fin 3 → ℂ // v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 }

private lemma Q1_re_im (v : Q1) :
    ((v.1 0).re ^ 2 + (v.1 1).re ^ 2 + (v.1 2).re ^ 2) -
      ((v.1 0).im ^ 2 + (v.1 1).im ^ 2 + (v.1 2).im ^ 2) = 1 ∧
    (v.1 0).re * (v.1 0).im + (v.1 1).re * (v.1 1).im + (v.1 2).re * (v.1 2).im = 0 := by
  have hre := congrArg Complex.re v.2
  have him := congrArg Complex.im v.2
  simp only [Complex.add_re, Complex.add_im, sq, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im] at hre him
  constructor <;> linarith

private theorem simplyConnectedSpace_Q1 : SimplyConnectedSpace Q1 := by
  have : SimplyConnectedSpace S2 := simplyConnectedSpace_S2
  let nx : Q1 → ℝ := fun v => (v.1 0).re ^ 2 + (v.1 1).re ^ 2 + (v.1 2).re ^ 2
  let ny : Q1 → ℝ := fun v => (v.1 0).im ^ 2 + (v.1 1).im ^ 2 + (v.1 2).im ^ 2
  have hnx_pos : ∀ v : Q1, 0 < nx v := fun v => by
    have h := (Q1_re_im v).1
    have hny : 0 ≤ ny v := by positivity
    dsimp [nx, ny] at *; linarith
  have hnx_cont : Continuous nx := by
    dsimp [nx]
    have h0 : Continuous fun v : Q1 => (v.1 0).re :=
      Complex.continuous_re.comp ((continuous_apply (0 : Fin 3)).comp continuous_subtype_val)
    have h1 : Continuous fun v : Q1 => (v.1 1).re :=
      Complex.continuous_re.comp ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val)
    have h2 : Continuous fun v : Q1 => (v.1 2).re :=
      Complex.continuous_re.comp ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)
    fun_prop
  have hny_cont : Continuous ny := by
    dsimp [ny]
    have h0 : Continuous fun v : Q1 => (v.1 0).im :=
      Complex.continuous_im.comp ((continuous_apply (0 : Fin 3)).comp continuous_subtype_val)
    have h1 : Continuous fun v : Q1 => (v.1 1).im :=
      Complex.continuous_im.comp ((continuous_apply (1 : Fin 3)).comp continuous_subtype_val)
    have h2 : Continuous fun v : Q1 => (v.1 2).im :=
      Complex.continuous_im.comp ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)
    fun_prop
  let toS2 : C(Q1, S2) :=
    ⟨fun v => ⟨fun i => (v.1 i).re / Real.sqrt (nx v), by
      have hsq : Real.sqrt (nx v) ^ 2 = nx v := Real.sq_sqrt (le_of_lt (hnx_pos v))
      have hne : Real.sqrt (nx v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hnx_pos v))
      have : ((v.1 0).re / Real.sqrt (nx v)) ^ 2 + ((v.1 1).re / Real.sqrt (nx v)) ^ 2 +
          ((v.1 2).re / Real.sqrt (nx v)) ^ 2 = nx v / Real.sqrt (nx v) ^ 2 := by
        dsimp [nx]; field_simp [hne]
      rw [this, hsq, div_self (ne_of_gt (hnx_pos v))]⟩,
     by
       refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
       exact (Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val)).div
         (Real.continuous_sqrt.comp hnx_cont)
         (fun v => ne_of_gt (Real.sqrt_pos.mpr (hnx_pos v)))⟩
  let fromS2 : C(S2, Q1) :=
    ⟨fun u => ⟨fun i => (u.1 i : ℂ), by
      have hu : ((u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast u.2
      simpa using hu⟩,
     by
       refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
       exact Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_subtype_val)⟩
  let heq : ContinuousMap.HomotopyEquiv Q1 S2 :=
    { toFun := toS2
      invFun := fromS2
      left_inv := by
        refine ⟨{
          toContinuousMap := ⟨fun p =>
            let t : ℝ := p.1
            let v : Q1 := p.2
            let c : ℝ := Real.sqrt (1 + t ^ 2 * ny v) / Real.sqrt (nx v)
            ⟨fun i => ⟨c * (v.1 i).re, t * (v.1 i).im⟩, by
              apply Complex.ext
              · simp only [Complex.add_re, sq, Complex.mul_re, Complex.one_re]
                have hcsq : c ^ 2 * nx v = 1 + t ^ 2 * ny v := by
                  have h1 : 0 ≤ 1 + t ^ 2 * ny v := by
                    have : 0 ≤ ny v := by positivity
                    positivity
                  dsimp only [c]
                  rw [div_pow, Real.sq_sqrt h1, Real.sq_sqrt (le_of_lt (hnx_pos v)),
                    div_mul_cancel₀ _ (ne_of_gt (hnx_pos v))]
                dsimp only [nx, ny] at hcsq
                nlinarith [hcsq]
              · simp only [Complex.add_im, sq, Complex.mul_im, Complex.one_im]
                have him := (Q1_re_im v).2
                linear_combination 2 * c * t * him⟩, ?_⟩
          map_zero_left := ?_
          map_one_left := ?_
        }⟩
        · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
          have hc : Continuous fun p : UI × Q1 =>
              Real.sqrt (1 + ((p.1 : ℝ) ^ 2) * ny p.2) / Real.sqrt (nx p.2) := by
            refine (Real.continuous_sqrt.comp ?_).div
              (Real.continuous_sqrt.comp (hnx_cont.comp continuous_snd))
              (fun p => ne_of_gt (Real.sqrt_pos.mpr (hnx_pos p.2)))
            exact continuous_const.add
              (((continuous_subtype_val.comp continuous_fst).pow 2).mul
                (hny_cont.comp continuous_snd))
          have hre : Continuous fun p : UI × Q1 =>
              (Real.sqrt (1 + ((p.1 : ℝ) ^ 2) * ny p.2) / Real.sqrt (nx p.2)) * (p.2.1 i).re :=
            hc.mul (Complex.continuous_re.comp
              ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
          have him : Continuous fun p : UI × Q1 => (p.1 : ℝ) * (p.2.1 i).im :=
            (continuous_subtype_val.comp continuous_fst).mul
              (Complex.continuous_im.comp
                ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
          exact continuous_complex_mk hre him
        · intro v
          apply Subtype.ext; funext i; apply Complex.ext
          · dsimp only [fromS2, toS2, ContinuousMap.coe_mk, ContinuousMap.comp_apply]
            rw [Complex.ofReal_re]
            have h0 : ((0 : UI) : ℝ) = 0 := rfl
            rw [h0]
            simp only [zero_pow two_ne_zero, zero_mul, add_zero, Real.sqrt_one]
            ring
          · simp [fromS2, toS2]
        · intro v
          have h1 : 1 + ny v = nx v := by
            have := (Q1_re_im v).1; dsimp only [nx, ny] at *; linarith
          apply Subtype.ext; funext i; apply Complex.ext
          · simp [h1, div_self (ne_of_gt (Real.sqrt_pos.mpr (hnx_pos v)))]
          · simp
      right_inv := by
        have hcomp : toS2.comp fromS2 = ContinuousMap.id S2 := by
          ext u i
          change (u.1 i) / Real.sqrt (nx (fromS2 u)) = u.1 i
          have hnxu : nx (fromS2 u) = 1 := by simpa [nx, fromS2] using u.2
          rw [hnxu]; simp
        rw [hcomp] }
  exact heq.simplyConnectedSpace

private def PunctPlane {m : ℕ} (p : Fin m → ℝ) : Set ℂ :=
  { z : ℂ | ∀ i : Fin m, z ≠ (p i : ℂ) }

private theorem pathConnectedSpace_puncturedPlane {m : ℕ} (p : Fin m → ℝ) :
    PathConnectedSpace (PunctPlane p) := by
  let R : ℝ := 1 + ∑ i : Fin m, |p i|
  have hR_lt : ∀ i : Fin m, -R < p i := fun i => by
    have hle : |p i| ≤ ∑ j : Fin m, |p j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (p j)) (Finset.mem_univ i)
    have hneg : -|p i| ≤ p i := neg_abs_le (p i)
    dsimp [R]; linarith
  let base : PunctPlane p := ⟨((-R : ℝ) : ℂ), fun i heq => by
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re] at hre
    linarith [hR_lt i]⟩
  refine ⟨⟨base⟩, fun z w => ?_⟩
  have htoBase : ∀ u : PunctPlane p, Joined u base := fun u => by
    let sgn : ℝ := if 0 ≤ u.1.im then 1 else -1
    have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
    let u1 : PunctPlane p := ⟨⟨u.1.re, sgn⟩, fun i heq => by
      have him := congrArg Complex.im heq
      simp only [Complex.ofReal_im] at him
      exact hsgn_ne him⟩
    let u2 : PunctPlane p := ⟨⟨-R, sgn⟩, fun i heq => by
      have him := congrArg Complex.im heq
      simp only [Complex.ofReal_im] at him
      exact hsgn_ne him⟩
    have j1 : Joined u u1 := by
      refine ⟨{ toFun := fun t => ⟨⟨u.1.re, (1 - (t : ℝ)) * u.1.im + (t : ℝ) * sgn⟩,
                  fun i heq => by
                    by_cases ht : (t : ℝ) = 0
                    · apply u.2 i
                      have : (⟨u.1.re, (1 - (t : ℝ)) * u.1.im + (t : ℝ) * sgn⟩ : ℂ) = u.1 := by
                        apply Complex.ext <;> simp [ht]
                      exact this ▸ heq
                    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
                      have him := congrArg Complex.im heq
                      simp only [Complex.ofReal_im] at him
                      dsimp [sgn] at him
                      split_ifs at him with huim
                      · nlinarith [t.2.2]
                      · nlinarith [t.2.2, not_le.mp huim]⟩
                continuous_toFun := Continuous.subtype_mk (by
                  have him : Continuous fun t : UI => (1 - (t : ℝ)) * u.1.im + (t : ℝ) * sgn := by
                    fun_prop
                  exact continuous_complex_mk continuous_const him) _
                source' := by apply Subtype.ext; apply Complex.ext <;> simp
                target' := by apply Subtype.ext; apply Complex.ext <;> simp [u1] }⟩
    have j2 : Joined u1 u2 := by
      refine ⟨{ toFun := fun t => ⟨⟨(1 - (t : ℝ)) * u.1.re + (t : ℝ) * (-R), sgn⟩,
                  fun i heq => by
                    have him := congrArg Complex.im heq
                    simp only [Complex.ofReal_im] at him
                    exact hsgn_ne him⟩
                continuous_toFun := Continuous.subtype_mk (by
                  have hre : Continuous fun t : UI => (1 - (t : ℝ)) * u.1.re + (t : ℝ) * (-R) := by
                    fun_prop
                  exact continuous_complex_mk hre continuous_const) _
                source' := by apply Subtype.ext; apply Complex.ext <;> simp [u1]
                target' := by apply Subtype.ext; apply Complex.ext <;> simp [u2] }⟩
    have j3 : Joined u2 base := by
      refine ⟨{ toFun := fun t => ⟨⟨-R, (1 - (t : ℝ)) * sgn⟩,
                  fun i heq => by
                    have hre := congrArg Complex.re heq
                    simp only [Complex.ofReal_re] at hre
                    linarith [hR_lt i]⟩
                continuous_toFun := Continuous.subtype_mk (by
                  have him : Continuous fun t : UI => (1 - (t : ℝ)) * sgn := by fun_prop
                  exact continuous_complex_mk continuous_const him) _
                source' := by apply Subtype.ext; apply Complex.ext <;> simp [u2]
                target' := by apply Subtype.ext; apply Complex.ext <;> simp [base] }⟩
    exact (j1.trans j2).trans j3
  exact (htoBase z).trans (htoBase w).symm

private theorem pathConnectedSpace_VSet {k : ℕ} (a : Fin k → ℝ) :
    PathConnectedSpace (VSet a) := by
  let p : Fin (k + 1) → ℝ := Fin.cons 0 a
  have hEq : VSet a = PunctPlane p := by
    ext z
    simp only [VSet, PunctPlane, Set.mem_ofPred_eq, Fin.forall_fin_succ, p,
      Fin.cons_zero, Fin.cons_succ, Complex.ofReal_zero]
  let e : VSet a ≃ₜ PunctPlane p := Homeomorph.setCongr hEq
  have : PathConnectedSpace (PunctPlane p) := pathConnectedSpace_puncturedPlane p
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

private noncomputable def fundamentalGroup_YSet_mulEquiv {k : ℕ} (a : Fin k → ℝ)
    (ha : ∀ i : Fin k, 0 < a i) :
    let v₀ : VSet a := ⟨-1, by
      refine ⟨by norm_num, fun i h => ?_⟩
      have hre := congrArg Complex.re h
      simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
      linarith [ha i]⟩
    let y₀ : YSet a := ⟨![Complex.I, 0, 0], by
      show (![Complex.I, 0, 0] : Fin 3 → ℂ) 0 ^ 2 + (![Complex.I, 0, 0] : Fin 3 → ℂ) 1 ^ 2 +
        (![Complex.I, 0, 0] : Fin 3 → ℂ) 2 ^ 2 ∈ VSet a
      have h : (![Complex.I, 0, 0] : Fin 3 → ℂ) 0 ^ 2 + (![Complex.I, 0, 0] : Fin 3 → ℂ) 1 ^ 2 +
          (![Complex.I, 0, 0] : Fin 3 → ℂ) 2 ^ 2 = -1 := by simp
      rw [h]; exact v₀.2⟩
    FundamentalGroup (YSet a) y₀ ≃* FundamentalGroup (VSet a) v₀ := by
  intro v₀ y₀
  let Qmap : C(YSet a, VSet a) :=
    ⟨fun w => ⟨w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2, w.2⟩,
     Continuous.subtype_mk (by
       have h0 : Continuous fun w : YSet a => w.1 0 :=
         (continuous_apply (0 : Fin 3)).comp continuous_subtype_val
       have h1 : Continuous fun w : YSet a => w.1 1 :=
         (continuous_apply (1 : Fin 3)).comp continuous_subtype_val
       have h2 : Continuous fun w : YSet a => w.1 2 :=
         (continuous_apply (2 : Fin 3)).comp continuous_subtype_val
       exact ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)) _⟩
  have hQ0 : Qmap y₀ = v₀ := by ext; simp [Qmap, y₀, v₀]
  let Φ : FundamentalGroup (YSet a) y₀ →* FundamentalGroup (VSet a) v₀ :=
    FundamentalGroup.mapOfEq Qmap hQ0
  have cov : IsCoveringMap (fun z : CStar => (⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩ : CStar)) :=
    isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  let cstarI : CStar := ⟨Complex.I, Complex.I_ne_zero⟩
  have hsurj : Function.Surjective Φ := by
    intro q
    refine Quotient.inductionOn' q fun δ => ?_
    let δC : C(UI, CStar) :=
      ⟨fun t => ⟨(δ t).1, (δ t).2.1⟩,
       (continuous_subtype_val.comp δ.continuous).subtype_mk fun t => (δ t).2.1⟩
    have hδ0 : δC 0 = ⟨cstarI.1 ^ 2, pow_ne_zero 2 cstarI.2⟩ := by
      ext; simp [δC, δ.source, v₀, cstarI]
    let r : C(UI, CStar) := cov.liftPath δC cstarI hδ0
    have hr0 : r 0 = cstarI := cov.liftPath_zero δC cstarI hδ0
    have hr_sq : ∀ t : UI, (r t).1 ^ 2 = (δ t).1 := fun t =>
      congrArg Subtype.val (congrFun (cov.liftPath_lifts δC cstarI hδ0) t)
    have hr1_sq : (r 1).1 ^ 2 = Complex.I ^ 2 := by
      rw [hr_sq 1, δ.target]; simp [v₀]
    have hσ_exists : ∃ σ : C(UI, Q1), (σ 0).1 = ![1, 0, 0] ∧
        (∀ j : Fin 3, (r 1).1 * (σ 1).1 j = y₀.1 j) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr1_sq with hpos | hneg
      · refine ⟨ContinuousMap.const UI ⟨![1, 0, 0], by simp⟩, rfl, fun j => ?_⟩
        fin_cases j <;> simp [hpos, y₀]
      · refine ⟨⟨fun t => ⟨fun j =>
            if j = 0 then (Real.cos (Real.pi * (t : ℝ)) : ℂ)
            else if j = 1 then (Real.sin (Real.pi * (t : ℝ)) : ℂ)
            else 0, by
            show (Real.cos (Real.pi * (t : ℝ)) : ℂ) ^ 2 +
                (Real.sin (Real.pi * (t : ℝ)) : ℂ) ^ 2 + 0 ^ 2 = 1
            rw [sq, sq, zero_pow two_ne_zero, add_zero]
            norm_cast
            simpa [sq] using Real.cos_sq_add_sin_sq (Real.pi * (t : ℝ))⟩,
          by
            refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
            fin_cases j
            · exact Complex.continuous_ofReal.comp
                (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))
            · exact Complex.continuous_ofReal.comp
                (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
            · exact continuous_const⟩, ?_, fun j => ?_⟩
        · ext j; fin_cases j <;> simp
        · fin_cases j <;> simp [hneg, y₀]
    obtain ⟨σ, hσ0, hσ1⟩ := hσ_exists
    let γ : Path y₀ y₀ :=
      { toFun := fun t => ⟨fun j => (r t).1 * (σ t).1 j, by
          have hsq : ((r t).1 * (σ t).1 0) ^ 2 + ((r t).1 * (σ t).1 1) ^ 2 +
              ((r t).1 * (σ t).1 2) ^ 2 = (δ t).1 := by
            calc
              ((r t).1 * (σ t).1 0) ^ 2 + ((r t).1 * (σ t).1 1) ^ 2 + ((r t).1 * (σ t).1 2) ^ 2
                = (r t).1 ^ 2 * ((σ t).1 0 ^ 2 + (σ t).1 1 ^ 2 + (σ t).1 2 ^ 2) := by ring
              _ = (δ t).1 * 1 := by rw [hr_sq t, (σ t).2]
              _ = (δ t).1 := mul_one _
          show ((r t).1 * (σ t).1 0) ^ 2 + ((r t).1 * (σ t).1 1) ^ 2 +
              ((r t).1 * (σ t).1 2) ^ 2 ∈ VSet a
          rw [hsq]
          exact (δ t).2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
          exact (continuous_subtype_val.comp r.continuous).mul
            ((continuous_apply j).comp (continuous_subtype_val.comp σ.continuous))
        source' := by
          apply Subtype.ext; ext j
          show (r 0).1 * (σ 0).1 j = y₀.1 j
          rw [hr0, hσ0]; fin_cases j <;> simp [cstarI, y₀]
        target' := by
          apply Subtype.ext; ext j
          show (r 1).1 * (σ 1).1 j = y₀.1 j
          exact hσ1 j }
    refine ⟨mkFG γ, ?_⟩
    change FundamentalGroup.mapOfEq Qmap hQ0 (mkFG γ) = mkFG δ
    rw [FundamentalGroup.mapOfEq_apply]
    change mkFG ((γ.map Qmap.continuous).cast hQ0.symm hQ0.symm) = mkFG δ
    congr 1
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Qmap, ContinuousMap.coe_mk, γ]
    calc
      ((r t).1 * (σ t).1 0) ^ 2 + ((r t).1 * (σ t).1 1) ^ 2 + ((r t).1 * (σ t).1 2) ^ 2
        = (r t).1 ^ 2 * ((σ t).1 0 ^ 2 + (σ t).1 1 ^ 2 + (σ t).1 2 ^ 2) := by ring
      _ = (δ t).1 * 1 := by rw [hr_sq t, (σ t).2]
      _ = (δ t).1 := mul_one _
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro p
    refine Quotient.inductionOn' p fun γ hp => ?_
    change FundamentalGroup.mapOfEq Qmap hQ0 (mkFG γ) = 1 at hp
    rw [FundamentalGroup.mapOfEq_apply] at hp
    have hhom : Path.Homotopic ((γ.map Qmap.continuous).cast hQ0.symm hQ0.symm) (Path.refl v₀) :=
      (mkFG_eq_iff _ _).mp hp
    obtain ⟨H⟩ := hhom
    let toCStar : C(VSet a, CStar) :=
      ⟨fun v => ⟨v.1, v.2.1⟩, continuous_subtype_val.subtype_mk fun v => v.2.1⟩
    let f₀C : C(UI, CStar) :=
      toCStar.comp ((γ.map Qmap.continuous).cast hQ0.symm hQ0.symm).toContinuousMap
    let f₁C : C(UI, CStar) := ContinuousMap.const UI ⟨-1, by norm_num⟩
    let HC : f₀C.HomotopyRel f₁C {0, 1} :=
      { toContinuousMap := toCStar.comp H.toContinuousMap
        map_zero_left := fun t => by simp [f₀C]
        map_one_left := fun t => by simp [f₁C, toCStar, v₀]
        prop' := fun s t ht => by
          change toCStar (H (s, t)) = f₀C t
          exact congrArg toCStar (H.prop s t ht) }
    have hf0 : f₀C 0 = ⟨cstarI.1 ^ 2, pow_ne_zero 2 cstarI.2⟩ := by
      ext; simp [f₀C, toCStar, Qmap, v₀, y₀, cstarI]
    let r₀ : C(UI, CStar) := cov.liftPath f₀C cstarI hf0
    let r₁ : C(UI, CStar) := ContinuousMap.const UI cstarI
    have hr₀_lifts : (fun z : CStar => (⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩ : CStar)) ∘ r₀ = f₀C :=
      cov.liftPath_lifts f₀C cstarI hf0
    have hr₁_lifts : (fun z : CStar => (⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩ : CStar)) ∘ r₁ = f₁C := by
      ext t; simp [r₁, f₁C, cstarI]
    let Hr : r₀.HomotopyRel r₁ {0, 1} :=
      cov.liftHomotopyRel HC ⟨0, Or.inl rfl, by simp [r₀, r₁, cov.liftPath_zero]⟩
        hr₀_lifts hr₁_lifts
    have hHr_sq : ∀ s t : UI, (Hr (s, t)).1 ^ 2 = (H (s, t)).1 := fun s t => by
      have h := congrFun (cov.liftHomotopy_lifts HC.toContinuousMap r₀
        (fun a => (HC.apply_zero a).trans (congrFun hr₀_lifts a).symm)) (s, t)
      exact congrArg Subtype.val h
    have hr₀_zero : r₀ 0 = cstarI := cov.liftPath_zero f₀C cstarI hf0
    have hr₀_one : r₀ 1 = cstarI := by
      have h1 : Hr (1, 1) = r₀ 1 := Hr.prop 1 1 (Or.inr rfl)
      rw [Hr.apply_one 1] at h1
      exact h1.symm
    have hHr_t0 : ∀ s : UI, Hr (s, 0) = cstarI := fun s =>
      (Hr.prop s 0 (Or.inl rfl)).trans hr₀_zero
    have hHr_t1 : ∀ s : UI, Hr (s, 1) = cstarI := fun s =>
      (Hr.prop s 1 (Or.inr rfl)).trans hr₀_one
    have hr₀_sq : ∀ t : UI, (r₀ t).1 ^ 2 = (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 + (γ t).1 2 ^ 2 := fun t => by
      have := congrArg Subtype.val (congrFun hr₀_lifts t)
      simpa [f₀C, toCStar, Qmap] using this
    let q0 : Q1 := ⟨![1, 0, 0], by simp⟩
    let β : Path q0 q0 :=
      { toFun := fun t => ⟨fun j => (r₀ t).1⁻¹ * (γ t).1 j, by
          calc
            ((r₀ t).1⁻¹ * (γ t).1 0) ^ 2 + ((r₀ t).1⁻¹ * (γ t).1 1) ^ 2 +
                ((r₀ t).1⁻¹ * (γ t).1 2) ^ 2
              = ((r₀ t).1 ^ 2)⁻¹ * ((γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 + (γ t).1 2 ^ 2) := by ring
            _ = ((r₀ t).1 ^ 2)⁻¹ * (r₀ t).1 ^ 2 := by rw [hr₀_sq t]
            _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (r₀ t).2)⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
          exact ((continuous_subtype_val.comp r₀.continuous).inv₀ fun t => (r₀ t).2).mul
            ((continuous_apply j).comp (continuous_subtype_val.comp γ.continuous))
        source' := by
          apply Subtype.ext; ext j
          show (r₀ 0).1⁻¹ * (γ 0).1 j = q0.1 j
          rw [hr₀_zero, γ.source]; fin_cases j <;> simp [cstarI, y₀, q0]
        target' := by
          apply Subtype.ext; ext j
          show (r₀ 1).1⁻¹ * (γ 1).1 j = q0.1 j
          rw [hr₀_one, γ.target]; fin_cases j <;> simp [cstarI, y₀, q0] }
    have : SimplyConnectedSpace Q1 := simplyConnectedSpace_Q1
    obtain ⟨G⟩ := SimplyConnectedSpace.paths_homotopic β (Path.refl q0)
    have hnull : Path.Homotopic γ (Path.refl y₀) := by
      refine ⟨{
        toContinuousMap := ⟨fun st => ⟨fun j => (Hr st).1 * (G st).1 j, by
          have hsq : ((Hr st).1 * (G st).1 0) ^ 2 + ((Hr st).1 * (G st).1 1) ^ 2 +
              ((Hr st).1 * (G st).1 2) ^ 2 = (H st).1 := by
            calc
              ((Hr st).1 * (G st).1 0) ^ 2 + ((Hr st).1 * (G st).1 1) ^ 2 +
                  ((Hr st).1 * (G st).1 2) ^ 2
                = (Hr st).1 ^ 2 * ((G st).1 0 ^ 2 + (G st).1 1 ^ 2 + (G st).1 2 ^ 2) := by ring
              _ = (H st).1 * 1 := by rw [hHr_sq st.1 st.2, (G st).2]
              _ = (H st).1 := mul_one _
          show ((Hr st).1 * (G st).1 0) ^ 2 + ((Hr st).1 * (G st).1 1) ^ 2 +
              ((Hr st).1 * (G st).1 2) ^ 2 ∈ VSet a
          rw [hsq]
          exact (H st).2⟩,
          by
            refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
            exact (continuous_subtype_val.comp Hr.continuous).mul
              ((continuous_apply j).comp (continuous_subtype_val.comp G.continuous))⟩
        map_zero_left := fun t => by
          apply Subtype.ext; ext j
          show (Hr (0, t)).1 * (G (0, t)).1 j = (γ t).1 j
          rw [Hr.apply_zero t, G.apply_zero t]
          show (r₀ t).1 * ((r₀ t).1⁻¹ * (γ t).1 j) = (γ t).1 j
          exact mul_inv_cancel_left₀ (r₀ t).2 _
        map_one_left := fun t => by
          apply Subtype.ext; ext j
          show (Hr (1, t)).1 * (G (1, t)).1 j = y₀.1 j
          rw [Hr.apply_one t, G.apply_one t]
          show cstarI.1 * q0.1 j = y₀.1 j
          fin_cases j <;> simp [cstarI, q0, y₀]
        prop' := fun s t ht => by
          rcases ht with rfl | rfl
          · apply Subtype.ext; ext j
            show (Hr (s, 0)).1 * (G (s, 0)).1 j = (γ 0).1 j
            have hG0 : G (s, 0) = q0 := (G.prop s 0 (Or.inl rfl)).trans β.source
            rw [hHr_t0 s, hG0, γ.source]
            fin_cases j <;> simp [cstarI, q0, y₀]
          · apply Subtype.ext; ext j
            show (Hr (s, 1)).1 * (G (s, 1)).1 j = (γ 1).1 j
            have hG1 : G (s, 1) = q0 := (G.prop s 1 (Or.inr rfl)).trans β.target
            rw [hHr_t1 s, hG1, γ.target]
            fin_cases j <;> simp [cstarI, q0, y₀]
      }⟩
    exact (mkFG_eq_iff γ (Path.refl y₀)).mpr hnull
  exact MulEquiv.ofBijective Φ ⟨hinj, hsurj⟩

private theorem pathConnectedSpace_YSet {k : ℕ} (a : Fin k → ℝ) (ha : ∀ i : Fin k, 0 < a i) :
    PathConnectedSpace (YSet a) := by
  have : PathConnectedSpace (VSet a) := pathConnectedSpace_VSet a
  have : SimplyConnectedSpace Q1 := simplyConnectedSpace_Q1
  let v₀ : VSet a := ⟨-1, by
    refine ⟨by norm_num, fun i h => ?_⟩
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith [ha i]⟩
  let y₀ : YSet a := ⟨![Complex.I, 0, 0], by
    show (![Complex.I, 0, 0] : Fin 3 → ℂ) 0 ^ 2 + (![Complex.I, 0, 0] : Fin 3 → ℂ) 1 ^ 2 +
      (![Complex.I, 0, 0] : Fin 3 → ℂ) 2 ^ 2 ∈ VSet a
    have h : (![Complex.I, 0, 0] : Fin 3 → ℂ) 0 ^ 2 + (![Complex.I, 0, 0] : Fin 3 → ℂ) 1 ^ 2 +
        (![Complex.I, 0, 0] : Fin 3 → ℂ) 2 ^ 2 = -1 := by simp
    rw [h]; exact v₀.2⟩
  have cov : IsCoveringMap (fun z : CStar => (⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩ : CStar)) :=
    isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  refine ⟨⟨y₀⟩, fun w₁ w₂ => ?_⟩
  have hto0 : ∀ w : YSet a, Joined w y₀ := fun w => by
    let Qw : VSet a := ⟨w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2, w.2⟩
    let δ : Path Qw v₀ := PathConnectedSpace.somePath Qw v₀
    let r0 : CStar := ⟨Complex.exp (Complex.log Qw.1 / 2), Complex.exp_ne_zero _⟩
    have hr0_sq : r0.1 ^ 2 = Qw.1 := by
      dsimp only [r0]
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log Qw.2.1]
    let δC : C(UI, CStar) :=
      ⟨fun t => ⟨(δ t).1, (δ t).2.1⟩,
       (continuous_subtype_val.comp δ.continuous).subtype_mk fun t => (δ t).2.1⟩
    have hδ0 : δC 0 = ⟨r0.1 ^ 2, pow_ne_zero 2 r0.2⟩ := by
      ext; simp [δC, δ.source, hr0_sq]
    let r : C(UI, CStar) := cov.liftPath δC r0 hδ0
    have hr_zero : r 0 = r0 := cov.liftPath_zero δC r0 hδ0
    have hr_sq : ∀ t : UI, (r t).1 ^ 2 = (δ t).1 := fun t =>
      congrArg Subtype.val (congrFun (cov.liftPath_lifts δC r0 hδ0) t)
    let qStart : Q1 := ⟨fun j => r0.1⁻¹ * w.1 j, by
      calc
        (r0.1⁻¹ * w.1 0) ^ 2 + (r0.1⁻¹ * w.1 1) ^ 2 + (r0.1⁻¹ * w.1 2) ^ 2
          = (r0.1 ^ 2)⁻¹ * Qw.1 := by dsimp only [Qw]; ring
        _ = Qw.1⁻¹ * Qw.1 := by rw [hr0_sq]
        _ = 1 := inv_mul_cancel₀ Qw.2.1⟩
    let qEnd : Q1 := ⟨fun j => (r 1).1⁻¹ * y₀.1 j, by
      have h1 : (r 1).1 ^ 2 = -1 := by rw [hr_sq 1, δ.target]
      calc
        ((r 1).1⁻¹ * y₀.1 0) ^ 2 + ((r 1).1⁻¹ * y₀.1 1) ^ 2 + ((r 1).1⁻¹ * y₀.1 2) ^ 2
          = ((r 1).1 ^ 2)⁻¹ * (y₀.1 0 ^ 2 + y₀.1 1 ^ 2 + y₀.1 2 ^ 2) := by ring
        _ = (-1 : ℂ)⁻¹ * (-1) := by rw [h1]; simp [y₀]
        _ = 1 := by norm_num⟩
    let σ : Path qStart qEnd := PathConnectedSpace.somePath qStart qEnd
    let γ : Path w y₀ :=
      { toFun := fun t => ⟨fun j => (r t).1 * (σ t).1 j, by
          have hsq : ((r t).1 * (σ t).1 0) ^ 2 + ((r t).1 * (σ t).1 1) ^ 2 +
              ((r t).1 * (σ t).1 2) ^ 2 = (δ t).1 := by
            calc
              ((r t).1 * (σ t).1 0) ^ 2 + ((r t).1 * (σ t).1 1) ^ 2 + ((r t).1 * (σ t).1 2) ^ 2
                = (r t).1 ^ 2 * ((σ t).1 0 ^ 2 + (σ t).1 1 ^ 2 + (σ t).1 2 ^ 2) := by ring
              _ = (δ t).1 * 1 := by rw [hr_sq t, (σ t).2]
              _ = (δ t).1 := mul_one _
          show ((r t).1 * (σ t).1 0) ^ 2 + ((r t).1 * (σ t).1 1) ^ 2 +
              ((r t).1 * (σ t).1 2) ^ 2 ∈ VSet a
          rw [hsq]
          exact (δ t).2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
          exact (continuous_subtype_val.comp r.continuous).mul
            ((continuous_apply j).comp (continuous_subtype_val.comp σ.continuous))
        source' := by
          apply Subtype.ext; ext j
          show (r 0).1 * (σ 0).1 j = w.1 j
          simp [hr_zero, σ.source, qStart, mul_inv_cancel_left₀ r0.2]
        target' := by
          apply Subtype.ext; ext j
          show (r 1).1 * (σ 1).1 j = y₀.1 j
          simp [σ.target, qEnd, mul_inv_cancel_left₀ (r 1).2] }
    exact ⟨γ⟩
  exact (hto0 w₁).trans (hto0 w₂).symm

/-! ### Part 5: `π₁(VSet a) ≃* FreeGroup (Fin (k + 1))` & Final Assembly -/

private noncomputable def openHalfLeftHomeo (L : ℝ) : { z : ℂ // z.re < L } ≃ₜ ℂ where
  toFun z := ⟨-Real.log (L - z.1.re), z.1.im⟩
  invFun w := ⟨⟨L - Real.exp (-w.re), w.im⟩, by simp [Real.exp_pos]⟩
  left_inv z := by
    apply Subtype.ext; apply Complex.ext
    · simp [Real.exp_log (sub_pos.mpr z.2)]
    · simp
  right_inv w := by
    apply Complex.ext
    · simp [Real.log_exp]
    · simp
  continuous_toFun := by
    have hre : Continuous fun z : { z : ℂ // z.re < L } => -Real.log (L - z.1.re) :=
      (Real.continuousOn_log.comp_continuous
        (continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val))
        (fun z => ne_of_gt (sub_pos.mpr z.2))).neg
    have him : Continuous fun z : { z : ℂ // z.re < L } => z.1.im :=
      Complex.continuous_im.comp continuous_subtype_val
    exact continuous_complex_mk hre him
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hre : Continuous fun w : ℂ => L - Real.exp (-w.re) :=
      continuous_const.sub (Real.continuous_exp.comp Complex.continuous_re.neg)
    exact continuous_complex_mk hre Complex.continuous_im

private noncomputable def openHalfRightHomeo (L : ℝ) : { z : ℂ // L < z.re } ≃ₜ ℂ where
  toFun z := ⟨Real.log (z.1.re - L), z.1.im⟩
  invFun w := ⟨⟨L + Real.exp w.re, w.im⟩, by simp [Real.exp_pos]⟩
  left_inv z := by
    apply Subtype.ext; apply Complex.ext
    · simp [Real.exp_log (sub_pos.mpr z.2)]
    · simp
  right_inv w := by
    apply Complex.ext
    · simp [Real.log_exp]
    · simp
  continuous_toFun := by
    have hre : Continuous fun z : { z : ℂ // L < z.re } => Real.log (z.1.re - L) :=
      Real.continuousOn_log.comp_continuous
        ((Complex.continuous_re.comp continuous_subtype_val).sub continuous_const)
        (fun z => ne_of_gt (sub_pos.mpr z.2))
    have him : Continuous fun z : { z : ℂ // L < z.re } => z.1.im :=
      Complex.continuous_im.comp continuous_subtype_val
    exact continuous_complex_mk hre him
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hre : Continuous fun w : ℂ => L + Real.exp w.re :=
      continuous_const.add (Real.continuous_exp.comp Complex.continuous_re)
    exact continuous_complex_mk hre Complex.continuous_im

private theorem fundamentalGroup_puncturedPlane :
    ∀ (m : ℕ) (p : Fin (m + 1) → ℝ), StrictMono p →
      ∀ b : PunctPlane p,
        Nonempty (FundamentalGroup (PunctPlane p) b ≃* FreeGroup (Fin (m + 1))) := by
  intro m
  induction m with
  | zero =>
    intro p _ b
    let e : PunctPlane p ≃ₜ CStar :=
      { toFun := fun z => ⟨z.1 - (p 0 : ℂ), sub_ne_zero.mpr (z.2 0)⟩
        invFun := fun w => ⟨w.1 + (p 0 : ℂ), fun i => by
          rw [Fin.eq_zero i]
          intro h; exact w.2 (by linear_combination h)⟩
        left_inv := fun z => Subtype.ext (sub_add_cancel _ _)
        right_inv := fun w => Subtype.ext (add_sub_cancel_right _ _)
        continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk _
        continuous_invFun := (continuous_subtype_val.add continuous_const).subtype_mk _ }
    have : PathConnectedSpace CStar := pathConnectedSpace_CStar
    exact ⟨((fundamentalGroup_mulEquiv_of_homeomorph e b).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (e b) cstarOne)).trans
      (fundamentalGroup_CStar.trans freeGroup_fin_one)⟩
  | succ m ih =>
    intro p hp b
    let c : ℝ := (p (Fin.last m).castSucc + p (Fin.last (m + 1))) / 2
    let ε : ℝ := (p (Fin.last (m + 1)) - p (Fin.last m).castSucc) / 4
    have hgap : p (Fin.last m).castSucc < p (Fin.last (m + 1)) :=
      hp (Fin.castSucc_lt_last (Fin.last m))
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hleft_lt : ∀ i : Fin (m + 1), p i.castSucc < c - ε := fun i => by
      have hle : p i.castSucc ≤ p (Fin.last m).castSucc :=
        hp.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
      dsimp [c, ε]; linarith
    have hright_gt : c + ε < p (Fin.last (m + 1)) := by dsimp [c, ε]; linarith
    let b₀ : PunctPlane p := ⟨(c : ℂ), fun j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re] at hre
        linarith [hright_gt, hε, hre]
      · intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re] at hre
        linarith [hleft_lt i, hε, hre]⟩
    let W₀ : Set (PunctPlane p) := { z : PunctPlane p | z.1.re < c + ε }
    let W₁ : Set (PunctPlane p) := { z : PunctPlane p | c - ε < z.1.re }
    have hW₀ : IsOpen W₀ :=
      isOpen_Iio.preimage (Complex.continuous_re.comp continuous_subtype_val)
    have hW₁ : IsOpen W₁ :=
      isOpen_Ioi.preimage (Complex.continuous_re.comp continuous_subtype_val)
    have hcov : W₀ ∪ W₁ = Set.univ := by
      ext z; simp only [Set.mem_union, Set.mem_univ, iff_true, W₀, W₁, Set.mem_ofPred_eq]
      by_cases h : z.1.re < c + ε
      · left; exact h
      · right; linarith
    have hb₀ : b₀ ∈ W₀ ∩ W₁ := ⟨by simp [W₀, b₀, hε], by simp [W₁, b₀, hε]⟩
    let Strip : Set ℂ := { z : ℂ | c - ε < z.re ∧ z.re < c + ε }
    have hStrip_sub : ∀ z ∈ Strip, z ∈ PunctPlane p := fun z hz j => by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re] at hre
        linarith [hz.2, hright_gt, hre]
      · intro heq
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re] at hre
        linarith [hz.1, hleft_lt i, hre]
    let eStrip : ↥(W₀ ∩ W₁) ≃ₜ Strip :=
      { toFun := fun z => ⟨z.1.1, z.2.2, z.2.1⟩
        invFun := fun w => ⟨⟨w.1, hStrip_sub w.1 w.2⟩, w.2.2, w.2.1⟩
        left_inv := fun z => by ext; rfl
        right_inv := fun w => by ext; rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have hStrip_conv : Convex ℝ Strip := by
      intro z hz w hw a b ha hb hab
      constructor
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hw.1]
        · have h1 : 0 < a * (z.re - (c - ε)) := mul_pos ha' (sub_pos.mpr hz.1)
          have h2 : 0 ≤ b * (w.re - (c - ε)) := mul_nonneg hb (le_of_lt (sub_pos.mpr hw.1))
          have hsum : a * z.re + b * w.re - (c - ε) =
              a * (z.re - (c - ε)) + b * (w.re - (c - ε)) := by
            linear_combination (c - ε) * hab
          linarith
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith [hw.2]
        · have h1 : 0 < a * ((c + ε) - z.re) := mul_pos ha' (sub_pos.mpr hz.2)
          have h2 : 0 ≤ b * ((c + ε) - w.re) := mul_nonneg hb (le_of_lt (sub_pos.mpr hw.2))
          have hsum : (c + ε) - (a * z.re + b * w.re) =
              a * ((c + ε) - z.re) + b * ((c + ε) - w.re) := by
            linear_combination -(c + ε) * hab
          linarith
    have hStrip_sc : SimplyConnectedSpace Strip := by
      have hc : ContractibleSpace Strip :=
        hStrip_conv.contractibleSpace ⟨(c : ℂ), by simp [Strip, hε]⟩
      exact SimplyConnectedSpace.ofContractible Strip
    have hsc01 : SimplyConnectedSpace ↥(W₀ ∩ W₁) :=
      eStrip.toHomotopyEquiv.simplyConnectedSpace
    have hconn01 : IsPathConnected (W₀ ∩ W₁) :=
      isPathConnected_iff_pathConnectedSpace.mpr inferInstance
    let p₀ : Fin (m + 1) → ℝ := fun i => -Real.log (c + ε - p i.castSucc)
    have hp₀ : StrictMono p₀ := by
      intro i j hij
      dsimp [p₀]
      rw [neg_lt_neg_iff]
      apply Real.log_lt_log (by linarith [hleft_lt j, hε])
      have := hp (Fin.castSucc_lt_castSucc_iff.mpr hij)
      linarith
    let hL := openHalfLeftHomeo (c + ε)
    have hp₀_val : ∀ i : Fin (m + 1),
        (p₀ i : ℂ) = hL ⟨(p i.castSucc : ℂ), by simp; linarith [hleft_lt i, hε]⟩ := fun i => by
      apply Complex.ext <;> simp [hL, openHalfLeftHomeo, p₀]
    let eW₀ : W₀ ≃ₜ PunctPlane p₀ :=
      { toFun := fun z => ⟨hL ⟨z.1.1, z.2⟩, fun i heq => by
          rw [hp₀_val i] at heq
          have hsub := congrArg Subtype.val (hL.injective heq)
          exact z.1.2 i.castSucc hsub⟩
        invFun := fun w =>
          let z := hL.symm w.1
          ⟨⟨z.1, Fin.lastCases (fun heq => by
              have hre := congrArg Complex.re heq
              simp only [Complex.ofReal_re] at hre
              linarith [z.2, hright_gt, hre])
            (fun i heq => by
              apply w.2 i
              rw [hp₀_val i]
              have hz : z = ⟨(p i.castSucc : ℂ), by simp; linarith [hleft_lt i, hε]⟩ :=
                Subtype.ext heq
              simpa [z] using congrArg hL hz)⟩, z.2⟩
        left_inv := fun z => by
          apply Subtype.ext; apply Subtype.ext
          show (hL.symm (hL ⟨z.1.1, z.2⟩)).1 = z.1.1
          exact congrArg Subtype.val (hL.left_inv ⟨z.1.1, z.2⟩)
        right_inv := fun w => by
          apply Subtype.ext
          exact hL.right_inv w.1
        continuous_toFun :=
          (hL.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun z => z.2)).subtype_mk _
        continuous_invFun :=
          ((continuous_subtype_val.comp (hL.symm.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }
    have hconn₀ : IsPathConnected W₀ := by
      rw [isPathConnected_iff_pathConnectedSpace]
      have : PathConnectedSpace (PunctPlane p₀) := pathConnectedSpace_puncturedPlane p₀
      exact eW₀.symm.surjective.pathConnectedSpace eW₀.symm.continuous
    let p₁ : Fin 1 → ℝ := fun _ => Real.log (p (Fin.last (m + 1)) - (c - ε))
    let hR := openHalfRightHomeo (c - ε)
    have hp₁_val : (p₁ 0 : ℂ) = hR ⟨(p (Fin.last (m + 1)) : ℂ), by simp; linarith [hright_gt, hε]⟩ := by
      apply Complex.ext <;> simp [hR, openHalfRightHomeo, p₁]
    let eW₁ : W₁ ≃ₜ PunctPlane p₁ :=
      { toFun := fun z => ⟨hR ⟨z.1.1, z.2⟩, fun i heq => by
          rw [Fin.eq_zero i, hp₁_val] at heq
          have hsub := congrArg Subtype.val (hR.injective heq)
          exact z.1.2 (Fin.last (m + 1)) hsub⟩
        invFun := fun w =>
          let z := hR.symm w.1
          ⟨⟨z.1, Fin.lastCases (fun heq => by
              apply w.2 0
              rw [hp₁_val]
              have hz : z = ⟨(p (Fin.last (m + 1)) : ℂ), by simp; linarith [hright_gt, hε]⟩ :=
                Subtype.ext heq
              simpa [z] using congrArg hR hz)
            (fun i heq => by
              have hre := congrArg Complex.re heq
              simp only [Complex.ofReal_re] at hre
              linarith [z.2, hleft_lt i, hre])⟩, z.2⟩
        left_inv := fun z => by
          apply Subtype.ext; apply Subtype.ext
          show (hR.symm (hR ⟨z.1.1, z.2⟩)).1 = z.1.1
          exact congrArg Subtype.val (hR.left_inv ⟨z.1.1, z.2⟩)
        right_inv := fun w => by
          apply Subtype.ext
          exact hR.right_inv w.1
        continuous_toFun :=
          (hR.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun z => z.2)).subtype_mk _
        continuous_invFun :=
          ((continuous_subtype_val.comp (hR.symm.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _ }
    have hconn₁ : IsPathConnected W₁ := by
      rw [isPathConnected_iff_pathConnectedSpace]
      have : PathConnectedSpace (PunctPlane p₁) := pathConnectedSpace_puncturedPlane p₁
      exact eW₁.symm.surjective.pathConnectedSpace eW₁.symm.continuous
    obtain ⟨e₀'⟩ := ih p₀ hp₀ (eW₀ ⟨b₀, hb₀.1⟩)
    let e₀ : FundamentalGroup W₀ ⟨b₀, hb₀.1⟩ ≃* FreeGroup (Fin (m + 1)) :=
      (fundamentalGroup_mulEquiv_of_homeomorph eW₀ ⟨b₀, hb₀.1⟩).trans e₀'
    let e₁CStar : PunctPlane p₁ ≃ₜ CStar :=
      { toFun := fun z => ⟨z.1 - (p₁ 0 : ℂ), sub_ne_zero.mpr (z.2 0)⟩
        invFun := fun w => ⟨w.1 + (p₁ 0 : ℂ), fun i => by
          rw [Fin.eq_zero i]; intro h; exact w.2 (by linear_combination h)⟩
        left_inv := fun z => Subtype.ext (sub_add_cancel _ _)
        right_inv := fun w => Subtype.ext (add_sub_cancel_right _ _)
        continuous_toFun := (continuous_subtype_val.sub continuous_const).subtype_mk _
        continuous_invFun := (continuous_subtype_val.add continuous_const).subtype_mk _ }
    have : PathConnectedSpace CStar := pathConnectedSpace_CStar
    let e₁ : FundamentalGroup W₁ ⟨b₀, hb₀.2⟩ ≃* FreeGroup (Fin 1) :=
      ((fundamentalGroup_mulEquiv_of_homeomorph (eW₁.trans e₁CStar) ⟨b₀, hb₀.2⟩).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ cstarOne)).trans
        (fundamentalGroup_CStar.trans freeGroup_fin_one)
    let eBase : FundamentalGroup (PunctPlane p) b₀ ≃* FreeGroup (Fin (m + 2)) :=
      seifertVanKampen_freeGroup hW₀ hW₁ hcov hb₀ hconn₀ hconn₁ hconn01 hsc01 e₀ e₁
    have : PathConnectedSpace (PunctPlane p) := pathConnectedSpace_puncturedPlane p
    exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected b b₀).trans eBase⟩

private theorem fundamentalGroup_VSet {k : ℕ} (a : Fin k → ℝ)
    (ha : ∀ i : Fin k, 0 < a i) (hinj : Function.Injective a) (v₀ : VSet a) :
    Nonempty (FundamentalGroup (VSet a) v₀ ≃* FreeGroup (Fin (k + 1))) := by
  classical
  let S : Finset ℝ := insert 0 (Finset.univ.image a)
  have h0not : (0 : ℝ) ∉ Finset.univ.image a := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi; linarith [ha i]
  have hcard : S.card = k + 1 := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let emb : Fin (k + 1) ↪o ℝ := S.orderEmbOfFin hcard
  have hEq : VSet a = PunctPlane emb := by
    ext z
    simp only [VSet, PunctPlane, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz0, hza⟩ j heq
      have hmem : emb j ∈ S := Finset.orderEmbOfFin_mem S hcard j
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with hj0 | ⟨i, hi⟩
      · exact hz0 (by simpa [hj0] using heq)
      · exact hza i (by simpa [hi] using heq)
    · intro h
      refine ⟨?_, fun i => ?_⟩
      · have h0mem : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
        have hrange : (0 : ℝ) ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact h0mem
        obtain ⟨j, hj⟩ := hrange
        simpa [hj] using h j
      · have himem : a i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i))
        have hrange : a i ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact himem
        obtain ⟨j, hj⟩ := hrange
        simpa [hj] using h j
  let e : VSet a ≃ₜ PunctPlane emb := Homeomorph.setCongr hEq
  obtain ⟨eFG⟩ := fundamentalGroup_puncturedPlane k emb emb.strictMono (e v₀)
  exact ⟨(fundamentalGroup_mulEquiv_of_homeomorph e v₀).trans eFG⟩

theorem main_proof :
    ∀ (k : ℕ) (a : Fin k → ℝ),
      (∀ i : Fin k, 0 < a i) →
      Function.Injective a →
      ∀ x₀ : quadricDomain a,
        Nonempty (FundamentalGroup (quadricDomain a) x₀ ≃*
          Multiplicative ℤ × FreeGroup (Fin (k + 1))) := by
  intro k a ha hinj x₀
  have : PathConnectedSpace CStar := pathConnectedSpace_CStar
  have : PathConnectedSpace (YSet a) := pathConnectedSpace_YSet a ha
  have : PathConnectedSpace (CStar × YSet a) := inferInstance
  let hProd : quadricDomain a ≃ₜ CStar × YSet a := quadricDomainHomeo a
  have : PathConnectedSpace (quadricDomain a) :=
    hProd.symm.surjective.pathConnectedSpace hProd.symm.continuous
  let v₀ : VSet a := ⟨-1, by
    refine ⟨by norm_num, fun i h => ?_⟩
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith [ha i]⟩
  let y₀ : YSet a := ⟨![Complex.I, 0, 0], by
    show (![Complex.I, 0, 0] : Fin 3 → ℂ) 0 ^ 2 + (![Complex.I, 0, 0] : Fin 3 → ℂ) 1 ^ 2 +
      (![Complex.I, 0, 0] : Fin 3 → ℂ) 2 ^ 2 ∈ VSet a
    have h : (![Complex.I, 0, 0] : Fin 3 → ℂ) 0 ^ 2 + (![Complex.I, 0, 0] : Fin 3 → ℂ) 1 ^ 2 +
        (![Complex.I, 0, 0] : Fin 3 → ℂ) 2 ^ 2 = -1 := by simp
    rw [h]; exact v₀.2⟩
  let xBase : quadricDomain a := hProd.symm (cstarOne, y₀)
  have eBase : FundamentalGroup (quadricDomain a) x₀ ≃*
      FundamentalGroup (quadricDomain a) xBase :=
    FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ xBase
  have eHomeo : FundamentalGroup (quadricDomain a) xBase ≃*
      FundamentalGroup (CStar × YSet a) (cstarOne, y₀) := by
    have hpt : hProd xBase = (cstarOne, y₀) := hProd.apply_symm_apply (cstarOne, y₀)
    exact (fundamentalGroup_mulEquiv_of_homeomorph hProd xBase).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (hProd xBase) |>.cast rfl hpt.symm))
  have eSplit : FundamentalGroup (CStar × YSet a) (cstarOne, y₀) ≃*
      FundamentalGroup CStar cstarOne × FundamentalGroup (YSet a) y₀ :=
    fundamentalGroup_prod_mulEquiv cstarOne y₀
  have eY : FundamentalGroup (YSet a) y₀ ≃* FundamentalGroup (VSet a) v₀ :=
    fundamentalGroup_YSet_mulEquiv a ha
  obtain ⟨eV⟩ := fundamentalGroup_VSet a ha hinj v₀
  exact ⟨(((eBase.trans eHomeo).trans eSplit).trans
    (MulEquiv.prodCongr fundamentalGroup_CStar (eY.trans eV)))⟩

end MO393036Proof

theorem OMA.solution : type_of% @OMA.S_mo_393036.main :=
  MO393036Proof.main_proof
