import OMAStatements.S_mo_400742

namespace OMA.P_mo_400742

open scoped Manifold ContDiff ContinuousMap unitInterval RealInnerProductSpace Topology
open CategoryTheory

/-! ### Part 1: Semidirect products (ZMod 11) ⋊_u ℤ and non-isomorphism -/

private structure SemiZ11 (u : (ZMod 11)ˣ) where
  r : ZMod 11
  k : ℤ

namespace SemiZ11

variable {u : (ZMod 11)ˣ}

private lemma ext {a b : SemiZ11 u} (hr : a.r = b.r) (hk : a.k = b.k) : a = b := by
  cases a; cases b; simp only at hr hk; subst hr; subst hk; rfl

private instance : One (SemiZ11 u) := ⟨⟨0, 0⟩⟩
private instance : Mul (SemiZ11 u) :=
  ⟨fun a b => ⟨a.r + ((u ^ a.k : (ZMod 11)ˣ) : ZMod 11) * b.r, a.k + b.k⟩⟩
private instance : Inv (SemiZ11 u) :=
  ⟨fun a => ⟨-(((u ^ (-a.k) : (ZMod 11)ˣ) : ZMod 11) * a.r), -a.k⟩⟩

@[simp] private lemma one_r : (1 : SemiZ11 u).r = 0 := rfl
@[simp] private lemma one_k : (1 : SemiZ11 u).k = 0 := rfl
@[simp] private lemma mul_r (a b : SemiZ11 u) :
    (a * b).r = a.r + ((u ^ a.k : (ZMod 11)ˣ) : ZMod 11) * b.r := rfl
@[simp] private lemma mul_k (a b : SemiZ11 u) : (a * b).k = a.k + b.k := rfl
@[simp] private lemma inv_r (a : SemiZ11 u) :
    a⁻¹.r = -(((u ^ (-a.k) : (ZMod 11)ˣ) : ZMod 11) * a.r) := rfl
@[simp] private lemma inv_k (a : SemiZ11 u) : a⁻¹.k = -a.k := rfl

private instance : Group (SemiZ11 u) where
  mul_assoc a b c := by
    apply SemiZ11.ext
    · simp only [mul_r, mul_k, zpow_add, Units.val_mul]
      ring
    · simp only [mul_k]
      ring
  one_mul a := by
    apply SemiZ11.ext
    · simp only [mul_r, one_r, one_k, zpow_zero, Units.val_one, one_mul, zero_add]
    · simp only [mul_k, one_k, zero_add]
  mul_one a := by
    apply SemiZ11.ext
    · simp only [mul_r, one_r, mul_zero, add_zero]
    · simp only [mul_k, one_k, add_zero]
  inv_mul_cancel a := by
    apply SemiZ11.ext
    · simp only [mul_r, inv_r, inv_k, one_r, neg_add_cancel]
    · simp only [mul_k, inv_k, one_k, neg_add_cancel]

private lemma npow_k (a : SemiZ11 u) (n : ℕ) : (a ^ n).k = (n : ℤ) * a.k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_k, ih]
    push_cast
    ring

private lemma zpow_k (a : SemiZ11 u) (m : ℤ) : (a ^ m).k = m * a.k := by
  cases m with
  | ofNat n => simpa using npow_k a n
  | negSucc n =>
    rw [zpow_negSucc, inv_k, npow_k, Int.negSucc_eq]
    push_cast
    ring

private lemma npow_of_k_zero (r : ZMod 11) (n : ℕ) :
    (⟨r, 0⟩ : SemiZ11 u) ^ n = ⟨(n : ZMod 11) * r, 0⟩ := by
  induction n with
  | zero => apply SemiZ11.ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    apply SemiZ11.ext <;> simp [add_mul]

private lemma zpow_gen_t (m : ℤ) : (⟨0, 1⟩ : SemiZ11 u) ^ m = ⟨0, m⟩ := by
  have hnat : ∀ n : ℕ, (⟨0, 1⟩ : SemiZ11 u) ^ n = ⟨0, n⟩ := by
    intro n
    induction n with
    | zero => apply SemiZ11.ext <;> simp
    | succ n ih =>
      rw [pow_succ, ih]
      apply SemiZ11.ext <;> simp
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, hnat]
    apply SemiZ11.ext
    · simp
    · simp only [inv_k, Int.negSucc_eq]
      omega

private lemma pow_eleven_eq_one_iff (a : SemiZ11 u) : a ^ 11 = 1 ↔ a.k = 0 := by
  constructor
  · intro h
    have hk : (a ^ 11).k = 0 := by rw [h]; rfl
    rw [npow_k] at hk
    omega
  · intro hk
    have ha : a = ⟨a.r, 0⟩ := SemiZ11.ext rfl hk
    rw [ha, npow_of_k_zero]
    apply SemiZ11.ext
    · change (11 : ZMod 11) * a.r = 0
      rw [show (11 : ZMod 11) = 0 by decide, zero_mul]
    · rfl

end SemiZ11

private def u4 : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩
private def u5 : (ZMod 11)ˣ := ⟨5, 9, by decide, by decide⟩

private lemma u4_pow_five : u4 ^ (5 : ℤ) = 1 := by decide
private lemma u4_sq_eq_u5 : u4 ^ (2 : ℤ) = u5 := by decide
private lemma zmod11_five_ne_four : (5 : ZMod 11) ≠ 4 := by decide
private lemma zmod11_nine_ne_four : (9 : ZMod 11) ≠ 4 := by decide

private lemma semiZ11_not_mulEquiv : IsEmpty (SemiZ11 u4 ≃* SemiZ11 u5) := by
  refine ⟨fun φ => ?_⟩
  let a : SemiZ11 u4 := ⟨1, 0⟩
  let t : SemiZ11 u4 := ⟨0, 1⟩
  have hphi_k_zero : ∀ r : ZMod 11, (φ ⟨r, 0⟩).k = 0 := by
    intro r
    rw [← SemiZ11.pow_eleven_eq_one_iff, ← map_pow,
      (SemiZ11.pow_eleven_eq_one_iff ⟨r, 0⟩).mpr rfl, map_one]
  have hphi_k : ∀ x : SemiZ11 u4, (φ x).k = x.k * (φ t).k := by
    intro x
    have hx : x = ⟨x.r, 0⟩ * t ^ x.k := by
      rw [SemiZ11.zpow_gen_t]
      apply SemiZ11.ext <;> simp
    conv_lhs => rw [hx]
    rw [map_mul, map_zpow, SemiZ11.mul_k, hphi_k_zero, zero_add, SemiZ11.zpow_k]
  have hunit : (φ t).k = 1 ∨ (φ t).k = -1 := by
    have h1 := hphi_k (φ.symm ⟨0, 1⟩)
    simp only [MulEquiv.apply_symm_apply] at h1
    have hdvd : (φ t).k ∣ 1 := ⟨(φ.symm ⟨0, 1⟩).k, by linarith⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
  have ha_k : (φ a).k = 0 := hphi_k_zero 1
  have ha_r_ne : (φ a).r ≠ 0 := by
    intro hr
    have h1 : φ a = 1 := SemiZ11.ext hr ha_k
    have h2 : a = 1 := φ.injective (h1.trans (map_one φ).symm)
    have h3 : (1 : ZMod 11) = 0 := congr_arg SemiZ11.r h2
    exact absurd h3 (by decide)
  have hrel : t * a = a ^ 4 * t := by
    rw [SemiZ11.npow_of_k_zero]
    apply SemiZ11.ext
    · change (0 : ZMod 11) + ((u4 ^ (1 : ℤ) : (ZMod 11)ˣ) : ZMod 11) * 1 =
        (4 : ZMod 11) * 1 + ((u4 ^ (0 : ℤ) : (ZMod 11)ˣ) : ZMod 11) * 0
      simp [u4]
    · simp [t, a]
  have hrel' := congr_arg φ hrel
  rw [map_mul, map_mul, map_pow] at hrel'
  have hrel_r := congr_arg SemiZ11.r hrel'
  have hphi_a_pow : (φ a) ^ 4 = ⟨(4 : ZMod 11) * (φ a).r, 0⟩ := by
    have hfa : φ a = ⟨(φ a).r, 0⟩ := SemiZ11.ext rfl ha_k
    conv_lhs => rw [hfa]
    rw [SemiZ11.npow_of_k_zero]
    norm_num
  rw [hphi_a_pow] at hrel_r
  simp only [SemiZ11.mul_r, zpow_zero, Units.val_one, one_mul] at hrel_r
  have hmul : (((u5 ^ (φ t).k : (ZMod 11)ˣ) : ZMod 11)) * (φ a).r = 4 * (φ a).r := by
    linear_combination hrel_r
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hval : ((u5 ^ (φ t).k : (ZMod 11)ˣ) : ZMod 11) = 4 :=
    mul_right_cancel₀ ha_r_ne hmul
  rcases hunit with h1 | hneg1
  · rw [h1, zpow_one] at hval
    exact zmod11_five_ne_four hval
  · rw [hneg1, zpow_neg_one] at hval
    exact zmod11_nine_ne_four hval

/-! ### Part 2: Homotopy equivalence preserves fundamental groups -/

private noncomputable def fundamentalGroupMulEquivOfHomotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (he : X ≃ₕ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (he x) :=
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv he
  { toFun := fun f => E.functor.map f
    invFun := fun g => E.fullyFaithfulFunctor.preimage g
    left_inv := fun f => E.fullyFaithfulFunctor.preimage_map f
    right_inv := fun g => E.fullyFaithfulFunctor.map_preimage g
    map_mul' := fun f g => E.functor.map_comp g f }

private def mulEquivOfMulOpposite {G H : Type*} [Group G] [Group H]
    (e : Gᵐᵒᵖ ≃* Hᵐᵒᵖ) : G ≃* H where
  toFun g := (e (MulOpposite.op g)).unop
  invFun h := (e.symm (MulOpposite.op h)).unop
  left_inv g := by simp
  right_inv h := by simp
  map_mul' g₁ g₂ := by
    rw [MulOpposite.op_mul, map_mul, MulOpposite.unop_mul]

private lemma not_homotopyEquiv_of_quotientCoveringMap
    {E₁ E₂ M N Γ₁ Γ₂ : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace M] [TopologicalSpace N]
    [Group Γ₁] [Group Γ₂] [MulAction Γ₁ E₁] [MulAction Γ₂ E₂]
    [SimplyConnectedSpace E₁] [SimplyConnectedSpace E₂]
    [PathConnectedSpace N]
    {p₁ : E₁ → M} {p₂ : E₂ → N}
    (hp₁ : IsQuotientCoveringMap p₁ Γ₁) (hp₂ : IsQuotientCoveringMap p₂ Γ₂)
    (hne : IsEmpty (Γ₁ ≃* Γ₂)) : IsEmpty (M ≃ₕ N) := by
  refine ⟨fun he => ?_⟩
  have _ : Nonempty E₁ := inferInstance
  have _ : Nonempty E₂ := inferInstance
  let e₁ : E₁ := Classical.arbitrary E₁
  let e₂ : E₂ := Classical.arbitrary E₂
  have iso1 : FundamentalGroup M (p₁ e₁) ≃* Γ₁ᵐᵒᵖ := hp₁.fundamentalGroupEquiv ⟨e₁, rfl⟩
  have iso2 : FundamentalGroup N (p₂ e₂) ≃* Γ₂ᵐᵒᵖ := hp₂.fundamentalGroupEquiv ⟨e₂, rfl⟩
  have isoM : FundamentalGroup M (p₁ e₁) ≃* FundamentalGroup N (he (p₁ e₁)) :=
    fundamentalGroupMulEquivOfHomotopyEquiv he (p₁ e₁)
  have isoN : FundamentalGroup N (he (p₁ e₁)) ≃* FundamentalGroup N (p₂ e₂) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (he (p₁ e₁)) (p₂ e₂)
  have isoOp : Γ₁ᵐᵒᵖ ≃* Γ₂ᵐᵒᵖ := iso1.symm.trans (isoM.trans (isoN.trans iso2))
  exact hne.false (mulEquivOfMulOpposite isoOp)

/-! ### Part 3: Simply connected spaces (products and spheres S^n for n >= 2) -/

private lemma simplyConnectedSpace_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ => ?_⟩
  have h₁ := SimplyConnectedSpace.paths_homotopic (γ.map continuous_fst) (Path.refl x.1)
  have h₂ := SimplyConnectedSpace.paths_homotopic (γ.map continuous_snd) (Path.refl x.2)
  rcases h₁ with ⟨H₁⟩
  rcases h₂ with ⟨H₂⟩
  refine ⟨{
    toFun := fun p => (H₁ p, H₂ p)
    continuous_toFun := H₁.continuous.prodMk H₂.continuous
    map_zero_left := fun t => Prod.ext (H₁.apply_zero t) (H₂.apply_zero t)
    map_one_left := fun t => Prod.ext (H₁.apply_one t) (H₂.apply_one t)
    prop' := fun s t ht => Prod.ext (H₁.prop s t ht) (H₂.prop s t ht)
  }⟩

private lemma exists_notMem_finset_submodules {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset (Submodule ℝ E)) (hs : ∀ V ∈ s, V ≠ ⊤) :
    ∃ w : E, ∀ V ∈ s, w ∉ V := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert V s hVs ih =>
    have hs' : ∀ W ∈ s, W ≠ ⊤ := fun W hW => hs W (Finset.mem_insert_of_mem hW)
    obtain ⟨x, hx⟩ := ih hs'
    by_cases hxV : x ∈ V
    · have hVne : V ≠ ⊤ := hs V (Finset.mem_insert_self V s)
      have ⟨y, hyV⟩ : ∃ y : E, y ∉ V := by
        by_contra hall
        push Not at hall
        exact hVne (eq_top_iff.mpr fun z _ => hall z)
      have hbad_fin : ∀ W ∈ s, Set.Finite {c : ℝ | x + c • y ∈ W} := by
        intro W hW
        refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ => ?_
        by_contra hne
        have hsub : (c₁ - c₂) • y ∈ W := by
          have : (x + c₁ • y) - (x + c₂ • y) ∈ W := W.sub_mem hc₁ hc₂
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hyW : y ∈ W := by
          have := W.smul_mem (c₁ - c₂)⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at this
        have hxW : x ∈ W := by
          have := W.sub_mem hc₁ (W.smul_mem c₁ hyW)
          rwa [add_sub_cancel_right] at this
        exact hx W hW hxW
      have hunion_fin : (({0} : Set ℝ) ∪ ⋃ W ∈ s, {c : ℝ | x + c • y ∈ W}).Finite :=
        (Set.finite_singleton 0).union (s.finite_toSet.biUnion hbad_fin)
      have ⟨c, hc⟩ : ∃ c : ℝ, c ∉ ({0} : Set ℝ) ∪ ⋃ W ∈ s, {c : ℝ | x + c • y ∈ W} := by
        by_contra hall
        push Not at hall
        have huniv : (Set.univ : Set ℝ).Finite := hunion_fin.subset (fun r _ => hall r)
        exact Set.infinite_univ huniv
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
        not_or, not_exists] at hc
      refine ⟨x + c • y, fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hWs
      · intro hmem
        have hcy : c • y ∈ W := by
          have := W.sub_mem hmem hxV
          rwa [add_sub_cancel_left] at this
        have hy : y ∈ W := by
          have := W.smul_mem c⁻¹ hcy
          rwa [smul_smul, inv_mul_cancel₀ hc.1, one_smul] at this
        exact hyV hy
      · exact hc.2 W hWs
    · refine ⟨x, fun W hW => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hWs
      · exact hxV
      · exact hx W hWs

private noncomputable def gridPt (N : ℕ) (k : ℕ) : I :=
  ⟨max 0 (min 1 ((k : ℝ) / N)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma gridPt_val {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    (gridPt N k : ℝ) = (k : ℝ) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
  have h1 : (k : ℝ) / N ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr hk)
  simp [gridPt, min_eq_right h1, max_eq_right h0]

private noncomputable def ramp (N : ℕ) (k : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (t * (N : ℝ) - (k : ℝ)))

private lemma finrank_span_pair_le_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (u v : E) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set E)) ≤ 2 := by
  classical
  have hset : ({u, v} : Set E) = ↑({u, v} : Finset E) := by simp
  rw [hset]
  calc Module.finrank ℝ (Submodule.span ℝ (↑({u, v} : Finset E) : Set E))
    _ ≤ ({u, v} : Finset E).card := finrank_span_finset_le_card _
    _ ≤ 2 := by simpa using Finset.card_insert_le u ({v} : Finset E)

private lemma pathConnectedSpace_sphere_of_three_le_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) :
    PathConnectedSpace (Metric.sphere (0 : E) 1) := by
  have hne : Nonempty (Metric.sphere (0 : E) 1) := by
    have h0 : 0 < Module.finrank ℝ E := by omega
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos h0
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩⟩
  refine ⟨hne, fun x y => ?_⟩
  let V : Submodule ℝ E := Submodule.span ℝ {(x : E), (y : E)}
  have hVfin : Module.finrank ℝ V ≤ 2 := finrank_span_pair_le_two (x : E) (y : E)
  have hVne : V ≠ ⊤ := by
    intro htop
    have := hVfin
    rw [htop, finrank_top] at this
    omega
  obtain ⟨w, hw⟩ : ∃ w : E, w ∉ V := by
    by_contra hall
    push Not at hall
    exact hVne (eq_top_iff.mpr fun z _ => hall z)
  have hw0 : w ≠ 0 := fun h => hw (h ▸ V.zero_mem)
  let v : Metric.sphere (0 : E) 1 :=
    ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]⟩
  have hxv : x ≠ v := by
    intro h
    apply hw
    have hxV : (x : E) ∈ V := Submodule.subset_span (by simp)
    have hvV : (v : E) ∈ V := h ▸ hxV
    have := V.smul_mem ‖w‖ hvV
    simpa [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)] using this
  have hyv : y ≠ v := by
    intro h
    apply hw
    have hyV : (y : E) ∈ V := Submodule.subset_span (by simp)
    have hvV : (v : E) ∈ V := h ▸ hyV
    have := V.smul_mem ‖w‖ hvV
    simpa [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)] using this
  let φ := stereographic (norm_eq_of_mem_sphere v)
  have hxsrc : x ∈ φ.source := by simpa [φ] using hxv
  have hysrc : y ∈ φ.source := by simpa [φ] using hyv
  refine ⟨{
    toFun := fun t => φ.symm ((1 - (t : ℝ)) • φ x + (t : ℝ) • φ y)
    continuous_toFun := by
      have hc : Continuous (fun t : I => (1 - (t : ℝ)) • φ x + (t : ℝ) • φ y) := by fun_prop
      exact (continuous_stereoInvFun (norm_eq_of_mem_sphere v)).comp hc
    source' := by
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact φ.left_inv hxsrc
    target' := by
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact φ.left_inv hysrc
  }⟩

private lemma simplyConnectedSpace_sphere_of_three_le_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 3 ≤ Module.finrank ℝ E) :
    SimplyConnectedSpace (Metric.sphere (0 : E) 1) := by
  have : PathConnectedSpace (Metric.sphere (0 : E) 1) :=
    pathConnectedSpace_sphere_of_three_le_finrank hdim
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun x γ => ?_⟩
  have hcontE : Continuous (fun t : I => (γ t : E)) := continuous_subtype_val.comp γ.continuous
  have huc : UniformContinuous (fun t : I => (γ t : E)) :=
    CompactSpace.uniformContinuous_of_continuous hcontE
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc 1 zero_lt_one
  obtain ⟨N, hNinv⟩ := exists_nat_one_div_lt hδpos
  let M : ℕ := N + 1
  have hMpos : 0 < M := Nat.succ_pos N
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hMinv : (1 : ℝ) / M < δ := by
    simpa [M] using hNinv
  let P : I → E := fun t =>
    (γ 0 : E) + ∑ k ∈ Finset.range M,
      ramp M k (t : ℝ) • ((γ (gridPt M (k + 1)) : E) - (γ (gridPt M k) : E))
  have hP_cont : Continuous P := by
    have hterm : ∀ k : ℕ, Continuous (fun t : I =>
        ramp M k (t : ℝ) • ((γ (gridPt M (k + 1)) : E) - (γ (gridPt M k) : E))) := by
      intro k
      unfold ramp
      fun_prop
    exact continuous_const.add (continuous_finsetSum _ fun k _ => hterm k)
  have hP_seg : ∀ t : I, ∃ j : Fin M,
      (j : ℝ) / M ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / M ∧
      P t = (1 - ((t : ℝ) * M - j.val)) • (γ (gridPt M j.val) : E) +
            ((t : ℝ) * M - j.val) • (γ (gridPt M (j.val + 1)) : E) := by
    intro t
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    obtain ⟨j, hjlt, hjlo, hjhi⟩ : ∃ j : ℕ, j < M ∧
        (j : ℝ) / M ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / M := by
      by_cases hteq : (t : ℝ) = 1
      · refine ⟨N, Nat.lt_succ_self N, ?_, ?_⟩
        · rw [hteq, div_le_one hMposR]; exact_mod_cast Nat.le_succ N
        · rw [hteq]; change 1 ≤ (M : ℝ) / (M : ℝ); rw [div_self hMposR.ne']
      · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne ht1 hteq
        let j := Nat.floor ((t : ℝ) * M)
        have hjlt : j < M := by
          rw [Nat.floor_lt (by positivity)]
          nlinarith
        refine ⟨j, hjlt, ?_, ?_⟩
        · rw [div_le_iff₀ hMposR]
          exact Nat.floor_le (by positivity)
        · rw [le_div_iff₀ hMposR]
          push_cast
          exact (Nat.lt_floor_add_one ((t : ℝ) * M)).le
    refine ⟨⟨j, hjlt⟩, hjlo, hjhi, ?_⟩
    have hjlo' : (j : ℝ) ≤ (t : ℝ) * M := (div_le_iff₀ hMposR).mp hjlo
    have hjhi' : (t : ℝ) * M ≤ (j : ℝ) + 1 := by
      have := (le_div_iff₀ hMposR).mp hjhi
      push_cast at this
      exact this
    have hsplit : ∑ k ∈ Finset.range M,
        ramp M k (t : ℝ) • ((γ (gridPt M (k + 1)) : E) - (γ (gridPt M k) : E)) =
        (∑ k ∈ Finset.range j, ((γ (gridPt M (k + 1)) : E) - (γ (gridPt M k) : E))) +
        ((t : ℝ) * M - j) • ((γ (gridPt M (j + 1)) : E) - (γ (gridPt M j) : E)) := by
      have h1 : Finset.range M = Finset.range (j + 1) ∪ Finset.Ico (j + 1) M := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      rw [h1, Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
        omega)]
      have hhi_zero : ∑ k ∈ Finset.Ico (j + 1) M,
          ramp M k (t : ℝ) • ((γ (gridPt M (k + 1)) : E) - (γ (gridPt M k) : E)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp only [Finset.mem_Ico] at hk
        have hle : (t : ℝ) * M - (k : ℝ) ≤ 0 := by
          have hk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
          linarith
        have hr : ramp M k (t : ℝ) = 0 := by
          unfold ramp
          rw [min_eq_right (by linarith), max_eq_left hle]
        simp [hr]
      rw [hhi_zero, add_zero, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_range] at hk
        have hk' : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hk
        have hge : 1 ≤ (t : ℝ) * M - (k : ℝ) := by linarith
        have hr : ramp M k (t : ℝ) = 1 := by
          unfold ramp
          rw [min_eq_left hge, max_eq_right zero_le_one]
        simp [hr]
      · have hr : ramp M j (t : ℝ) = (t : ℝ) * M - (j : ℝ) := by
          unfold ramp
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [hr]
    have htelesc : ∑ k ∈ Finset.range j,
        ((γ (gridPt M (k + 1)) : E) - (γ (gridPt M k) : E)) =
        (γ (gridPt M j) : E) - (γ 0 : E) := by
      have h := Finset.sum_range_sub (fun k => (γ (gridPt M k) : E)) j
      have hg0 : gridPt M 0 = 0 := by
        apply Subtype.ext
        rw [gridPt_val hMpos (Nat.zero_le M)]
        simp
      simpa [hg0] using h
    dsimp only [P]
    rw [hsplit, htelesc]
    module
  have hP0 : P 0 = (x : E) := by
    obtain ⟨j, hjlo, -, hPeq⟩ := hP_seg 0
    have hj0 : j.val = 0 := by
      have : (j.val : ℝ) ≤ 0 := by
        have := (div_le_iff₀ hMposR).mp hjlo
        simpa using this
      exact_mod_cast le_antisymm this (Nat.cast_nonneg j.val)
    have hg0 : gridPt M j.val = 0 := by
      apply Subtype.ext
      rw [gridPt_val hMpos j.2.le, hj0]
      simp
    rw [hPeq, hg0]
    simp [hj0]
  have hP1 : P 1 = (x : E) := by
    obtain ⟨j, -, hjhi, hPeq⟩ := hP_seg 1
    have hjN : j.val + 1 = M := by
      have : (M : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by
        have := (le_div_iff₀ hMposR).mp hjhi
        simpa using this
      have h1 : M ≤ j.val + 1 := Nat.cast_le.mp this
      omega
    have hlam : (M : ℝ) - (j.val : ℝ) = 1 := by
      have : (j.val : ℝ) + 1 = (M : ℝ) := by exact_mod_cast hjN
      linarith
    have hg1 : gridPt M (j.val + 1) = 1 := by
      apply Subtype.ext
      rw [gridPt_val hMpos (by omega), hjN]
      simp
    rw [hPeq, hg1]
    simp [hlam]
  have hP_dist : ∀ t : I, ‖P t - (γ t : E)‖ < 1 := by
    intro t
    obtain ⟨j, hjlo, hjhi, hPeq⟩ := hP_seg t
    set lam : ℝ := (t : ℝ) * M - j.val
    have hlam0 : 0 ≤ lam := by
      have := (div_le_iff₀ hMposR).mp hjlo
      linarith
    have hlam1 : lam ≤ 1 := by
      have := (le_div_iff₀ hMposR).mp hjhi
      push_cast at this
      linarith
    have hstep : ((j.val + 1 : ℕ) : ℝ) / M = (j.val : ℝ) / M + 1 / M := by
      push_cast; rw [add_div]
    have hstep_pos : (0 : ℝ) ≤ 1 / M := by positivity
    have hd1 : ‖(γ (gridPt M j.val) : E) - (γ t : E)‖ < 1 := by
      rw [← dist_eq_norm]
      apply hδ
      rw [Subtype.dist_eq, Real.dist_eq, gridPt_val hMpos j.2.le]
      have hdiff : |(j.val : ℝ) / M - (t : ℝ)| ≤ 1 / M := by
        rw [abs_le]
        constructor <;> linarith
      exact lt_of_le_of_lt hdiff hMinv
    have hd2 : ‖(γ (gridPt M (j.val + 1)) : E) - (γ t : E)‖ < 1 := by
      rw [← dist_eq_norm]
      apply hδ
      rw [Subtype.dist_eq, Real.dist_eq, gridPt_val hMpos j.2]
      have hdiff : |((j.val + 1 : ℕ) : ℝ) / M - (t : ℝ)| ≤ 1 / M := by
        rw [abs_le]
        constructor <;> linarith
      exact lt_of_le_of_lt hdiff hMinv
    have hrewrite : P t - (γ t : E) =
        (1 - lam) • ((γ (gridPt M j.val) : E) - (γ t : E)) +
        lam • ((γ (gridPt M (j.val + 1)) : E) - (γ t : E)) := by
      rw [hPeq]; module
    rw [hrewrite]
    calc ‖(1 - lam) • ((γ (gridPt M j.val) : E) - (γ t : E)) +
          lam • ((γ (gridPt M (j.val + 1)) : E) - (γ t : E))‖
      _ ≤ ‖(1 - lam) • ((γ (gridPt M j.val) : E) - (γ t : E))‖ +
          ‖lam • ((γ (gridPt M (j.val + 1)) : E) - (γ t : E))‖ := norm_add_le _ _
      _ = (1 - lam) * ‖(γ (gridPt M j.val) : E) - (γ t : E)‖ +
          lam * ‖(γ (gridPt M (j.val + 1)) : E) - (γ t : E)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hlam0]
      _ < (1 - lam) * 1 + lam * 1 := by
          by_cases hlam0' : lam = 0
          · rw [hlam0']; linarith
          · by_cases hlam1' : lam = 1
            · rw [hlam1']; linarith
            · have h1 : (1 - lam) * ‖(γ (gridPt M j.val) : E) - (γ t : E)‖ < (1 - lam) * 1 :=
                mul_lt_mul_of_pos_left hd1 (sub_pos.mpr (lt_of_le_of_ne hlam1 hlam1'))
              have h2 : lam * ‖(γ (gridPt M (j.val + 1)) : E) - (γ t : E)‖ < lam * 1 :=
                mul_lt_mul_of_pos_left hd2 (lt_of_le_of_ne hlam0 (Ne.symm hlam0'))
              linarith
      _ = 1 := by ring
  have hlin_ne : ∀ (s t : I), (1 - (s : ℝ)) • (γ t : E) + (s : ℝ) • P t ≠ 0 := by
    intro s t hzero
    have hnorm1 : ‖(γ t : E)‖ = 1 := norm_eq_of_mem_sphere (γ t)
    have hrew : (1 - (s : ℝ)) • (γ t : E) + (s : ℝ) • P t =
        (γ t : E) + (s : ℝ) • (P t - (γ t : E)) := by module
    rw [hrew] at hzero
    have h1 : ‖(γ t : E)‖ = ‖(s : ℝ) • (P t - (γ t : E))‖ := by
      have heq := eq_neg_of_add_eq_zero_left hzero
      conv_lhs => rw [heq]
      rw [norm_neg]
    rw [hnorm1, norm_smul, Real.norm_of_nonneg s.2.1] at h1
    have hlt : (s : ℝ) * ‖P t - (γ t : E)‖ < 1 := by
      calc (s : ℝ) * ‖P t - (γ t : E)‖ ≤ 1 * ‖P t - (γ t : E)‖ :=
            mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg _)
        _ < 1 := by simpa using hP_dist t
    linarith
  have hP_ne : ∀ t : I, P t ≠ 0 := by
    intro t
    have h1 := hlin_ne 1 t
    simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] at h1
    exact h1
  let phat : Path x x :=
    { toFun := fun t => ⟨‖P t‖⁻¹ • P t, by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hP_ne t))]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (hP_cont.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hP_ne t)).smul hP_cont
      source' := by
        apply Subtype.ext
        simp [hP0, norm_eq_of_mem_sphere x]
      target' := by
        apply Subtype.ext
        simp [hP1, norm_eq_of_mem_sphere x] }
  have hhom1 : Path.Homotopic γ phat := by
    let F : I × I → E := fun p => (1 - (p.1 : ℝ)) • (γ p.2 : E) + (p.1 : ℝ) • P p.2
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun p : I × I => (1 - (p.1 : ℝ)) • (γ p.2 : E)) :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hcontE.comp continuous_snd)
      have h2 : Continuous (fun p : I × I => (p.1 : ℝ) • P p.2) :=
        (continuous_subtype_val.comp continuous_fst).smul (hP_cont.comp continuous_snd)
      exact h1.add h2
    have hF_ne : ∀ p : I × I, F p ≠ 0 := fun p => hlin_ne p.1 p.2
    refine ⟨{
      toFun := fun p => ⟨‖F p‖⁻¹ • F p, by
        simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hF_ne p))]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (hF_cont.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hF_ne p)).smul hF_cont
      map_zero_left := fun t => by
        apply Subtype.ext
        simp [F, norm_eq_of_mem_sphere (γ t)]
      map_one_left := fun t => by
        apply Subtype.ext
        simp [F, phat]
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · apply Subtype.ext
          have hFs : F (s, 0) = (x : E) := by
            simp only [F, Path.source, hP0]; module
          simp [hFs, norm_eq_of_mem_sphere x]
        · apply Subtype.ext
          have hFs : F (s, 1) = (x : E) := by
            simp only [F, Path.target, hP1]; module
          simp [hFs, norm_eq_of_mem_sphere x]
    }⟩
  let V : Fin M → Submodule ℝ E := fun j =>
    Submodule.span ℝ {(γ (gridPt M j.val) : E), (γ (gridPt M (j.val + 1)) : E)}
  have hV_ne_top : ∀ j : Fin M, V j ≠ ⊤ := by
    intro j htop
    have hle : Module.finrank ℝ (V j) ≤ 2 :=
      finrank_span_pair_le_two (γ (gridPt M j.val) : E) (γ (gridPt M (j.val + 1)) : E)
    rw [htop, finrank_top] at hle
    omega
  obtain ⟨w, hw⟩ := exists_notMem_finset_submodules (Finset.univ.image V) (by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨j, -, rfl⟩
    exact hV_ne_top j)
  have hw_notMem : ∀ j : Fin M, w ∉ V j := fun j =>
    hw (V j) (Finset.mem_image_of_mem V (Finset.mem_univ j))
  have hw0 : w ≠ 0 := fun h => hw_notMem ⟨0, hMpos⟩ (h ▸ (V ⟨0, hMpos⟩).zero_mem)
  let v : Metric.sphere (0 : E) 1 :=
    ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]⟩
  have hmiss : ∀ t : I, phat t ≠ v := by
    intro t heq
    obtain ⟨j, -, -, hPeq⟩ := hP_seg t
    have hPt_mem : P t ∈ V j := by
      rw [hPeq]
      exact (V j).add_mem
        ((V j).smul_mem _ (Submodule.subset_span (by simp)))
        ((V j).smul_mem _ (Submodule.subset_span (by simp)))
    have hphat_mem : (phat t : E) ∈ V j := (V j).smul_mem _ hPt_mem
    have hv_mem : (v : E) ∈ V j := heq ▸ hphat_mem
    have hw_mem : w ∈ V j := by
      have := (V j).smul_mem ‖w‖ hv_mem
      simpa [v, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)] using this
    exact hw_notMem j hw_mem
  let φ := stereographic (norm_eq_of_mem_sphere v)
  have hphat_src : ∀ t : I, phat t ∈ φ.source := fun t => by simpa [φ] using hmiss t
  have hx_src : x ∈ φ.source := by simpa [phat.source] using hphat_src 0
  have hφ_phat_cont : Continuous (fun t : I => φ (phat t)) :=
    φ.continuousOn.comp_continuous phat.continuous hphat_src
  have hhom2 : Path.Homotopic phat (Path.refl x) := by
    refine ⟨{
      toFun := fun p => φ.symm ((1 - (p.1 : ℝ)) • φ (phat p.2) + (p.1 : ℝ) • φ x)
      continuous_toFun := by
        have hc : Continuous (fun p : I × I =>
            (1 - (p.1 : ℝ)) • φ (phat p.2) + (p.1 : ℝ) • φ x) :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (hφ_phat_cont.comp continuous_snd)).add
            ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
        exact (continuous_stereoInvFun (norm_eq_of_mem_sphere v)).comp hc
      map_zero_left := fun t => by
        simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
        exact φ.left_inv (hphat_src t)
      map_one_left := fun t => by
        simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
        exact φ.left_inv hx_src
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · change φ.symm ((1 - (s : ℝ)) • φ (phat 0) + (s : ℝ) • φ x) = phat 0
          have hlin : (1 - (s : ℝ)) • φ (phat 0) + (s : ℝ) • φ x = φ x := by
            rw [phat.source]; module
          rw [hlin, φ.left_inv hx_src, phat.source]
        · change φ.symm ((1 - (s : ℝ)) • φ (phat 1) + (s : ℝ) • φ x) = phat 1
          have hlin : (1 - (s : ℝ)) • φ (phat 1) + (s : ℝ) • φ x = φ x := by
            rw [phat.target]; module
          rw [hlin, φ.left_inv hx_src, phat.target]
    }⟩
  exact hhom1.trans hhom2

/-! ### Part 4: Explicit oriented two-chart atlas on S^9 and SO(10) invariance -/

private abbrev E10 := EuclideanSpace ℝ (Fin 10)
private abbrev E9 := EuclideanSpace ℝ (Fin 9)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev S9 := Metric.sphere (0 : E10) 1

private noncomputable def cons10 (a : ℝ) (u : E9) : E10 :=
  WithLp.toLp 2 (Fin.cons a (fun i : Fin 9 => u i))

private noncomputable def tail10 (x : E10) : E9 :=
  WithLp.toLp 2 (fun i : Fin 9 => x i.succ)

@[simp] private lemma cons10_zero (a : ℝ) (u : E9) : cons10 a u 0 = a := rfl
@[simp] private lemma cons10_succ (a : ℝ) (u : E9) (i : Fin 9) : cons10 a u i.succ = u i := rfl
@[simp] private lemma tail10_apply (x : E10) (i : Fin 9) : tail10 x i = x i.succ := rfl

private lemma cons10_tail10 (x : E10) : cons10 (x 0) (tail10 x) = x := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

private lemma norm_sq_cons10 (a : ℝ) (u : E9) : ‖cons10 a u‖ ^ 2 = a ^ 2 + ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [Fin.sum_univ_succ]
  simp [cons10, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_E10_split (x : E10) : ‖x‖ ^ 2 = (x 0) ^ 2 + ‖tail10 x‖ ^ 2 := by
  conv_lhs => rw [← cons10_tail10 x]
  exact norm_sq_cons10 (x 0) (tail10 x)

private noncomputable def split10LinearEquiv : (ℝ × E9) ≃ₗ[ℝ] E10 where
  toFun p := cons10 p.1 p.2
  invFun x := (x 0, tail10 x)
  left_inv p := by ext <;> rfl
  right_inv x := cons10_tail10 x
  map_add' p q := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [cons10]
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [cons10]

private noncomputable def split10 : (ℝ × E9) ≃L[ℝ] E10 :=
  split10LinearEquiv.toContinuousLinearEquiv

@[simp] private lemma split10_apply (p : ℝ × E9) : split10 p = cons10 p.1 p.2 := rfl
@[simp] private lemma split10_symm_apply (x : E10) : split10.symm x = (x 0, tail10 x) := rfl

private noncomputable def splitSwap : (E9 × ℝ) ≃L[ℝ] E10 :=
  (ContinuousLinearEquiv.prodComm ℝ E9 ℝ).trans split10

@[simp] private lemma splitSwap_apply (p : E9 × ℝ) : splitSwap p = cons10 p.2 p.1 := rfl
@[simp] private lemma splitSwap_symm_apply (x : E10) : splitSwap.symm x = (tail10 x, x 0) := rfl

private noncomputable def refl0LinearEquiv : E9 ≃ₗ[ℝ] E9 where
  toFun u := WithLp.toLp 2 (fun i : Fin 9 => if i = 0 then -(u i) else u i)
  invFun u := WithLp.toLp 2 (fun i : Fin 9 => if i = 0 then -(u i) else u i)
  left_inv u := by
    ext i; dsimp only; split_ifs <;> simp
  right_inv u := by
    ext i; dsimp only; split_ifs <;> simp
  map_add' u v := by
    ext i; dsimp only; by_cases hi : i = 0 <;> simp [hi, add_comm]
  map_smul' c u := by
    ext i; dsimp only; by_cases hi : i = 0 <;> simp [hi]

private noncomputable def refl0 : E9 ≃L[ℝ] E9 :=
  refl0LinearEquiv.toContinuousLinearEquiv

@[simp] private lemma refl0_apply (u : E9) (i : Fin 9) :
    refl0 u i = if i = 0 then -(u i) else u i := rfl

@[simp] private lemma refl0_refl0 (u : E9) : refl0 (refl0 u) = u :=
  refl0LinearEquiv.left_inv u

private lemma norm_refl0 (u : E9) : ‖refl0 u‖ = ‖u‖ := by
  have hsq : ‖refl0 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [refl0_apply, Real.norm_eq_abs]
    split_ifs <;> simp
  nlinarith [norm_nonneg (refl0 u), norm_nonneg u]

private lemma det_refl0 : LinearMap.det refl0.toLinearMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 9) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b refl0.toLinearMap =
      Matrix.diagonal (fun i : Fin 9 => if i = 0 then (-1 : ℝ) else 1) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.diagonal_apply, b,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr]
    change (if i = 0 then -(EuclideanSpace.basisFun (Fin 9) ℝ j i)
      else EuclideanSpace.basisFun (Fin 9) ℝ j i) = _
    simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = 0 <;> simp [hi0]
    · by_cases hi0 : i = 0
      · have h0j : (0 : Fin 9) ≠ j := hi0 ▸ hij
        simp [hi0, h0j]
      · simp [hij, hi0]
  rw [hmat, Matrix.det_diagonal]
  have hprod : (∏ i : Fin 9, if i = 0 then (-1 : ℝ) else 1) = -1 := by
    rw [Fin.prod_univ_succ]
    simp
  exact hprod

private lemma stereoPosInv_mem (u : E9) :
    ((‖u‖ ^ 2 + 1)⁻¹ • cons10 (‖u‖ ^ 2 - 1) ((2 : ℝ) • u)) ∈ S9 := by
  rw [mem_sphere_zero_iff_norm]
  have hpos : (0 : ℝ) < ‖u‖ ^ 2 + 1 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  suffices h : ‖cons10 (‖u‖ ^ 2 - 1) ((2 : ℝ) • u)‖ = ‖u‖ ^ 2 + 1 by
    rw [h, inv_mul_cancel₀ hpos.ne']
  have hsq : ‖cons10 (‖u‖ ^ 2 - 1) ((2 : ℝ) • u)‖ ^ 2 = (‖u‖ ^ 2 + 1) ^ 2 := by
    rw [norm_sq_cons10, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    ring
  nlinarith [norm_nonneg (cons10 (‖u‖ ^ 2 - 1) ((2 : ℝ) • u))]

private lemma stereoNegInv_mem (v : E9) :
    ((‖v‖ ^ 2 + 1)⁻¹ • cons10 (1 - ‖v‖ ^ 2) ((2 : ℝ) • refl0 v)) ∈ S9 := by
  rw [mem_sphere_zero_iff_norm]
  have hpos : (0 : ℝ) < ‖v‖ ^ 2 + 1 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  suffices h : ‖cons10 (1 - ‖v‖ ^ 2) ((2 : ℝ) • refl0 v)‖ = ‖v‖ ^ 2 + 1 by
    rw [h, inv_mul_cancel₀ hpos.ne']
  have hsq : ‖cons10 (1 - ‖v‖ ^ 2) ((2 : ℝ) • refl0 v)‖ ^ 2 = (‖v‖ ^ 2 + 1) ^ 2 := by
    rw [norm_sq_cons10, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), norm_refl0]
    ring
  nlinarith [norm_nonneg (cons10 (1 - ‖v‖ ^ 2) ((2 : ℝ) • refl0 v))]

private noncomputable def chartPos : OpenPartialHomeomorph S9 E9 where
  toFun x := (1 - (x : E10) 0)⁻¹ • tail10 (x : E10)
  invFun u := ⟨(‖u‖ ^ 2 + 1)⁻¹ • cons10 (‖u‖ ^ 2 - 1) ((2 : ℝ) • u), stereoPosInv_mem u⟩
  source := {x : S9 | (x : E10) 0 ≠ 1}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' u _ := by
    change ((‖u‖ ^ 2 + 1)⁻¹ • cons10 (‖u‖ ^ 2 - 1) ((2 : ℝ) • u)) 0 ≠ 1
    simp only [PiLp.smul_apply, smul_eq_mul, cons10_zero]
    have hpos : (0 : ℝ) < ‖u‖ ^ 2 + 1 := by positivity
    intro heq
    have h1 : ‖u‖ ^ 2 - 1 = ‖u‖ ^ 2 + 1 := by
      have := congr_arg ((‖u‖ ^ 2 + 1) * ·) heq
      field_simp [hpos.ne'] at this
      linarith
    linarith
  left_inv' x hx := by
    apply Subtype.ext
    have hx1 : (x : E10) 0 ≠ 1 := hx
    have hnorm : ((x : E10) 0) ^ 2 + ‖tail10 (x : E10)‖ ^ 2 = 1 := by
      rw [← norm_sq_E10_split, norm_eq_of_mem_sphere x]; norm_num
    have h1m : 1 - (x : E10) 0 ≠ 0 := sub_ne_zero.mpr hx1.symm
    have h1m_pos : 0 < 1 - (x : E10) 0 := by
      have hle : (x : E10) 0 ≤ 1 := by nlinarith [sq_nonneg ‖tail10 (x : E10)‖]
      exact lt_of_le_of_ne (sub_nonneg.mpr hle) h1m.symm
    have hu_sq : ‖(1 - (x : E10) 0)⁻¹ • tail10 (x : E10)‖ ^ 2 =
        (1 + (x : E10) 0) / (1 - (x : E10) 0) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1m_pos.le), mul_pow, inv_pow]
      have htail : ‖tail10 (x : E10)‖ ^ 2 = (1 - (x : E10) 0) * (1 + (x : E10) 0) := by linarith
      rw [htail]
      field_simp [h1m]
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [PiLp.smul_apply, smul_eq_mul, cons10_zero, hu_sq]
      field_simp [h1m]
      ring
    · intro j
      simp only [PiLp.smul_apply, smul_eq_mul, cons10_succ, tail10_apply, hu_sq]
      field_simp [h1m]
      ring
  right_inv' u _ := by
    have hpos : (0 : ℝ) < ‖u‖ ^ 2 + 1 := by positivity
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, tail10_apply, cons10_zero, cons10_succ]
    field_simp [hpos.ne']
    ring
  open_source := by
    have hc : Continuous (fun x : S9 => (x : E10) 0) :=
      (EuclideanSpace.proj (0 : Fin 10)).continuous.comp continuous_subtype_val
    exact isOpen_ne.preimage hc
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hc0 : Continuous (fun x : S9 => (x : E10) 0) :=
      (EuclideanSpace.proj (0 : Fin 10)).continuous.comp continuous_subtype_val
    have hct : Continuous (fun x : S9 => tail10 (x : E10)) :=
      (ContinuousLinearMap.snd ℝ ℝ E9).continuous.comp
        (split10.symm.continuous.comp continuous_subtype_val)
    have hinv : ContinuousOn (fun x : S9 => (1 - (x : E10) 0)⁻¹) {x : S9 | (x : E10) 0 ≠ 1} :=
      ((continuous_const (y := (1 : ℝ))).sub hc0).continuousOn.inv₀ fun x hx =>
        sub_ne_zero.mpr (Ne.symm hx)
    exact hinv.smul hct.continuousOn
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun u : E9 => (‖u‖ ^ 2 + 1)⁻¹) :=
      ((continuous_norm.pow 2).add (continuous_const (y := (1 : ℝ)))).inv₀ fun u => by
        exact ne_of_gt (by positivity : (0 : ℝ) < ‖u‖ ^ 2 + 1)
    have h2 : Continuous (fun u : E9 => cons10 (‖u‖ ^ 2 - 1) ((2 : ℝ) • u)) :=
      split10.continuous.comp
        (((continuous_norm.pow 2).sub (continuous_const (y := (1 : ℝ)))).prodMk
          ((continuous_const (y := (2 : ℝ))).smul continuous_id))
    exact h1.smul h2

private noncomputable def chartNeg : OpenPartialHomeomorph S9 E9 where
  toFun x := (1 + (x : E10) 0)⁻¹ • refl0 (tail10 (x : E10))
  invFun v := ⟨(‖v‖ ^ 2 + 1)⁻¹ • cons10 (1 - ‖v‖ ^ 2) ((2 : ℝ) • refl0 v), stereoNegInv_mem v⟩
  source := {x : S9 | (x : E10) 0 ≠ -1}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' v _ := by
    change ((‖v‖ ^ 2 + 1)⁻¹ • cons10 (1 - ‖v‖ ^ 2) ((2 : ℝ) • refl0 v)) 0 ≠ -1
    simp only [PiLp.smul_apply, smul_eq_mul, cons10_zero]
    have hpos : (0 : ℝ) < ‖v‖ ^ 2 + 1 := by positivity
    intro heq
    have h1 : 1 - ‖v‖ ^ 2 = -(‖v‖ ^ 2 + 1) := by
      have := congr_arg ((‖v‖ ^ 2 + 1) * ·) heq
      field_simp [hpos.ne'] at this
      linarith
    linarith
  left_inv' x hx := by
    apply Subtype.ext
    have hx1 : (x : E10) 0 ≠ -1 := hx
    have hnorm : ((x : E10) 0) ^ 2 + ‖tail10 (x : E10)‖ ^ 2 = 1 := by
      rw [← norm_sq_E10_split, norm_eq_of_mem_sphere x]; norm_num
    have h1p : 1 + (x : E10) 0 ≠ 0 := by intro h; apply hx1; linarith
    have h1p_pos : 0 < 1 + (x : E10) 0 := by
      have hge : -1 ≤ (x : E10) 0 := by nlinarith [sq_nonneg ‖tail10 (x : E10)‖]
      exact lt_of_le_of_ne (by linarith) h1p.symm
    have hv_sq : ‖(1 + (x : E10) 0)⁻¹ • refl0 (tail10 (x : E10))‖ ^ 2 =
        (1 - (x : E10) 0) / (1 + (x : E10) 0) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1p_pos.le), norm_refl0, mul_pow, inv_pow]
      have htail : ‖tail10 (x : E10)‖ ^ 2 = (1 + (x : E10) 0) * (1 - (x : E10) 0) := by linarith
      rw [htail]
      field_simp [h1p]
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [PiLp.smul_apply, smul_eq_mul, cons10_zero, hv_sq]
      field_simp [h1p]
      ring
    · intro j
      have href : refl0 ((1 + (x : E10) 0)⁻¹ • refl0 (tail10 (x : E10))) =
          (1 + (x : E10) 0)⁻¹ • tail10 (x : E10) := by
        rw [map_smul, refl0_refl0]
      simp only [hv_sq, href, PiLp.smul_apply, smul_eq_mul, cons10_succ, tail10_apply]
      field_simp [h1p]
      ring
  right_inv' v _ := by
    have hpos : (0 : ℝ) < ‖v‖ ^ 2 + 1 := by positivity
    have htail : tail10 ((‖v‖ ^ 2 + 1)⁻¹ • cons10 (1 - ‖v‖ ^ 2) ((2 : ℝ) • refl0 v)) =
        (‖v‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • refl0 v) := by
      ext i; simp [tail10, cons10]
    have h0 : ((‖v‖ ^ 2 + 1)⁻¹ • cons10 (1 - ‖v‖ ^ 2) ((2 : ℝ) • refl0 v)) 0 =
        (‖v‖ ^ 2 + 1)⁻¹ * (1 - ‖v‖ ^ 2) := by
      simp [cons10]
    dsimp only
    rw [htail, h0, map_smul, map_smul, refl0_refl0]
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hpos.ne']
    ring
  open_source := by
    have hc : Continuous (fun x : S9 => (x : E10) 0) :=
      (EuclideanSpace.proj (0 : Fin 10)).continuous.comp continuous_subtype_val
    exact isOpen_ne.preimage hc
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hc0 : Continuous (fun x : S9 => (x : E10) 0) :=
      (EuclideanSpace.proj (0 : Fin 10)).continuous.comp continuous_subtype_val
    have hct : Continuous (fun x : S9 => refl0 (tail10 (x : E10))) :=
      refl0.continuous.comp ((ContinuousLinearMap.snd ℝ ℝ E9).continuous.comp
        (split10.symm.continuous.comp continuous_subtype_val))
    have hinv : ContinuousOn (fun x : S9 => (1 + (x : E10) 0)⁻¹) {x : S9 | (x : E10) 0 ≠ -1} :=
      ((continuous_const (y := (1 : ℝ))).add hc0).continuousOn.inv₀ fun x hx h => by
        change 1 + (x : E10) 0 = 0 at h
        exact hx (by linarith)
    exact hinv.smul hct.continuousOn
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun v : E9 => (‖v‖ ^ 2 + 1)⁻¹) :=
      ((continuous_norm.pow 2).add (continuous_const (y := (1 : ℝ)))).inv₀ fun v => by
        exact ne_of_gt (by positivity : (0 : ℝ) < ‖v‖ ^ 2 + 1)
    have h2 : Continuous (fun v : E9 => cons10 (1 - ‖v‖ ^ 2) ((2 : ℝ) • refl0 v)) :=
      split10.continuous.comp
        (((continuous_const (y := (1 : ℝ))).sub (continuous_norm.pow 2)).prodMk
          ((continuous_const (y := (2 : ℝ))).smul refl0.continuous))
    exact h1.smul h2

private noncomputable def chartOf (b : Bool) : OpenPartialHomeomorph S9 E9 :=
  if b then chartPos else chartNeg

private lemma mem_chartOf_source (x : S9) : ∃ b : Bool, x ∈ (chartOf b).source := by
  by_cases h : (x : E10) 0 = 1
  · refine ⟨false, ?_⟩
    change (x : E10) 0 ≠ -1
    rw [h]; norm_num
  · exact ⟨true, h⟩

private noncomputable def psiPos (p : ℝ × E9) : E10 :=
  p.1 • (chartPos.symm p.2 : E10)

private noncomputable def psiNeg (p : ℝ × E9) : E10 :=
  p.1 • (chartNeg.symm p.2 : E10)

private noncomputable def psiOf (b : Bool) (p : ℝ × E9) : E10 :=
  if b then psiPos p else psiNeg p

private noncomputable def psiPosInv (w : E10) : ℝ × E9 :=
  (‖w‖, (‖w‖ - w 0)⁻¹ • tail10 w)

private noncomputable def psiNegInv (w : E10) : ℝ × E9 :=
  (‖w‖, (‖w‖ + w 0)⁻¹ • refl0 (tail10 w))

private noncomputable def psiInvOf (b : Bool) (w : E10) : ℝ × E9 :=
  if b then psiPosInv w else psiNegInv w

private def domPos : Set E10 := {w : E10 | w 0 < ‖w‖}
private def domNeg : Set E10 := {w : E10 | -‖w‖ < w 0}
private def domOf (b : Bool) : Set E10 := if b then domPos else domNeg

private lemma isOpen_domOf (b : Bool) : IsOpen (domOf b) := by
  have hc0 : Continuous (fun w : E10 => w 0) := (EuclideanSpace.proj (0 : Fin 10)).continuous
  cases b
  · exact isOpen_lt continuous_norm.neg hc0
  · exact isOpen_lt hc0 continuous_norm

private lemma ne_zero_of_mem_domOf {b : Bool} {w : E10} (hw : w ∈ domOf b) : w ≠ 0 := by
  intro h0
  cases b
  · simp [domOf, domNeg, h0] at hw
  · simp [domOf, domPos, h0] at hw

private lemma contDiff_psiOf (b : Bool) : ContDiff ℝ ∞ (psiOf b) := by
  have hsq : ContDiff ℝ ∞ (fun p : ℝ × E9 => ‖p.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd
  have hinv : ContDiff ℝ ∞ (fun p : ℝ × E9 => (‖p.2‖ ^ 2 + 1)⁻¹) :=
    (hsq.add (contDiff_const (c := (1 : ℝ)))).inv fun p => by positivity
  cases b
  · have hvec : ContDiff ℝ ∞ (fun p : ℝ × E9 =>
        cons10 (1 - ‖p.2‖ ^ 2) ((2 : ℝ) • refl0 p.2)) :=
      split10.contDiff.comp
        (((contDiff_const (c := (1 : ℝ))).sub hsq).prodMk
          ((contDiff_const (c := (2 : ℝ))).smul (refl0.contDiff.comp contDiff_snd)))
    exact contDiff_fst.smul (hinv.smul hvec)
  · have hvec : ContDiff ℝ ∞ (fun p : ℝ × E9 =>
        cons10 (‖p.2‖ ^ 2 - 1) ((2 : ℝ) • p.2)) :=
      split10.contDiff.comp
        ((hsq.sub (contDiff_const (c := (1 : ℝ)))).prodMk
          ((contDiff_const (c := (2 : ℝ))).smul contDiff_snd))
    exact contDiff_fst.smul (hinv.smul hvec)

private lemma contDiffOn_psiInvOf (b : Bool) : ContDiffOn ℝ ∞ (psiInvOf b) (domOf b) := by
  have hnorm : ContDiffOn ℝ ∞ (fun w : E10 => ‖w‖) (domOf b) := fun w hw =>
    (contDiffAt_norm ℝ (ne_zero_of_mem_domOf hw)).contDiffWithinAt
  have hc0 : ContDiffOn ℝ ∞ (fun w : E10 => w 0) (domOf b) :=
    ((ContinuousLinearMap.fst ℝ ℝ E9).comp split10.symm.toContinuousLinearMap).contDiff.contDiffOn
  have htail : ContDiffOn ℝ ∞ tail10 (domOf b) :=
    ((ContinuousLinearMap.snd ℝ ℝ E9).comp split10.symm.toContinuousLinearMap).contDiff.contDiffOn
  cases b
  · refine hnorm.prodMk ?_
    refine ((hnorm.add hc0).inv fun w hw => ?_).smul (refl0.contDiff.comp_contDiffOn htail)
    have : -‖w‖ < w 0 := hw
    linarith
  · refine hnorm.prodMk ?_
    refine ((hnorm.sub hc0).inv fun w hw => ?_).smul htail
    have : w 0 < ‖w‖ := hw
    linarith

private lemma psiOf_mem_domOf (b : Bool) {r : ℝ} (hr : 0 < r) (u : E9) :
    psiOf b (r, u) ∈ domOf b := by
  cases b
  · change -‖r • (chartNeg.symm u : E10)‖ < (r • (chartNeg.symm u : E10)) 0
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere, mul_one,
      PiLp.smul_apply, smul_eq_mul]
    have hgt : -1 < (chartNeg.symm u : E10) 0 := by
      have hne : (chartNeg.symm u : E10) 0 ≠ -1 := chartNeg.map_target (Set.mem_univ u)
      have hge : -1 ≤ (chartNeg.symm u : E10) 0 := by
        have hsq := norm_sq_E10_split (chartNeg.symm u : E10)
        rw [norm_eq_of_mem_sphere] at hsq
        nlinarith [sq_nonneg ‖tail10 (chartNeg.symm u : E10)‖]
      exact lt_of_le_of_ne hge hne.symm
    nlinarith
  · change (r • (chartPos.symm u : E10)) 0 < ‖r • (chartPos.symm u : E10)‖
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere, mul_one,
      PiLp.smul_apply, smul_eq_mul]
    have hlt : (chartPos.symm u : E10) 0 < 1 := by
      have hne : (chartPos.symm u : E10) 0 ≠ 1 := chartPos.map_target (Set.mem_univ u)
      have hle : (chartPos.symm u : E10) 0 ≤ 1 := by
        have hsq := norm_sq_E10_split (chartPos.symm u : E10)
        rw [norm_eq_of_mem_sphere] at hsq
        nlinarith [sq_nonneg ‖tail10 (chartPos.symm u : E10)‖]
      exact lt_of_le_of_ne hle hne
    nlinarith

private lemma psiInvOf_comp_psiOf (b : Bool) {r : ℝ} (hr : 0 < r) (u : E9) :
    psiInvOf b (psiOf b (r, u)) = (r, u) := by
  have hscale : ∀ (x : S9), ‖r • (x : E10)‖ = r := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere, mul_one]
  cases b
  · simp only [psiInvOf, psiOf, psiNegInv, psiNeg, Bool.false_eq_true, ↓reduceIte]
    refine Prod.ext (hscale (chartNeg.symm u)) ?_
    have h1 := hscale (chartNeg.symm u)
    have ht : tail10 (r • (chartNeg.symm u : E10)) = r • tail10 (chartNeg.symm u : E10) := by
      ext i; simp [tail10]
    have h0 : (r • (chartNeg.symm u : E10)) 0 = r * (chartNeg.symm u : E10) 0 := rfl
    rw [h1, ht, h0, map_smul, smul_smul]
    have hcoeff : (r + r * (chartNeg.symm u : E10) 0)⁻¹ * r =
        (1 + (chartNeg.symm u : E10) 0)⁻¹ := by
      rw [show r + r * (chartNeg.symm u : E10) 0 = r * (1 + (chartNeg.symm u : E10) 0) by ring,
        mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    rw [hcoeff]
    exact chartNeg.right_inv (Set.mem_univ u)
  · simp only [psiInvOf, psiOf, psiPosInv, psiPos, ↓reduceIte]
    refine Prod.ext (hscale (chartPos.symm u)) ?_
    have h1 := hscale (chartPos.symm u)
    have ht : tail10 (r • (chartPos.symm u : E10)) = r • tail10 (chartPos.symm u : E10) := by
      ext i; simp [tail10]
    have h0 : (r • (chartPos.symm u : E10)) 0 = r * (chartPos.symm u : E10) 0 := rfl
    rw [h1, ht, h0, smul_smul]
    have hcoeff : (r - r * (chartPos.symm u : E10) 0)⁻¹ * r =
        (1 - (chartPos.symm u : E10) 0)⁻¹ := by
      rw [show r - r * (chartPos.symm u : E10) 0 = r * (1 - (chartPos.symm u : E10) 0) by ring,
        mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    rw [hcoeff]
    exact chartPos.right_inv (Set.mem_univ u)

private lemma continuous_clm_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    Continuous (fun L : V →L[ℝ] V => LinearMap.det L.toLinearMap) := by
  let b := Module.finBasis ℝ V
  have heq : (fun L : V →L[ℝ] V => LinearMap.det L.toLinearMap) =
      fun L => Matrix.det (LinearMap.toMatrix b b L.toLinearMap) := by
    ext L; exact (LinearMap.det_toMatrix b L.toLinearMap).symm
  rw [heq]
  refine Continuous.matrix_det ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hentry : (fun L : V →L[ℝ] V => LinearMap.toMatrix b b L.toLinearMap i j) =
      fun L => b.repr (L (b j)) i := by
    ext L; simp [LinearMap.toMatrix_apply]
  rw [hentry]
  exact (continuous_apply i).comp
    (b.equivFunL.continuous.comp (ContinuousLinearMap.apply ℝ V (b j)).continuous)

private noncomputable def detPsi (b : Bool) (u : E9) : ℝ :=
  LinearMap.det (split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf b) (1, u))).toLinearMap

private lemma detPsi_ne_zero (b : Bool) (u : E9) : detPsi b u ≠ 0 := by
  have hd1 : DifferentiableAt ℝ (psiOf b) (1, u) :=
    (contDiff_psiOf b).differentiable (by simp) (1, u)
  have hd2 : DifferentiableAt ℝ (psiInvOf b) (psiOf b (1, u)) :=
    ((contDiffOn_psiInvOf b).differentiableOn (by simp)).differentiableAt
      ((isOpen_domOf b).mem_nhds (psiOf_mem_domOf b zero_lt_one u))
  have heq : psiInvOf b ∘ psiOf b =ᶠ[𝓝 (1, u)] id := by
    have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E9)) := isOpen_Ioi.prod isOpen_univ
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨Set.mem_Ioi.mpr zero_lt_one, Set.mem_univ u⟩) ?_
    rintro ⟨r, v⟩ ⟨hr, -⟩
    exact psiInvOf_comp_psiOf b hr v
  have hcomp : (fderiv ℝ (psiInvOf b) (psiOf b (1, u))).comp (fderiv ℝ (psiOf b) (1, u)) =
      ContinuousLinearMap.id ℝ (ℝ × E9) := by
    rw [← fderiv_comp (1, u) hd2 hd1, heq.fderiv_eq, fderiv_id]
  intro hzero
  have hmul : LinearMap.det
      (((fderiv ℝ (psiInvOf b) (psiOf b (1, u))).comp split10.toContinuousLinearMap).toLinearMap.comp
      (split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf b) (1, u))).toLinearMap) = 1 := by
    have hlin :
        ((fderiv ℝ (psiInvOf b) (psiOf b (1, u))).comp split10.toContinuousLinearMap).toLinearMap.comp
        (split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf b) (1, u))).toLinearMap =
        LinearMap.id := by
      refine LinearMap.ext fun p => ?_
      have := congr_arg (fun L => L p) hcomp
      simpa [cons10_tail10] using this
    rw [hlin, LinearMap.det_id]
  rw [LinearMap.det_comp] at hmul
  dsimp only [detPsi] at hzero
  rw [hzero, mul_zero] at hmul
  norm_num at hmul

private lemma detPsi_at_zero_neg (b : Bool) : detPsi b 0 < 0 := by
  let p0 : ℝ × E9 := (1, 0)
  have hnorm_sq0 : HasFDerivAt (fun p : ℝ × E9 => ‖p.2‖ ^ 2) (0 : ℝ × E9 →L[ℝ] ℝ) p0 := by
    have h0 : HasFDerivAt (fun u : E9 => ‖u‖ ^ 2) (0 : E9 →L[ℝ] ℝ) 0 := by
      have hs := (hasStrictFDerivAt_norm_sq (0 : E9)).hasFDerivAt
      simpa using hs
    have h1 := h0.comp p0 (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E9) (p := p0))
    rw [ContinuousLinearMap.zero_comp] at h1
    exact h1
  have hinv0 : HasFDerivAt (fun p : ℝ × E9 => (‖p.2‖ ^ 2 + 1)⁻¹) (0 : ℝ × E9 →L[ℝ] ℝ) p0 := by
    have hadd : HasFDerivAt (fun p : ℝ × E9 => ‖p.2‖ ^ 2 + 1) (0 : ℝ × E9 →L[ℝ] ℝ) p0 := by
      have ha := hnorm_sq0.fun_add (hasFDerivAt_const (1 : ℝ) p0)
      rwa [add_zero] at ha
    have h1 := (hasFDerivAt_inv (by positivity : (‖p0.2‖ ^ 2 + 1 : ℝ) ≠ 0)).comp p0 hadd
    rw [ContinuousLinearMap.comp_zero] at h1
    exact h1
  cases b
  · have hf1 : HasFDerivAt
        (fun p : ℝ × E9 => p.1 * ((‖p.2‖ ^ 2 + 1)⁻¹ * (1 - ‖p.2‖ ^ 2)))
        (ContinuousLinearMap.fst ℝ ℝ E9) p0 := by
      have hsub : HasFDerivAt (fun p : ℝ × E9 => 1 - ‖p.2‖ ^ 2) (0 : ℝ × E9 →L[ℝ] ℝ) p0 := by
        simpa using (hasFDerivAt_const (1 : ℝ) p0).fun_sub hnorm_sq0
      have hmul1 : HasFDerivAt (fun p : ℝ × E9 => (‖p.2‖ ^ 2 + 1)⁻¹ * (1 - ‖p.2‖ ^ 2))
          (0 : ℝ × E9 →L[ℝ] ℝ) p0 := by
        simpa using hinv0.fun_mul hsub
      have hmul2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E9) (p := p0)).fun_mul hmul1
      have hL : p0.1 • (0 : ℝ × E9 →L[ℝ] ℝ) +
          ((‖p0.2‖ ^ 2 + 1)⁻¹ * (1 - ‖p0.2‖ ^ 2)) • ContinuousLinearMap.fst ℝ ℝ E9 =
          ContinuousLinearMap.fst ℝ ℝ E9 := by
        simp [p0]
      rwa [hL] at hmul2
    have hf2 : HasFDerivAt
        (fun p : ℝ × E9 => (p.1 * (‖p.2‖ ^ 2 + 1)⁻¹ * 2) • refl0 p.2)
        ((2 : ℝ) • refl0.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E9)) p0 := by
      have hscal : HasFDerivAt (fun p : ℝ × E9 => p.1 * (‖p.2‖ ^ 2 + 1)⁻¹ * 2)
          ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ E9) p0 := by
        have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E9) (p := p0)).fun_mul hinv0).fun_mul
          (hasFDerivAt_const (2 : ℝ) p0)
        have hL : (p0.1 * (‖p0.2‖ ^ 2 + 1)⁻¹) • (0 : ℝ × E9 →L[ℝ] ℝ) +
            (2 : ℝ) • (p0.1 • (0 : ℝ × E9 →L[ℝ] ℝ) +
              (‖p0.2‖ ^ 2 + 1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ E9) =
            (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ E9 := by
          simp [p0]
        rwa [hL] at h1
      have hvec : HasFDerivAt (fun p : ℝ × E9 => refl0 p.2)
          (refl0.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E9)) p0 :=
        refl0.hasFDerivAt.comp p0 (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E9) (p := p0))
      have hsm := hscal.fun_smul hvec
      have hL : (p0.1 * (‖p0.2‖ ^ 2 + 1)⁻¹ * 2) •
            (refl0.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E9)) +
          ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ E9).smulRight (refl0 p0.2) =
          (2 : ℝ) • refl0.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E9) := by
        simp [p0]
      rwa [hL] at hsm
    have hprod : HasFDerivAt (fun p : ℝ × E9 => split10.symm (psiOf false p))
        ((ContinuousLinearMap.fst ℝ ℝ E9).prod
          ((2 : ℝ) • refl0.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E9))) p0 := by
      have heq : (fun p : ℝ × E9 => split10.symm (psiOf false p)) =
          fun p => (p.1 * ((‖p.2‖ ^ 2 + 1)⁻¹ * (1 - ‖p.2‖ ^ 2)),
                    (p.1 * (‖p.2‖ ^ 2 + 1)⁻¹ * 2) • refl0 p.2) := by
        ext p
        · simp [psiOf, psiNeg, chartNeg, cons10]
        · simp [psiOf, psiNeg, chartNeg, tail10, cons10, mul_assoc]
      rw [heq]
      exact hf1.prodMk hf2
    have hfd : split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf false) p0) =
        (ContinuousLinearMap.fst ℝ ℝ E9).prod
          ((2 : ℝ) • refl0.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E9)) := by
      have hd := (contDiff_psiOf false).differentiable (by simp) p0
      have h1 : HasFDerivAt (split10.symm ∘ psiOf false)
          (split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf false) p0)) p0 :=
        split10.symm.hasFDerivAt.comp p0 hd.hasFDerivAt
      exact h1.unique hprod
    dsimp only [detPsi]
    change LinearMap.det
      (split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf false) p0)).toLinearMap < 0
    rw [hfd]
    have hpm : ((ContinuousLinearMap.fst ℝ ℝ E9).prod
        ((2 : ℝ) • refl0.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ E9))).toLinearMap =
        LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) ((2 : ℝ) • refl0.toLinearMap) := by
      refine LinearMap.ext fun p => ?_
      ext <;> simp
    rw [hpm, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, det_refl0,
      finrank_euclideanSpace_fin]
    norm_num
  · have hf1 : HasFDerivAt
        (fun p : ℝ × E9 => p.1 * ((‖p.2‖ ^ 2 + 1)⁻¹ * (‖p.2‖ ^ 2 - 1)))
        (-(ContinuousLinearMap.fst ℝ ℝ E9)) p0 := by
      have hsub : HasFDerivAt (fun p : ℝ × E9 => ‖p.2‖ ^ 2 - 1) (0 : ℝ × E9 →L[ℝ] ℝ) p0 := by
        simpa using hnorm_sq0.fun_sub (hasFDerivAt_const (1 : ℝ) p0)
      have hmul1 : HasFDerivAt (fun p : ℝ × E9 => (‖p.2‖ ^ 2 + 1)⁻¹ * (‖p.2‖ ^ 2 - 1))
          (0 : ℝ × E9 →L[ℝ] ℝ) p0 := by
        simpa using hinv0.fun_mul hsub
      have hmul2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E9) (p := p0)).fun_mul hmul1
      have hL : p0.1 • (0 : ℝ × E9 →L[ℝ] ℝ) +
          ((‖p0.2‖ ^ 2 + 1)⁻¹ * (‖p0.2‖ ^ 2 - 1)) • ContinuousLinearMap.fst ℝ ℝ E9 =
          -(ContinuousLinearMap.fst ℝ ℝ E9) := by
        refine ContinuousLinearMap.ext fun q => ?_
        simp [p0]
      rwa [hL] at hmul2
    have hf2 : HasFDerivAt
        (fun p : ℝ × E9 => (p.1 * (‖p.2‖ ^ 2 + 1)⁻¹ * 2) • p.2)
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ E9) p0 := by
      have hscal : HasFDerivAt (fun p : ℝ × E9 => p.1 * (‖p.2‖ ^ 2 + 1)⁻¹ * 2)
          ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ E9) p0 := by
        have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E9) (p := p0)).fun_mul hinv0).fun_mul
          (hasFDerivAt_const (2 : ℝ) p0)
        have hL : (p0.1 * (‖p0.2‖ ^ 2 + 1)⁻¹) • (0 : ℝ × E9 →L[ℝ] ℝ) +
            (2 : ℝ) • (p0.1 • (0 : ℝ × E9 →L[ℝ] ℝ) +
              (‖p0.2‖ ^ 2 + 1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ E9) =
            (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ E9 := by
          simp [p0]
        rwa [hL] at h1
      have hsm := hscal.fun_smul (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E9) (p := p0))
      have hL : (p0.1 * (‖p0.2‖ ^ 2 + 1)⁻¹ * 2) • ContinuousLinearMap.snd ℝ ℝ E9 +
          ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ E9).smulRight p0.2 =
          (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ E9 := by
        simp [p0]
      rwa [hL] at hsm
    have hprod : HasFDerivAt (fun p : ℝ × E9 => split10.symm (psiOf true p))
        ((-(ContinuousLinearMap.fst ℝ ℝ E9)).prod
          ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ E9)) p0 := by
      have heq : (fun p : ℝ × E9 => split10.symm (psiOf true p)) =
          fun p => (p.1 * ((‖p.2‖ ^ 2 + 1)⁻¹ * (‖p.2‖ ^ 2 - 1)),
                    (p.1 * (‖p.2‖ ^ 2 + 1)⁻¹ * 2) • p.2) := by
        ext p
        · simp [psiOf, psiPos, chartPos, cons10]
        · simp [psiOf, psiPos, chartPos, tail10, cons10, mul_assoc]
      rw [heq]
      exact hf1.prodMk hf2
    have hfd : split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf true) p0) =
        (-(ContinuousLinearMap.fst ℝ ℝ E9)).prod
          ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ E9) := by
      have hd := (contDiff_psiOf true).differentiable (by simp) p0
      have h1 : HasFDerivAt (split10.symm ∘ psiOf true)
          (split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf true) p0)) p0 :=
        split10.symm.hasFDerivAt.comp p0 hd.hasFDerivAt
      exact h1.unique hprod
    dsimp only [detPsi]
    change LinearMap.det
      (split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf true) p0)).toLinearMap < 0
    rw [hfd]
    have hpm : ((-(ContinuousLinearMap.fst ℝ ℝ E9)).prod
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ E9)).toLinearMap =
        LinearMap.prodMap (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ((2 : ℝ) • (LinearMap.id : E9 →ₗ[ℝ] E9)) := by
      refine LinearMap.ext fun p => ?_
      ext <;> simp
    rw [hpm, LinearMap.det_prodMap, LinearMap.det_ring, LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace_fin]
    norm_num

private lemma detPsi_neg (b : Bool) (u : E9) : detPsi b u < 0 := by
  have hcont : Continuous (detPsi b) := by
    have hfd : Continuous (fun u : E9 => fderiv ℝ (psiOf b) (1, u)) :=
      ((contDiff_psiOf b).continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
    have hcomp : Continuous (fun u : E9 =>
        split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf b) (1, u))) :=
      (ContinuousLinearMap.compL ℝ (ℝ × E9) E10 (ℝ × E9)
        split10.symm.toContinuousLinearMap).continuous.comp hfd
    exact continuous_clm_det.comp hcomp
  by_contra hge
  push Not at hge
  have hpos : 0 < detPsi b u := lt_of_le_of_ne hge (detPsi_ne_zero b u).symm
  have h0_mem : (0 : ℝ) ∈ Set.Icc (detPsi b 0) (detPsi b u) :=
    ⟨(detPsi_at_zero_neg b).le, hpos.le⟩
  have hsub := isPreconnected_univ.intermediate_value (Set.mem_univ (0 : E9)) (Set.mem_univ u)
    hcont.continuousOn
  obtain ⟨v, -, hv⟩ := hsub h0_mem
  exact detPsi_ne_zero b v hv

private noncomputable def sphereHomeomorphOfIsometry (T : E10 ≃ₗᵢ[ℝ] E10) : S9 ≃ₜ S9 where
  toFun x := ⟨T x, by rw [mem_sphere_zero_iff_norm, T.norm_map, norm_eq_of_mem_sphere]⟩
  invFun x := ⟨T.symm x, by rw [mem_sphere_zero_iff_norm, T.symm.norm_map, norm_eq_of_mem_sphere]⟩
  left_inv x := Subtype.ext (T.symm_apply_apply x)
  right_inv x := Subtype.ext (T.apply_symm_apply x)
  continuous_toFun := Continuous.subtype_mk (T.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (T.symm.continuous.comp continuous_subtype_val) _

private lemma contDiffOn_and_det_pos_chartOf_transition
    (b₁ b₂ : Bool) (T : E10 ≃ₗᵢ[ℝ] E10) (hdetT : LinearMap.det T.toLinearMap = 1) :
    let h := (chartOf b₁).symm ≫ₕ ((sphereHomeomorphOfIsometry T).toOpenPartialHomeomorph ≫ₕ chartOf b₂)
    ContDiffOn ℝ ∞ h h.source ∧
    ∀ u ∈ h.source, 0 < LinearMap.det (fderiv ℝ h u).toLinearMap := by
  intro h
  have hmem_dom : ∀ u ∈ h.source, T (psiOf b₁ (1, u)) ∈ domOf b₂ := by
    intro u hu
    have hsrc : sphereHomeomorphOfIsometry T ((chartOf b₁).symm u) ∈ (chartOf b₂).source := hu.2.2
    have h1 : T (psiOf b₁ (1, u)) = (sphereHomeomorphOfIsometry T ((chartOf b₁).symm u) : E10) := by
      cases b₁ <;> simp [psiOf, psiPos, psiNeg, chartOf, sphereHomeomorphOfIsometry]
    rw [h1]
    set y := sphereHomeomorphOfIsometry T ((chartOf b₁).symm u)
    cases b₂
    · change -‖(y : E10)‖ < (y : E10) 0
      rw [norm_eq_of_mem_sphere]
      have hne : (y : E10) 0 ≠ -1 := hsrc
      have hge : -1 ≤ (y : E10) 0 := by
        have hsq := norm_sq_E10_split (y : E10)
        rw [norm_eq_of_mem_sphere] at hsq
        nlinarith [sq_nonneg ‖tail10 (y : E10)‖]
      exact lt_of_le_of_ne hge hne.symm
    · change (y : E10) 0 < ‖(y : E10)‖
      rw [norm_eq_of_mem_sphere]
      have hne : (y : E10) 0 ≠ 1 := hsrc
      have hle : (y : E10) 0 ≤ 1 := by
        have hsq := norm_sq_E10_split (y : E10)
        rw [norm_eq_of_mem_sphere] at hsq
        nlinarith [sq_nonneg ‖tail10 (y : E10)‖]
      exact lt_of_le_of_ne hle hne
  have heq_on : Set.EqOn h (fun u => (psiInvOf b₂ (T (psiOf b₁ (1, u)))).2) h.source := by
    intro u hu
    have h1 : T (psiOf b₁ (1, u)) = (sphereHomeomorphOfIsometry T ((chartOf b₁).symm u) : E10) := by
      cases b₁ <;> simp [psiOf, psiPos, psiNeg, chartOf, sphereHomeomorphOfIsometry]
    dsimp only [h]
    simp only [OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply]
    rw [h1]
    set y := sphereHomeomorphOfIsometry T ((chartOf b₁).symm u)
    cases b₂ <;> simp [chartOf, chartPos, chartNeg, psiInvOf, psiPosInv, psiNegInv,
      norm_eq_of_mem_sphere y]
  have hsmooth : ContDiffOn ℝ ∞ h h.source := by
    refine ContDiffOn.congr ?_ heq_on
    have hA : ContDiffOn ℝ ∞ (fun u : E9 => T (psiOf b₁ (1, u))) h.source :=
      (T.toContinuousLinearEquiv.contDiff.comp ((contDiff_psiOf b₁).comp
        (contDiff_const.prodMk contDiff_id))).contDiffOn
    exact contDiff_snd.comp_contDiffOn ((contDiffOn_psiInvOf b₂).comp hA hmem_dom)
  refine ⟨hsmooth, fun u hu => ?_⟩
  have heq_rad : (fun p : ℝ × E9 => psiOf b₂ (p.1, h p.2)) =ᶠ[𝓝 (1, u)]
      (fun p : ℝ × E9 => T (psiOf b₁ p)) := by
    have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ h.source) := isOpen_Ioi.prod h.open_source
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨Set.mem_Ioi.mpr zero_lt_one, hu⟩) ?_
    rintro ⟨r, v⟩ ⟨-, hv⟩
    have hsrc : sphereHomeomorphOfIsometry T ((chartOf b₁).symm v) ∈ (chartOf b₂).source := hv.2.2
    have hleft : (chartOf b₂).symm (h v) = sphereHomeomorphOfIsometry T ((chartOf b₁).symm v) := by
      dsimp only [h]
      simp only [OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply]
      exact (chartOf b₂).left_inv hsrc
    have hpsi2 : psiOf b₂ (r, h v) = r • ((chartOf b₂).symm (h v) : E10) := by
      cases b₂ <;> rfl
    have hpsi1 : psiOf b₁ (r, v) = r • ((chartOf b₁).symm v : E10) := by
      cases b₁ <;> rfl
    change psiOf b₂ (r, h v) = T (psiOf b₁ (r, v))
    rw [hpsi2, hleft, hpsi1, map_smul]
    rfl
  have hd_h : DifferentiableAt ℝ h u :=
    (hsmooth.differentiableOn (by simp)).differentiableAt (h.open_source.mem_nhds hu)
  have hd_map : HasFDerivAt (fun p : ℝ × E9 => (p.1, h p.2))
      ((ContinuousLinearMap.fst ℝ ℝ E9).prod
        ((fderiv ℝ h u).comp (ContinuousLinearMap.snd ℝ ℝ E9))) (1, u) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E9) (p := ((1 : ℝ), u))).prodMk
      (hd_h.hasFDerivAt.comp (1, u)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E9) (p := ((1 : ℝ), u))))
  have hd_lhs : HasFDerivAt (fun p : ℝ × E9 => psiOf b₂ (p.1, h p.2))
      ((fderiv ℝ (psiOf b₂) (1, h u)).comp
        ((ContinuousLinearMap.fst ℝ ℝ E9).prod
          ((fderiv ℝ h u).comp (ContinuousLinearMap.snd ℝ ℝ E9)))) (1, u) := by
    have hpsi := ((contDiff_psiOf b₂).differentiable (by simp) ((1 : ℝ), h u)).hasFDerivAt
    exact HasFDerivAt.comp ((1 : ℝ), u) hpsi hd_map
  have hd_rhs : HasFDerivAt (fun p : ℝ × E9 => T (psiOf b₁ p))
      (T.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (psiOf b₁) (1, u))) (1, u) :=
    T.toContinuousLinearEquiv.hasFDerivAt.comp (1, u)
      ((contDiff_psiOf b₁).differentiable (by simp) (1, u)).hasFDerivAt
  have hfderiv_eq :
      (fderiv ℝ (psiOf b₂) (1, h u)).comp
        ((ContinuousLinearMap.fst ℝ ℝ E9).prod
          ((fderiv ℝ h u).comp (ContinuousLinearMap.snd ℝ ℝ E9))) =
      T.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (psiOf b₁) (1, u)) :=
    (hd_lhs.congr_of_eventuallyEq heq_rad.symm).unique hd_rhs
  let e : E10 ≃ₗ[ℝ] ℝ × E9 := split10.symm.toLinearEquiv
  have hlin_eq :
      (split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf b₂) (1, h u))).toLinearMap.comp
        (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fderiv ℝ h u).toLinearMap) =
      ((e : E10 →ₗ[ℝ] ℝ × E9) ∘ₗ T.toLinearMap ∘ₗ (e.symm : ℝ × E9 →ₗ[ℝ] E10)).comp
        (split10.symm.toContinuousLinearMap.comp (fderiv ℝ (psiOf b₁) (1, u))).toLinearMap := by
    refine LinearMap.ext fun p => ?_
    have := congr_arg (fun L => split10.symm (L p)) hfderiv_eq
    simpa [e, LinearMap.prodMap, cons10_tail10] using this
  have hdet_eq := congr_arg LinearMap.det hlin_eq
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    LinearMap.det_conj T.toLinearMap e, hdetT, one_mul] at hdet_eq
  have hneg1 : detPsi b₁ u < 0 := detPsi_neg b₁ u
  have hneg2 : detPsi b₂ (h u) < 0 := detPsi_neg b₂ (h u)
  change detPsi b₂ (h u) * LinearMap.det (fderiv ℝ h u).toLinearMap = detPsi b₁ u at hdet_eq
  nlinarith

/-! ### Part 5: Explicit SO(10) rotation and shift generators -/

private noncomputable def blocksEquiv : E10 ≃ₗ[ℝ] (Fin 5 → (Fin 2 → ℝ)) where
  toFun x j k := x ⟨2 * j.val + k.val, by omega⟩
  invFun y := WithLp.toLp 2 (fun i : Fin 10 => y ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩)
  left_inv x := by
    ext i
    change x.ofLp ⟨2 * (i.val / 2) + i.val % 2, _⟩ = x.ofLp i
    apply congr_arg x.ofLp
    ext
    dsimp only
    omega
  right_inv y := by
    ext j k
    change y ⟨(2 * j.val + k.val) / 2, _⟩ ⟨(2 * j.val + k.val) % 2, _⟩ = y j k
    congr 1
    · ext; dsimp only; omega
    · ext; dsimp only; omega
  map_add' x y := by ext j k; rfl
  map_smul' c x := by ext j k; rfl

private lemma norm_sq_blocksEquiv (x : E10) :
    ‖x‖ ^ 2 = ∑ j : Fin 5, ((blocksEquiv x j 0) ^ 2 + (blocksEquiv x j 1) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  let e : Fin 10 ≃ Fin 5 × Fin 2 :=
    { toFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
      invFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      left_inv := fun i => by ext; dsimp only; omega
      right_inv := fun p => by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> omega }
  have hsum : (∑ i : Fin 10, ‖x i‖ ^ 2) =
      ∑ p : Fin 5 × Fin 2, ‖x ⟨2 * p.1.val + p.2.val, by omega⟩‖ ^ 2 := by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    change ‖x.ofLp i‖ ^ 2 = ‖x.ofLp ⟨2 * (i.val / 2) + i.val % 2, _⟩‖ ^ 2
    congr 2
    apply congr_arg x.ofLp
    ext
    dsimp only
    omega
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two]
  simp [blocksEquiv, Real.norm_eq_abs, sq_abs]

private noncomputable def rotBlock (θ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring

@[simp] private lemma rotBlock_apply_zero (θ : ℝ) (v : Fin 2 → ℝ) :
    rotBlock θ v 0 = Real.cos θ * v 0 - Real.sin θ * v 1 := rfl

@[simp] private lemma rotBlock_apply_one (θ : ℝ) (v : Fin 2 → ℝ) :
    rotBlock θ v 1 = Real.sin θ * v 0 + Real.cos θ * v 1 := rfl

private lemma rotBlock_zero : rotBlock 0 = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun i => ?_
  fin_cases i <;> simp [rotBlock]

private lemma rotBlock_comp (θ₁ θ₂ : ℝ) : (rotBlock θ₁).comp (rotBlock θ₂) = rotBlock (θ₁ + θ₂) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  fin_cases i
  · change rotBlock θ₁ (rotBlock θ₂ v) 0 = rotBlock (θ₁ + θ₂) v 0
    simp only [rotBlock_apply_zero, rotBlock_apply_one, Real.cos_add, Real.sin_add]
    ring
  · change rotBlock θ₁ (rotBlock θ₂ v) 1 = rotBlock (θ₁ + θ₂) v 1
    simp only [rotBlock_apply_zero, rotBlock_apply_one, Real.cos_add, Real.sin_add]
    ring

private lemma rotBlock_add_int_mul_two_pi (θ : ℝ) (m : ℤ) :
    rotBlock (θ + (m : ℝ) * (2 * Real.pi)) = rotBlock θ := by
  refine LinearMap.ext fun v => funext fun i => ?_
  fin_cases i
  · change rotBlock (θ + (m : ℝ) * (2 * Real.pi)) v 0 = rotBlock θ v 0
    simp only [rotBlock_apply_zero, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · change rotBlock (θ + (m : ℝ) * (2 * Real.pi)) v 1 = rotBlock θ v 1
    simp only [rotBlock_apply_one, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma rotBlock_norm_sq (θ : ℝ) (v : Fin 2 → ℝ) :
    (rotBlock θ v 0) ^ 2 + (rotBlock θ v 1) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  simp only [rotBlock_apply_zero, rotBlock_apply_one]
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma det_rotBlock (θ : ℝ) : LinearMap.det (rotBlock θ) = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix' (rotBlock θ) 0 0 = Real.cos θ := by
    simp [LinearMap.toMatrix'_apply, rotBlock]
  have h01 : LinearMap.toMatrix' (rotBlock θ) 0 1 = -Real.sin θ := by
    simp [LinearMap.toMatrix'_apply, rotBlock]
  have h10 : LinearMap.toMatrix' (rotBlock θ) 1 0 = Real.sin θ := by
    simp [LinearMap.toMatrix'_apply, rotBlock]
  have h11 : LinearMap.toMatrix' (rotBlock θ) 1 1 = Real.cos θ := by
    simp [LinearMap.toMatrix'_apply, rotBlock]
  rw [h00, h01, h10, h11]
  have h := Real.cos_sq_add_sin_sq θ
  linarith

private lemma rotBlock_eq_self_imp_dvd {m : ℤ} {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hfix : rotBlock (2 * Real.pi * (m : ℝ) / 11) v = v) : (11 : ℤ) ∣ m := by
  have h0 : Real.cos (2 * Real.pi * (m : ℝ) / 11) * v 0 -
      Real.sin (2 * Real.pi * (m : ℝ) / 11) * v 1 = v 0 := congr_fun hfix 0
  have h1 : Real.sin (2 * Real.pi * (m : ℝ) / 11) * v 0 +
      Real.cos (2 * Real.pi * (m : ℝ) / 11) * v 1 = v 1 := congr_fun hfix 1
  have hvpos : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    apply hv
    ext i; fin_cases i <;> assumption
  have hcos : Real.cos (2 * Real.pi * (m : ℝ) / 11) = 1 := by
    have hsum : Real.cos (2 * Real.pi * (m : ℝ) / 11) * ((v 0) ^ 2 + (v 1) ^ 2) =
        (v 0) ^ 2 + (v 1) ^ 2 := by
      linear_combination v 0 * h0 + v 1 * h1
    nlinarith
  have hsin_half : Real.sin ((2 * Real.pi * (m : ℝ) / 11) / 2) = 0 := by
    have h2 := Real.cos_two_mul' ((2 * Real.pi * (m : ℝ) / 11) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((2 * Real.pi * (m : ℝ) / 11) / 2)
    have hmul2 : 2 * ((2 * Real.pi * (m : ℝ) / 11) / 2) = 2 * Real.pi * (m : ℝ) / 11 := by ring
    rw [hmul2, hcos] at h2
    have hsq0 : Real.sin ((2 * Real.pi * (m : ℝ) / 11) / 2) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin_half
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul : (11 : ℝ) * (k : ℝ) = (m : ℝ) := by
    have h1 : Real.pi * ((11 : ℝ) * (k : ℝ)) = Real.pi * (m : ℝ) := by
      have := congr_arg (· * 11) hk
      field_simp at this
      linarith
    exact mul_left_cancel₀ hpi h1
  have hint : (11 : ℤ) * k = m := by
    exact_mod_cast hmul
  exact ⟨k, hint.symm⟩

private def weights (j : Fin 5) : ℕ :=
  match j.val with
  | 0 => 1
  | 1 => 4
  | 2 => 5
  | 3 => 9
  | _ => 3

private lemma weights_cast_zmod (j : Fin 5) :
    (weights j : ZMod 11) = ((u4 ^ (j.val : ℤ) : (ZMod 11)ˣ) : ZMod 11) := by
  fin_cases j <;> decide

private lemma weights_not_dvd_eleven (j : Fin 5) : ¬ (11 : ℤ) ∣ (weights j : ℤ) := by
  fin_cases j <;> decide

private noncomputable def rotPowLin (r : ZMod 11) : E10 →ₗ[ℝ] E10 :=
  blocksEquiv.symm.toLinearMap.comp
    ((LinearMap.pi fun j : Fin 5 =>
      (rotBlock (2 * Real.pi * ((r.val * weights j : ℕ) : ℝ) / 11)).comp
        (LinearMap.proj j)).comp blocksEquiv.toLinearMap)

private lemma blocksEquiv_rotPowLin (r : ZMod 11) (x : E10) (j : Fin 5) :
    blocksEquiv (rotPowLin r x) j =
      rotBlock (2 * Real.pi * ((r.val * weights j : ℕ) : ℝ) / 11) (blocksEquiv x j) := by
  simp [rotPowLin]

private lemma rotPowLin_eq_of_zmod_eq (r : ZMod 11) (j : Fin 5) (m : ℤ)
    (hm : (m : ZMod 11) = r * (weights j : ZMod 11)) :
    rotBlock (2 * Real.pi * (m : ℝ) / 11) =
      rotBlock (2 * Real.pi * ((r.val * weights j : ℕ) : ℝ) / 11) := by
  have hdvd : ((11 : ℕ) : ℤ) ∣ m - (r.val * weights j : ℕ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hm, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hangle : 2 * Real.pi * (m : ℝ) / 11 =
      2 * Real.pi * ((r.val * weights j : ℕ) : ℝ) / 11 + (q : ℝ) * (2 * Real.pi) := by
    have hqR : (m : ℝ) = ((r.val * weights j : ℕ) : ℝ) + 11 * (q : ℝ) := by
      have : m = (r.val * weights j : ℕ) + 11 * q := by push_cast at hq ⊢; linarith
      exact_mod_cast this
    rw [hqR]
    ring
  rw [hangle, rotBlock_add_int_mul_two_pi]

private lemma rotPowLin_zero : rotPowLin 0 = LinearMap.id := by
  refine LinearMap.ext fun x => blocksEquiv.injective (funext fun j => funext fun k => ?_)
  rw [blocksEquiv_rotPowLin]
  simp [rotBlock_zero]

private lemma rotPowLin_comp (r₁ r₂ : ZMod 11) :
    (rotPowLin r₁).comp (rotPowLin r₂) = rotPowLin (r₁ + r₂) := by
  refine LinearMap.ext fun x => blocksEquiv.injective (funext fun j => funext fun k => ?_)
  simp only [LinearMap.comp_apply, blocksEquiv_rotPowLin]
  have hcomp := congr_fun (congr_arg (fun f => f (blocksEquiv x j))
    (rotBlock_comp (2 * Real.pi * ((r₁.val * weights j : ℕ) : ℝ) / 11)
      (2 * Real.pi * ((r₂.val * weights j : ℕ) : ℝ) / 11))) k
  simp only [LinearMap.comp_apply] at hcomp
  rw [hcomp]
  have hsum : 2 * Real.pi * ((r₁.val * weights j : ℕ) : ℝ) / 11 +
      2 * Real.pi * ((r₂.val * weights j : ℕ) : ℝ) / 11 =
      2 * Real.pi * (((r₁.val * weights j + r₂.val * weights j : ℕ) : ℤ) : ℝ) / 11 := by
    push_cast; ring
  rw [hsum]
  have hmod : (((r₁.val * weights j + r₂.val * weights j : ℕ) : ℤ) : ZMod 11) =
      (r₁ + r₂) * (weights j : ZMod 11) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  rw [rotPowLin_eq_of_zmod_eq (r₁ + r₂) j _ hmod]

private noncomputable def rotPow (r : ZMod 11) : E10 ≃ₗᵢ[ℝ] E10 :=
  { toLinearEquiv :=
      { toLinearMap := rotPowLin r
        invFun := rotPowLin (-r)
        left_inv := fun x => by
          have := congr_arg (fun f => f x) (rotPowLin_comp (-r) r)
          simpa [rotPowLin_zero] using this
        right_inv := fun x => by
          have := congr_arg (fun f => f x) (rotPowLin_comp r (-r))
          simpa [rotPowLin_zero] using this }
    norm_map' := fun x => by
      change ‖rotPowLin r x‖ = ‖x‖
      have hsq : ‖rotPowLin r x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_blocksEquiv, norm_sq_blocksEquiv]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [blocksEquiv_rotPowLin, rotBlock_norm_sq]
      nlinarith [norm_nonneg (rotPowLin r x), norm_nonneg x] }

private lemma det_rotPow (r : ZMod 11) : LinearMap.det (rotPow r).toLinearMap = 1 := by
  change LinearMap.det (blocksEquiv.symm.toLinearMap ∘ₗ
    (LinearMap.pi fun j : Fin 5 =>
      (rotBlock (2 * Real.pi * ((r.val * weights j : ℕ) : ℝ) / 11)).comp
        (LinearMap.proj j)) ∘ₗ blocksEquiv.symm.symm.toLinearMap) = 1
  rw [LinearMap.det_conj, LinearMap.det_pi]
  simp [det_rotBlock]

private lemma rotPow_fixed_eq_zero {r : ZMod 11} {x : E10} (hx : x ≠ 0) (hfix : rotPow r x = x) :
    r = 0 := by
  have ⟨j, hj⟩ : ∃ j : Fin 5, blocksEquiv x j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx
    apply blocksEquiv.injective
    ext j k
    exact congr_fun (hall j) k
  have hfixj : rotBlock (2 * Real.pi * ((r.val * weights j : ℕ) : ℝ) / 11) (blocksEquiv x j) =
      blocksEquiv x j := by
    have := congr_fun (congr_arg blocksEquiv hfix) j
    simpa [rotPow, blocksEquiv_rotPowLin] using this
  have hdvd : (11 : ℤ) ∣ ((r.val * weights j : ℕ) : ℤ) :=
    rotBlock_eq_self_imp_dvd hj (by simpa using hfixj)
  have hprime : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  push_cast at hdvd
  rcases hprime.dvd_or_dvd hdvd with h1 | h2
  · have hz : ((r.val : ℤ) : ZMod 11) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
    simpa using hz
  · exact absurd h2 (weights_not_dvd_eleven j)

private def shiftIdx (k : ℤ) (j : Fin 5) : Fin 5 :=
  ⟨(((j.val : ℤ) + k) % 5).toNat, by
    have h0 : 0 ≤ ((j.val : ℤ) + k) % 5 := Int.emod_nonneg _ (by decide)
    have h5 : ((j.val : ℤ) + k) % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

private lemma shiftIdx_zero (j : Fin 5) : shiftIdx 0 j = j := by
  ext
  dsimp only [shiftIdx]
  have h := j.2
  omega

private lemma shiftIdx_add (k₁ k₂ : ℤ) (j : Fin 5) :
    shiftIdx k₂ (shiftIdx k₁ j) = shiftIdx (k₁ + k₂) j := by
  ext
  dsimp only [shiftIdx]
  have h0 : 0 ≤ ((j.val : ℤ) + k₁) % 5 := Int.emod_nonneg _ (by decide)
  have h1 : ((((j.val : ℤ) + k₁) % 5).toNat : ℤ) = ((j.val : ℤ) + k₁) % 5 :=
    Int.toNat_of_nonneg h0
  have h2 : (((((j.val : ℤ) + k₁) % 5).toNat : ℤ) + k₂) % 5 =
      ((j.val : ℤ) + (k₁ + k₂)) % 5 := by
    rw [h1, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_assoc]
  rw [h2]

private lemma shiftIdx_add_five_mul (k m : ℤ) (j : Fin 5) :
    shiftIdx (k + 5 * m) j = shiftIdx k j := by
  ext
  dsimp only [shiftIdx]
  have : ((j.val : ℤ) + (k + 5 * m)) % 5 = ((j.val : ℤ) + k) % 5 := by
    rw [show (j.val : ℤ) + (k + 5 * m) = ((j.val : ℤ) + k) + 5 * m by ring,
      Int.add_mul_emod_self_left]
  rw [this]

private lemma weights_shiftIdx_zmod (k : ℤ) (j : Fin 5) :
    (weights (shiftIdx k j) : ZMod 11) =
      ((u4 ^ k : (ZMod 11)ˣ) : ZMod 11) * (weights j : ZMod 11) := by
  rw [weights_cast_zmod, weights_cast_zmod, ← Units.val_mul, ← zpow_add]
  congr 1
  have hmod : (((shiftIdx k j).val : ℤ) : ℤ) ≡ k + (j.val : ℤ) [ZMOD 5] := by
    dsimp only [shiftIdx]
    have h0 : 0 ≤ ((j.val : ℤ) + k) % 5 := Int.emod_nonneg _ (by decide)
    rw [Int.ModEq, Int.toNat_of_nonneg h0, Int.emod_emod, add_comm]
  obtain ⟨q, hq⟩ : (5 : ℤ) ∣ ((shiftIdx k j).val : ℤ) - (k + (j.val : ℤ)) :=
    Int.modEq_iff_dvd.mp hmod.symm
  have heq : ((shiftIdx k j).val : ℤ) = (k + (j.val : ℤ)) + 5 * q := by linarith
  rw [heq, zpow_add, zpow_mul, u4_pow_five, one_zpow, mul_one]

private noncomputable def shiftPowLin (k : ℤ) : E10 →ₗ[ℝ] E10 :=
  blocksEquiv.symm.toLinearMap.comp
    ((LinearMap.pi fun j : Fin 5 => LinearMap.proj (shiftIdx k j)).comp blocksEquiv.toLinearMap)

private lemma blocksEquiv_shiftPowLin (k : ℤ) (x : E10) (j : Fin 5) :
    blocksEquiv (shiftPowLin k x) j = blocksEquiv x (shiftIdx k j) := by
  simp [shiftPowLin]

private lemma shiftPowLin_zero : shiftPowLin 0 = LinearMap.id := by
  refine LinearMap.ext fun x => blocksEquiv.injective (funext fun j => funext fun m => ?_)
  rw [blocksEquiv_shiftPowLin, shiftIdx_zero]
  rfl

private lemma shiftPowLin_comp (k₁ k₂ : ℤ) :
    (shiftPowLin k₁).comp (shiftPowLin k₂) = shiftPowLin (k₁ + k₂) := by
  refine LinearMap.ext fun x => blocksEquiv.injective (funext fun j => funext fun m => ?_)
  simp only [LinearMap.comp_apply, blocksEquiv_shiftPowLin, shiftIdx_add]

private lemma shiftPowLin_add_five_mul (k m : ℤ) : shiftPowLin (k + 5 * m) = shiftPowLin k := by
  refine LinearMap.ext fun x => blocksEquiv.injective (funext fun j => funext fun l => ?_)
  simp only [blocksEquiv_shiftPowLin, shiftIdx_add_five_mul]

private noncomputable def shiftPow (k : ℤ) : E10 ≃ₗᵢ[ℝ] E10 :=
  { toLinearEquiv :=
      { toLinearMap := shiftPowLin k
        invFun := shiftPowLin (-k)
        left_inv := fun x => by
          have := congr_arg (fun f => f x) (shiftPowLin_comp (-k) k)
          simpa [shiftPowLin_zero] using this
        right_inv := fun x => by
          have := congr_arg (fun f => f x) (shiftPowLin_comp k (-k))
          simpa [shiftPowLin_zero] using this }
    norm_map' := fun x => by
      change ‖shiftPowLin k x‖ = ‖x‖
      have hsq : ‖shiftPowLin k x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_blocksEquiv, norm_sq_blocksEquiv]
        simp_rw [blocksEquiv_shiftPowLin]
        refine Fintype.sum_equiv
          { toFun := shiftIdx k
            invFun := shiftIdx (-k)
            left_inv := fun j => by rw [shiftIdx_add, add_neg_cancel, shiftIdx_zero]
            right_inv := fun j => by rw [shiftIdx_add, neg_add_cancel, shiftIdx_zero] }
          _ _ fun _ => rfl
      nlinarith [norm_nonneg (shiftPowLin k x), norm_nonneg x] }

private def permShift1 : Equiv.Perm (Fin 10) where
  toFun i := ⟨(i.val + 2) % 10, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.val + 8) % 10, Nat.mod_lt _ (by decide)⟩
  left_inv i := by ext; dsimp only; omega
  right_inv i := by ext; dsimp only; omega

private lemma sign_permShift1 : Equiv.Perm.sign permShift1 = 1 := by decide

private lemma shiftPowLin_one_apply (x : E10) (i : Fin 10) :
    shiftPowLin 1 x i = x (permShift1 i) := by
  have h1 := congr_fun (blocksEquiv_shiftPowLin 1 x ⟨i.val / 2, by omega⟩) ⟨i.val % 2, by omega⟩
  have hL : blocksEquiv (shiftPowLin 1 x) ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩ =
      shiftPowLin 1 x i := by
    change (shiftPowLin 1 x).ofLp ⟨2 * (i.val / 2) + i.val % 2, _⟩ = (shiftPowLin 1 x).ofLp i
    apply congr_arg (shiftPowLin 1 x).ofLp
    ext; dsimp only; omega
  have hR : blocksEquiv x (shiftIdx 1 ⟨i.val / 2, by omega⟩) ⟨i.val % 2, by omega⟩ =
      x (permShift1 i) := by
    change x.ofLp ⟨2 * (shiftIdx 1 ⟨i.val / 2, by omega⟩).val + i.val % 2, _⟩ =
      x.ofLp (permShift1 i)
    apply congr_arg x.ofLp
    fin_cases i <;> decide
  rw [← hL, ← hR]
  exact h1

private lemma det_shiftPowLin_one : LinearMap.det (shiftPowLin 1) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 10) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (shiftPowLin 1) =
      (1 : Matrix (Fin 10) (Fin 10) ℝ).submatrix permShift1 id := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq, b,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      shiftPowLin_one_apply, PiLp.single_apply]
  rw [hmat, Matrix.det_permute, sign_permShift1]
  simp

private lemma det_shiftPow (k : ℤ) : LinearMap.det (shiftPow k).toLinearMap = 1 := by
  change LinearMap.det (shiftPowLin k) = 1
  have hnat : ∀ n : ℕ, LinearMap.det (shiftPowLin (n : ℤ)) = 1 := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, shiftPowLin_zero, LinearMap.det_id]
    | succ n ih =>
      have : shiftPowLin ((n + 1 : ℕ) : ℤ) = (shiftPowLin 1).comp (shiftPowLin (n : ℤ)) := by
        rw [shiftPowLin_comp]; congr 1; push_cast; ring
      rw [this, LinearMap.det_comp, det_shiftPowLin_one, ih, one_mul]
  have heq : shiftPowLin k = shiftPowLin ((k % 5).toNat : ℤ) := by
    have h0 : 0 ≤ k % 5 := Int.emod_nonneg _ (by decide)
    have hdiv : k = (k % 5).toNat + 5 * (k / 5) := by
      have := Int.emod_add_mul_ediv k 5
      omega
    conv_lhs => rw [hdiv]
    exact shiftPowLin_add_five_mul _ _
  rw [heq]
  exact hnat (k % 5).toNat

private lemma shiftPow_comm_rotPow (k : ℤ) (r : ZMod 11) (x : E10) :
    shiftPow k (rotPow r x) =
      rotPow (((u4 ^ k : (ZMod 11)ˣ) : ZMod 11) * r) (shiftPow k x) := by
  apply blocksEquiv.injective
  ext j m
  change blocksEquiv (shiftPowLin k (rotPowLin r x)) j m =
    blocksEquiv (rotPowLin (((u4 ^ k : (ZMod 11)ˣ) : ZMod 11) * r) (shiftPowLin k x)) j m
  rw [blocksEquiv_shiftPowLin, blocksEquiv_rotPowLin, blocksEquiv_rotPowLin,
    blocksEquiv_shiftPowLin]
  have hmod : (((r.val * weights (shiftIdx k j) : ℕ) : ℤ) : ZMod 11) =
      (((u4 ^ k : (ZMod 11)ˣ) : ZMod 11) * r) * (weights j : ZMod 11) := by
    push_cast
    rw [ZMod.natCast_zmod_val, weights_shiftIdx_zmod]
    ring
  have hrot := rotPowLin_eq_of_zmod_eq (((u4 ^ k : (ZMod 11)ˣ) : ZMod 11) * r) j
    ((r.val * weights (shiftIdx k j) : ℕ) : ℤ) hmod
  rw [Int.cast_natCast] at hrot
  exact congr_fun (congr_arg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) =>
    f (blocksEquiv x (shiftIdx k j))) hrot) m

/-! ### Part 6: General quotient manifold builder -/

private lemma secondCountableTopology_of_isOpenQuotientMap {E Q : Type*}
    [TopologicalSpace E] [TopologicalSpace Q] [SecondCountableTopology E]
    {p : E → Q} (hp : IsOpenQuotientMap p) : SecondCountableTopology Q := by
  obtain ⟨B, hBcount, -, hBbasis⟩ := TopologicalSpace.exists_countable_basis E
  let B' : Set (Set Q) := (fun U => p '' U) '' B
  have hB'count : B'.Countable := hBcount.image _
  have hB'basis : TopologicalSpace.IsTopologicalBasis B' := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact hp.isOpenMap U (hBbasis.isOpen hU)
    · intro q W hqW hWopen
      obtain ⟨e, rfl⟩ := hp.surjective q
      have heW : e ∈ p ⁻¹' W := hqW
      obtain ⟨U, hUB, heU, hUW⟩ := hBbasis.isOpen_iff.mp (hWopen.preimage hp.continuous) e heW
      refine ⟨p '' U, ⟨U, hUB, rfl⟩, ⟨e, heU, rfl⟩, ?_⟩
      rintro _ ⟨x, hxU, rfl⟩
      exact hUW hxU
  exact ⟨⟨B', hB'count, hB'basis.eq_generateFrom⟩⟩

private lemma openPartialHomeomorph_image_eq {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (φ : OpenPartialHomeomorph α β) {U : Set α} (hU : U ⊆ φ.source) :
    φ '' U = φ.target ∩ φ.symm ⁻¹' U := by
  ext y
  constructor
  · rintro ⟨x, hxU, rfl⟩
    refine ⟨φ.map_source (hU hxU), ?_⟩
    simpa [φ.left_inv (hU hxU)] using hxU
  · rintro ⟨hy, hyU⟩
    exact ⟨φ.symm y, hyU, φ.right_inv hy⟩

private lemma openPartialHomeomorph_isOpen_image {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (φ : OpenPartialHomeomorph α β) {U : Set α}
    (hUopen : IsOpen U) (hU : U ⊆ φ.source) : IsOpen (φ '' U) := by
  rw [openPartialHomeomorph_image_eq φ hU]
  exact φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hUopen

private lemma injOn_of_disjoint {E Q Γ : Type*} [TopologicalSpace E] [TopologicalSpace Q]
    [Group Γ] [MulAction Γ E] {p : E → Q} (hcov : IsQuotientCoveringMap p Γ) {U : Set E}
    (hdisj : ∀ g : Γ, ((g • ·) '' U ∩ U).Nonempty → g = 1) :
    Set.InjOn p U := by
  intro x hx y hy hxy
  obtain ⟨g, hg⟩ := hcov.apply_eq_iff_mem_orbit.mp hxy
  dsimp only at hg
  have hg1 : g = 1 := hdisj g ⟨x, ⟨y, hy, hg⟩, hx⟩
  rw [← hg, hg1, one_smul]

private noncomputable def quotChart {E Q Γ : Type*} [TopologicalSpace E] [TopologicalSpace Q]
    [Group Γ] [MulAction Γ E] {p : E → Q} (hcov : IsQuotientCoveringMap p Γ) {n : ℕ}
    (φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n)))
    (U : Set E) (hUopen : IsOpen U) (hUsub : U ⊆ φ.source)
    (hdisj : ∀ g : Γ, ((g • ·) '' U ∩ U).Nonempty → g = 1) :
    OpenPartialHomeomorph Q (EuclideanSpace ℝ (Fin n)) := by
  classical
  have hpinj := injOn_of_disjoint hcov hdisj
  have htoFun_eq : ∀ x ∈ U,
      (if h : p x ∈ p '' U then φ h.choose else 0) = φ x := by
    intro x hx
    have hmem : p x ∈ p '' U := ⟨x, hx, rfl⟩
    rw [dif_pos hmem]
    congr 1
    exact hpinj hmem.choose_spec.1 hx hmem.choose_spec.2
  exact
    { toFun := fun q => if h : q ∈ p '' U then φ h.choose else 0
      invFun := fun u => p (φ.symm u)
      source := p '' U
      target := φ '' U
      map_source' := by
        rintro q ⟨x, hx, rfl⟩
        rw [htoFun_eq x hx]
        exact ⟨x, hx, rfl⟩
      map_target' := by
        rintro u ⟨x, hx, rfl⟩
        rw [φ.left_inv (hUsub hx)]
        exact ⟨x, hx, rfl⟩
      left_inv' := by
        rintro q ⟨x, hx, rfl⟩
        rw [htoFun_eq x hx, φ.left_inv (hUsub hx)]
      right_inv' := by
        rintro u ⟨x, hx, rfl⟩
        rw [φ.left_inv (hUsub hx), htoFun_eq x hx]
      open_source := hcov.isOpenQuotientMap.isOpenMap U hUopen
      open_target := openPartialHomeomorph_isOpen_image φ hUopen hUsub
      continuousOn_toFun := by
        rw [continuousOn_open_iff (hcov.isOpenQuotientMap.isOpenMap U hUopen)]
        intro W hW
        have hpre : (p '' U) ∩ (fun q => if h : q ∈ p '' U then φ h.choose else 0) ⁻¹' W =
            p '' (U ∩ φ ⁻¹' W) := by
          ext q
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hW'⟩
            simp only [Set.mem_preimage] at hW'
            rw [htoFun_eq x hx] at hW'
            exact ⟨x, ⟨hx, hW'⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hWx⟩, rfl⟩
            refine ⟨⟨x, hx, rfl⟩, ?_⟩
            simp only [Set.mem_preimage]
            rw [htoFun_eq x hx]
            exact hWx
        rw [hpre]
        have hopenUW : IsOpen (U ∩ φ ⁻¹' W) := by
          have h1 : U ∩ φ ⁻¹' W = U ∩ (φ.source ∩ φ ⁻¹' W) := by
            ext x
            constructor
            · rintro ⟨hxU, hxW⟩; exact ⟨hxU, hUsub hxU, hxW⟩
            · rintro ⟨hxU, -, hxW⟩; exact ⟨hxU, hxW⟩
          rw [h1]
          exact hUopen.inter (φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hW)
        exact hcov.isOpenQuotientMap.isOpenMap _ hopenUW
      continuousOn_invFun := by
        have hsub : φ '' U ⊆ φ.target := by
          rintro _ ⟨x, hx, rfl⟩
          exact φ.map_source (hUsub hx)
        exact hcov.continuous.comp_continuousOn (φ.continuousOn_invFun.mono hsub) }

private lemma quotChart_apply_mk {E Q Γ : Type*} [TopologicalSpace E] [TopologicalSpace Q]
    [Group Γ] [MulAction Γ E] {p : E → Q} (hcov : IsQuotientCoveringMap p Γ) {n : ℕ}
    (φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n)))
    (U : Set E) (hUopen : IsOpen U) (hUsub : U ⊆ φ.source)
    (hdisj : ∀ g : Γ, ((g • ·) '' U ∩ U).Nonempty → g = 1)
    {x : E} (hx : x ∈ U) :
    quotChart hcov φ U hUopen hUsub hdisj (p x) = φ x := by
  classical
  have hpinj := injOn_of_disjoint hcov hdisj
  have hmem : p x ∈ p '' U := ⟨x, hx, rfl⟩
  dsimp only [quotChart, OpenPartialHomeomorph.coe_mk, PartialEquiv.coe_mk]
  rw [dif_pos hmem]
  congr 1
  exact hpinj hmem.choose_spec.1 hx hmem.choose_spec.2

private lemma quotChart_transition {E Q Γ : Type*} [TopologicalSpace E] [TopologicalSpace Q]
    [Group Γ] [MulAction Γ E] {p : E → Q} (hcov : IsQuotientCoveringMap p Γ) {n : ℕ}
    (φ₁ φ₂ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n)))
    (U₁ U₂ : Set E) (hU₁open : IsOpen U₁) (hU₂open : IsOpen U₂)
    (hU₁sub : U₁ ⊆ φ₁.source) (hU₂sub : U₂ ⊆ φ₂.source)
    (hdisj₁ : ∀ g : Γ, ((g • ·) '' U₁ ∩ U₁).Nonempty → g = 1)
    (hdisj₂ : ∀ g : Γ, ((g • ·) '' U₂ ∩ U₂).Nonempty → g = 1)
    (htrans : ∀ g : Γ,
      letI := hcov.toContinuousConstSMul
      let h := φ₁.symm ≫ₕ ((Homeomorph.smul g).toOpenPartialHomeomorph ≫ₕ φ₂)
      ContDiffOn ℝ ∞ h h.source ∧
      ∀ u ∈ h.source, 0 < LinearMap.det (fderiv ℝ h u).toLinearMap) :
    let e₁ := quotChart hcov φ₁ U₁ hU₁open hU₁sub hdisj₁
    let e₂ := quotChart hcov φ₂ U₂ hU₂open hU₂sub hdisj₂
    ContDiffOn ℝ ∞ (e₁.symm ≫ₕ e₂) (e₁.symm ≫ₕ e₂).source ∧
    ∀ u ∈ (e₁.symm ≫ₕ e₂).source,
      0 < LinearMap.det (fderiv ℝ (e₁.symm ≫ₕ e₂) u).toLinearMap := by
  intro e₁ e₂
  have := hcov.toContinuousConstSMul
  have hlocal : ∀ u ∈ (e₁.symm ≫ₕ e₂).source,
      ContDiffAt ℝ ∞ (e₁.symm ≫ₕ e₂) u ∧
      0 < LinearMap.det (fderiv ℝ (e₁.symm ≫ₕ e₂) u).toLinearMap := by
    intro u hu
    have hu1 : u ∈ φ₁ '' U₁ := hu.1
    have hu2 : p (φ₁.symm u) ∈ p '' U₂ := hu.2
    obtain ⟨x₁, hx₁U₁, rfl⟩ := hu1
    have hφ₁x₁ : φ₁.symm (φ₁ x₁) = x₁ := φ₁.left_inv (hU₁sub hx₁U₁)
    rw [hφ₁x₁] at hu2
    obtain ⟨x₂, hx₂U₂, hx₂eq⟩ := hu2
    obtain ⟨g, hg⟩ := hcov.apply_eq_iff_mem_orbit.mp hx₂eq
    let V : Set E := U₁ ∩ (fun x => g • x) ⁻¹' U₂
    have hVopen : IsOpen V := hU₁open.inter (hU₂open.preimage (continuous_const_smul g))
    have hVsub : V ⊆ φ₁.source := Set.Subset.trans Set.inter_subset_left hU₁sub
    let W : Set (EuclideanSpace ℝ (Fin n)) := φ₁ '' V
    have hWopen : IsOpen W := openPartialHomeomorph_isOpen_image φ₁ hVopen hVsub
    have huW : φ₁ x₁ ∈ W := ⟨x₁, ⟨hx₁U₁, by simpa [hg] using hx₂U₂⟩, rfl⟩
    let h := φ₁.symm ≫ₕ ((Homeomorph.smul g).toOpenPartialHomeomorph ≫ₕ φ₂)
    have hWsub : W ⊆ h.source := by
      rintro _ ⟨x, ⟨hxU₁, hxgU₂⟩, rfl⟩
      refine ⟨φ₁.map_source (hU₁sub hxU₁), ?_⟩
      simp only [Set.mem_preimage, OpenPartialHomeomorph.trans_source,
        Homeomorph.toOpenPartialHomeomorph_source, Set.univ_inter,
        Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.smul_apply,
        OpenPartialHomeomorph.symm_symm]
      rw [φ₁.left_inv (hU₁sub hxU₁)]
      exact hU₂sub hxgU₂
    have heq : (e₁.symm ≫ₕ e₂) =ᶠ[𝓝 (φ₁ x₁)] h := by
      refine Filter.mem_of_superset (hWopen.mem_nhds huW) ?_
      rintro _ ⟨x, ⟨hxU₁, hxgU₂⟩, rfl⟩
      have hleft : φ₁.symm (φ₁ x) = x := φ₁.left_inv (hU₁sub hxU₁)
      change e₂ (p (φ₁.symm (φ₁ x))) = φ₂ (g • φ₁.symm (φ₁ x))
      rw [hleft, ← hcov.map_smul g (e := x)]
      exact quotChart_apply_mk hcov φ₂ U₂ hU₂open hU₂sub hdisj₂ hxgU₂
    obtain ⟨hcd, hdet⟩ := htrans g
    have hu_hsrc : φ₁ x₁ ∈ h.source := hWsub huW
    have hcd_at : ContDiffAt ℝ ∞ h (φ₁ x₁) :=
      hcd.contDiffAt (h.open_source.mem_nhds hu_hsrc)
    refine ⟨hcd_at.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.fderiv_eq]
    exact hdet (φ₁ x₁) hu_hsrc
  refine ⟨fun u hu => (hlocal u hu).1.contDiffWithinAt, fun u hu => (hlocal u hu).2⟩

private lemma exists_oriented_manifold_on_quotient {E Q Γ : Type*}
    [TopologicalSpace E] [TopologicalSpace Q] [Group Γ] [MulAction Γ E]
    {p : E → Q} (hcov : IsQuotientCoveringMap p Γ) {n : ℕ}
    (A_E : Set (OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n))))
    (hcover : ∀ x : E, ∃ φ ∈ A_E, x ∈ φ.source)
    (htrans : ∀ (g : Γ), ∀ φ₁ ∈ A_E, ∀ φ₂ ∈ A_E,
      letI := hcov.toContinuousConstSMul
      let h := φ₁.symm ≫ₕ ((Homeomorph.smul g).toOpenPartialHomeomorph ≫ₕ φ₂)
      ContDiffOn ℝ ∞ h h.source ∧
      ∀ u ∈ h.source, 0 < LinearMap.det (fderiv ℝ h u).toLinearMap) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q) (_ : IsManifold (𝓡 n) ∞ Q),
      OMA.S_mo_400742.IsOrientableSmoothManifold n Q := by
  classical
  let atlasQ : Set (OpenPartialHomeomorph Q (EuclideanSpace ℝ (Fin n))) :=
    {e | ∃ (φ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin n))) (_ : φ ∈ A_E)
      (U : Set E) (hUopen : IsOpen U) (hUsub : U ⊆ φ.source)
      (hdisj : ∀ g : Γ, ((g • ·) '' U ∩ U).Nonempty → g = 1),
      e = quotChart hcov φ U hUopen hUsub hdisj}
  have hex : ∀ q : Q, ∃ e ∈ atlasQ, q ∈ e.source := by
    intro q
    obtain ⟨x, rfl⟩ := hcov.surjective q
    obtain ⟨φ, hφA, hxφ⟩ := hcover x
    obtain ⟨U₀, hU₀nhds, hU₀disj⟩ := hcov.disjoint x
    let U : Set E := interior U₀ ∩ φ.source
    have hUopen : IsOpen U := isOpen_interior.inter φ.open_source
    have hUsub : U ⊆ φ.source := Set.inter_subset_right
    have hxU : x ∈ U := ⟨mem_interior_iff_mem_nhds.mpr hU₀nhds, hxφ⟩
    have hUdisj : ∀ g : Γ, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
      rintro g ⟨y, ⟨z, hzU, rfl⟩, hyU⟩
      exact hU₀disj g ⟨g • z, ⟨z, interior_subset hzU.1, rfl⟩, interior_subset hyU.1⟩
    refine ⟨quotChart hcov φ U hUopen hUsub hUdisj,
      ⟨φ, hφA, U, hUopen, hUsub, hUdisj, rfl⟩, ⟨x, hxU, rfl⟩⟩
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q :=
    { atlas := atlasQ
      chartAt := fun q => (hex q).choose
      mem_chart_source := fun q => (hex q).choose_spec.2
      chart_mem_atlas := fun q => (hex q).choose_spec.1 }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Q := cs
  have hatlas : ∀ e₁ ∈ atlas (EuclideanSpace ℝ (Fin n)) Q,
      ∀ e₂ ∈ atlas (EuclideanSpace ℝ (Fin n)) Q,
      ContDiffOn ℝ ∞ (e₁.symm ≫ₕ e₂) (e₁.symm ≫ₕ e₂).source ∧
      ∀ u ∈ (e₁.symm ≫ₕ e₂).source,
        0 < LinearMap.det (fderiv ℝ (e₁.symm ≫ₕ e₂) u).toLinearMap := by
    rintro e₁ ⟨φ₁, hφ₁, U₁, hU₁open, hU₁sub, hdisj₁, rfl⟩
      e₂ ⟨φ₂, hφ₂, U₂, hU₂open, hU₂sub, hdisj₂, rfl⟩
    exact quotChart_transition hcov φ₁ φ₂ U₁ U₂ hU₁open hU₂open hU₁sub hU₂sub hdisj₁ hdisj₂
      fun g => htrans g φ₁ hφ₁ φ₂ hφ₂
  have hman : IsManifold (𝓡 n) ∞ Q := by
    refine isManifold_of_contDiffOn (𝓡 n) ∞ Q fun e₁ e₂ he₁ he₂ => ?_
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using (hatlas e₁ he₁ e₂ he₂).1
  refine ⟨cs, hman, ?_⟩
  exact ⟨atlas (EuclideanSpace ℝ (Fin n)) Q,
    StructureGroupoid.subset_maximalAtlas (contDiffGroupoid ∞ (𝓡 n)),
    fun q => ⟨chartAt _ q, chart_mem_atlas _ q, mem_chart_source _ q⟩,
    fun e₁ he₁ e₂ he₂ => (hatlas e₁ he₁ e₂ he₂).2⟩

/-! ### Part 7: The manifolds M = (S^9 × ℝ)/Γ₁, N = (S^9 × ℝ)/Γ₂, and S = ℝ/ℤ -/

private noncomputable def prodChart (b : Bool) : OpenPartialHomeomorph (S9 × ℝ) E10 :=
  ((chartOf b).prod (OpenPartialHomeomorph.refl ℝ)) ≫ₕ
    splitSwap.toHomeomorph.toOpenPartialHomeomorph

private lemma contDiffOn_and_det_pos_prodChart_transition
    (b₁ b₂ : Bool) (T : E10 ≃ₗᵢ[ℝ] E10) (hdetT : LinearMap.det T.toLinearMap = 1) (c : ℝ) :
    let act : (S9 × ℝ) ≃ₜ (S9 × ℝ) :=
      (sphereHomeomorphOfIsometry T).prodCongr (Homeomorph.addRight c)
    let h := (prodChart b₁).symm ≫ₕ (act.toOpenPartialHomeomorph ≫ₕ prodChart b₂)
    ContDiffOn ℝ ∞ h h.source ∧
    ∀ w ∈ h.source, 0 < LinearMap.det (fderiv ℝ h w).toLinearMap := by
  intro act h
  let hS := (chartOf b₁).symm ≫ₕ
    ((sphereHomeomorphOfIsometry T).toOpenPartialHomeomorph ≫ₕ chartOf b₂)
  obtain ⟨hS_cd, hS_det⟩ := contDiffOn_and_det_pos_chartOf_transition b₁ b₂ T hdetT
  have hsrc_mem : ∀ w ∈ h.source, (splitSwap.symm w).1 ∈ hS.source := by
    intro w hw
    have hw2 : sphereHomeomorphOfIsometry T ((chartOf b₁).symm (splitSwap.symm w).1) ∈
        (chartOf b₂).source := hw.2.2.1.1
    refine ⟨?_, ⟨Set.mem_univ _, hw2⟩⟩
    cases b₁ <;> exact Set.mem_univ _
  have heq : ∀ w : E10, h w = splitSwap (hS (splitSwap.symm w).1, (splitSwap.symm w).2 + c) := by
    intro w
    rfl
  have hcd : ContDiffOn ℝ ∞ h h.source := by
    have hfun : h = fun w => splitSwap (hS (splitSwap.symm w).1, (splitSwap.symm w).2 + c) :=
      funext heq
    rw [hfun]
    have h1 : ContDiffOn ℝ ∞ (fun w : E10 => hS (splitSwap.symm w).1) h.source :=
      hS_cd.comp ((ContinuousLinearMap.fst ℝ E9 ℝ).comp
        splitSwap.symm.toContinuousLinearMap).contDiff.contDiffOn hsrc_mem
    have h2 : ContDiffOn ℝ ∞ (fun w : E10 => (splitSwap.symm w).2 + c) h.source :=
      (((ContinuousLinearMap.snd ℝ E9 ℝ).comp
        splitSwap.symm.toContinuousLinearMap).contDiff.add contDiff_const).contDiffOn
    exact splitSwap.contDiff.comp_contDiffOn (h1.prodMk h2)
  refine ⟨hcd, fun w hw => ?_⟩
  set u := (splitSwap.symm w).1
  have hu : u ∈ hS.source := hsrc_mem w hw
  have hd_hS : DifferentiableAt ℝ hS u :=
    (hS_cd.differentiableOn (by simp)).differentiableAt (hS.open_source.mem_nhds hu)
  have hd_inner : HasFDerivAt
      (fun w' : E10 => (hS (splitSwap.symm w').1, (splitSwap.symm w').2 + c))
      (((fderiv ℝ hS u).comp ((ContinuousLinearMap.fst ℝ E9 ℝ).comp
          splitSwap.symm.toContinuousLinearMap)).prod
        ((ContinuousLinearMap.snd ℝ E9 ℝ).comp splitSwap.symm.toContinuousLinearMap)) w := by
    have h1 : HasFDerivAt (fun w' : E10 => hS (splitSwap.symm w').1)
        ((fderiv ℝ hS u).comp ((ContinuousLinearMap.fst ℝ E9 ℝ).comp
          splitSwap.symm.toContinuousLinearMap)) w :=
      hd_hS.hasFDerivAt.comp w
        ((ContinuousLinearMap.fst ℝ E9 ℝ).comp splitSwap.symm.toContinuousLinearMap).hasFDerivAt
    have h2 : HasFDerivAt (fun w' : E10 => (splitSwap.symm w').2 + c)
        ((ContinuousLinearMap.snd ℝ E9 ℝ).comp splitSwap.symm.toContinuousLinearMap) w := by
      have ha := ((ContinuousLinearMap.snd ℝ E9 ℝ).comp
        splitSwap.symm.toContinuousLinearMap).hasFDerivAt.fun_add (hasFDerivAt_const c w)
      rwa [add_zero] at ha
    exact h1.prodMk h2
  have hd_h : HasFDerivAt h
      (splitSwap.toContinuousLinearMap.comp
        (((fderiv ℝ hS u).comp ((ContinuousLinearMap.fst ℝ E9 ℝ).comp
            splitSwap.symm.toContinuousLinearMap)).prod
          ((ContinuousLinearMap.snd ℝ E9 ℝ).comp splitSwap.symm.toContinuousLinearMap))) w := by
    have hfun : (⇑h) = fun w' => splitSwap (hS (splitSwap.symm w').1, (splitSwap.symm w').2 + c) :=
      funext heq
    rw [hfun]
    exact splitSwap.hasFDerivAt.comp w hd_inner
  rw [hd_h.fderiv]
  let e : (E9 × ℝ) ≃ₗ[ℝ] E10 := splitSwap.toLinearEquiv
  have hconj :
      (splitSwap.toContinuousLinearMap.comp
        (((fderiv ℝ hS u).comp ((ContinuousLinearMap.fst ℝ E9 ℝ).comp
            splitSwap.symm.toContinuousLinearMap)).prod
          ((ContinuousLinearMap.snd ℝ E9 ℝ).comp
            splitSwap.symm.toContinuousLinearMap))).toLinearMap =
      (e : E9 × ℝ →ₗ[ℝ] E10) ∘ₗ
        LinearMap.prodMap (fderiv ℝ hS u).toLinearMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) ∘ₗ
        (e.symm : E10 →ₗ[ℝ] E9 × ℝ) := by
    refine LinearMap.ext fun x => ?_
    simp [e, LinearMap.prodMap]
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  exact hS_det u hu

private noncomputable def isoOf {u : (ZMod 11)ˣ} (m : ℕ) (γ : SemiZ11 u) : E10 ≃ₗᵢ[ℝ] E10 :=
  (shiftPow ((m : ℤ) * γ.k)).trans (rotPow γ.r)

private lemma isoOf_apply {u : (ZMod 11)ˣ} (m : ℕ) (γ : SemiZ11 u) (x : E10) :
    isoOf m γ x = rotPow γ.r (shiftPow ((m : ℤ) * γ.k) x) := rfl

private lemma det_isoOf {u : (ZMod 11)ˣ} (m : ℕ) (γ : SemiZ11 u) :
    LinearMap.det (isoOf m γ).toLinearMap = 1 := by
  have hcomp : (isoOf m γ).toLinearMap =
      (rotPow γ.r).toLinearMap.comp (shiftPow ((m : ℤ) * γ.k)).toLinearMap := rfl
  rw [hcomp, LinearMap.det_comp, det_rotPow, det_shiftPow, one_mul]

private lemma isoOf_one {u : (ZMod 11)ˣ} (m : ℕ) (x : E10) : isoOf m (1 : SemiZ11 u) x = x := by
  change rotPowLin 0 (shiftPowLin ((m : ℤ) * 0) x) = x
  simp [rotPowLin_zero, shiftPowLin_zero]

private lemma isoOf_mul {u : (ZMod 11)ˣ} (m : ℕ) (hu : u = u4 ^ (m : ℤ))
    (γ₁ γ₂ : SemiZ11 u) (x : E10) :
    isoOf m (γ₁ * γ₂) x = isoOf m γ₁ (isoOf m γ₂ x) := by
  rw [isoOf_apply, isoOf_apply, isoOf_apply]
  rw [shiftPow_comm_rotPow]
  have hu_pow : u4 ^ ((m : ℤ) * γ₁.k) = u ^ γ₁.k := by
    rw [zpow_mul, ← hu]
  rw [hu_pow]
  change rotPowLin (γ₁.r + ((u ^ γ₁.k : (ZMod 11)ˣ) : ZMod 11) * γ₂.r)
      (shiftPowLin ((m : ℤ) * (γ₁.k + γ₂.k)) x) =
    rotPowLin γ₁.r (rotPowLin (((u ^ γ₁.k : (ZMod 11)ˣ) : ZMod 11) * γ₂.r)
      (shiftPowLin ((m : ℤ) * γ₁.k) (shiftPowLin ((m : ℤ) * γ₂.k) x)))
  have hr := congr_arg (fun f => f (shiftPowLin ((m : ℤ) * γ₁.k + (m : ℤ) * γ₂.k) x))
    (rotPowLin_comp γ₁.r (((u ^ γ₁.k : (ZMod 11)ˣ) : ZMod 11) * γ₂.r))
  have hs := congr_arg (fun f => f x) (shiftPowLin_comp ((m : ℤ) * γ₁.k) ((m : ℤ) * γ₂.k))
  simp only [LinearMap.comp_apply] at hr hs
  rw [hs, mul_add]
  exact hr.symm

private noncomputable def actionOf (u : (ZMod 11)ˣ) (m : ℕ) (hu : u = u4 ^ (m : ℤ)) :
    MulAction (SemiZ11 u) (S9 × ℝ) where
  smul γ p := (sphereHomeomorphOfIsometry (isoOf m γ) p.1, p.2 + (γ.k : ℝ))
  one_smul p := by
    refine Prod.ext (Subtype.ext (isoOf_one m p.1)) ?_
    change p.2 + ((0 : ℤ) : ℝ) = p.2
    simp
  mul_smul γ₁ γ₂ p := by
    refine Prod.ext (Subtype.ext (isoOf_mul m hu γ₁ γ₂ p.1)) ?_
    change p.2 + ((γ₁.k + γ₂.k : ℤ) : ℝ) = p.2 + (γ₂.k : ℝ) + (γ₁.k : ℝ)
    push_cast
    ring

private lemma semiZ11_dist_smul (u : (ZMod 11)ˣ) (m : ℕ) (hu : u = u4 ^ (m : ℤ)) :
    let _ : MulAction (SemiZ11 u) (S9 × ℝ) := actionOf u m hu
    ∀ (γ : SemiZ11 u) (a b : S9 × ℝ), dist (γ • a) (γ • b) = dist a b := by
  intro _ γ a b
  rw [Prod.dist_eq, Prod.dist_eq]
  congr 1
  · rw [Subtype.dist_eq, Subtype.dist_eq]
    exact (isoOf m γ).isometry.dist_eq a.1 b.1
  · change dist (a.2 + (γ.k : ℝ)) (b.2 + (γ.k : ℝ)) = dist a.2 b.2
    simp [Real.dist_eq]

private lemma semiZ11_isQuotientCoveringMap (u : (ZMod 11)ˣ) (m : ℕ) (hu : u = u4 ^ (m : ℤ)) :
    let _ : MulAction (SemiZ11 u) (S9 × ℝ) := actionOf u m hu
    let Q := Quotient (MulAction.orbitRel (SemiZ11 u) (S9 × ℝ))
    let p : S9 × ℝ → Q := Quotient.mk _
    IsQuotientCoveringMap p (SemiZ11 u) := by
  let _ : MulAction (SemiZ11 u) (S9 × ℝ) := actionOf u m hu
  let Q := Quotient (MulAction.orbitRel (SemiZ11 u) (S9 × ℝ))
  let p : S9 × ℝ → Q := Quotient.mk _
  have hcont_smul : ContinuousConstSMul (SemiZ11 u) (S9 × ℝ) :=
    ⟨fun γ => (sphereHomeomorphOfIsometry (isoOf m γ)).continuous.prodMap
      (continuous_id.add continuous_const)⟩
  refine
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      toContinuousConstSMul := hcont_smul
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun ⟨z, t⟩ => ?_ }
  let S0 : Finset (ZMod 11) := Finset.univ.erase 0
  have hS0ne : S0.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩⟩
  let dmin : ℝ := S0.inf' hS0ne (fun r => dist (rotPow r (z : E10)) (z : E10))
  have hdmin_pos : 0 < dmin := by
    rw [Finset.lt_inf'_iff]
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    rw [dist_pos]
    intro hfix
    have hz0 : (z : E10) ≠ 0 := by
      intro h0
      have := norm_eq_of_mem_sphere z
      rw [h0, norm_zero] at this
      norm_num at this
    exact hr0 (rotPow_fixed_eq_zero hz0 hfix)
  let ε : ℝ := dmin / 2
  have hε_pos : 0 < ε := by positivity
  let U : Set (S9 × ℝ) := Metric.ball z ε ×ˢ Metric.ball t (1 / 2)
  have hUopen : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hUmem : (z, t) ∈ U := ⟨Metric.mem_ball_self hε_pos, Metric.mem_ball_self (by norm_num)⟩
  refine ⟨U, hUopen.mem_nhds hUmem, ?_⟩
  rintro γ ⟨⟨z₂, t₂⟩, ⟨⟨z₁, t₁⟩, ⟨hz₁, ht₁⟩, hact⟩, ⟨hz₂, ht₂⟩⟩
  have ht_eq : t₁ + (γ.k : ℝ) = t₂ := congr_arg Prod.snd hact
  have hk0 : γ.k = 0 := by
    have h1 : |t₁ - t| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht₁
    have h2 : |t₂ - t| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using ht₂
    have habs : |(γ.k : ℝ)| < 1 := by
      have : (γ.k : ℝ) = (t₂ - t) - (t₁ - t) := by linarith
      rw [this]
      calc |(t₂ - t) - (t₁ - t)| ≤ |t₂ - t| + |t₁ - t| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h2 h1
        _ = 1 := by norm_num
    have hlt : |γ.k| < 1 := by exact_mod_cast habs
    have hbd := abs_lt.mp hlt
    omega
  have hr0 : γ.r = 0 := by
    by_contra hne
    have hmemS0 : γ.r ∈ S0 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ γ.r⟩
    have hdle : dmin ≤ dist (rotPow γ.r (z : E10)) (z : E10) := Finset.inf'_le _ hmemS0
    have hz_eq : rotPow γ.r (z₁ : E10) = (z₂ : E10) := by
      have h1 := congr_arg (fun q : S9 × ℝ => (q.1 : E10)) hact
      change rotPow γ.r (shiftPow ((m : ℤ) * γ.k) (z₁ : E10)) = (z₂ : E10) at h1
      rw [hk0, mul_zero] at h1
      change rotPow γ.r (shiftPowLin 0 (z₁ : E10)) = (z₂ : E10) at h1
      simpa [shiftPowLin_zero] using h1
    have hdist1 : dist (rotPow γ.r (z : E10)) (rotPow γ.r (z₁ : E10)) < ε := by
      rw [(rotPow γ.r).isometry.dist_eq, dist_comm]
      simpa [Metric.mem_ball, Subtype.dist_eq] using hz₁
    have hdist2 : dist (z₂ : E10) (z : E10) < ε := by
      simpa [Metric.mem_ball, Subtype.dist_eq] using hz₂
    have hlt : dist (rotPow γ.r (z : E10)) (z : E10) < dmin :=
      calc dist (rotPow γ.r (z : E10)) (z : E10)
        _ ≤ dist (rotPow γ.r (z : E10)) (z₂ : E10) + dist (z₂ : E10) (z : E10) :=
            dist_triangle _ _ _
        _ = dist (rotPow γ.r (z : E10)) (rotPow γ.r (z₁ : E10)) + dist (z₂ : E10) (z : E10) := by
            rw [hz_eq]
        _ < ε + ε := add_lt_add hdist1 hdist2
        _ = dmin := by dsimp only [ε]; ring
    linarith
  exact SemiZ11.ext hr0 hk0

private lemma semiZ11_t2Space (u : (ZMod 11)ˣ) (m : ℕ) (hu : u = u4 ^ (m : ℤ)) :
    let _ : MulAction (SemiZ11 u) (S9 × ℝ) := actionOf u m hu
    T2Space (Quotient (MulAction.orbitRel (SemiZ11 u) (S9 × ℝ))) := by
  classical
  let _ : MulAction (SemiZ11 u) (S9 × ℝ) := actionOf u m hu
  let Q := Quotient (MulAction.orbitRel (SemiZ11 u) (S9 × ℝ))
  let p : S9 × ℝ → Q := Quotient.mk _
  have hcov : IsQuotientCoveringMap p (SemiZ11 u) := semiZ11_isQuotientCoveringMap u m hu
  have hisom := semiZ11_dist_smul u m hu
  refine ⟨fun q₁ q₂ hne => ?_⟩
  obtain ⟨x₁, rfl⟩ := hcov.surjective q₁
  obtain ⟨x₂, rfl⟩ := hcov.surjective q₂
  let lo : ℤ := ⌊x₂.2 - x₁.2⌋ - 2
  let hi : ℤ := ⌈x₂.2 - x₁.2⌉ + 2
  have hlohi : lo ≤ hi := by
    have : ⌊x₂.2 - x₁.2⌋ ≤ ⌈x₂.2 - x₁.2⌉ := Int.floor_le_ceil _
    omega
  let K : Finset ℤ := Finset.Icc lo hi
  have hKne : K.Nonempty := ⟨lo, Finset.left_mem_Icc.mpr hlohi⟩
  let F : Finset (SemiZ11 u) := (Finset.univ ×ˢ K).image (fun ab => ⟨ab.1, ab.2⟩)
  have hFne : F.Nonempty :=
    ⟨⟨0, lo⟩, Finset.mem_image.mpr ⟨(0, lo), Finset.mem_product.mpr ⟨Finset.mem_univ 0,
      Finset.left_mem_Icc.mpr hlohi⟩, rfl⟩⟩
  let dmin : ℝ := F.inf' hFne (fun γ => dist (γ • x₁) x₂)
  have hdmin_pos : 0 < dmin := by
    rw [Finset.lt_inf'_iff]
    intro γ _
    rw [dist_pos]
    intro heq
    apply hne
    exact (hcov.apply_eq_iff_mem_orbit.mpr ⟨γ, heq⟩).symm
  let ε : ℝ := min (1 / 2) (dmin / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  let U₁ : Set (S9 × ℝ) := Metric.ball x₁ ε
  let U₂ : Set (S9 × ℝ) := Metric.ball x₂ ε
  refine ⟨p '' U₁, p '' U₂,
    hcov.isOpenQuotientMap.isOpenMap _ Metric.isOpen_ball,
    hcov.isOpenQuotientMap.isOpenMap _ Metric.isOpen_ball,
    ⟨x₁, Metric.mem_ball_self hε_pos, rfl⟩,
    ⟨x₂, Metric.mem_ball_self hε_pos, rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hpy⟩
  obtain ⟨γ, hγ⟩ := hcov.apply_eq_iff_mem_orbit.mp hpy
  dsimp only at hγ
  have hdist : dist (γ • x₁) x₂ < 2 * ε := by
    calc dist (γ • x₁) x₂
      _ ≤ dist (γ • x₁) (γ • y₁) + dist (γ • y₁) x₂ := dist_triangle _ _ _
      _ = dist x₁ y₁ + dist y₂ x₂ := by rw [hisom, hγ]
      _ < ε + ε := add_lt_add (by rwa [dist_comm]) hy₂
      _ = 2 * ε := by ring
  have hlt1 : dist (γ • x₁) x₂ < 1 := lt_of_lt_of_le hdist (by linarith [min_le_left (1 / 2 : ℝ) (dmin / 2)])
  have hltd : dist (γ • x₁) x₂ < dmin := lt_of_lt_of_le hdist (by linarith [min_le_right (1 / 2 : ℝ) (dmin / 2)])
  have hk_bound : |(x₁.2 + (γ.k : ℝ)) - x₂.2| < 1 := by
    have hle : dist (x₁.2 + (γ.k : ℝ)) x₂.2 ≤ dist (γ • x₁) x₂ := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    rw [Real.dist_eq] at hle
    exact lt_of_le_of_lt hle hlt1
  have hγF : γ ∈ F := by
    refine Finset.mem_image.mpr ⟨(γ.r, γ.k), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [Finset.mem_Icc]
    have hfl : (⌊x₂.2 - x₁.2⌋ : ℝ) ≤ x₂.2 - x₁.2 := Int.floor_le _
    have hce : x₂.2 - x₁.2 ≤ (⌈x₂.2 - x₁.2⌉ : ℝ) := Int.le_ceil _
    have habs := abs_lt.mp hk_bound
    have h1 : (lo : ℝ) < (γ.k : ℝ) := by dsimp only [lo]; push_cast; linarith
    have h2 : (γ.k : ℝ) < (hi : ℝ) := by dsimp only [hi]; push_cast; linarith
    exact ⟨(Int.cast_lt.mp h1).le, (Int.cast_lt.mp h2).le⟩
  have hdle : dmin ≤ dist (γ • x₁) x₂ := Finset.inf'_le _ hγF
  linarith

private lemma semiZ11_manifold (u : (ZMod 11)ˣ) (m : ℕ) (hu : u = u4 ^ (m : ℤ)) :
    let _ : MulAction (SemiZ11 u) (S9 × ℝ) := actionOf u m hu
    let Q := Quotient (MulAction.orbitRel (SemiZ11 u) (S9 × ℝ))
    ∃ (_ : ChartedSpace E10 Q) (_ : IsManifold (𝓡 10) ∞ Q),
      OMA.S_mo_400742.IsOrientableSmoothManifold 10 Q := by
  let _ : MulAction (SemiZ11 u) (S9 × ℝ) := actionOf u m hu
  let Q := Quotient (MulAction.orbitRel (SemiZ11 u) (S9 × ℝ))
  let p : S9 × ℝ → Q := Quotient.mk _
  have hcov : IsQuotientCoveringMap p (SemiZ11 u) := semiZ11_isQuotientCoveringMap u m hu
  let A_E : Set (OpenPartialHomeomorph (S9 × ℝ) E10) := {φ | ∃ b : Bool, φ = prodChart b}
  have hcover : ∀ x : S9 × ℝ, ∃ φ ∈ A_E, x ∈ φ.source := by
    rintro ⟨z, t⟩
    obtain ⟨b, hb⟩ := mem_chartOf_source z
    exact ⟨prodChart b, ⟨b, rfl⟩, ⟨⟨hb, Set.mem_univ t⟩, Set.mem_univ _⟩⟩
  have htrans : ∀ (γ : SemiZ11 u), ∀ φ₁ ∈ A_E, ∀ φ₂ ∈ A_E,
      let _ := hcov.toContinuousConstSMul
      let h := φ₁.symm ≫ₕ ((Homeomorph.smul γ).toOpenPartialHomeomorph ≫ₕ φ₂)
      ContDiffOn ℝ ∞ h h.source ∧
      ∀ w ∈ h.source, 0 < LinearMap.det (fderiv ℝ h w).toLinearMap := by
    rintro γ _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩
    let _ : ContinuousConstSMul (SemiZ11 u) (S9 × ℝ) := hcov.toContinuousConstSMul
    have hsmul : (Homeomorph.smul γ : (S9 × ℝ) ≃ₜ (S9 × ℝ)) =
        (sphereHomeomorphOfIsometry (isoOf m γ)).prodCongr (Homeomorph.addRight (γ.k : ℝ)) :=
      Homeomorph.ext fun _ => rfl
    change ContDiffOn ℝ ∞
        ((prodChart b₁).symm ≫ₕ ((Homeomorph.smul γ).toOpenPartialHomeomorph ≫ₕ prodChart b₂))
        ((prodChart b₁).symm ≫ₕ ((Homeomorph.smul γ).toOpenPartialHomeomorph ≫ₕ prodChart b₂)).source ∧
      ∀ w ∈ ((prodChart b₁).symm ≫ₕ ((Homeomorph.smul γ).toOpenPartialHomeomorph ≫ₕ prodChart b₂)).source,
        0 < LinearMap.det (fderiv ℝ
          ((prodChart b₁).symm ≫ₕ ((Homeomorph.smul γ).toOpenPartialHomeomorph ≫ₕ prodChart b₂)) w).toLinearMap
    rw [hsmul]
    exact contDiffOn_and_det_pos_prodChart_transition b₁ b₂ (isoOf m γ) (det_isoOf m γ) (γ.k : ℝ)
  exact exists_oriented_manifold_on_quotient hcov A_E hcover htrans

private lemma semiZ11_quotient_properties (u : (ZMod 11)ˣ) (m : ℕ) (hu : u = u4 ^ (m : ℤ)) :
    let _ : MulAction (SemiZ11 u) (S9 × ℝ) := actionOf u m hu
    let Q := Quotient (MulAction.orbitRel (SemiZ11 u) (S9 × ℝ))
    let p : S9 × ℝ → Q := Quotient.mk _
    IsQuotientCoveringMap p (SemiZ11 u) ∧
    T2Space Q ∧
    SecondCountableTopology Q ∧
    CompactSpace Q ∧
    ConnectedSpace Q ∧
    PathConnectedSpace Q ∧
    ∃ (_ : ChartedSpace E10 Q) (_ : IsManifold (𝓡 10) ∞ Q),
      OMA.S_mo_400742.IsOrientableSmoothManifold 10 Q := by
  let _ : MulAction (SemiZ11 u) (S9 × ℝ) := actionOf u m hu
  let Q := Quotient (MulAction.orbitRel (SemiZ11 u) (S9 × ℝ))
  let p : S9 × ℝ → Q := Quotient.mk _
  have hcov : IsQuotientCoveringMap p (SemiZ11 u) := semiZ11_isQuotientCoveringMap u m hu
  have hT2 : T2Space Q := semiZ11_t2Space u m hu
  have hSC : SecondCountableTopology Q :=
    secondCountableTopology_of_isOpenQuotientMap hcov.isOpenQuotientMap
  have hComp : CompactSpace Q := by
    rw [← isCompact_univ_iff]
    have hK : IsCompact ((Set.univ : Set S9) ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ.prod isCompact_Icc
    have him : p '' ((Set.univ : Set S9) ×ˢ Set.Icc (0 : ℝ) 1) = Set.univ := by
      ext q
      simp only [Set.mem_univ, iff_true]
      obtain ⟨⟨z, t⟩, rfl⟩ := hcov.surjective q
      let γ : SemiZ11 u := ⟨0, -⌊t⌋⟩
      refine ⟨γ • (z, t), ⟨Set.mem_univ _, ?_⟩, hcov.map_smul γ⟩
      change t + ((-⌊t⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) 1
      push_cast
      constructor
      · linarith [Int.floor_le t]
      · linarith [Int.lt_floor_add_one t]
    rw [← him]
    exact hK.image hcov.continuous
  have hS9_pc : PathConnectedSpace S9 :=
    pathConnectedSpace_sphere_of_three_le_finrank (by rw [finrank_euclideanSpace_fin]; omega)
  have hPC : PathConnectedSpace Q := by
    have _ : Nonempty (S9 × ℝ) := inferInstance
    refine ⟨⟨p (Classical.arbitrary (S9 × ℝ))⟩, fun q₁ q₂ => ?_⟩
    obtain ⟨x₁, rfl⟩ := hcov.surjective q₁
    obtain ⟨x₂, rfl⟩ := hcov.surjective q₂
    obtain ⟨γ⟩ := PathConnectedSpace.joined x₁ x₂
    exact ⟨γ.map hcov.continuous⟩
  have hConn : ConnectedSpace Q := inferInstance
  exact ⟨hcov, hT2, hSC, hComp, hConn, hPC, semiZ11_manifold u m hu⟩

/-! ### Part 8: The circle S = E1 / ℤ -/

private noncomputable def vec1 (t : ℝ) : E1 :=
  WithLp.toLp 2 (fun _ : Fin 1 => t)

@[simp] private lemma vec1_zero (t : ℝ) : vec1 t 0 = t := rfl

private lemma vec1_apply_zero (x : E1) : vec1 (x 0) = x := by
  ext i
  fin_cases i
  rfl

private noncomputable def circleAction : MulAction (Multiplicative ℤ) E1 where
  smul g x := x + vec1 ((Multiplicative.toAdd g : ℤ) : ℝ)
  one_smul x := by
    ext i; fin_cases i
    change x.ofLp 0 + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) = x.ofLp 0
    simp
  mul_smul g₁ g₂ x := by
    ext i; fin_cases i
    change x.ofLp 0 + ((Multiplicative.toAdd (g₁ * g₂) : ℤ) : ℝ) =
      (x.ofLp 0 + ((Multiplicative.toAdd g₂ : ℤ) : ℝ)) + ((Multiplicative.toAdd g₁ : ℤ) : ℝ)
    simp only [toAdd_mul, Int.cast_add]
    ring

private lemma circle_quotient_properties :
    let _ : MulAction (Multiplicative ℤ) E1 := circleAction
    let S := Quotient (MulAction.orbitRel (Multiplicative ℤ) E1)
    let p : E1 → S := Quotient.mk _
    IsQuotientCoveringMap p (Multiplicative ℤ) ∧
    T2Space S ∧
    SecondCountableTopology S ∧
    CompactSpace S ∧
    ConnectedSpace S ∧
    ∃ (_ : ChartedSpace E1 S) (_ : IsManifold (𝓡 1) ∞ S),
      OMA.S_mo_400742.IsOrientableSmoothManifold 1 S := by
  let _ : MulAction (Multiplicative ℤ) E1 := circleAction
  let S := Quotient (MulAction.orbitRel (Multiplicative ℤ) E1)
  let p : E1 → S := Quotient.mk _
  have hcont_smul : ContinuousConstSMul (Multiplicative ℤ) E1 :=
    ⟨fun g => continuous_id.add continuous_const⟩
  have hdist_eq : ∀ x y : E1, dist x y = |x 0 - y 0| := by
    intro x y
    rw [dist_eq_norm]
    have hsq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]
    have h1 : ‖x - y‖ ^ 2 = |x 0 - y 0| ^ 2 := by rw [hsq, sq_abs]
    nlinarith [norm_nonneg (x - y), abs_nonneg (x 0 - y 0)]
  have hisom : ∀ (g : Multiplicative ℤ) (a b : E1), dist (g • a) (g • b) = dist a b := by
    intro g a b
    rw [hdist_eq, hdist_eq]
    change |(a 0 + ((Multiplicative.toAdd g : ℤ) : ℝ)) -
      (b 0 + ((Multiplicative.toAdd g : ℤ) : ℝ))| = |a 0 - b 0|
    ring_nf
  have hcov : IsQuotientCoveringMap p (Multiplicative ℤ) := by
    refine
      { toIsQuotientMap := isQuotientMap_quotient_mk'
        toContinuousConstSMul := hcont_smul
        apply_eq_iff_mem_orbit := Quotient.eq''
        disjoint := fun x => ?_ }
    refine ⟨Metric.ball x (1 / 2), Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)), ?_⟩
    rintro g ⟨y₂, ⟨y₁, hy₁, hact⟩, hy₂⟩
    have h0 : y₁ 0 + ((Multiplicative.toAdd g : ℤ) : ℝ) = y₂ 0 :=
      congr_arg (fun w : E1 => w 0) hact
    have h1 : |y₁ 0 - x 0| < 1 / 2 := by simpa [Metric.mem_ball, hdist_eq] using hy₁
    have h2 : |y₂ 0 - x 0| < 1 / 2 := by simpa [Metric.mem_ball, hdist_eq] using hy₂
    have habs : |((Multiplicative.toAdd g : ℤ) : ℝ)| < 1 := by
      have : ((Multiplicative.toAdd g : ℤ) : ℝ) = (y₂ 0 - x 0) - (y₁ 0 - x 0) := by linarith
      rw [this]
      calc |(y₂ 0 - x 0) - (y₁ 0 - x 0)| ≤ |y₂ 0 - x 0| + |y₁ 0 - x 0| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h2 h1
        _ = 1 := by norm_num
    have hz : Multiplicative.toAdd g = 0 := by
      have hlt : |Multiplicative.toAdd g| < 1 := by exact_mod_cast habs
      have hbd := abs_lt.mp hlt
      omega
    exact Multiplicative.toAdd.injective (by simpa using hz)
  have hT2 : T2Space S := by
    refine ⟨fun q₁ q₂ hne => ?_⟩
    obtain ⟨x₁, rfl⟩ := hcov.surjective q₁
    obtain ⟨x₂, rfl⟩ := hcov.surjective q₂
    let lo : ℤ := ⌊x₂ 0 - x₁ 0⌋ - 2
    let hi : ℤ := ⌈x₂ 0 - x₁ 0⌉ + 2
    have hlohi : lo ≤ hi := by
      have : ⌊x₂ 0 - x₁ 0⌋ ≤ ⌈x₂ 0 - x₁ 0⌉ := Int.floor_le_ceil _
      omega
    let F : Finset (Multiplicative ℤ) := (Finset.Icc lo hi).image Multiplicative.ofAdd
    have hFne : F.Nonempty := ⟨Multiplicative.ofAdd lo,
      Finset.mem_image.mpr ⟨lo, Finset.left_mem_Icc.mpr hlohi, rfl⟩⟩
    let dmin : ℝ := F.inf' hFne (fun g => dist (g • x₁) x₂)
    have hdmin_pos : 0 < dmin := by
      rw [Finset.lt_inf'_iff]
      intro g _
      rw [dist_pos]
      intro heq
      apply hne
      exact (hcov.apply_eq_iff_mem_orbit.mpr ⟨g, heq⟩).symm
    let ε : ℝ := min (1 / 2) (dmin / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    refine ⟨p '' Metric.ball x₁ ε, p '' Metric.ball x₂ ε,
      hcov.isOpenQuotientMap.isOpenMap _ Metric.isOpen_ball,
      hcov.isOpenQuotientMap.isOpenMap _ Metric.isOpen_ball,
      ⟨x₁, Metric.mem_ball_self hε_pos, rfl⟩,
      ⟨x₂, Metric.mem_ball_self hε_pos, rfl⟩,
      Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hpy⟩
    obtain ⟨g, hg⟩ := hcov.apply_eq_iff_mem_orbit.mp hpy
    dsimp only at hg
    have hdist : dist (g • x₁) x₂ < 2 * ε := by
      calc dist (g • x₁) x₂
        _ ≤ dist (g • x₁) (g • y₁) + dist (g • y₁) x₂ := dist_triangle _ _ _
        _ = dist x₁ y₁ + dist y₂ x₂ := by rw [hisom, hg]
        _ < ε + ε := add_lt_add (by rwa [dist_comm]) hy₂
        _ = 2 * ε := by ring
    have hlt1 : dist (g • x₁) x₂ < 1 :=
      lt_of_lt_of_le hdist (by linarith [min_le_left (1 / 2 : ℝ) (dmin / 2)])
    have hltd : dist (g • x₁) x₂ < dmin :=
      lt_of_lt_of_le hdist (by linarith [min_le_right (1 / 2 : ℝ) (dmin / 2)])
    have hgF : g ∈ F := by
      refine Finset.mem_image.mpr ⟨Multiplicative.toAdd g, ?_, by simp⟩
      rw [Finset.mem_Icc]
      have habs : |(x₁ 0 + ((Multiplicative.toAdd g : ℤ) : ℝ)) - x₂ 0| < 1 := by
        rw [hdist_eq] at hlt1
        exact hlt1
      have hfl : (⌊x₂ 0 - x₁ 0⌋ : ℝ) ≤ x₂ 0 - x₁ 0 := Int.floor_le _
      have hce : x₂ 0 - x₁ 0 ≤ (⌈x₂ 0 - x₁ 0⌉ : ℝ) := Int.le_ceil _
      have hbd := abs_lt.mp habs
      have h1 : (lo : ℝ) < ((Multiplicative.toAdd g : ℤ) : ℝ) := by
        dsimp only [lo]; push_cast; linarith
      have h2 : ((Multiplicative.toAdd g : ℤ) : ℝ) < (hi : ℝ) := by
        dsimp only [hi]; push_cast; linarith
      exact ⟨(Int.cast_lt.mp h1).le, (Int.cast_lt.mp h2).le⟩
    have hdle : dmin ≤ dist (g • x₁) x₂ := Finset.inf'_le _ hgF
    linarith
  have hSC : SecondCountableTopology S :=
    secondCountableTopology_of_isOpenQuotientMap hcov.isOpenQuotientMap
  have hComp : CompactSpace S := by
    rw [← isCompact_univ_iff]
    have hvec_cont : Continuous vec1 := by
      refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp ?_
      exact continuous_pi fun _ => continuous_id
    have hK : IsCompact (vec1 '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hvec_cont
    have him : p '' (vec1 '' Set.Icc (0 : ℝ) 1) = Set.univ := by
      ext q
      simp only [Set.mem_univ, iff_true]
      obtain ⟨x, rfl⟩ := hcov.surjective q
      let g : Multiplicative ℤ := Multiplicative.ofAdd (-⌊x 0⌋)
      refine ⟨g • x, ⟨x 0 - (⌊x 0⌋ : ℝ), ⟨?_, ?_⟩, ?_⟩, hcov.map_smul g⟩
      · linarith [Int.floor_le (x 0)]
      · linarith [Int.lt_floor_add_one (x 0)]
      · ext i; fin_cases i
        change x 0 - (⌊x 0⌋ : ℝ) = x 0 + ((-⌊x 0⌋ : ℤ) : ℝ)
        push_cast; ring
    rw [← him]
    exact hK.image hcov.continuous
  have hPC : PathConnectedSpace S := by
    refine ⟨⟨p 0⟩, fun q₁ q₂ => ?_⟩
    obtain ⟨x₁, rfl⟩ := hcov.surjective q₁
    obtain ⟨x₂, rfl⟩ := hcov.surjective q₂
    let γ : Path x₁ x₂ :=
      { toFun := fun t => (1 - (t : ℝ)) • x₁ + (t : ℝ) • x₂
        continuous_toFun :=
          ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const)
        source' := by simp
        target' := by simp }
    exact ⟨γ.map hcov.continuous⟩
  have hConn : ConnectedSpace S := inferInstance
  let A_E : Set (OpenPartialHomeomorph E1 E1) := {OpenPartialHomeomorph.refl E1}
  have hcover : ∀ x : E1, ∃ φ ∈ A_E, x ∈ φ.source :=
    fun x => ⟨OpenPartialHomeomorph.refl E1, Set.mem_singleton _, Set.mem_univ x⟩
  have htrans : ∀ (g : Multiplicative ℤ), ∀ φ₁ ∈ A_E, ∀ φ₂ ∈ A_E,
      let _ := hcov.toContinuousConstSMul
      let h := φ₁.symm ≫ₕ ((Homeomorph.smul g).toOpenPartialHomeomorph ≫ₕ φ₂)
      ContDiffOn ℝ ∞ h h.source ∧
      ∀ w ∈ h.source, 0 < LinearMap.det (fderiv ℝ h w).toLinearMap := by
    rintro g _ rfl _ rfl
    let _ : ContinuousConstSMul (Multiplicative ℤ) E1 := hcov.toContinuousConstSMul
    dsimp only
    have heq : ⇑((OpenPartialHomeomorph.refl E1).symm ≫ₕ
        ((Homeomorph.smul g).toOpenPartialHomeomorph ≫ₕ OpenPartialHomeomorph.refl E1)) =
        fun x : E1 => x + vec1 ((Multiplicative.toAdd g : ℤ) : ℝ) := rfl
    refine ⟨?_, fun w _ => ?_⟩
    · rw [heq]
      exact (contDiff_id.add contDiff_const).contDiffOn
    · rw [heq]
      have hfd : HasFDerivAt (fun x : E1 => x + vec1 ((Multiplicative.toAdd g : ℤ) : ℝ))
          (ContinuousLinearMap.id ℝ E1) w := by
        have h1 := (ContinuousLinearMap.id ℝ E1).hasFDerivAt.fun_add
          (hasFDerivAt_const (vec1 ((Multiplicative.toAdd g : ℤ) : ℝ)) w)
        rwa [add_zero] at h1
      rw [hfd.fderiv]
      change 0 < LinearMap.det (LinearMap.id : E1 →ₗ[ℝ] E1)
      rw [LinearMap.det_id]
      norm_num
  exact ⟨hcov, hT2, hSC, hComp, hConn,
    exists_oriented_manifold_on_quotient hcov A_E hcover htrans⟩

/-! ### Part 9: Homeomorphism M × S ≃ₜ N × S and final disproof -/

private lemma prod_homeomorph_counterexample :
    let _ : MulAction (SemiZ11 u4) (S9 × ℝ) := actionOf u4 1 (by simp)
    let _ : MulAction (SemiZ11 u5) (S9 × ℝ) := actionOf u5 2 u4_sq_eq_u5.symm
    let _ : MulAction (Multiplicative ℤ) E1 := circleAction
    let M := Quotient (MulAction.orbitRel (SemiZ11 u4) (S9 × ℝ))
    let N := Quotient (MulAction.orbitRel (SemiZ11 u5) (S9 × ℝ))
    let S := Quotient (MulAction.orbitRel (Multiplicative ℤ) E1)
    Nonempty ((M × S) ≃ₜ (N × S)) := by
  let _ : MulAction (SemiZ11 u4) (S9 × ℝ) := actionOf u4 1 (by simp)
  let _ : MulAction (SemiZ11 u5) (S9 × ℝ) := actionOf u5 2 u4_sq_eq_u5.symm
  let _ : MulAction (Multiplicative ℤ) E1 := circleAction
  let M := Quotient (MulAction.orbitRel (SemiZ11 u4) (S9 × ℝ))
  let N := Quotient (MulAction.orbitRel (SemiZ11 u5) (S9 × ℝ))
  let S := Quotient (MulAction.orbitRel (Multiplicative ℤ) E1)
  let pM : S9 × ℝ → M := Quotient.mk _
  let pN : S9 × ℝ → N := Quotient.mk _
  let pS : E1 → S := Quotient.mk _
  have hcovM := (semiZ11_quotient_properties u4 1 (by simp)).1
  have hcovN := (semiZ11_quotient_properties u5 2 u4_sq_eq_u5.symm).1
  have hcovS := circle_quotient_properties.1
  have hopenM : IsOpenQuotientMap (Prod.map pM pS) :=
    ⟨hcovM.isOpenQuotientMap.surjective.prodMap hcovS.isOpenQuotientMap.surjective,
     hcovM.isOpenQuotientMap.continuous.prodMap hcovS.isOpenQuotientMap.continuous,
     hcovM.isOpenQuotientMap.isOpenMap.prodMap hcovS.isOpenQuotientMap.isOpenMap⟩
  have hopenN : IsOpenQuotientMap (Prod.map pN pS) :=
    ⟨hcovN.isOpenQuotientMap.surjective.prodMap hcovS.isOpenQuotientMap.surjective,
     hcovN.isOpenQuotientMap.continuous.prodMap hcovS.isOpenQuotientMap.continuous,
     hcovN.isOpenQuotientMap.isOpenMap.prodMap hcovS.isOpenQuotientMap.isOpenMap⟩
  let toFun : M × S → N × S := fun q =>
    Quotient.liftOn₂ q.1 q.2
      (fun (x : S9 × ℝ) (s : E1) =>
        (pN (x.1, 3 * x.2 - 5 * (s 0)), pS (vec1 (-x.2 + 2 * (s 0)))))
      (by
        rintro ⟨z₁, t₁⟩ s₁ ⟨z₂, t₂⟩ s₂ ⟨γ, hγ⟩ ⟨g, hg⟩
        dsimp only at hγ hg
        have hz : sphereHomeomorphOfIsometry (isoOf 1 γ) z₂ = z₁ := congr_arg Prod.fst hγ
        have ht : t₂ + (γ.k : ℝ) = t₁ := congr_arg Prod.snd hγ
        have hs : s₂ 0 + ((Multiplicative.toAdd g : ℤ) : ℝ) = s₁ 0 :=
          congr_arg (fun w : E1 => w 0) hg
        refine Prod.ext ?_ ?_
        · apply hcovN.apply_eq_iff_mem_orbit.mpr
          let γ' : SemiZ11 u5 := ⟨γ.r, 3 * γ.k - 5 * Multiplicative.toAdd g⟩
          refine ⟨γ', Prod.ext (Subtype.ext ?_) ?_⟩
          · change rotPow γ.r (shiftPow (2 * (3 * γ.k - 5 * Multiplicative.toAdd g)) (z₂ : E10)) =
              (z₁ : E10)
            have hshift : shiftPowLin (2 * (3 * γ.k - 5 * Multiplicative.toAdd g)) =
                shiftPowLin ((1 : ℕ) * γ.k) := by
              have hmod : 2 * (3 * γ.k - 5 * Multiplicative.toAdd g) =
                  ((1 : ℕ) : ℤ) * γ.k + 5 * (γ.k - 2 * Multiplicative.toAdd g) := by ring
              rw [hmod, shiftPowLin_add_five_mul]
            have hzE : rotPow γ.r (shiftPow ((1 : ℕ) * γ.k) (z₂ : E10)) = (z₁ : E10) :=
              congr_arg Subtype.val hz
            change rotPow γ.r (shiftPowLin (2 * (3 * γ.k - 5 * Multiplicative.toAdd g)) (z₂ : E10)) =
              (z₁ : E10)
            rw [hshift]
            exact hzE
          · change (3 * t₂ - 5 * (s₂ 0)) + ((3 * γ.k - 5 * Multiplicative.toAdd g : ℤ) : ℝ) =
              3 * t₁ - 5 * (s₁ 0)
            push_cast
            linarith
        · apply hcovS.apply_eq_iff_mem_orbit.mpr
          refine ⟨Multiplicative.ofAdd (-γ.k + 2 * Multiplicative.toAdd g), ?_⟩
          ext i; fin_cases i
          change (-t₂ + 2 * (s₂ 0)) + ((-γ.k + 2 * Multiplicative.toAdd g : ℤ) : ℝ) =
            -t₁ + 2 * (s₁ 0)
          push_cast
          linarith)
  let invFun : N × S → M × S := fun q =>
    Quotient.liftOn₂ q.1 q.2
      (fun (x : S9 × ℝ) (s : E1) =>
        (pM (x.1, 2 * x.2 + 5 * (s 0)), pS (vec1 (x.2 + 3 * (s 0)))))
      (by
        rintro ⟨z₁, t₁⟩ s₁ ⟨z₂, t₂⟩ s₂ ⟨γ, hγ⟩ ⟨g, hg⟩
        dsimp only at hγ hg
        have hz : sphereHomeomorphOfIsometry (isoOf 2 γ) z₂ = z₁ := congr_arg Prod.fst hγ
        have ht : t₂ + (γ.k : ℝ) = t₁ := congr_arg Prod.snd hγ
        have hs : s₂ 0 + ((Multiplicative.toAdd g : ℤ) : ℝ) = s₁ 0 :=
          congr_arg (fun w : E1 => w 0) hg
        refine Prod.ext ?_ ?_
        · apply hcovM.apply_eq_iff_mem_orbit.mpr
          let γ' : SemiZ11 u4 := ⟨γ.r, 2 * γ.k + 5 * Multiplicative.toAdd g⟩
          refine ⟨γ', Prod.ext (Subtype.ext ?_) ?_⟩
          · change rotPow γ.r (shiftPowLin ((1 : ℕ) * (2 * γ.k + 5 * Multiplicative.toAdd g))
                (z₂ : E10)) = (z₁ : E10)
            have hshift : shiftPowLin ((1 : ℕ) * (2 * γ.k + 5 * Multiplicative.toAdd g)) =
                shiftPowLin ((2 : ℕ) * γ.k) := by
              have hmod : ((1 : ℕ) : ℤ) * (2 * γ.k + 5 * Multiplicative.toAdd g) =
                  ((2 : ℕ) : ℤ) * γ.k + 5 * Multiplicative.toAdd g := by ring
              rw [hmod, shiftPowLin_add_five_mul]
            have hzE : rotPow γ.r (shiftPow ((2 : ℕ) * γ.k) (z₂ : E10)) = (z₁ : E10) :=
              congr_arg Subtype.val hz
            rw [hshift]
            exact hzE
          · change (2 * t₂ + 5 * (s₂ 0)) + ((2 * γ.k + 5 * Multiplicative.toAdd g : ℤ) : ℝ) =
              2 * t₁ + 5 * (s₁ 0)
            push_cast
            linarith
        · apply hcovS.apply_eq_iff_mem_orbit.mpr
          refine ⟨Multiplicative.ofAdd (γ.k + 3 * Multiplicative.toAdd g), ?_⟩
          ext i; fin_cases i
          change (t₂ + 3 * (s₂ 0)) + ((γ.k + 3 * Multiplicative.toAdd g : ℤ) : ℝ) =
            t₁ + 3 * (s₁ 0)
          push_cast
          linarith)
  have hvec_cont : Continuous vec1 :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)
  have hcont_to : Continuous toFun := by
    rw [← hopenM.continuous_comp_iff]
    have hcomp : toFun ∘ Prod.map pM pS = fun q : (S9 × ℝ) × E1 =>
        (pN (q.1.1, 3 * q.1.2 - 5 * (q.2 0)), pS (vec1 (-q.1.2 + 2 * (q.2 0)))) := rfl
    rw [hcomp]
    have hq0 : Continuous (fun q : (S9 × ℝ) × E1 => q.2 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
    have hq1 : Continuous (fun q : (S9 × ℝ) × E1 => q.1.2) :=
      continuous_snd.comp continuous_fst
    refine (hcovN.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_const.mul hq1).sub (continuous_const.mul hq0)))).prodMk
      (hcovS.continuous.comp (hvec_cont.comp (hq1.neg.add (continuous_const.mul hq0))))
  have hcont_inv : Continuous invFun := by
    rw [← hopenN.continuous_comp_iff]
    have hcomp : invFun ∘ Prod.map pN pS = fun q : (S9 × ℝ) × E1 =>
        (pM (q.1.1, 2 * q.1.2 + 5 * (q.2 0)), pS (vec1 (q.1.2 + 3 * (q.2 0)))) := rfl
    rw [hcomp]
    have hq0 : Continuous (fun q : (S9 × ℝ) × E1 => q.2 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
    have hq1 : Continuous (fun q : (S9 × ℝ) × E1 => q.1.2) :=
      continuous_snd.comp continuous_fst
    refine (hcovM.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_const.mul hq1).add (continuous_const.mul hq0)))).prodMk
      (hcovS.continuous.comp (hvec_cont.comp (hq1.add (continuous_const.mul hq0))))
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun ⟨qM, qS⟩ => by
      obtain ⟨⟨z, t⟩, rfl⟩ := hcovM.surjective qM
      obtain ⟨s, rfl⟩ := hcovS.surjective qS
      refine Prod.ext (congr_arg pM (Prod.ext rfl (by simp only [vec1_zero]; ring))) ?_
      refine congr_arg pS ?_
      conv_rhs => rw [← vec1_apply_zero s]
      congr 1
      simp only [vec1_zero]
      ring
    right_inv := fun ⟨qN, qS⟩ => by
      obtain ⟨⟨z, t⟩, rfl⟩ := hcovN.surjective qN
      obtain ⟨s, rfl⟩ := hcovS.surjective qS
      refine Prod.ext (congr_arg pN (Prod.ext rfl (by simp only [vec1_zero]; ring))) ?_
      refine congr_arg pS ?_
      conv_rhs => rw [← vec1_apply_zero s]
      congr 1
      simp only [vec1_zero]
      ring
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv
  }⟩

end OMA.P_mo_400742

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400742.main) := by
  intro hmain
  let _ : MulAction (OMA.P_mo_400742.SemiZ11 OMA.P_mo_400742.u4)
      (OMA.P_mo_400742.S9 × ℝ) :=
    OMA.P_mo_400742.actionOf OMA.P_mo_400742.u4 1 (by simp)
  let _ : MulAction (OMA.P_mo_400742.SemiZ11 OMA.P_mo_400742.u5)
      (OMA.P_mo_400742.S9 × ℝ) :=
    OMA.P_mo_400742.actionOf OMA.P_mo_400742.u5 2 OMA.P_mo_400742.u4_sq_eq_u5.symm
  let _ : MulAction (Multiplicative ℤ) OMA.P_mo_400742.E1 := OMA.P_mo_400742.circleAction
  let M := Quotient (MulAction.orbitRel (OMA.P_mo_400742.SemiZ11 OMA.P_mo_400742.u4)
    (OMA.P_mo_400742.S9 × ℝ))
  let N := Quotient (MulAction.orbitRel (OMA.P_mo_400742.SemiZ11 OMA.P_mo_400742.u5)
    (OMA.P_mo_400742.S9 × ℝ))
  let S := Quotient (MulAction.orbitRel (Multiplicative ℤ) OMA.P_mo_400742.E1)
  obtain ⟨hcovM, hT2M, hSCM, hCompM, hConnM, -, csM, hManM, hOriM⟩ :=
    OMA.P_mo_400742.semiZ11_quotient_properties OMA.P_mo_400742.u4 1 (by simp)
  obtain ⟨hcovN, hT2N, hSCN, hCompN, hConnN, hPCN, csN, hManN, hOriN⟩ :=
    OMA.P_mo_400742.semiZ11_quotient_properties OMA.P_mo_400742.u5 2
      OMA.P_mo_400742.u4_sq_eq_u5.symm
  obtain ⟨-, hT2S, hSCS, hCompS, hConnS, csS, hManS, hOriS⟩ :=
    OMA.P_mo_400742.circle_quotient_properties
  obtain ⟨hHomeo⟩ := OMA.P_mo_400742.prod_homeomorph_counterexample
  have hS9_sc : SimplyConnectedSpace OMA.P_mo_400742.S9 :=
    OMA.P_mo_400742.simplyConnectedSpace_sphere_of_three_le_finrank
      (by rw [finrank_euclideanSpace_fin]; omega)
  have hProd_sc : SimplyConnectedSpace (OMA.P_mo_400742.S9 × ℝ) :=
    OMA.P_mo_400742.simplyConnectedSpace_prod
  have hMheN : Nonempty (ContinuousMap.HomotopyEquiv M N) :=
    @hmain 10 10 1 1 M N S S
      _ hT2M hSCM hCompM hConnM csM hManM
      _ hT2N hSCN hCompN hConnN csN hManN
      _ hT2S hSCS hCompS hConnS csS hManS
      _ hT2S hSCS hCompS hConnS csS hManS
      hOriM hOriN hOriS hOriS
      ⟨ContinuousMap.HomotopyEquiv.refl S⟩
      ⟨hHomeo.toHomotopyEquiv⟩
  have hEmpty : IsEmpty (ContinuousMap.HomotopyEquiv M N) :=
    OMA.P_mo_400742.not_homotopyEquiv_of_quotientCoveringMap hcovM hcovN
      OMA.P_mo_400742.semiZ11_not_mulEquiv
  exact hMheN.elim hEmpty.false
