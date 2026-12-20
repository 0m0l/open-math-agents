import OMAStatements.S_mo_155125

open OMA.S_mo_155125
open scoped InnerProductSpace

private lemma ref_re_nonneg {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : V →L[ℂ] H) (hJ_norm : ‖J‖ ≤ 1) (u : V) :
    0 ≤ (referenceForm J u u).re := by
  have h1 : ‖J u‖ ≤ ‖u‖ := by
    calc ‖J u‖ ≤ ‖J‖ * ‖u‖ := J.le_opNorm u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hJ_norm (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  have hsq : ‖J u‖ ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg (J u), norm_nonneg u]
  have hre : (referenceForm J u u).re = ‖u‖ ^ 2 - ‖J u‖ ^ 2 := by
    simp only [referenceForm, Complex.sub_re, inner_self_eq_norm_sq_to_K]
    norm_cast
  linarith

private lemma ref_re_eq {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : V →L[ℂ] H) (u : V) :
    (referenceForm J u u).re = ‖u‖ ^ 2 - ‖J u‖ ^ 2 := by
  simp only [referenceForm, Complex.sub_re, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem OMA.solution : type_of% @OMA.S_mo_155125.main := by
  intro V H _ _ _ _ _ _ J B a b hJ_inj hJ_dense hJ_norm hB_sa ha0 ha1 hb0 hbound
  let c : ℝ := b + (1 - a)
  let δ : ℝ := 1 - a
  have hδ_pos : 0 < δ := by linarith
  -- Define the bounded self-adjoint coercive operator M representing perturbedForm + c * ⟪J ·, J ·⟫
  let M : V →L[ℂ] V :=
    ContinuousLinearMap.id ℂ V + ((c - 1 : ℝ) : ℂ) • ((ContinuousLinearMap.adjoint J).comp J) + B
  have hM_inner : ∀ v u : V,
      ⟪v, M u⟫_ℂ = perturbedForm J B v u + (c : ℂ) * ⟪J v, J u⟫_ℂ := by
    intro v u
    simp only [M, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      perturbedForm, referenceForm]
    push_cast
    ring
  have hB_sym : ∀ v u : V, ⟪B v, u⟫_ℂ = ⟪v, B u⟫_ℂ := by
    intro v u
    have h := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB_sa) v u
    exact h
  have hM_sym : ∀ v u : V, ⟪M v, u⟫_ℂ = ⟪v, M u⟫_ℂ := by
    intro v u
    simp only [M, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      Complex.conj_ofReal]
    rw [hB_sym v u]
  -- Coercivity of M
  have hM_coercive : ∀ u : V, δ * ‖u‖ ^ 2 ≤ (⟪u, M u⟫_ℂ).re := by
    intro u
    have href_nn : 0 ≤ (referenceForm J u u).re := ref_re_nonneg J hJ_norm u
    have hB_re_ge : -(a * (referenceForm J u u).re + b * ‖J u‖ ^ 2) ≤ (⟪u, B u⟫_ℂ).re := by
      have h1 : |(⟪u, B u⟫_ℂ).re| ≤ ‖⟪u, B u⟫_ℂ‖ := Complex.abs_re_le_norm _
      have h2 := hbound u
      linarith [neg_abs_le (⟪u, B u⟫_ℂ).re]
    have hinner_re : (⟪u, M u⟫_ℂ).re =
        (referenceForm J u u).re + (⟪u, B u⟫_ℂ).re + c * ‖J u‖ ^ 2 := by
      rw [hM_inner u u, perturbedForm]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hnorm : (referenceForm J u u).re + ‖J u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [ref_re_eq J u]; ring
    nlinarith [href_nn, hB_re_ge, hinner_re, hnorm]
  -- Lower norm bound: δ * ‖u‖ ≤ ‖M u‖
  have hM_lower : ∀ u : V, δ * ‖u‖ ≤ ‖M u‖ := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hcs : (⟪u, M u⟫_ℂ).re ≤ ‖u‖ * ‖M u‖ :=
        calc (⟪u, M u⟫_ℂ).re ≤ ‖⟪u, M u⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖u‖ * ‖M u‖ := norm_inner_le_norm u (M u)
      have h1 : δ * ‖u‖ ^ 2 ≤ ‖u‖ * ‖M u‖ := le_trans (hM_coercive u) hcs
      nlinarith
  have hM_inj : Function.Injective M := by
    intro u v huv
    have h0 : M (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h1 := hM_lower (u - v)
    rw [h0, norm_zero] at h1
    have h2 : ‖u - v‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h2)
  -- Range of M is closed
  have hM_closed : IsClosed (Set.range M) := by
    apply IsSeqClosed.isClosed
    intro s w hs hsw
    choose u hu using hs
    have hdiff : ∀ m n, ‖u m - u n‖ ≤ δ⁻¹ * ‖s m - s n‖ := by
      intro m n
      have h1 := hM_lower (u m - u n)
      have h2 : M (u m - u n) = s m - s n := by rw [map_sub, hu m, hu n]
      rw [h2] at h1
      have hδinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ_pos.le
      calc ‖u m - u n‖ = δ⁻¹ * (δ * ‖u m - u n‖) := by field_simp
        _ ≤ δ⁻¹ * ‖s m - s n‖ := mul_le_mul_of_nonneg_left h1 hδinv
    have hs_cauchy : CauchySeq s := hsw.cauchySeq
    have hu_cauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff] at hs_cauchy ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hs_cauchy (δ * ε) (mul_pos hδ_pos hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hlt : ‖s m - s n‖ < δ * ε := by simpa [dist_eq_norm] using hN m hm n hn
      calc ‖u m - u n‖ ≤ δ⁻¹ * ‖s m - s n‖ := hdiff m n
        _ < δ⁻¹ * (δ * ε) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hδ_pos)
        _ = ε := by field_simp
    obtain ⟨u0, hu0⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    have hMu0 : Filter.Tendsto (fun n => M (u n)) Filter.atTop (nhds (M u0)) :=
      M.continuous.continuousAt.tendsto.comp hu0
    have heq : (fun n => M (u n)) = s := funext hu
    rw [heq] at hMu0
    exact ⟨u0, tendsto_nhds_unique hMu0 hsw⟩
  -- Range of M is dense (orthogonal complement is ⊥)
  have hM_orth : (LinearMap.range M.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have h0 : ⟪w, M w⟫_ℂ = 0 := by
      have hmem : M w ∈ LinearMap.range M.toLinearMap := ⟨w, rfl⟩
      have := hw (M w) hmem
      rwa [inner_eq_zero_symm] at this
    have hc := hM_coercive w
    rw [h0, Complex.zero_re] at hc
    by_contra hne
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
    have : 0 < δ * ‖w‖ ^ 2 := by positivity
    linarith
  have hM_surj : Function.Surjective M := by
    have hcl : (LinearMap.range M.toLinearMap).topologicalClosure = ⊤ :=
      (Submodule.topologicalClosure_eq_top_iff).mpr hM_orth
    have hEq : (LinearMap.range M.toLinearMap).topologicalClosure = LinearMap.range M.toLinearMap := by
      apply SetLike.coe_injective
      change closure (Set.range M) = Set.range M
      exact hM_closed.closure_eq
    rw [hEq] at hcl
    intro y
    have hy : y ∈ LinearMap.range M.toLinearMap := by rw [hcl]; trivial
    exact hy
  -- ContinuousLinearMap.adjoint J is injective because J has dense range
  have hJadj_inj : Function.Injective (ContinuousLinearMap.adjoint J) := by
    intro f1 f2 hf
    have h0 : ContinuousLinearMap.adjoint J (f1 - f2) = 0 := by rw [map_sub, hf, sub_self]
    have horth : ∀ v : V, ⟪J v, f1 - f2⟫_ℂ = 0 := by
      intro v
      rw [← ContinuousLinearMap.adjoint_inner_right, h0, inner_zero_right]
    have hzero : f1 - f2 = 0 := by
      have hcl : ∀ y ∈ closure (Set.range J), ⟪y, f1 - f2⟫_ℂ = 0 := by
        have hclosed : IsClosed {y : H | ⟪y, f1 - f2⟫_ℂ = 0} :=
          isClosed_eq (continuous_id.inner continuous_const) continuous_const
        apply closure_minimal _ hclosed
        rintro _ ⟨v, rfl⟩
        exact horth v
      have hself : ⟪f1 - f2, f1 - f2⟫_ℂ = 0 := hcl (f1 - f2) (hJ_dense (f1 - f2))
      exact inner_self_eq_zero.mp hself
    exact sub_eq_zero.mp hzero
  -- Define right inverse g : H → V with M (g f) = ContinuousLinearMap.adjoint J f, and resolvent R = J ∘ g
  choose g hg using fun f : H => hM_surj (ContinuousLinearMap.adjoint J f)
  let R : H → H := fun f => J (g f)
  -- R is linear
  have hg_add : ∀ x y : H, g (x + y) = g x + g y := by
    intro x y
    apply hM_inj
    rw [hg, map_add, map_add, hg, hg]
  have hg_smul : ∀ (r : ℂ) (x : H), g (r • x) = r • g x := by
    intro r x
    apply hM_inj
    rw [hg, map_smul, map_smul, hg]
  let Rlin : H →ₗ[ℂ] H :=
    { toFun := R
      map_add' := fun x y => by simp only [R, hg_add, map_add]
      map_smul' := fun r x => by simp only [R, hg_smul, map_smul, RingHom.id_apply] }
  -- R is injective
  have hR_inj : Function.Injective R := by
    intro f1 f2 hf
    have hgf : g f1 = g f2 := hJ_inj hf
    apply hJadj_inj
    rw [← hg f1, ← hg f2, hgf]
  -- R is symmetric
  have hR_sym : ∀ x y : H, ⟪x, R y⟫_ℂ = ⟪R x, y⟫_ℂ := by
    intro x y
    calc ⟪x, R y⟫_ℂ = ⟪x, J (g y)⟫_ℂ := rfl
      _ = ⟪ContinuousLinearMap.adjoint J x, g y⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left J (g y) x).symm
      _ = ⟪M (g x), g y⟫_ℂ := by rw [hg x]
      _ = ⟪g x, M (g y)⟫_ℂ := hM_sym (g x) (g y)
      _ = ⟪g x, ContinuousLinearMap.adjoint J y⟫_ℂ := by rw [hg y]
      _ = ⟪J (g x), y⟫_ℂ := ContinuousLinearMap.adjoint_inner_right J (g x) y
      _ = ⟪R x, y⟫_ℂ := rfl
  -- Key characterization of formGraph via R
  have hgraph_iff : ∀ x y : H, (x, y) ∈ formGraph J B ↔ x = R (y + (c : ℂ) • x) := by
    intro x y
    constructor
    · rintro ⟨u, hJu, hu⟩
      dsimp only at hJu hu
      have hMu : M u = ContinuousLinearMap.adjoint J (y + (c : ℂ) • x) := by
        apply ext_inner_left ℂ
        intro v
        rw [hM_inner v u, hu v, ContinuousLinearMap.adjoint_inner_right,
          inner_add_right, inner_smul_right, hJu]
      have hug : u = g (y + (c : ℂ) • x) := hM_inj (hMu.trans (hg _).symm)
      change x = J (g (y + (c : ℂ) • x))
      rw [← hug, hJu]
    · intro hx
      refine ⟨g (y + (c : ℂ) • x), hx.symm, fun v => ?_⟩
      have h1 : ⟪v, M (g (y + (c : ℂ) • x))⟫_ℂ = ⟪v, ContinuousLinearMap.adjoint J (y + (c : ℂ) • x)⟫_ℂ := by
        rw [hg]
      rw [hM_inner, ContinuousLinearMap.adjoint_inner_right, inner_add_right,
        inner_smul_right] at h1
      have hJu : J (g (y + (c : ℂ) • x)) = x := hx.symm
      rw [hJu] at h1
      exact add_right_cancel h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- 1. Domain of G is dense in H
  · have hdom : {x : H | ∃ y : H, (x, y) ∈ formGraph J B} = (LinearMap.range Rlin : Set H) := by
      ext x
      constructor
      · rintro ⟨y, hxy⟩
        exact ⟨y + (c : ℂ) • x, ((hgraph_iff x y).mp hxy).symm⟩
      · rintro ⟨f, rfl⟩
        exact ⟨f - (c : ℂ) • R f, (hgraph_iff (R f) (f - (c : ℂ) • R f)).mpr (by simp [Rlin])⟩
    rw [hdom]
    have hR_orth : (LinearMap.range Rlin)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      have hRz : R z = 0 := by
        apply ext_inner_left ℂ
        intro f
        have hmem : R f ∈ LinearMap.range Rlin := ⟨f, rfl⟩
        have := hz (R f) hmem
        rw [hR_sym f z, inner_zero_right]
        exact this
      have hg0 : g 0 = 0 := by simpa using hg_smul 0 0
      exact hR_inj (hRz.trans (by simp [R, hg0]))
    have hcl : (LinearMap.range Rlin).topologicalClosure = ⊤ :=
      (Submodule.topologicalClosure_eq_top_iff).mpr hR_orth
    rw [dense_iff_closure_eq]
    exact congrArg SetLike.coe hcl
  -- 2. G is single-valued
  · intro x y z hxy hxz
    have h1 := (hgraph_iff x y).mp hxy
    have h2 := (hgraph_iff x z).mp hxz
    have heq : y + (c : ℂ) • x = z + (c : ℂ) • x := hR_inj (h1.symm.trans h2)
    exact add_right_cancel heq
  -- 3. G is self-adjoint
  · intro x y
    rw [hgraph_iff x y]
    have hsym_iff : (∀ u v : H, (u, v) ∈ formGraph J B → ⟪x, v⟫_ℂ = ⟪y, u⟫_ℂ) ↔
        ∀ f : H, ⟪x, f⟫_ℂ = ⟪y + (c : ℂ) • x, R f⟫_ℂ := by
      constructor
      · intro h f
        have hmem : (R f, f - (c : ℂ) • R f) ∈ formGraph J B :=
          (hgraph_iff (R f) (f - (c : ℂ) • R f)).mpr (by simp)
        have hf := h (R f) (f - (c : ℂ) • R f) hmem
        simp only [inner_sub_right, inner_smul_right, inner_add_left, inner_smul_left,
          Complex.conj_ofReal] at hf ⊢
        linear_combination hf
      · intro h u v huv
        have hu : u = R (v + (c : ℂ) • u) := (hgraph_iff u v).mp huv
        have hf := h (v + (c : ℂ) • u)
        rw [← hu] at hf
        simp only [inner_add_right, inner_smul_right, inner_add_left, inner_smul_left,
          Complex.conj_ofReal] at hf
        linear_combination hf
    rw [hsym_iff]
    constructor
    · intro hx f
      rw [hR_sym, ← hx]
    · intro h
      apply ext_inner_right ℂ
      intro f
      rw [h f, hR_sym]
  -- 4. Lower bound -b * ‖x‖^2 ≤ Re ⟪x, y⟫
  · intro x y ⟨u, hJu, hu⟩
    dsimp only at hJu hu
    have h1 : ⟪x, y⟫_ℂ = perturbedForm J B u u := by
      rw [← hJu, ← hu u]
    have href_nn : 0 ≤ (referenceForm J u u).re := ref_re_nonneg J hJ_norm u
    have hB_re : -(a * (referenceForm J u u).re + b * ‖J u‖ ^ 2) ≤ (⟪u, B u⟫_ℂ).re := by
      have habs : |(⟪u, B u⟫_ℂ).re| ≤ ‖⟪u, B u⟫_ℂ‖ := Complex.abs_re_le_norm _
      linarith [hbound u, neg_abs_le (⟪u, B u⟫_ℂ).re]
    rw [h1, perturbedForm, Complex.add_re, ← hJu]
    nlinarith
  -- 5. Nonnegative form implies nonpositive operator
  · intro hnn x y ⟨u, hJu, hu⟩
    dsimp only at hJu hu
    have h1 : ⟪x, -y⟫_ℂ = -perturbedForm J B u u := by
      rw [inner_neg_right, ← hJu, ← hu u]
    rw [h1, Complex.neg_re]
    linarith [hnn u]
