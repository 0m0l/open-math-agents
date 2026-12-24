import OMAStatements.S_mo_195088
open OMA.S_mo_195088 Set MeasureTheory Filter Metric
open scoped Topology Gradient InnerProductSpace ENNReal ContDiff
namespace Counter
abbrev V := EuclideanSpace ℝ (Fin 3)

def shell (a b : ℝ) := {x : V | a < ‖x‖ ∧ ‖x‖ < b}

lemma outer {a b : ℝ} : closure (shell a b) ⊆ closedBall 0 b :=
  closure_minimal (fun x hx => by simpa [mem_closedBall] using hx.2.le) isClosed_closedBall

lemma smooth {a b : ℝ} (hab : a < b) (hb : 0 < b) (ha : a ≠ 0)
    (hc : IsConnected (shell a b)) : SmoothDomain (shell a b) := by
  have ho : IsOpen (shell a b) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine ⟨ho, hc, isBounded_closedBall.subset (subset_closure.trans outer), ?_⟩
  intro x hx
  have h₁ : a ≤ ‖x‖ := closure_minimal
    (s := shell a b) (t := {y : V | a ≤ ‖y‖}) (fun y hy => hy.1.le)
    (isClosed_le continuous_const continuous_norm) hx.1
  have h₂ : ‖x‖ ≤ b := by simpa [mem_closedBall] using outer hx.1
  rw [ho.frontier_eq] at hx
  have hn : ‖x‖ ≠ 0 := by
    intro h
    exact hx.2 ⟨lt_of_le_of_ne h₁ (by rwa [h]), by linarith⟩
  have hd : fderiv ℝ (fun y : V => ‖y‖ ^ 2) x ≠ 0 := by
    intro h
    have e := DFunLike.congr_fun h x
    simp [fderiv_norm_sq_apply, hn] at e
  have hs : ContDiff ℝ ∞ (fun y : V => ‖y‖ ^ 2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  rcases h₁.eq_or_lt with he | hl
  · refine ⟨fun y => a^2 - ‖y‖^2, (contDiff_const.sub hs).contDiffAt,
      by simp [he], by rw [fderiv_const_sub]; exact neg_ne_zero.mpr hd, ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖x‖ < b by linarith))] with y hy
    change ‖y‖ < b at hy
    change (a < ‖y‖ ∧ ‖y‖ < b) ↔ _
    rw [and_iff_left hy, sub_neg, sq_lt_sq₀ (by rw [he]; positivity) (norm_nonneg y)]
  · have he := h₂.eq_or_lt.resolve_right (fun h => hx.2 ⟨hl, h⟩)
    refine ⟨fun y => ‖y‖^2 - b^2, (hs.sub contDiff_const).contDiffAt,
      by simp [he], by rw [fderiv_sub_const]; exact hd, ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hl)] with y hy
    change a < ‖y‖ at hy
    change (a < ‖y‖ ∧ ‖y‖ < b) ↔ _
    rw [and_iff_right hy, sub_neg, sq_lt_sq₀ (norm_nonneg y) hb.le]

abbrev W := shell 1 4
abbrev D := shell (-1) 5

lemma disk : SmoothDomain D := by
  apply smooth (by norm_num) (by norm_num) (by norm_num)
  have e : shell (-1) 5 = ball (0 : V) 5 := by
    ext x
    simp [shell, mem_ball, show (-1 : ℝ) < ‖x‖ by linarith [norm_nonneg x]]
  rw [e]
  exact (convex_ball _ _).isConnected (nonempty_ball.mpr (by norm_num))

lemma ringDomain : SmoothDomain W := by
  apply smooth (by norm_num) (by norm_num) (by norm_num)
  have h := isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (show 1 < Module.finrank ℝ V by simp [V])) (0 : V) (show (0 : ℝ) ≤ 1 by norm_num)
  let F : ℝ × V → V := fun p => p.1 • p.2
  have e : shell 1 4 = F '' (Ioo 1 4 ×ˢ sphere (0 : V) 1) := by
    ext x
    constructor
    · rintro ⟨hl, hu⟩
      have hp : 0 < ‖x‖ := by linarith
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨hl, hu⟩, ?_⟩, smul_inv_smul₀ hp.ne' _⟩
      simp [norm_smul, hp.ne']
    · rintro ⟨⟨r,y⟩, ⟨⟨hl,hu⟩,hy⟩,rfl⟩
      change 1 < r at hl
      simp at hy
      simpa [shell, F, norm_smul, hy, abs_of_pos (show 0 < r by linarith)] using And.intro hl hu
  rw [e]
  exact ((isConnected_Ioo (by norm_num : (1 : ℝ) < 4)).prod h).image F
    (continuous_fst.smul continuous_snd).continuousOn

lemma gradMem {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (s : Set V) : MemLp (gradient f) 2 (volume.restrict s) := by
  have he : gradient f = (InnerProductSpace.toDual ℝ V).symm ∘ fderiv ℝ f := rfl
  rw [he]
  exact ((InnerProductSpace.toDual ℝ V).symm.continuous.comp
    (hf.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
      ((hc.fderiv ℝ).comp_left (map_zero _))

lemma sob {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Sobolev 2 W f (gradient f) := by
  have hp : ENNReal.ofReal 2 = 2 := by norm_num
  refine ⟨hf.continuous.memLp_of_hasCompactSupport hc, hp.symm ▸ gradMem hf hc W, ?_⟩
  rintro φ ⟨hφ, cφ, sφ⟩ v
  have e : ∀ x, ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v :=
    fun _ => InnerProductSpace.toDual_symm_apply
  simp_rw [e]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [fderiv_of_notMem_tsupport ℝ (mt (@sφ x) hx)]; simp),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (mt (@sφ x) hx), mul_zero])]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hφ.continuous).integrable_of_hasCompactSupport cφ.mul_left
  · exact (hf.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_right
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hφ.differentiable (by simp) x

lemma energy {μ : Measure V} {f g : V → V} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (ho : (∫ x, ⟪g x, f x⟫_ℝ ∂μ) = 0) :
    eLpNorm f 2 μ ≤ eLpNorm (f - g) 2 μ := by
  have he : ⟪hg.toLp g, hf.toLp f⟫_ℝ = 0 := by
    rw [L2.inner_def, ← ho]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have h := (norm_sub_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero
    (hf.toLp f) (hg.toLp g)).mpr (by rw [real_inner_comm]; exact he)
  rw [← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at h
  apply (ENNReal.toReal_le_toReal hf.2.ne (hf.sub hg).2.ne).mp
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (f - g) 2 μ)]

noncomputable def B : ContDiffBump (0 : V) := ⟨2, 3, by norm_num, by norm_num⟩

lemma inside : closure W ⊆ D := by
  intro x hx
  have h : ‖x‖ ≤ 4 := by simpa [mem_closedBall] using outer hx
  exact ⟨by linarith [norm_nonneg x], by linarith⟩

lemma bumpTest : Test D B := by
  refine ⟨B.contDiff, B.hasCompactSupport, ?_⟩
  rw [B.tsupport_eq]
  intro x hx
  have h : ‖x‖ ≤ 3 := by simpa [B, mem_closedBall] using hx
  exact ⟨by linarith [norm_nonneg x], by linarith⟩

lemma flat {x : V} (hx : ‖x‖ ≤ 1) : B =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖x‖ < 2 by linarith))] with y hy
  exact B.one_of_mem_closedBall (by simpa [B, mem_closedBall] using (show ‖y‖ ≤ 2 from le_of_lt hy))

lemma gradSupp {φ : V → ℝ} (hφ : Test W φ) :
    Function.support (gradient (fun x => B x - φ x)) ⊆ W := by
  intro x hx
  by_contra hn
  have hp := fderiv_of_notMem_tsupport ℝ (mt (@hφ.2.2 x) hn)
  have hb : fderiv ℝ (⇑B) x = 0 := by
    by_cases h : ‖x‖ ≤ 1
    · rw [(flat h).fderiv_eq]; simp
    · apply fderiv_of_notMem_tsupport
      rw [B.tsupport_eq]
      intro hm
      have hh : ‖x‖ ≤ 3 := by simpa [B, mem_closedBall] using hm
      exact hn ⟨lt_of_not_ge h, by linarith⟩
  apply hx
  unfold gradient
  rw [fderiv_fun_sub (bumpTest.1.differentiable (by simp) x)
    (hφ.1.differentiable (by simp) x), hb, hp, sub_zero, map_zero]

noncomputable def L := eLpNorm ((ball (0 : V) 1).indicator (fun _ => (1 : ℝ))) 2 volume
noncomputable def C : ℝ≥0∞ :=
  ↑(eLpNormLESNormFDerivOfLeConst ℝ (volume : Measure V) D 2 2)

lemma lp : 0 < L := by
  unfold L
  rw [eLpNorm_indicator_const measurableSet_ball (by norm_num) (by norm_num), enorm_one, one_mul]
  exact ENNReal.rpow_pos_of_nonneg (measure_ball_pos _ _ (by norm_num)) (by positivity)

lemma lower {φ : V → ℝ} (hφ : Test W φ) (ht : Test D (fun x => B x - φ x)) :
    L ≤ C * eLpNorm (gradient (fun x => B x - φ x)) 2 (volume.restrict W) := by
  let f : V → ℝ := fun x => B x - φ x
  have h : L ≤ eLpNorm f 2 volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ ball (0 : V) 1
    · have h1 : ‖x‖ < 1 := by simpa [mem_ball] using hx
      have hz := image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport φ from fun hh => (not_lt.mpr h1.le) (hφ.2.2 hh).1)
      simp [indicator_of_mem hx, f, hz, (flat h1.le).eq_of_nhds]
    · simp [indicator_of_notMem hx]
  have hs : Function.support f ⊆ D := (subset_tsupport f).trans ht.2.2
  have he := eLpNorm_le_eLpNorm_fderiv (volume : Measure V)
    (show ContDiff ℝ 1 f from ht.1.of_le (by simp)) hs (p := 2)
    (by norm_num) (by norm_num [V]) disk.2.2.1
  rw [ENNReal.coe_ofNat] at he
  rw [eLpNorm_restrict_eq_of_support_subset (gradSupp hφ)]
  refine h.trans (he.trans ?_)
  apply le_of_eq
  congr 1
  apply eLpNorm_congr_norm_ae
  exact Eventually.of_forall fun x => ((InnerProductSpace.toDual ℝ V).symm.norm_map
    (fderiv ℝ f x)).symm

end Counter
open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195088.main) := by
  intro H
  have hc : C + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩
  obtain ⟨u,g,φ,hu,hg,hφ,_,he⟩ := H V (by simp [V]) W D ringDomain disk inside
    2 (by norm_num) B (gradient B) (sob bumpTest.1 bumpTest.2.1)
    (L / (C + 1)) (ENNReal.div_pos lp.ne' hc)
  let f : V → ℝ := fun x => B x - φ x
  have ht : Test D f :=
    ⟨bumpTest.1.sub hφ.1, bumpTest.2.1.sub hφ.2.1,
      (tsupport_sub _ _).trans (union_subset bumpTest.2.2
        (hφ.2.2.trans (subset_closure.trans inside)))⟩
  have ho := hg f ht
  simp only [sub_self, Real.rpow_zero, one_smul] at ho
  have hz : ∀ x ∉ W, ⟪g x, gradient f x⟫_ℝ = 0 := by
    intro x hx
    have h : gradient f x = 0 := by
      by_contra h
      exact hx (gradSupp hφ h)
    rw [h, inner_zero_right]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hz x (mt (fun h => inside (subset_closure h)) hx)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz] at ho
  have hm := hu.2.1
  norm_num at hm he
  have hle := energy (gradMem ht.1 ht.2.1 W)
    (hm.mono_measure (Measure.restrict_mono (subset_closure.trans inside) le_rfl)) ho
  have eq : gradient f - g = fun x => gradient B x - g x - gradient φ x := by
    funext x
    simp only [Pi.sub_apply, f, gradient, fderiv_fun_sub
      (bumpTest.1.differentiable (by simp) x) (hφ.1.differentiable (by simp) x), map_sub]
    abel
  rw [← eq] at he
  have hh := (ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl hc)).mp he
  apply hh.not_ge
  rw [mul_comm]
  exact (lower hφ ht).trans (mul_le_mul (by simp) hle (by positivity) (by positivity))
