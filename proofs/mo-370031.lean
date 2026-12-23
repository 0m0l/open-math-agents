import OMAStatements.S_mo_370031

open OMA.S_mo_370031

noncomputable def mo370031evD (n : ℕ) (ψ : TF) : ℝ := iteratedDeriv n (ψ : ℝ → ℝ) (n : ℝ)

lemma mo370031evD_eq_zero (n : ℕ) (ψ : TF) (h : (n : ℝ) ∉ tsupport (ψ : ℝ → ℝ)) :
    mo370031evD n ψ = 0 := by
  unfold mo370031evD
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have : iteratedFDeriv ℝ n (ψ : ℝ → ℝ) (n : ℝ) = 0 := by
    by_contra hne
    exact h (support_iteratedFDeriv_subset n (Function.mem_support.2 hne))
  simp [this]

lemma mo370031_finite_support (ψ : TF) : (Function.support fun n => mo370031evD n ψ).Finite := by
  have hb : Bornology.IsBounded (tsupport (ψ : ℝ → ℝ)) := ψ.hasCompactSupport.isCompact.isBounded
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 hb
  refine (Set.finite_Iic ⌈r⌉₊).subset ?_
  intro n hn
  have hn' : (n : ℝ) ∈ tsupport (ψ : ℝ → ℝ) := by
    by_contra h
    exact hn (mo370031evD_eq_zero n ψ h)
  have := hr hn'
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_natCast] at this
  exact Set.mem_Iic.2 (Nat.le_ceil r |> fun h => (Nat.cast_le.1 (this.trans h)))

lemma mo370031evD_add (n : ℕ) (ψ φ : TF) :
    mo370031evD n (ψ + φ) = mo370031evD n ψ + mo370031evD n φ := by
  unfold mo370031evD
  have h1 : ContDiffAt ℝ n (ψ : ℝ → ℝ) (n : ℝ) := (ψ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
  have h2 : ContDiffAt ℝ n (φ : ℝ → ℝ) (n : ℝ) := (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
  have : ((ψ + φ : TF) : ℝ → ℝ) = (ψ : ℝ → ℝ) + (φ : ℝ → ℝ) := rfl
  rw [this]
  exact iteratedDeriv_add h1 h2

lemma mo370031evD_smul (n : ℕ) (c : ℝ) (ψ : TF) :
    mo370031evD n (c • ψ) = c * mo370031evD n ψ := by
  unfold mo370031evD
  have : ((c • ψ : TF) : ℝ → ℝ) = c • (ψ : ℝ → ℝ) := rfl
  rw [this]
  have h1 : ContDiffAt ℝ n (ψ : ℝ → ℝ) (n : ℝ) := (ψ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
  simp [iteratedDeriv_const_smul h1 c]

noncomputable def mo370031T (ψ : TF) : ℝ := ∑ᶠ n : ℕ, mo370031evD n ψ

lemma mo370031T_add (ψ φ : TF) : mo370031T (ψ + φ) = mo370031T ψ + mo370031T φ := by
  unfold mo370031T
  rw [← finsum_add_distrib (mo370031_finite_support ψ) (mo370031_finite_support φ)]
  exact finsum_congr (fun n => mo370031evD_add n ψ φ)

lemma mo370031T_smul (c : ℝ) (ψ : TF) : mo370031T (c • ψ) = c * mo370031T ψ := by
  unfold mo370031T
  rw [mul_finsum (fun n => mo370031evD n ψ) c]
  exact finsum_congr (fun n => mo370031evD_smul n c ψ)

lemma mo370031_cont_comp (K : TopologicalSpace.Compacts ℝ)
    (hK : (K : Set ℝ) ⊆ ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) :
    Continuous (mo370031T ∘ TestFunction.ofSupportedIn hK) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 K.isCompact.isBounded
  have key : ∀ f : ContDiffMapSupportedIn ℝ ℝ ⊤ K, mo370031T (TestFunction.ofSupportedIn hK f)
      = ∑ n ∈ Finset.range (⌈r⌉₊ + 1), mo370031evD n (TestFunction.ofSupportedIn hK f) := by
    intro f
    apply finsum_eq_sum_of_support_subset
    intro n hn
    have hn' : (n : ℝ) ∈ tsupport ((TestFunction.ofSupportedIn hK f : TF) : ℝ → ℝ) := by
      by_contra h
      exact hn (mo370031evD_eq_zero n _ h)
    have h2 : (n : ℝ) ∈ (K : Set ℝ) := f.tsupport_subset hn'
    have h3 := hr h2
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_natCast] at h3
    have h4 : n ≤ ⌈r⌉₊ := Nat.cast_le.1 (h3.trans (Nat.le_ceil r))
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le h4))
  have hfun : (mo370031T ∘ TestFunction.ofSupportedIn hK) = fun f : ContDiffMapSupportedIn ℝ ℝ ⊤ K =>
      ∑ n ∈ Finset.range (⌈r⌉₊ + 1), mo370031evD n (TestFunction.ofSupportedIn hK f) :=
    funext key
  rw [hfun]
  apply continuous_finsetSum
  intro n _
  have hn : (fun f : ContDiffMapSupportedIn ℝ ℝ ⊤ K => mo370031evD n (TestFunction.ofSupportedIn hK f))
      = fun f => (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ n f) (n : ℝ) (fun _ => 1) := by
    funext f
    simp [mo370031evD, iteratedDeriv_eq_iteratedFDeriv]
  rw [hn]
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ) ℝ (fun _ => 1)).continuous.comp
    (BoundedContinuousFunction.evalCLM ℝ (n : ℝ)).continuous).comp
      (ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ n).continuous

noncomputable def mo370031CLM : TF →L[ℝ] ℝ :=
  TestFunction.mkCLM ℝ mo370031T mo370031T_add mo370031T_smul mo370031_cont_comp

lemma mo370031_whitney_base (U : Set TF)
    (hU : TopologicalSpace.GenerateOpen
      {U | ∃ (φ : TF) (k : ℕ) (f : ℕ → ℝ → ℝ),
        (∀ j, Continuous (f j)) ∧ (∀ j x, 0 < f j x) ∧ U = whitneyBall φ k f} U) :
    ∀ φ ∈ U, ∃ (k : ℕ) (g : ℕ → ℝ → ℝ), (∀ j, Continuous (g j)) ∧ (∀ j x, 0 < g j x) ∧
      whitneyBall φ k g ⊆ U := by
  induction hU with
  | basic U hU =>
    obtain ⟨φ0, k0, f0, hc, hp, rfl⟩ := hU
    intro φ hφ
    refine ⟨k0, fun j x => if j ≤ k0 then f0 j x - |iteratedDeriv j (φ : ℝ → ℝ) x
      - iteratedDeriv j (φ0 : ℝ → ℝ) x| else 1, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j ≤ k0
      · simp only [hj, if_true]
        have h1 : Continuous (iteratedDeriv j (φ : ℝ → ℝ)) :=
          φ.contDiff.continuous_iteratedDeriv j (by exact_mod_cast le_top)
        have h2 : Continuous (iteratedDeriv j (φ0 : ℝ → ℝ)) :=
          φ0.contDiff.continuous_iteratedDeriv j (by exact_mod_cast le_top)
        exact (hc j).sub (h1.sub h2).abs
      · simp only [hj, if_false]
        exact continuous_const
    · intro j x
      by_cases hj : j ≤ k0
      · simp only [hj, if_true]
        have := hφ j hj x
        linarith
      · simp only [hj, if_false]
        exact one_pos
    · intro ψ hψ j hj x
      have h1 := hψ j hj x
      have h2 := hφ j hj x
      simp only [hj, if_true] at h1
      calc |iteratedDeriv j (ψ : ℝ → ℝ) x - iteratedDeriv j (φ0 : ℝ → ℝ) x|
          = |(iteratedDeriv j (ψ : ℝ → ℝ) x - iteratedDeriv j (φ : ℝ → ℝ) x)
            + (iteratedDeriv j (φ : ℝ → ℝ) x - iteratedDeriv j (φ0 : ℝ → ℝ) x)| := by ring_nf
        _ ≤ |iteratedDeriv j (ψ : ℝ → ℝ) x - iteratedDeriv j (φ : ℝ → ℝ) x|
            + |iteratedDeriv j (φ : ℝ → ℝ) x - iteratedDeriv j (φ0 : ℝ → ℝ) x| := abs_add_le _ _
        _ < f0 j x := by linarith
  | univ =>
    intro φ _
    exact ⟨0, fun _ _ => 1, fun _ => continuous_const, fun _ _ => one_pos, fun _ _ => trivial⟩
  | inter U V _ _ ihU ihV =>
    intro φ hφ
    obtain ⟨k1, g1, hc1, hp1, hs1⟩ := ihU φ hφ.1
    obtain ⟨k2, g2, hc2, hp2, hs2⟩ := ihV φ hφ.2
    refine ⟨max k1 k2, fun j x => min (g1 j x) (g2 j x), fun j => (hc1 j).min (hc2 j),
      fun j x => lt_min (hp1 j x) (hp2 j x), ?_⟩
    intro ψ hψ
    refine ⟨hs1 ?_, hs2 ?_⟩
    · intro j hj x
      exact lt_of_lt_of_le (hψ j (hj.trans (le_max_left _ _)) x) (min_le_left _ _)
    · intro j hj x
      exact lt_of_lt_of_le (hψ j (hj.trans (le_max_right _ _)) x) (min_le_right _ _)
  | sUnion S _ ih =>
    intro φ hφ
    obtain ⟨V, hV, hφV⟩ := hφ
    obtain ⟨k, g, hc, hp, hs⟩ := ih V hV φ hφV
    exact ⟨k, g, hc, hp, fun ψ hψ => ⟨V, hV, hs hψ⟩⟩

noncomputable def mo370031chi : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def mo370031h (n : ℕ) (y : ℝ) : ℝ := mo370031chi y * (y ^ n / (n.factorial : ℝ))

lemma mo370031h_contDiff (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mo370031h n) := by
  unfold mo370031h
  exact mo370031chi.contDiff.mul ((contDiff_id.pow n).div_const _)

lemma mo370031h_out (n : ℕ) (y : ℝ) (hy : 1 / 2 < |y|) : mo370031h n y = 0 := by
  unfold mo370031h
  have : mo370031chi y = 0 := by
    apply mo370031chi.zero_of_le_dist
    rw [dist_zero_right, Real.norm_eq_abs]
    exact hy.le
  rw [this, zero_mul]

lemma mo370031h_iter_out (n j : ℕ) (y : ℝ) (hy : 1 / 2 < |y|) :
    iteratedDeriv j (mo370031h n) y = 0 := by
  have hev : mo370031h n =ᶠ[nhds y] fun _ => (0 : ℝ) := by
    have : IsOpen {z : ℝ | 1 / 2 < |z|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [this.mem_nhds hy] with z hz
    exact mo370031h_out n z hz
  rw [Filter.EventuallyEq.iteratedDeriv_eq j hev]
  simp

lemma mo370031h_iter_zero (n : ℕ) : iteratedDeriv n (mo370031h n) 0 = 1 := by
  have hev : mo370031h n =ᶠ[nhds (0 : ℝ)] fun y => (n.factorial : ℝ)⁻¹ * y ^ n := by
    have hmem : Metric.closedBall (0 : ℝ) (1 / 4) ∈ nhds (0 : ℝ) :=
      Metric.closedBall_mem_nhds _ (by norm_num)
    filter_upwards [hmem] with z hz
    have : mo370031chi z = 1 := mo370031chi.one_of_mem_closedBall hz
    unfold mo370031h
    rw [this]
    ring
  rw [Filter.EventuallyEq.iteratedDeriv_eq n hev, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  simp [this]

noncomputable def mo370031psi (n : ℕ) (l : ℝ) (x : ℝ) : ℝ := (l ^ n)⁻¹ * mo370031h n (l * (x - n))

lemma mo370031psi_contDiff (n : ℕ) (l : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mo370031psi n l) :=
  contDiff_const.mul ((mo370031h_contDiff n).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma mo370031psi_out (n : ℕ) (l : ℝ) (hl : 1 ≤ l) (x : ℝ) (hx : 1 / 2 < |x - n|) :
    mo370031psi n l x = 0 := by
  unfold mo370031psi
  rw [mo370031h_out n _ ?_, mul_zero]
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ l)]
  nlinarith [abs_nonneg (x - n)]

lemma mo370031psi_compact (n : ℕ) (l : ℝ) (hl : 1 ≤ l) : HasCompactSupport (mo370031psi n l) := by
  apply HasCompactSupport.intro (isCompact_closedBall (n : ℝ) (1 / 2))
  intro x hx
  apply mo370031psi_out n l hl
  rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hx
  exact hx

noncomputable def mo370031Psi (n : ℕ) (l : ℝ) (hl : 1 ≤ l) : TF :=
  ⟨mo370031psi n l, mo370031psi_contDiff n l, mo370031psi_compact n l hl, by simp⟩

lemma mo370031Psi_coe (n : ℕ) (l : ℝ) (hl : 1 ≤ l) :
    ((mo370031Psi n l hl : TF) : ℝ → ℝ) = mo370031psi n l := rfl

lemma mo370031psi_iter (n j : ℕ) (l : ℝ) (x : ℝ) :
    iteratedDeriv j (mo370031psi n l) x
      = (l ^ n)⁻¹ * (l ^ j * iteratedDeriv j (mo370031h n) (l * (x - n))) := by
  unfold mo370031psi
  rw [iteratedDeriv_const_mul_field]
  congr 1
  have h1 := congrFun (iteratedDeriv_comp_sub_const j (fun y => mo370031h n (l * y)) (n : ℝ)) x
  have hh : ContDiff ℝ (j : WithTop ℕ∞) (mo370031h n) :=
    (mo370031h_contDiff n).of_le (by exact_mod_cast le_top)
  have h2 := congrFun (iteratedDeriv_comp_const_mul hh l) (x - n)
  rw [h1]
  simpa using h2

lemma mo370031_exists (k : ℕ) (g : ℕ → ℝ → ℝ) (hc : ∀ j, Continuous (g j))
    (hp : ∀ j x, 0 < g j x) :
    ∃ ψ : TF, ψ ∈ whitneyBall 0 k g ∧ mo370031T ψ = 1 := by
  set n : ℕ := k + 1 with hn
  have hM : ∃ M : ℝ, 0 < M ∧ ∀ j ≤ k, ∀ y, |iteratedDeriv j (mo370031h n) y| ≤ M := by
    have hS : IsCompact ((Finset.range (k + 1) : Set ℕ) ×ˢ Metric.closedBall (0 : ℝ) (1 / 2)) :=
      (Set.Finite.isCompact (Finset.finite_toSet _)).prod (isCompact_closedBall 0 _)
    have hF : Continuous (fun p : ℕ × ℝ => |iteratedDeriv p.1 (mo370031h n) p.2|) := by
      apply continuous_prod_of_discrete_left.2
      intro j
      exact ((mo370031h_contDiff n).continuous_iteratedDeriv j (by exact_mod_cast le_top)).abs
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hF.continuousOn
    refine ⟨max C 0 + 1, by positivity, ?_⟩
    intro j hj y
    by_cases hy : 1 / 2 < |y|
    · rw [mo370031h_iter_out n j y hy]
      simp only [abs_zero]
      positivity
    · have hy' : y ∈ Metric.closedBall (0 : ℝ) (1 / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact not_lt.1 hy
      have := hC (j, y) ⟨by simpa using Nat.lt_succ_of_le hj, hy'⟩
      simp only [Real.norm_eq_abs, abs_abs] at this
      linarith [le_max_left C 0]
  have hm : ∃ m : ℝ, 0 < m ∧ ∀ j ≤ k, ∀ x ∈ Metric.closedBall (n : ℝ) (1 / 2), m ≤ g j x := by
    have hS : IsCompact ((Finset.range (k + 1) : Set ℕ) ×ˢ Metric.closedBall (n : ℝ) (1 / 2)) :=
      (Set.Finite.isCompact (Finset.finite_toSet _)).prod (isCompact_closedBall _ _)
    have hF : Continuous (fun p : ℕ × ℝ => g p.1 p.2) :=
      continuous_prod_of_discrete_left.2 (fun j => hc j)
    have hne : ((Finset.range (k + 1) : Set ℕ) ×ˢ Metric.closedBall (n : ℝ) (1 / 2)).Nonempty :=
      ⟨(0, (n : ℝ)), by simp⟩
    obtain ⟨p, hpS, hpmin⟩ := hS.exists_isMinOn hne hF.continuousOn
    refine ⟨g p.1 p.2, hp _ _, ?_⟩
    intro j hj x hx
    exact hpmin (show (j, x) ∈ (Finset.range (k + 1) : Set ℕ) ×ˢ Metric.closedBall (n : ℝ) (1 / 2) from
      ⟨by simpa using Nat.lt_succ_of_le hj, hx⟩)
  obtain ⟨M, hMpos, hMb⟩ := hM
  obtain ⟨m, hmpos, hmb⟩ := hm
  set l : ℝ := M / m + 1 with hl
  have hl1 : 1 ≤ l := by
    have : 0 ≤ M / m := by positivity
    linarith
  have hl0 : 0 < l := by linarith
  refine ⟨mo370031Psi n l hl1, ?_, ?_⟩
  · intro j hj x
    rw [mo370031Psi_coe]
    have h0 : iteratedDeriv j (((0 : TF)) : ℝ → ℝ) x = 0 := by
      have : (((0 : TF)) : ℝ → ℝ) = 0 := rfl
      rw [this]
      simp
    rw [h0, sub_zero, mo370031psi_iter]
    by_cases hx : 1 / 2 < |l * (x - n)|
    · rw [mo370031h_iter_out n j _ hx]
      simpa using hp j x
    · have hx' : x ∈ Metric.closedBall (n : ℝ) (1 / 2) := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        rw [abs_mul, abs_of_nonneg hl0.le] at hx
        nlinarith [abs_nonneg (x - n), not_lt.1 hx]
      have hgx := hmb j hj x hx'
      have hb := hMb j hj (l * (x - n))
      have hpow : l ^ j * l ≤ l ^ n := by
        rw [hn, pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl1 hj) hl0.le
      have hcoef : (l ^ n)⁻¹ * l ^ j ≤ l⁻¹ := by
        rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
        calc l ^ j = l⁻¹ * (l ^ j * l) := by field_simp
          _ ≤ l⁻¹ * l ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = l⁻¹ * l ^ n := rfl
      have hlt : l⁻¹ * M < m := by
        rw [hl, inv_mul_eq_div, div_lt_iff₀ (by positivity)]
        have : M / m * m = M := div_mul_cancel₀ M hmpos.ne'
        nlinarith
      calc |(l ^ n)⁻¹ * (l ^ j * iteratedDeriv j (mo370031h n) (l * (x - n)))|
          = ((l ^ n)⁻¹ * l ^ j) * |iteratedDeriv j (mo370031h n) (l * (x - n))| := by
            rw [← mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ l⁻¹ * M := mul_le_mul hcoef hb (abs_nonneg _) (by positivity)
        _ < g j x := lt_of_lt_of_le hlt hgx
  · unfold mo370031T
    have hsupp : tsupport (mo370031psi n l) ⊆ Metric.closedBall (n : ℝ) (1 / 2) := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      by_contra hxn
      apply hx
      apply mo370031psi_out n l hl1
      rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hxn
      exact hxn
    rw [finsum_eq_single _ n]
    · unfold mo370031evD
      rw [mo370031Psi_coe, mo370031psi_iter]
      simp only [sub_self, mul_zero, mo370031h_iter_zero, mul_one]
      field_simp
    · intro m' hm'
      apply mo370031evD_eq_zero
      intro hmem
      have h1 := hsupp (by simpa [mo370031Psi_coe] using hmem)
      rw [Metric.mem_closedBall, Real.dist_eq] at h1
      rcases Nat.lt_or_gt_of_ne hm' with h | h
      · have : (m' : ℝ) + 1 ≤ n := by exact_mod_cast h
        have := abs_sub_comm (m' : ℝ) n
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ n - m')] at this
        linarith [abs_nonneg ((m' : ℝ) - n)]
      · have : (n : ℝ) + 1 ≤ m' := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ m' - n)] at h1
        linarith

theorem OMA.solution : type_of% @OMA.S_mo_370031.main := by
  refine ⟨mo370031CLM.toLinearMap, mo370031CLM.continuous, ?_⟩
  intro hcont
  have hopen : @IsOpen TF whitneyTopology (mo370031CLM ⁻¹' Set.Ioo (-1 : ℝ) 1) :=
    @Continuous.isOpen_preimage TF ℝ whitneyTopology _ _ hcont _ isOpen_Ioo
  have h0 : (0 : TF) ∈ mo370031CLM ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    simp
  obtain ⟨k, g, hc, hp, hsub⟩ := mo370031_whitney_base _ hopen 0 h0
  obtain ⟨ψ, hψ, hT⟩ := mo370031_exists k g hc hp
  have := hsub hψ
  have h1 : mo370031CLM ψ = 1 := hT
  simp only [Set.mem_preimage, h1, Set.mem_Ioo] at this
  linarith [this.2]
