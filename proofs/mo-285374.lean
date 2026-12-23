import OMAStatements.S_mo_285374

namespace OMA.P_mo_285374

open OMA.S_mo_285374
open Set Filter TopologicalSpace MeasureTheory
open scoped Classical ContDiff Distributions Topology

noncomputable section

def endpoint (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

def gap (n : ℕ) : Set ℝ := Ioo (endpoint (n + 1)) (endpoint n)

theorem endpoint_strict : StrictAnti endpoint := by
  intro m n h
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

theorem gap_disjoint {m n : ℕ} (hmn : m ≠ n) : Disjoint (gap m) (gap n) := by
  rcases lt_or_gt_of_ne hmn with h | h
  · apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge (endpoint_strict.antitone (Nat.succ_le_of_lt h)))
      (hx.1.trans hy.2)
  · apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge (endpoint_strict.antitone (Nat.succ_le_of_lt h)))
      (hy.1.trans hx.2)

def gaps : Opens ℝ := ⟨⋃ n, gap n, isOpen_iUnion fun _ => isOpen_Ioo⟩

theorem gap_subset (n : ℕ) : gap n ⊆ gaps :=
  subset_iUnion gap n

def compactInterval : Compacts ℝ := ⟨Icc 0 1, isCompact_Icc⟩

theorem gap_subset_compact (n : ℕ) : gap n ⊆ compactInterval := by
  intro x hx
  have h₀ : 0 ≤ endpoint (n + 1) := by unfold endpoint; positivity
  have h₁ : endpoint n ≤ 1 := by
    simpa [endpoint] using endpoint_strict.antitone (Nat.zero_le n)
  exact ⟨h₀.trans hx.1.le, hx.2.le.trans h₁⟩

abbrev FixedTests := ContDiffMapSupportedIn ℝ ℝ ⊤ compactInterval

theorem exists_bump (n : ℕ) :
    ∃ f : FixedTests, tsupport f ⊆ gap n ∧ 0 < ∫ x, f x := by
  obtain ⟨x, hx⟩ := (nonempty_Ioo.mpr (endpoint_strict (Nat.lt_succ_self n)) :
    (gap n).Nonempty)
  obtain ⟨f, hs, hc, hd, hr, h1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_Ioo.mem_nhds hx)
  let g : FixedTests := ⟨f, hd, fun t ht => by
    change f t = 0
    by_contra hf
    exact ht (gap_subset_compact n (hs (subset_tsupport f hf)))⟩
  refine ⟨g, hs, integral_pos_of_integrable_nonneg_nonzero (x := x) hd.continuous
    (hd.continuous.integrable_of_hasCompactSupport hc) (fun t => (hr ⟨t, rfl⟩).1) ?_⟩
  change f x ≠ 0
  rw [h1]
  exact one_ne_zero

/-- Scale one bump per gap so the sequence tends to zero in the fixed compact test space. -/
theorem exists_null_probes :
    ∃ f : ℕ → FixedTests, Tendsto f atTop (𝓝 0) ∧
      ∀ n, tsupport (f n) ⊆ gap n ∧ 0 < ∫ x, f n x := by
  choose g hs hi using exists_bump
  let s := ContDiffMapSupportedIn.seminorm ℝ ℝ ℝ ⊤ compactInterval
  let S := ContDiffMapSupportedIn.supSeminorm ℝ ℝ ℝ ⊤ compactInterval
  let k (n : ℕ) : ℝ := (1 / ((n : ℝ) + 1)) / (1 + S n (g n))
  have hk (n : ℕ) : 0 < k n := by
    dsimp [k]
    exact div_pos (by positivity) (by linarith [apply_nonneg (S n) (g n)])
  let f (n : ℕ) : FixedTests := k n • g n
  refine ⟨f, ?_, ?_⟩
  · apply (WithSeminorms.tendsto_nhds
      (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ compactInterval) f 0).2
    intro i ε hε
    filter_upwards [eventually_ge_atTop i,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds hε)] with n hin hn
    rw [sub_zero]
    change s i (k n • g n) < ε
    rw [map_smul_eq_mul, Real.norm_of_nonneg (hk n).le]
    have hle : s i (g n) ≤ S n (g n) :=
      (Finset.le_sup (f := s) (Finset.mem_Iic.mpr hin) : s i ≤ S n) (g n)
    refine lt_of_le_of_lt ?_ hn
    have hd : 0 < 1 + S n (g n) := by linarith [apply_nonneg (S n) (g n)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    gcongr
    linarith
  · intro n
    refine ⟨(tsupport_smul_subset_right (fun _ => k n) (g n)).trans (hs n), ?_⟩
    change 0 < ∫ x, k n * g n x
    rw [integral_const_mul]
    exact mul_pos (hk n) (hi n)

def gapValues (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  if h : ∃ n, x ∈ gap n then c (Classical.choose h) else 0

theorem gapValues_eq (c : ℕ → ℝ) {x : ℝ} {n : ℕ} (hx : x ∈ gap n) :
    gapValues c x = c n := by
  have h : ∃ i, x ∈ gap i := ⟨n, hx⟩
  rw [gapValues, dif_pos h]
  congr 1
  by_contra hne
  exact Set.disjoint_left.mp (gap_disjoint hne) (Classical.choose_spec h) hx

theorem gapValues_eventually (c : ℕ → ℝ) {x : ℝ} (hx : x ∈ gaps) :
    ∃ d : ℝ, gapValues c =ᶠ[𝓝 x] fun _ => d := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact ⟨c n, Filter.Eventually.mono (isOpen_Ioo.mem_nhds hn)
    fun _ hy => gapValues_eq c hy⟩

theorem gapValues_continuousOn (c : ℕ → ℝ) : ContinuousOn (gapValues c) gaps := by
  intro x hx
  obtain ⟨d, hd⟩ := gapValues_eventually c hx
  exact (continuousAt_const.congr hd.symm).continuousWithinAt

theorem chartOpen_self (x : ℝ) (U : Opens ℝ) : chartOpen (E := ℝ) x U = U := by
  ext t
  simp [chartOpen, chartAt_self_eq]

theorem changeChart_self (x y : ℝ) : changeChart (E := ℝ) x y =
    OpenPartialHomeomorph.refl ℝ := by
  simp [changeChart, chartAt_self_eq]

def regular {U : Opens ℝ} (f : ℝ → ℝ) : OMA.S_mo_285374.Dist U :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) volume f

theorem regular_eval {U : Opens ℝ} {f : ℝ → ℝ} (hf : LocallyIntegrableOn f U)
    (φ : Test U) : regular f φ = ∫ x, φ x * f x :=
  TestFunction.integralAgainstBilinCLM_eq_integral (B := ContinuousLinearMap.mul ℝ ℝ) hf

def gapForm (c : ℕ → ℝ) : Forms (E := ℝ) gaps 0 :=
  fun _ => AlternatingMap.constOfIsEmpty ℝ ℝ _ (regular (gapValues c))

theorem gapForm_eval (c : ℕ → ℝ) (x : ℝ) (v : Fin 0 → ℝ)
    (φ : Test (chartOpen (E := ℝ) x gaps)) :
    gapForm c x v φ = ∫ t, φ t * gapValues c t := by
  exact regular_eval (by
    rw [chartOpen_self]
    exact (gapValues_continuousOn c).locallyIntegrableOn gaps.isOpen.measurableSet) φ

theorem gapForm_compatible (c : ℕ → ℝ) : Compatible (gapForm c) := by
  classical
  intro x y v φ _ ψ hψ
  rw [Fintype.sum_unique, gapForm_eval, gapForm_eval]
  congr 1
  funext t
  have ht := hψ default t
  simp [changeChart_self, fderiv_id] at ht
  rw [ht]

theorem integral_lineDeriv_gapValues (c : ℕ → ℝ) {U : Opens ℝ} (hU : U ≤ gaps)
    (φ : Test U) (a : ℝ) :
    (∫ t, (TestFunction.lineDerivCLM ℝ a φ : Test U) t * gapValues c t) = 0 := by
  have hli : LocallyIntegrableOn (gapValues c) U :=
    ((gapValues_continuousOn c).mono hU).locallyIntegrableOn U.isOpen.measurableSet
  have hφdiff : Differentiable ℝ (φ : ℝ → ℝ) :=
    φ.contDiff.differentiable (by simp)
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t => a * (φ t * gapValues c t)) (fun t => ?_)
    ((TestFunction.lineDerivCLM ℝ a φ : Test U).integrable_bilin
      (ContinuousLinearMap.mul ℝ ℝ) hli)
    ((φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hli).const_mul a)
  have hline : (TestFunction.lineDerivCLM ℝ a φ : Test U) t = a * deriv φ t := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (hφdiff t).lineDeriv_eq_fderiv, fderiv_eq_smul_deriv]
    rfl
  rw [hline]
  by_cases ht : t ∈ U
  · obtain ⟨d, hd⟩ := gapValues_eventually c (hU ht)
    rw [hd.eq_of_nhds]
    rw [mul_assoc]
    apply (((hφdiff t).hasDerivAt.mul_const d).const_mul a).congr_of_eventuallyEq
    filter_upwards [hd] with y hy
    change a * (φ y * gapValues c y) = a * (φ y * d)
    rw [hy]
  · have hzero : (φ : ℝ → ℝ) =ᶠ[𝓝 t] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => ht (φ.tsupport_subset h))
    have hderiv : deriv φ t = 0 :=
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero).deriv
    rw [hderiv, mul_zero, zero_mul]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (hzero.mono fun y hy => by change φ y = 0 at hy; simp [hy])

theorem gapForm_closed (c : ℕ → ℝ) : Closed (gapForm c) := by
  intro x v
  ext φ
  rw [differential, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, Distribution.lineDerivCLM_apply,
    gapForm_eval]
  have h : chartOpen (E := ℝ) x gaps ≤ gaps := by rw [chartOpen_self]
  rw [integral_lineDeriv_gapValues c h, neg_zero]
  rfl

/-- The gap constants make the distribution pair to one with each test in the null sequence. -/
theorem no_global_extension :
    ∃ c : ℕ → ℝ, ∀ w : Forms (E := ℝ) (⊤ : Opens ℝ) 0, ¬ Restricts w (gapForm c) := by
  obtain ⟨f, hf, hs⟩ := exists_null_probes
  let c (n : ℕ) : ℝ := (∫ x, f n x)⁻¹
  refine ⟨c, fun w hw => ?_⟩
  let v : Fin 0 → ℝ := fun i => Fin.elim0 i
  have hK : (compactInterval : Set ℝ) ⊆ (chartOpen (E := ℝ) 0 (⊤ : Opens ℝ) : Set ℝ) := by
    rw [chartOpen_self]
    exact subset_univ _
  let ψ (n : ℕ) := TestFunction.ofSupportedIn hK (f n)
  let φ (n : ℕ) : Test (chartOpen (E := ℝ) 0 gaps) :=
    ⟨f n, (f n).contDiff, (f n).hasCompactSupport,
      (hs n).1.trans (by rw [chartOpen_self]; exact gap_subset n)⟩
  have hv (n : ℕ) : w 0 v (ψ n) = 1 := by
    rw [hw 0 v (φ n) (ψ n) rfl, gapForm_eval]
    calc
      (∫ x, φ n x * gapValues c x) = ∫ x, f n x * c n := by
        apply integral_congr_ae
        filter_upwards [] with x
        by_cases hx : x ∈ gap n
        · rw [gapValues_eq c hx]
          rfl
        · have hz : f n x = 0 := by
            by_contra hn
            exact hx ((hs n).1 (subset_tsupport _ hn))
          change f n x * gapValues c x = f n x * c n
          rw [hz, zero_mul, zero_mul]
      _ = 1 := by rw [integral_mul_const]; exact mul_inv_cancel₀ (hs n).2.ne'
  have H : Tendsto (fun n => w 0 v (ψ n)) atTop (𝓝 0) := by
    have hc : Continuous (fun g : FixedTests => w 0 v (TestFunction.ofSupportedIn hK g)) :=
      (w 0 v).continuous.comp (TestFunction.continuous_ofSupportedIn hK)
    have ht := (hc.continuousAt (x := 0)).tendsto.comp hf
    have hzero : TestFunction.ofSupportedIn hK (0 : FixedTests) = 0 := by
      ext x
      rfl
    simpa [ψ, Function.comp_def, hzero] using ht
  simp_rw [hv] at H
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds H)

end

end OMA.P_mo_285374

open OMA.S_mo_285374 OMA.P_mo_285374 TopologicalSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285374.main) := by
  intro h
  obtain ⟨c, hc⟩ := no_global_extension
  -- The cone cycle has zero global component and this closed zero-form on the complement.
  have hh := h ℝ ℝ gaps 0
  obtain ⟨_, w, r, _, _, _, _, _, _, hwr, hr⟩ :=
    hh.1 0 (gapForm c) (by simp [Compatible]) (gapForm_compatible c)
      (by simp [Closed, differential])
      (fun x v φ ψ _ => by rw [gapForm_closed c x v]; rfl)
  exact hc w (by simpa [Boundary, sub_eq_zero.mp (show r - gapForm c = 0 from hr)] using hwr)
