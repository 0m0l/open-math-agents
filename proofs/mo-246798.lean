import OMAStatements.S_mo_246798

open Filter MeasureTheory OMA.S_mo_246798

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246798.main) := by
  intro h
  let μ : Measure Bool := Measure.dirac true
  let T : PositiveDS μ :=
    { op := LinearMap.id
      positive := fun _ hf => hf
      contractive := fun _ _ _ => le_rfl }
  let X : Bool → ℂ := fun _ => 1
  have orbit (F : ℕ → Bool → ℂ) (h0 : F 0 = X) (ht : ∀ k, F k true = 1) :
      OrbitRep T X F := by
    have hx : MemLp X 1 μ := memLp_const 1
    refine ⟨hx, h0, fun k => ?_⟩
    change F k =ᵐ[μ] (((id : Lp ℂ 1 μ → Lp ℂ 1 μ)^[k] (hx.toLp X)) : Bool → ℂ)
    rw [Function.iterate_id]
    refine EventuallyEq.trans ?_ hx.coeFn_toLp.symm
    simp [μ, Filter.EventuallyEq, X, ht]
  obtain ⟨S, hS, hm, hall⟩ :=
    h Bool μ T 2 (by norm_num) X (memLp_const 1) (fun _ => X)
      (orbit _ rfl (fun _ => rfl))
  have hs : true ∈ S := by
    by_contra hn
    simp [μ, Measure.dirac_apply' _ hS, hn] at hm
  let G : ℕ → Bool → ℂ := fun k b => if b then 1 else 2 * (k : ℂ) + 1
  have hg : OrbitRep T X G := by
    apply orbit G _ (fun _ => rfl)
    funext b
    cases b <;> simp [G, X]
  obtain ⟨c, hc⟩ := hall Bool μ T X (memLp_const 1) G hg true hs false
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.range n, X true * G k false) = (n : ℂ) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp [X, G]
      ring
  have hn : Tendsto (fun n : ℕ => (n : ℂ)) atTop (nhds c) := by
    apply hc.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hsum, sq, mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')]
  have hr : Tendsto (fun n : ℕ => (n : ℝ)) atTop (nhds c.re) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto c).comp hn
  obtain ⟨n, hlt, hgt⟩ := ((hr.eventually (gt_mem_nhds (lt_add_one c.re))).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (c.re + 1)))).exists
  exact lt_asymm hlt hgt
