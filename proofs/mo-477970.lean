import OMAStatements.S_mo_477970

-- Problem: Dual space and conditions for weak convergence in Orlicz Space not having $\Delta_{2}$ property
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_477970.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Disproof of the hoped-for identification `(L^Φ)* = L^Ψ` for `Φ(t) = e^{|t|} - 1` on `[0,1]`.

Counter-functional: a generalized limit (standard part of a hyperreal, i.e. a limit along a
non-principal ultrafilter) of the normalized averages
`r_n(f) = (∫_{(0, ε_n]} f) / (ε_n (n+2))`, `ε_n = e^{-(n+1)}`.
It is bounded by the Luxembourg norm, vanishes on bounded functions and is `≥ 1/2` at `-log x`.
-/

namespace Mo477970

open MeasureTheory Filter Topology
open OMA.S_mo_477970

instance instFin : IsFiniteMeasure μ := by unfold μ; infer_instance

lemma mu_univ : μ Set.univ = 1 := by
  unfold μ
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  simp

noncomputable def ep (n : ℕ) : ℝ := Real.exp (-((n : ℝ) + 1))

noncomputable def dn (n : ℕ) : ℝ := ep n * ((n : ℝ) + 2)

noncomputable def In (n : ℕ) (f : ℝ →ₘ[μ] ℝ) : ℝ := ∫ x in Set.Ioc 0 (ep n), (f : ℝ → ℝ) x ∂μ

lemma ep_pos (n : ℕ) : 0 < ep n := Real.exp_pos _

lemma ep_le_one (n : ℕ) : ep n ≤ 1 := by
  unfold ep
  rw [Real.exp_le_one_iff]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma dn_pos (n : ℕ) : 0 < dn n := by
  unfold dn
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact mul_pos (ep_pos n) (by linarith)

lemma mu_Ioc (n : ℕ) : μ.real (Set.Ioc 0 (ep n)) = ep n := by
  have h : Set.Ioc 0 (ep n) ∩ Set.Icc 0 1 = Set.Ioc 0 (ep n) := by
    apply Set.inter_eq_left.2
    intro x hx
    exact ⟨hx.1.le, hx.2.trans (ep_le_one n)⟩
  rw [measureReal_def]
  unfold μ
  rw [Measure.restrict_apply measurableSet_Ioc, h, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (ep_pos n).le]

/-- Pointwise Young-type inequality replacing Jensen. -/
lemma pt (n : ℕ) (t : ℝ) : t ≤ ep n / 2 * (Real.exp t - 1) + ((n : ℝ) + 3 / 2) := by
  have h1 : ep n * Real.exp t = Real.exp (t - n - 2) * Real.exp 1 := by
    unfold ep
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 := Real.add_one_le_exp (t - n - 2)
  have h3 := Real.add_one_le_exp (1 : ℝ)
  have h4 := Real.exp_pos (t - n - 2)
  have h5 := ep_le_one n
  have h6 : 0 ≤ Real.exp (t - n - 2) * (Real.exp 1 - 2) := mul_nonneg h4.le (by linarith)
  nlinarith

lemma Phi_nonneg (t : ℝ) : 0 ≤ Φ t := by
  unfold Φ
  have := Real.add_one_le_exp |t|
  have := abs_nonneg t
  linarith

lemma Phi_cont : Continuous Φ := by
  unfold Φ
  fun_prop

/-- Key bound: membership of `k` in `lux f` controls every normalized average by `k`. -/
lemma key (f : ℝ →ₘ[μ] ℝ) (k : ℝ) (hk : 0 < k)
    (H : ∫⁻ x, ENNReal.ofReal (Φ ((f : ℝ → ℝ) x / k)) ∂μ ≤ 1) :
    Integrable (f : ℝ → ℝ) μ ∧ ∀ n, |In n f| ≤ k * dn n := by
  have hFm : AEStronglyMeasurable (f : ℝ → ℝ) μ := f.aestronglyMeasurable
  have hum : AEStronglyMeasurable (fun x => Φ ((f : ℝ → ℝ) x / k)) μ :=
    Phi_cont.comp_aestronglyMeasurable
      ((continuous_id.div_const k).comp_aestronglyMeasurable hFm)
  have hu0 : ∀ x, 0 ≤ Φ ((f : ℝ → ℝ) x / k) := fun x => Phi_nonneg _
  have hui : Integrable (fun x => Φ ((f : ℝ → ℝ) x / k)) μ :=
    ⟨hum, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hu0)).2 (lt_of_le_of_lt H ENNReal.one_lt_top)⟩
  have hu1 : ∫ x, Φ ((f : ℝ → ℝ) x / k) ∂μ ≤ 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hui (ae_of_all _ hu0)
    rw [← h] at H
    exact ENNReal.ofReal_le_one.1 H
  have habs : ∀ x, |(f : ℝ → ℝ) x| = k * |(f : ℝ → ℝ) x / k| := by
    intro x
    rw [abs_div, abs_of_pos hk]
    field_simp
  have hFi : Integrable (f : ℝ → ℝ) μ := by
    refine (hui.const_mul k).mono' hFm (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, habs x]
    apply mul_le_mul_of_nonneg_left _ hk.le
    unfold Φ
    have := Real.add_one_le_exp |(f : ℝ → ℝ) x / k|
    linarith
  refine ⟨hFi, fun n => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpt : ∀ x, ‖(f : ℝ → ℝ) x‖ ≤
      k * (ep n / 2) * Φ ((f : ℝ → ℝ) x / k) + k * ((n : ℝ) + 3 / 2) := by
    intro x
    rw [Real.norm_eq_abs, habs x]
    have := pt n |(f : ℝ → ℝ) x / k|
    unfold Φ
    nlinarith
  have hsub : ∫ x in Set.Ioc 0 (ep n), Φ ((f : ℝ → ℝ) x / k) ∂μ ≤ 1 :=
    (setIntegral_le_integral hui (ae_of_all _ hu0)).trans hu1
  have hc : 0 ≤ k * (ep n / 2) := by
    have := ep_pos n
    positivity
  calc |In n f| = ‖∫ x in Set.Ioc 0 (ep n), (f : ℝ → ℝ) x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in Set.Ioc 0 (ep n), ‖(f : ℝ → ℝ) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioc 0 (ep n),
          (k * (ep n / 2) * Φ ((f : ℝ → ℝ) x / k) + k * ((n : ℝ) + 3 / 2)) ∂μ :=
        integral_mono hFi.norm.restrict
          ((hui.restrict.const_mul _).add (integrable_const _)) hpt
    _ = k * (ep n / 2) * (∫ x in Set.Ioc 0 (ep n), Φ ((f : ℝ → ℝ) x / k) ∂μ)
          + ep n * (k * ((n : ℝ) + 3 / 2)) := by
        rw [integral_add (hui.restrict.const_mul _) (integrable_const _), integral_const_mul,
          setIntegral_const, mu_Ioc, smul_eq_mul]
    _ ≤ k * (ep n / 2) * 1 + ep n * (k * ((n : ℝ) + 3 / 2)) := by
        have := mul_le_mul_of_nonneg_left hsub hc
        linarith
    _ = k * dn n := by unfold dn; ring

lemma In_add (n : ℕ) (f g : ℝ →ₘ[μ] ℝ) (hf : Integrable (f : ℝ → ℝ) μ)
    (hg : Integrable (g : ℝ → ℝ) μ) : In n (f + g) = In n f + In n g := by
  unfold In
  rw [← integral_add hf.restrict hg.restrict]
  exact integral_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_add f g))

lemma In_smul (n : ℕ) (c : ℝ) (f : ℝ →ₘ[μ] ℝ) : In n (c • f) = c * In n f := by
  unfold In
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [AEEqFun.coeFn_smul c f] with x hx
  rw [hx]
  rfl

lemma In_zero (n : ℕ) : In n (0 : ℝ →ₘ[μ] ℝ) = 0 := by
  have h := In_smul n 0 (0 : ℝ →ₘ[μ] ℝ)
  rw [zero_smul, zero_mul] at h
  exact h

lemma In_le_const (n : ℕ) (f : ℝ →ₘ[μ] ℝ) (hf : Integrable (f : ℝ → ℝ) μ) (C : ℝ)
    (h : ∀ᵐ x ∂μ, |(f : ℝ → ℝ) x| ≤ C) : |In n f| ≤ C * ep n := by
  calc |In n f| = ‖∫ x in Set.Ioc 0 (ep n), (f : ℝ → ℝ) x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in Set.Ioc 0 (ep n), ‖(f : ℝ → ℝ) x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioc 0 (ep n), C ∂μ :=
        integral_mono_ae hf.norm.restrict (integrable_const C) (ae_restrict_of_ae h)
    _ = C * ep n := by rw [setIntegral_const, mu_Ioc, smul_eq_mul, mul_comm]

/-! ### The generalized limit -/

noncomputable def L (u : ℕ → ℝ) : ℝ := Hyperreal.st (Hyperreal.ofSeq u)

lemma const_le (u : ℕ → ℝ) (c : ℝ) (h : ∀ n, c ≤ u n) : (c : ℝ*) ≤ Hyperreal.ofSeq u := by
  change Hyperreal.ofSeq (fun _ => c) ≤ Hyperreal.ofSeq u
  exact Hyperreal.ofSeq_le_ofSeq.2 (Eventually.of_forall h)

lemma le_const (u : ℕ → ℝ) (c : ℝ) (h : ∀ n, u n ≤ c) : Hyperreal.ofSeq u ≤ (c : ℝ*) := by
  change Hyperreal.ofSeq u ≤ Hyperreal.ofSeq (fun _ => c)
  exact Hyperreal.ofSeq_le_ofSeq.2 (Eventually.of_forall h)

lemma notinf (u : ℕ → ℝ) (M : ℝ) (h : ∀ n, |u n| ≤ M) :
    ¬ Hyperreal.Infinite (Hyperreal.ofSeq u) := by
  rw [Hyperreal.not_infinite_iff_exist_lt_gt]
  refine ⟨-M - 1, M + 1, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (const_le u (-M) fun n => (abs_le.1 (h n)).1)
    exact Hyperreal.coe_lt_coe.2 (by linarith)
  · refine lt_of_le_of_lt (le_const u M fun n => (abs_le.1 (h n)).2) ?_
    exact Hyperreal.coe_lt_coe.2 (by linarith)

lemma L_ge (u : ℕ → ℝ) (M c : ℝ) (h : ∀ n, |u n| ≤ M) (hc : ∀ n, c ≤ u n) : c ≤ L u :=
  Hyperreal.IsSt.le (Hyperreal.isSt_refl_real c) (Hyperreal.isSt_st' (notinf u M h))
    (const_le u c hc)

lemma L_le (u : ℕ → ℝ) (M c : ℝ) (h : ∀ n, |u n| ≤ M) (hc : ∀ n, u n ≤ c) : L u ≤ c :=
  Hyperreal.IsSt.le (Hyperreal.isSt_st' (notinf u M h)) (Hyperreal.isSt_refl_real c)
    (le_const u c hc)

lemma L_abs_le (u : ℕ → ℝ) (M : ℝ) (h : ∀ n, |u n| ≤ M) : |L u| ≤ M :=
  abs_le.2 ⟨L_ge u M (-M) h fun n => (abs_le.1 (h n)).1, L_le u M M h fun n => (abs_le.1 (h n)).2⟩

lemma L_add (u v : ℕ → ℝ) (M N : ℝ) (hu : ∀ n, |u n| ≤ M) (hv : ∀ n, |v n| ≤ N) :
    L (fun n => u n + v n) = L u + L v := by
  have h := (Hyperreal.isSt_st' (notinf u M hu)).add (Hyperreal.isSt_st' (notinf v N hv))
  exact h.st_eq

lemma L_smul (c : ℝ) (u : ℕ → ℝ) (M : ℝ) (hu : ∀ n, |u n| ≤ M) :
    L (fun n => c * u n) = c * L u := by
  have h := (Hyperreal.isSt_refl_real c).mul (Hyperreal.isSt_st' (notinf u M hu))
  exact h.st_eq

lemma L_zero (u : ℕ → ℝ) (h : Tendsto u atTop (𝓝 0)) : L u = 0 :=
  (Hyperreal.isSt_of_tendsto h).st_eq

/-! ### The functional -/

def S : Submodule ℝ (ℝ →ₘ[μ] ℝ) where
  carrier := {f | Integrable (f : ℝ → ℝ) μ ∧ ∃ M : ℝ, ∀ n, |In n f| ≤ M * dn n}
  add_mem' := by
    rintro f g ⟨hf, M, hM⟩ ⟨hg, N, hN⟩
    refine ⟨(hf.add hg).congr (AEEqFun.coeFn_add f g).symm, M + N, fun n => ?_⟩
    rw [In_add n f g hf hg]
    have := abs_add_le (In n f) (In n g)
    have := hM n
    have := hN n
    nlinarith
  zero_mem' := by
    refine ⟨(integrable_zero ℝ ℝ μ).congr AEEqFun.coeFn_zero.symm, 0, fun n => ?_⟩
    rw [In_zero]
    simp
  smul_mem' := by
    rintro c f ⟨hf, M, hM⟩
    refine ⟨(hf.const_mul c).congr (AEEqFun.coeFn_smul c f).symm, |c| * M, fun n => ?_⟩
    rw [In_smul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM n) (abs_nonneg c)

lemma rbound {n : ℕ} {x M : ℝ} (h : |x| ≤ M * dn n) : |x / dn n| ≤ M := by
  rw [abs_div, abs_of_pos (dn_pos n), div_le_iff₀ (dn_pos n)]
  exact h

noncomputable def phiS : S →ₗ[ℝ] ℝ where
  toFun f := L (fun n => In n (f : ℝ →ₘ[μ] ℝ) / dn n)
  map_add' := by
    rintro ⟨f, hf, M, hM⟩ ⟨g, hg, N, hN⟩
    have h : (fun n => In n (f + g) / dn n) = fun n => In n f / dn n + In n g / dn n := by
      funext n
      rw [In_add n f g hf hg, add_div]
    change L (fun n => In n (f + g) / dn n) = L (fun n => In n f / dn n) + L (fun n => In n g / dn n)
    rw [h]
    exact L_add _ _ M N (fun n => rbound (hM n)) (fun n => rbound (hN n))
  map_smul' := by
    rintro c ⟨f, hf, M, hM⟩
    have h : (fun n => In n (c • f) / dn n) = fun n => c * (In n f / dn n) := by
      funext n
      rw [In_smul, mul_div_assoc]
    change L (fun n => In n (c • f) / dn n) = c * L (fun n => In n f / dn n)
    rw [h]
    exact L_smul c _ M (fun n => rbound (hM n))

/-! ### The two test functions -/

noncomputable def hfun (y : ℝ) : ℝ := y / (1 + y ^ 2)

lemma hfun_cont : Continuous hfun := by
  unfold hfun
  refine Continuous.div continuous_id (by fun_prop) (fun y => ?_)
  positivity

lemma hfun_abs (y : ℝ) : |hfun y| ≤ 1 / 2 := by
  unfold hfun
  have hp : (0 : ℝ) < 1 + y ^ 2 := by positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  nlinarith [sq_nonneg (|y| - 1), sq_abs y]

noncomputable def f0 : ℝ →ₘ[μ] ℝ :=
  AEEqFun.mk (fun x => -Real.log x) Real.measurable_log.neg.aestronglyMeasurable

lemma f0_coe : (f0 : ℝ → ℝ) =ᵐ[μ] fun x => -Real.log x := AEEqFun.coeFn_mk _ _

lemma ae_mem : ∀ᵐ x ∂μ, x ∈ Set.Ioc (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have h2 : ∀ᵐ x ∂μ, x ≠ 0 := by
    unfold μ
    apply ae_restrict_of_ae
    have h := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ) (μ := volume))
    filter_upwards [h] with x hx
    simpa using hx
  filter_upwards [h1, h2] with x hx hx0
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩

lemma rpow_int : Integrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) μ := by
  have h : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 h

lemma rpow_val : ∫ x, x ^ (-(1 / 2) : ℝ) ∂μ = 2 := by
  unfold μ
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num))]
  norm_num

lemma f0_lux : ∫⁻ x, ENNReal.ofReal (Φ ((f0 : ℝ → ℝ) x / 2)) ∂μ ≤ 1 := by
  have hae : ∀ᵐ x ∂μ, Φ ((f0 : ℝ → ℝ) x / 2) = x ^ (-(1 / 2) : ℝ) - 1 := by
    filter_upwards [f0_coe, ae_mem] with x hx hm
    rw [hx]
    unfold Φ
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hm.1.le hm.2
    rw [abs_of_nonneg (by linarith), Real.rpow_def_of_pos hm.1]
    congr 2
    ring
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x ^ (-(1 / 2) : ℝ) - 1 := by
    filter_upwards [ae_mem] with x hm
    have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hm.1 hm.2
      (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
    linarith
  have hi : Integrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ) - 1) μ := rpow_int.sub (integrable_const 1)
  rw [lintegral_congr_ae (hae.mono fun x hx => by rw [hx]),
    ← ofReal_integral_eq_lintegral_ofReal hi hnn, integral_sub rpow_int (integrable_const 1),
    rpow_val, integral_const, measureReal_def, mu_univ]
  norm_num

lemma f0_In (n : ℕ) : dn n / 2 ≤ In n f0 := by
  have hi : Integrable (fun x => -Real.log x) μ := (key f0 2 two_pos f0_lux).1.congr f0_coe
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : In n f0 = ∫ x in Set.Ioc 0 (ep n), -Real.log x ∂μ :=
    integral_congr_ae (ae_restrict_of_ae f0_coe)
  have h2 : ∫ x in Set.Ioc 0 (ep n), ((n : ℝ) + 1) ∂μ ≤ ∫ x in Set.Ioc 0 (ep n), -Real.log x ∂μ := by
    refine setIntegral_mono_on (integrable_const _) hi.restrict measurableSet_Ioc fun x hx => ?_
    have h := Real.log_le_log hx.1 hx.2
    unfold ep at h
    rw [Real.log_exp] at h
    linarith
  rw [setIntegral_const, mu_Ioc, smul_eq_mul] at h2
  rw [h1]
  unfold dn
  have := ep_pos n
  nlinarith

end Mo477970

open MeasureTheory Filter Topology OMA.S_mo_477970 Mo477970 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477970.main) := by
  intro hmain
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend phiS
  have hval : ∀ (f : ℝ →ₘ[μ] ℝ) (hf : f ∈ S), φ f = L (fun n => In n f / dn n) := by
    intro f hf
    exact LinearMap.congr_fun hφ ⟨f, hf⟩
  have hbd : ∀ f : ℝ →ₘ[μ] ℝ, (lux f).Nonempty → |φ f| ≤ 1 * lnorm f := by
    intro f hne
    rw [one_mul]
    unfold lnorm
    refine le_csInf hne ?_
    rintro k ⟨hk, hk1⟩
    obtain ⟨hi, hb⟩ := key f k hk hk1
    rw [hval f ⟨hi, k, hb⟩]
    exact L_abs_le _ k (fun n => rbound (hb n))
  obtain ⟨g, -, hg⟩ := hmain φ ⟨1, hbd⟩
  -- the bounded test function
  set f1 : ℝ →ₘ[μ] ℝ := AEEqFun.comp hfun hfun_cont g with hf1def
  have hf1 : (f1 : ℝ → ℝ) =ᵐ[μ] fun x => hfun ((g : ℝ → ℝ) x) := AEEqFun.coeFn_comp _ _ _
  have hf1b : ∀ᵐ x ∂μ, |(f1 : ℝ → ℝ) x| ≤ 1 / 2 := by
    filter_upwards [hf1] with x hx
    rw [hx]
    exact hfun_abs _
  have hlux1 : ∫⁻ x, ENNReal.ofReal (Φ ((f1 : ℝ → ℝ) x / 1)) ∂μ ≤ 1 := by
    have hle : ∀ᵐ x ∂μ, ENNReal.ofReal (Φ ((f1 : ℝ → ℝ) x / 1)) ≤ 1 := by
      filter_upwards [hf1b] with x hx
      rw [ENNReal.ofReal_le_one, div_one]
      unfold Φ
      have h1 : Real.exp |(f1 : ℝ → ℝ) x| ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hx
      have h2 : Real.exp (1 / 2) ≤ 1 / (1 - 1 / 2) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      norm_num at h2
      linarith
    calc ∫⁻ x, ENNReal.ofReal (Φ ((f1 : ℝ → ℝ) x / 1)) ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono_ae hle
      _ = 1 := by rw [lintegral_const, one_mul, mu_univ]
  obtain ⟨hi1, hb1⟩ := key f1 1 one_pos hlux1
  have hφ1 : φ f1 = 0 := by
    rw [hval f1 ⟨hi1, 1, hb1⟩]
    apply L_zero
    refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h := In_le_const n f1 hi1 (1 / 2) hf1b
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (dn_pos n), div_le_div_iff₀ (dn_pos n) (by linarith)]
    unfold dn
    have := ep_pos n
    nlinarith [abs_nonneg (In n f1)]
  have hint : ∫ x, (f1 : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂μ = 0 := by
    rw [← hg f1 ⟨1, one_pos, hlux1⟩, hφ1]
  have hprod : ∀ᵐ x ∂μ, (f1 : ℝ → ℝ) x * (g : ℝ → ℝ) x
      = (g : ℝ → ℝ) x ^ 2 / (1 + (g : ℝ → ℝ) x ^ 2) := by
    filter_upwards [hf1] with x hx
    rw [hx]
    unfold hfun
    ring
  have hnn : 0 ≤ᵐ[μ] fun x => (f1 : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
    filter_upwards [hprod] with x hx
    rw [hx]
    positivity
  have hpi : Integrable (fun x => (f1 : ℝ → ℝ) x * (g : ℝ → ℝ) x) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (f1.aestronglyMeasurable.mul g.aestronglyMeasurable) ?_
    filter_upwards [hprod] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_one (by positivity)]
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hpi).1 hint
  have hg0 : ∀ᵐ x ∂μ, (g : ℝ → ℝ) x = 0 := by
    filter_upwards [hz, hprod] with x hx hp
    have h0 : (g : ℝ → ℝ) x ^ 2 / (1 + (g : ℝ → ℝ) x ^ 2) = 0 := by
      rw [← hp]
      exact hx
    have hpos : (0 : ℝ) < 1 + (g : ℝ → ℝ) x ^ 2 := by positivity
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h0
    · exact absurd h0 hpos.ne'
  -- the logarithm
  obtain ⟨hi0, hb0⟩ := key f0 2 two_pos f0_lux
  have hφ0 : (1 : ℝ) / 2 ≤ φ f0 := by
    rw [hval f0 ⟨hi0, 2, hb0⟩]
    refine L_ge _ 2 (1 / 2) (fun n => rbound (hb0 n)) (fun n => ?_)
    rw [le_div_iff₀ (dn_pos n)]
    have := f0_In n
    linarith
  have h0 : φ f0 = 0 := by
    rw [hg f0 ⟨2, two_pos, f0_lux⟩]
    have : (fun x => (f0 : ℝ → ℝ) x * (g : ℝ → ℝ) x) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hg0] with x hx
      rw [hx, mul_zero]
    rw [integral_congr_ae this, integral_zero]
  linarith
