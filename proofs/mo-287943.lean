import OMAStatements.S_mo_287943

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology
open OMA.S_mo_287943

private noncomputable def delta : Dist := Distribution.delta 0

private noncomputable def testDeriv : Test →L[ℝ] Test := TestFunction.lineDerivCLM ℝ 1

private theorem testDeriv_apply (φ : Test) (x : ℝ) :
    testDeriv φ x = deriv (φ : ℝ → ℝ) x := by
  rw [testDeriv, TestFunction.lineDerivCLM_apply_of_le (by simp)]
  rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
    fderiv_apply_one_eq_deriv]

private theorem D_apply (T : Dist) (φ : Test) : D T φ = -T (testDeriv φ) :=
  Distribution.lineDerivCLM_apply

private theorem regular_apply (g : ℝ → ℝ) (hg : LocallyIntegrable g volume) (φ : Test) :
    regular g φ = ∫ x, φ x * g x := by
  exact TestFunction.integralAgainstBilinCLM_eq_integral (by
    simpa only [Opens.coe_top, locallyIntegrableOn_univ] using hg)

private noncomputable def frozen {n : ℕ} (a : Fin (n + 1) → ℝ) : Module.End ℝ Dist :=
  ∑ j, a j • D ^ j.val

private theorem frozen_apply {n : ℕ} (a : Fin (n + 1) → ℝ) (T : Dist) :
    frozen a T = ∑ j, a j • (D ^ j.val) T := by
  simp [frozen, LinearMap.sum_apply]

private theorem frozen_test {n : ℕ} (a : Fin (n + 1) → ℝ) (T : Dist) (φ : Test) :
    frozen a T φ = ∑ j, a j * (D ^ j.val) T φ := by
  simp [frozen_apply, smul_eq_mul]

/-- Separation by time test functions recovers each frozen equation. -/
private theorem freeze {n : ℕ} (a : Fin (n + 1) → ℝ → ℝ)
    (ha : ∀ j, Continuous (a j)) (g : ℝ → ℝ) (h : IsCausalKernel a g) (t : ℝ) :
    frozen (fun j => a j t) (regular g) = delta := by
  ext φ
  let F : ℝ → ℝ := fun t => ∑ j, a j t * (D ^ j.val) (regular g) φ
  have hF : Continuous F := continuous_finsetSum _ fun j _ => (ha j).mul continuous_const
  have hC : Continuous (fun _ : ℝ => φ 0) := continuous_const
  have hEq : F = fun _ => φ 0 := (hF.ae_eq_iff_eq volume hC).mp
    (ae_eq_of_integral_contDiff_smul_eq hF.locallyIntegrable hC.locallyIntegrable
      (fun η hη hηc => h.2.2 ⟨η, hη, hηc, subset_univ _⟩ φ))
  simpa only [frozen_test, delta, Distribution.delta_apply] using congrFun hEq t

private theorem commute_frozen {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    Commute (frozen a) (frozen b) := by
  unfold frozen
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  exact ((Commute.refl D).pow_pow _ _).smul_left _ |>.smul_right _

private theorem D_pow_delta (k : ℕ) (φ : Test) :
    (D ^ k) delta φ = (-1 : ℝ) ^ k * iteratedDeriv k (φ : ℝ → ℝ) 0 := by
  induction k generalizing φ with
  | zero => simp [delta]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, D_apply, ih, pow_succ', iteratedDeriv_succ']
    have h : (testDeriv φ : ℝ → ℝ) = deriv (φ : ℝ → ℝ) := funext (testDeriv_apply φ)
    rw [h]
    ring

private theorem bump_one (b : ContDiffBump (0 : ℝ)) : (b : ℝ → ℝ) =ᶠ[𝓝 0] 1 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) b.rIn_pos] with x hx
  exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)

private theorem frozen_delta_injective {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (h : frozen a delta = frozen b delta) : a = b := by
  funext i
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : Test := ⟨fun x => β x * x ^ i.val, β.contDiff.mul (contDiff_id.pow _),
    β.hasCompactSupport.mul_right, subset_univ _⟩
  have hloc : (φ : ℝ → ℝ) =ᶠ[𝓝 0] fun x => x ^ i.val := by
    filter_upwards [bump_one β] with x hx
    change β x * x ^ i.val = _
    rw [show β x = 1 from hx, one_mul]
  have hjet (j : Fin (n + 1)) :
      (D ^ j.val) delta φ =
        if j = i then (-1 : ℝ) ^ i.val * (i.val.factorial : ℝ) else 0 := by
    rw [D_pow_delta, hloc.iteratedDeriv_eq, iteratedDeriv_fun_pow_zero]
    by_cases hij : j = i
    · subst j
      simp
    · have hv : j.val ≠ i.val := fun hval => hij (Fin.ext hval)
      simp [hij, hv]
  have H := congrArg (fun T : Dist => T φ) h
  simp only [frozen_test, hjet] at H
  have hsum (c : Fin (n + 1) → ℝ) :
      (∑ j, c j * (if j = i then (-1 : ℝ) ^ i.val * (i.val.factorial : ℝ) else 0)) =
        c i * ((-1 : ℝ) ^ i.val * (i.val.factorial : ℝ)) := by
    simp [Finset.sum_ite_eq', mul_ite]
  rw [hsum, hsum] at H
  exact mul_right_cancel₀ (by positivity : ((-1 : ℝ) ^ i.val * ↑i.val.factorial) ≠ 0) H

private theorem delta_ne_zero : delta ≠ 0 := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : Test := ⟨β, β.contDiff, β.hasCompactSupport, subset_univ _⟩
  intro h
  have e : β 0 = 0 := congrArg (fun u : Dist => u φ) h
  rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)] at e
  exact one_ne_zero e

/-- No locally integrable function represents a nonzero multiple of a point mass. -/
private theorem order_zero_impossible (g : ℝ → ℝ) (hg : LocallyIntegrable g volume)
    (c : ℝ) (h : c • regular g = delta) : False := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact delta_ne_zero (by simpa using h.symm)
  have hAway : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ ({0} : Set ℝ)ᶜ → g x = 0 := by
    apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isClosed_singleton.isOpen_compl
      (hg.locallyIntegrableOn _)
    intro ψ hψ hψc hs
    let φ : Test := ⟨ψ, hψ, hψc, subset_univ _⟩
    have hz : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport
      (fun hmem => (hs hmem) (mem_singleton 0))
    have e := congrArg (fun T : Dist => T φ) h
    change c * (regular g φ) = ψ 0 at e
    rw [regular_apply g hg, hz] at e
    exact (mul_eq_zero.mp e).resolve_left hc
  have hNe : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  have hG : ∀ᵐ x ∂(volume : Measure ℝ), g x = 0 := by
    filter_upwards [hAway, hNe] with x hx hn
    exact hx hn
  have hReg : regular g = 0 := by
    ext φ
    rw [regular_apply g hg]
    change (∫ x, φ x * g x) = 0
    rw [← integral_zero ℝ]
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    simp [hx]
  exact delta_ne_zero (by simpa [hReg] using h.symm)

private noncomputable def rightRegular (f : ℝ → ℝ) : Dist :=
  regular ((Ioi (0 : ℝ)).indicator f)

private theorem rightRegular_apply (f : ℝ → ℝ) (hf : Continuous f) (φ : Test) :
    rightRegular f φ = ∫ x in Ioi 0, φ x * f x := by
  rw [rightRegular, regular_apply _ (hf.locallyIntegrable.indicator measurableSet_Ioi),
    ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]

/-- Differentiating a smooth function restricted to positive times adds its boundary jump. -/
private theorem rightRegular_deriv {f f' : ℝ → ℝ}
    (hf' : Continuous f') (h : ∀ x, HasDerivAt f (f' x) x) :
    D (rightRegular f) = rightRegular f' + f 0 • delta := by
  have hf : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun x => (h x).differentiableAt, by
      rwa [show deriv f = f' from funext fun x => (h x).deriv]⟩
  ext φ
  have hφ : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hprod : HasCompactSupport (fun x => φ x * f x) := φ.hasCompactSupport.mul_right
  have h1 : IntegrableOn (fun x => deriv (φ : ℝ → ℝ) x * f x) (Ioi 0) :=
    ((hφ.continuous_deriv le_rfl).mul hf.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.deriv.mul_right |>.integrableOn
  have h2 : IntegrableOn (fun x => φ x * f' x) (Ioi 0) :=
    (φ.continuous.mul hf').integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right |>.integrableOn
  have hdiff (x : ℝ) :
      deriv (fun y => φ y * f y) x = deriv (φ : ℝ → ℝ) x * f x + φ x * f' x := by
    change deriv ((φ : ℝ → ℝ) * f) x = _
    exact (((hφ.differentiable one_ne_zero x).hasDerivAt).mul (h x)).deriv
  have e := HasCompactSupport.integral_Ioi_deriv_eq (hφ.mul hf) hprod 0
  simp_rw [hdiff] at e
  rw [integral_add h1 h2] at e
  simp only [D_apply, rightRegular_apply _ hf.continuous, rightRegular_apply _ hf',
    testDeriv_apply, delta, add_apply, smul_apply,
    Distribution.delta_apply, smul_eq_mul]
  linarith [mul_comm (φ 0) (f 0)]

private theorem rightRegular_sum {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    rightRegular (fun x => ∑ i, c i * f i x) = ∑ i, c i • rightRegular (f i) := by
  classical
  ext φ
  have hcont : ∀ i, Continuous (fun x => φ x * (c i * f i x)) :=
    fun i => φ.continuous.mul (continuous_const.mul (hf i))
  have hi : ∀ i, IntegrableOn (fun x => φ x * (c i * f i x)) (Ioi 0) :=
    fun i => ((hcont i).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right).integrableOn
  have hsum : Continuous (fun x => ∑ i, c i * f i x) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hf i)
  rw [rightRegular_apply _ hsum]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have happly (i : ι) := rightRegular_apply (f i) (hf i) φ
  simp only [sum_apply, smul_apply, smul_eq_mul, happly]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

/-- The companion system for the homogeneous equation on the positive half-line. -/
private noncomputable def companion {k : ℕ} (a : Fin (k + 2) → ℝ) :
    (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.lastCases
    (∑ i : Fin (k + 1),
      (-(a (Fin.last (k + 1)))⁻¹ * a i.castSucc) • ContinuousLinearMap.proj i)
    (fun i => ContinuousLinearMap.proj i.succ))

private theorem positive_order_kernel {k : ℕ} (a : Fin (k + 2) → ℝ)
    (ha : a (Fin.last (k + 1)) ≠ 0) :
    ∃ g : ℝ → ℝ, LocallyIntegrable g volume ∧ (∀ x < 0, g x = 0) ∧
      frozen a (regular g) = delta := by
  let A := companion a
  let c := a (Fin.last (k + 1))
  let q : Fin (k + 1) → ℝ := fun i => -(c⁻¹) * a i.castSucc
  let v : Fin (k + 1) → ℝ := Fin.lastCases c⁻¹ (fun _ => 0)
  let Y : ℝ → Fin (k + 1) → ℝ := fun t => NormedSpace.exp (t • A) v
  have hY (t : ℝ) : HasDerivAt Y (A (Y t)) t := by
    simpa [Y] using
      (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t v)
  let y : Fin (k + 1) → ℝ → ℝ := fun i t => Y t i
  have hy (i : Fin (k + 1)) : Continuous (y i) :=
    continuous_iff_continuousAt.mpr fun t => (continuous_apply i).continuousAt.comp
      (hY t).continuousAt
  have h0 (i : Fin (k + 1)) : y i 0 = v i := by simp [y, Y]
  have hdi (i : Fin (k + 1)) (t : ℝ) : HasDerivAt (y i) (A (Y t) i) t := by
    let P : (Fin (k + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    change HasDerivAt (P ∘ Y) (P (A (Y t))) t
    exact P.hasFDerivAt.comp_hasDerivAt t (hY t)
  let T : Fin (k + 1) → Dist := fun i => rightRegular (y i)
  have hnext (i : Fin k) : D (T i.castSucc) = T i.succ := by
    have hd (t : ℝ) : HasDerivAt (y i.castSucc) (y i.succ t) t := by
      simpa [A, companion, y] using hdi i.castSucc t
    simpa [T, h0, v] using rightRegular_deriv (hy i.succ) hd
  have hlast :
      D (T (Fin.last k)) = (∑ i, q i • T i) + c⁻¹ • delta := by
    have hd (t : ℝ) : HasDerivAt (y (Fin.last k)) (∑ i, q i * y i t) t := by
      simpa [A, companion, y, q, c, smul_eq_mul] using hdi (Fin.last k) t
    have hcont : Continuous (fun t => ∑ i, q i * y i t) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (hy i)
    rw [show T (Fin.last k) = rightRegular (y (Fin.last k)) from rfl,
      rightRegular_deriv hcont hd, rightRegular_sum q y hy, h0]
    simp [T, v]
  have hpow (i : Fin (k + 1)) : (D ^ i.val) (T 0) = T i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [Fin.val_succ, pow_succ', Module.End.mul_apply, ← Fin.val_castSucc i, ih, hnext]
  refine ⟨(Ioi (0 : ℝ)).indicator (y 0), (hy 0).locallyIntegrable.indicator measurableSet_Ioi,
    fun x hx => indicator_of_notMem (not_lt.mpr hx.le) _, ?_⟩
  change frozen a (T 0) = delta
  rw [frozen_apply, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, pow_succ', Module.End.mul_apply]
  have htop : (D ^ k) (T 0) = T (Fin.last k) := hpow (Fin.last k)
  rw [htop, hlast]
  have hs (i : Fin (k + 1)) : (D ^ i.castSucc.val) (T 0) = T i := hpow i
  simp only [hs]
  change (∑ i : Fin (k + 1), a i.castSucc • T i) +
    c • ((∑ i : Fin (k + 1), q i • T i) + c⁻¹ • delta) = delta
  have hc : c ≠ 0 := ha
  rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, Finset.smul_sum]
  have hcoeff (i : Fin (k + 1)) : c * q i = -a i.castSucc := by
    dsimp [q]
    field_simp
  simp only [smul_smul, hcoeff, neg_smul, Finset.sum_neg_distrib]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_287943.main := by
  intro n a ha horder
  constructor
  · rintro ⟨g, hg⟩
    have hF (t : ℝ) := freeze a (fun j => (ha j).continuous) g hg t
    refine ⟨?_, ?_⟩
    · by_contra! hn
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst n
      have h := hF 0
      simp [frozen_apply] at h
      exact order_zero_impossible g hg.1 (a 0 0) h
    · intro j t
      have hcomm := (commute_frozen (fun j => a j t) (fun j => a j 0)).eq
      have he := congrArg (fun A : Module.End ℝ Dist => A (regular g)) hcomm
      simp only [Module.End.mul_apply, hF] at he
      exact congrFun (frozen_delta_injective he) j
  · rintro ⟨hn, hconst⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨t, ht⟩ := horder.resolve_left (Nat.succ_ne_zero _)
    have hlead : a (Fin.last (k + 1)) 0 ≠ 0 := hconst _ t ▸ ht
    obtain ⟨g, hg, hcausal, hsolve⟩ := positive_order_kernel (fun j => a j 0) hlead
    refine ⟨g, hg, hcausal, fun η φ => ?_⟩
    have he := congrArg (fun T : Dist => T φ) hsolve
    simp only [frozen_test, delta, Distribution.delta_apply] at he
    simp_rw [hconst, he]
