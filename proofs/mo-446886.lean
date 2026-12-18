import OMAStatements.S_mo_446886

namespace OMA.P_mo_446886

open OMA.S_mo_446886
open Filter Set FormalMultilinearSeries
open scoped Topology BigOperators NNReal ENNReal

noncomputable def kernel (k j : ℕ) : ℝ :=
  central (k + j) * ((k + j).choose k : ℝ) / central k

private theorem central_pos (k : ℕ) : 0 < central k := by
  unfold central
  exact_mod_cast Nat.choose_pos (show k ≤ 2 * k by omega)

private theorem kernel_nonneg (k j : ℕ) : 0 ≤ kernel k j := by
  unfold kernel
  positivity [central_pos k, central_pos (k + j)]

private theorem kernel_step (k j : ℕ) :
    kernel k (j + 1) * (j + 1 : ℝ) = kernel k j * (4 * ((k : ℝ) + j) + 2) := by
  have h₁ : ((k + j : ℕ) + 1 : ℝ) * central (k + j + 1) =
      2 * (2 * (k + j : ℕ) + 1) * central (k + j) := by
    unfold central
    exact_mod_cast Nat.succ_mul_centralBinom_succ (k+j)
  have h₂ : ((k + j).choose k : ℝ) * ((k + j : ℕ) + 1 : ℝ) =
      ((k + j + 1).choose k : ℝ) * (j + 1 : ℝ) := by
    exact_mod_cast (show (k + j).choose k * (k + j + 1) =
      (k + j + 1).choose k * (j + 1) by
        simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using
          Nat.choose_mul_succ_eq (k + j) k)
  rw [kernel, kernel, ← Nat.add_assoc]
  calc
    _ = central (k+j+1) * (((k+j+1).choose k : ℝ) * (j+1)) / central k := by ring
    _ = ((k+j).choose k : ℝ) * (((k+j : ℕ) + 1 : ℝ) * central (k+j+1)) / central k := by
      rw [← h₂]
      ring
    _ = _ := by rw [h₁]; push_cast; ring

private theorem choose_step (a : ℝ) (j : ℕ) :
    Ring.choose a (j + 1) * (j + 1 : ℝ) = Ring.choose a j * (a - j) := by
  simp only [Ring.choose_eq_smul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    descPochhammer_succ_right, Polynomial.smeval_mul,
    Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, nsmul_eq_mul]
  field_simp

private theorem kernel_eq (k j : ℕ) :
    kernel k j = Ring.choose (-(k : ℝ) - 1 / 2) j * (-4 : ℝ) ^ j := by
  induction j with
  | zero => simp [kernel, (central_pos k).ne']
  | succ j ih =>
      have hj : (j + 1 : ℝ) ≠ 0 := by positivity
      apply mul_right_cancel₀ hj
      rw [kernel_step, ih, pow_succ]
      linear_combination (-4 : ℝ) ^ j * 4 * choose_step (-(k : ℝ) - 1 / 2) j

private theorem kernel_sum (k : ℕ) {z : ℝ} (hz : |4 * z| < 1) :
    HasSum (fun j => kernel k j * z ^ j) ((1 - 4 * z) ^ (-(k : ℝ) - 1 / 2)) := by
  have he : -4 * z ∈ Metric.eball (0 : ℝ) 1 := by
    simp only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ← ENNReal.coe_one,
      ENNReal.coe_lt_coe]
    exact_mod_cast (show |-4 * z| < 1 by rw [show -4 * z = -(4*z) by ring, abs_neg]; exact hz)
  have hh := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    (a := -(k : ℝ) - 1 / 2)).hasSum_sub he
  rw [show 1 + -4 * z = 1 - 4*z by ring] at hh
  simp only [sub_zero, binomialSeries, ofScalars_apply_eq, smul_eq_mul] at hh
  have hfun : (fun j => kernel k j * z ^ j) =
      (fun j => Ring.choose (-(k : ℝ) - 1/2) j * (-4*z)^j) := by
    ext j
    rw [kernel_eq, mul_pow]
    ring
  rw [hfun]
  exact hh

noncomputable def evalSeries (s : ℕ → ℝ) (x : ℝ) : ℝ := ∑' n, s n * x ^ n

private theorem scalar_radius (s : ℕ → ℝ) (R : ℝ≥0)
    (hs : Summable (fun n => |s n| * (R : ℝ) ^ n)) :
    (R : ℝ≥0∞) ≤ (ofScalars ℝ s).radius := by
  apply le_radius_of_summable
  simpa [ofScalars_norm, Real.norm_eq_abs] using hs

private theorem series_ball (s : ℕ → ℝ) (R : ℝ≥0) (hR : 0 < R)
    (hs : Summable (fun n => |s n| * (R : ℝ) ^ n)) :
    HasFPowerSeriesOnBall (evalSeries s) (ofScalars ℝ s) 0 R := by
  have he : (ofScalars ℝ s).sum = evalSeries s := by
    change (ofScalarsSum s : ℝ → ℝ) = _
    rw [ofScalarsSum_eq_tsum]
    rfl
  rw [← he]
  have hpos : 0 < (R : ℝ≥0∞) := by exact_mod_cast hR
  have hr := scalar_radius s R hs
  exact ((ofScalars ℝ s).hasFPowerSeriesOnBall (hpos.trans_le hr)).mono hpos hr

private theorem mem_ball {x : ℝ} {R : ℝ≥0} (hx : |x| < R) :
    x ∈ Metric.eball (0 : ℝ) R := by
  simp only [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
  exact_mod_cast hx

private theorem weighted_sum {s : ℕ → ℝ} {R : ℝ≥0} {x : ℝ} (hx : |x| < R)
    (hs : Summable (fun n => |s n| * (R : ℝ) ^ n)) (a b : ℝ) :
    HasSum (fun n : ℕ => s n * (a * n + b) * x ^ n)
      (a * x * deriv (evalSeries s) x + b * evalSeries s x) := by
  have hR : 0 < R := by exact_mod_cast (abs_nonneg x).trans_lt hx
  have hf := series_ball s R hR hs
  have h₁ := hf.hasSum_sub (mem_ball hx)
  have h₂ := hf.fderiv.hasSum_sub (mem_ball hx)
  have hm := (ContinuousLinearMap.apply ℝ ℝ x).hasSum h₂
  have hj : HasSum (fun n : ℕ => (n : ℝ) * (s n * x ^ n))
      (x * deriv (evalSeries s) x) := by
    have hh : HasSum (fun n : ℕ => ((n+1 : ℕ) : ℝ) * (s (n+1) * x ^ (n+1)))
        (x * deriv (evalSeries s) x) := by
      simpa only [ContinuousLinearMap.apply_apply, sub_zero, derivSeries_apply_diag,
        ofScalars_apply_eq, nsmul_eq_mul, fderiv_eq_deriv_mul, smul_eq_mul, mul_comm x] using hm
    have h := (hasSum_nat_add_iff (f := fun n : ℕ => (n : ℝ) * (s n * x^n)) 1).mp hh
    simpa using h
  have hfun : (fun n : ℕ => s n * (a * n + b) * x ^ n) =
      (fun n : ℕ => a * (n * (s n * x ^ n)) + b * ((ofScalars ℝ s n) (fun _ => x - 0))) := by
    ext n
    simp only [sub_zero, ofScalars_apply_eq, smul_eq_mul]
    ring
  rw [hfun]
  simpa only [mul_assoc] using (hj.mul_left a).add (h₁.mul_left b)

noncomputable def summand (p : ℕ) (r : ℝ) (s : ℕ → ℝ) (z : ℝ)
    (n j : ℕ) : ℝ :=
  (s n * z ^ (p*n)) * (kernel (p*n) j * (r*z)^j)

private theorem row_sum (p : ℕ) (r : ℝ) (s : ℕ → ℝ) (z : ℝ)
    (hz : |4 * (r * z)| < 1) (n : ℕ) :
    HasSum (summand p r s z n)
      ((1 - 4*(r*z)) ^ (-(1 / 2) : ℝ) * (s n * (z / (1 - 4*(r*z))) ^ (p*n))) := by
  let v := 1 - 4 * (r*z)
  have hv : 0 < v := by dsimp [v]; linarith [(abs_lt.mp hz).2]
  have h := (kernel_sum (p*n) hz).mul_left (s n * z^(p*n))
  change HasSum (summand p r s z n) _ at h
  convert h using 1
  change v ^ (-(1/2) : ℝ) * (s n * (z / v) ^ (p*n)) =
    s n * z^(p*n) * v ^ (-(↑(p*n) : ℝ) - 1 / 2)
  rw [show -(↑(p*n) : ℝ) - 1 / 2 = -(1 / 2) + -(↑(p*n) : ℝ) by ring,
    Real.rpow_add hv]
  simp only [Real.rpow_neg hv.le, Real.rpow_natCast, div_eq_mul_inv]
  ring

private def fiberEquiv (p m : ℕ) (hp : 0 < p) :
    {a : ℕ × ℕ // p*a.1 + a.2 ∈ ({m} : Set ℕ)} ≃
      ↥((Finset.range (m+1)).filter (fun n => p*n ≤ m)) where
  toFun a := ⟨a.val.1, by
    have ha : p*a.val.1 + a.val.2 = m := a.property
    simp only [Finset.mem_filter, Finset.mem_range]
    have hn := Nat.le_mul_of_pos_left a.val.1 hp
    omega⟩
  invFun n := ⟨(n.val, m-p*n.val), by
    have hn := (Finset.mem_filter.mp n.property).2
    show p*n.val + (m-p*n.val) = m
    omega⟩
  left_inv a := by
    apply Subtype.ext
    have ha : p*a.val.1 + a.val.2 = m := a.property
    apply Prod.ext
    · rfl
    · change m - p*a.val.1 = a.val.2
      omega
  right_inv n := by rfl

private theorem fiber_sum (p : ℕ) (hp : 0 < p) (r : ℝ) (s : ℕ → ℝ) (z : ℝ) (m : ℕ) :
    (∑' a : {a : ℕ × ℕ // p*a.1 + a.2 ∈ ({m} : Set ℕ)},
      summand p r s z a.val.1 a.val.2) = transform p r s m * z^m := by
  classical
  rw [← (fiberEquiv p m hp).symm.tsum_eq, tsum_fintype]
  unfold transform
  rw [Finset.sum_mul]
  conv_rhs => rw [← Finset.sum_finset_coe]
  apply Finset.sum_congr rfl
  intro n hn
  have hle := (Finset.mem_filter.mp n.property).2
  change summand p r s z n.val (m-p*n.val) = _
  have he : p*n.val + (m-p*n.val) = m := by omega
  simp only [summand, kernel, he, mul_pow]
  rw [show z^m = z^(p*n.val) * z^(m-p*n.val) by rw [← pow_add, he]]
  ring

/-- Absolute convergence permits grouping by the source index or the output degree. -/
private theorem local_eq (p : ℕ) (hp : 0 < p) (r z : ℝ) (s : ℕ → ℝ) {R : ℝ}
    (hR : Summable (fun n => |s n| * R^n))
    (hz : 4 * (|r| * |z|) < 1)
    (hsmall : (|z| / (1 - 4*(|r| * |z|)))^p < R) :
    evalSeries (transform p r s) z =
      (1 - 4*(r*z)) ^ (-(1/2) : ℝ) * evalSeries s ((z/(1 - 4*(r*z)))^p) := by
  have hpos : 0 < 1 - 4*(|r| * |z|) := by linarith
  have h₁ : |4 * (|r| * |z|)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact hz
  have h₂ : |4 * (r * z)| < 1 := by simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] using hz
  let f : ℕ × ℕ → ℝ := fun a => summand p r s z a.1 a.2
  let g : ℕ × ℕ → ℝ := fun a => summand p |r| (fun n => |s n|) |z| a.1 a.2
  have habs (a : ℕ × ℕ) : ‖f a‖ = g a := by
    simp [f, g, summand, Real.norm_eq_abs,
      abs_of_nonneg (kernel_nonneg _ _)]
  have hrow := row_sum p |r| (fun n => |s n|) |z| h₁
  have hg : Summable g := by
    apply (summable_prod_of_nonneg (fun a => by rw [← habs]; positivity)).mpr
    refine ⟨fun n => (hrow n).summable, ?_⟩
    dsimp only [g]
    have hEq n := (hrow n).tsum_eq
    simp_rw [hEq, pow_mul]
    apply Summable.mul_left
    refine hR.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    gcongr
  have hf : Summable f := Summable.of_norm (hg.congr fun a => (habs a).symm)
  have hcols := hf.hasSum.tsum_fiberwise (fun a : ℕ × ℕ => p*a.1 + a.2)
  have hfib :
      HasSum (fun m => transform p r s m * z^m) (∑' a, f a) := by
    have hfun : (fun m => ∑' a : {a : ℕ × ℕ // p*a.1 + a.2 ∈ ({m} : Set ℕ)}, f a) =
        (fun m => transform p r s m * z^m) := funext (fiber_sum p hp r s z)
    rw [← hfun]
    exact hcols
  rw [evalSeries, hfib.tsum_eq, hf.tsum_prod]
  change (∑' n, ∑' j, summand p r s z n j) = _
  have hEq n := (row_sum p r s z h₂ n).tsum_eq
  simp_rw [hEq, pow_mul, tsum_mul_left, evalSeries]

/-- Continue the generating function identity on the common real interval. -/
private theorem eventually_identity (p : ℕ) (hp : 0 < p) (r : ℝ) (s : ℕ → ℝ)
    (R₁ R₂ : ℝ≥0) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hs : Summable (fun n => |s n| * (R₁ : ℝ)^n))
    (ht : Summable (fun n => |transform p r s n| * (R₂ : ℝ)^n))
    {q x : ℝ} (hq : 0 < q) (hqpow : q^p = R₁)
    (hx₁ : 0 < 1 - 4*(r*x)) (hx₂ : |x| < R₂) (hx₃ : |x| < q*(1-4*(r*x))) :
    evalSeries (transform p r s) =ᶠ[𝓝 x]
      (fun z => (1-4*(r*z)) ^ (-(1/2) : ℝ) * evalSeries s ((z/(1-4*(r*z)))^p)) := by
  let v (z : ℝ) := 1 - 4*(r*z)
  let U : Set ℝ := {z | 0 < v z ∧ |z| < R₂ ∧ |z| < q*v z}
  have hv_cont : Continuous v := by dsimp [v]; fun_prop
  have hq_cont : Continuous (fun z => q * v z) := continuous_const.mul hv_cont
  have hUopen : IsOpen U :=
    (isOpen_lt (f := fun _ : ℝ => 0) continuous_const hv_cont).inter
      ((isOpen_lt continuous_abs (continuous_const (y := (R₂ : ℝ)))).inter
        (isOpen_lt continuous_abs hq_cont))
  have hUconvex : Convex ℝ U := by
    intro y hy z hz a b ha hb hab
    simp only [U, mem_ofPred_eq, smul_eq_mul] at hy hz ⊢
    have hv : v (a*y+b*z) = a*v y + b*v z := by
      dsimp [v]
      linear_combination -(hab)
    have hlin {Y Z : ℝ} (hY : 0 < Y) (hZ : 0 < Z) : 0 < a*Y+b*Z := by
      rcases ha.eq_or_lt with h | h
      · have h' : b = 1 := by linarith
        rw [← h, h']
        simpa using hZ
      · positivity
    have hnorm : |a*y + b*z| ≤ a * |y| + b * |z| := by
      simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*y) (b*z)
    refine ⟨hv ▸ hlin hy.1 hz.1, hnorm.trans_lt ?_, hnorm.trans_lt ?_⟩
    · have hh := hlin (sub_pos.mpr hy.2.1) (sub_pos.mpr hz.2.1)
      nlinarith only [hh, hab, congrArg (fun t : ℝ => t * (R₂ : ℝ)) hab]
    · rw [hv]
      have hh := hlin (sub_pos.mpr hy.2.2) (sub_pos.mpr hz.2.2)
      linarith only [show a * |y| + b * |z| + (a*(q*v y - |y|)+b*(q*v z - |z|)) =
        q*(a*v y+b*v z) by ring, hh]
  have hzero : (0 : ℝ) ∈ U := by
    simpa [U, v] using And.intro hR₂ hq
  have hleft : AnalyticOnNhd ℝ (evalSeries (transform p r s)) U := by
    intro z hz
    exact (series_ball _ R₂ hR₂ ht).analyticAt_of_mem (mem_ball hz.2.1)
  have hright : AnalyticOnNhd ℝ
      (fun z => v z ^ (-(1/2) : ℝ) * evalSeries s ((z / v z)^p)) U := by
    intro z hz
    have hv : 0 < v z := hz.1
    have hva : AnalyticAt ℝ v z := by dsimp [v]; fun_prop
    have hbase : AnalyticAt ℝ (fun w => w ^ (-(1/2) : ℝ)) (v z) := by
      have hl := analyticAt_log hv
      have hh : AnalyticAt ℝ (fun w => Real.exp (Real.log w * (-(1/2) : ℝ))) (v z) := by
        fun_prop
      exact hh.congr ((lt_mem_nhds hv).mono fun w hw => (Real.rpow_def_of_pos hw _).symm)
    have hy : |(z/v z)^p| < R₁ := by
      rw [abs_pow, abs_div, abs_of_pos hv, ← hqpow]
      exact pow_lt_pow_left₀ ((div_lt_iff₀ hv).mpr hz.2.2) (by positivity) hp.ne'
    have hcomp : AnalyticAt ℝ (fun y => (y / v y)^p) z :=
      (analyticAt_id.div hva hv.ne').pow p
    have hF : AnalyticAt ℝ (evalSeries s) ((z/v z)^p) :=
      (series_ball _ R₁ hR₁ hs).analyticAt_of_mem (mem_ball hy)
    exact (hbase.comp hva).mul (hF.comp (g := evalSeries s) (f := fun y : ℝ => (y/v y)^p) hcomp)
  have hnear : evalSeries (transform p r s) =ᶠ[𝓝 (0 : ℝ)]
      (fun z => v z ^ (-(1/2) : ℝ) * evalSeries s ((z/v z)^p)) := by
    have hct : ContinuousAt (fun z : ℝ => 4*(|r| * |z|)) 0 := by fun_prop
    have hct' : ContinuousAt (fun z : ℝ => (|z| / (1 - 4*(|r| * |z|)))^p) 0 := by
      apply ContinuousAt.pow
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      simp
    have hsmall : (0 : ℝ) < R₁ := by exact_mod_cast hR₁
    have hN : ∀ᶠ z : ℝ in 𝓝 0, 4*(|r| * |z|) < 1 :=
      hct.eventually (gt_mem_nhds (show 4*(|r| * |(0 : ℝ)|) < 1 by simp))
    have hN' : ∀ᶠ z : ℝ in 𝓝 0, (|z| / (1 - 4*(|r| * |z|)))^p < R₁ :=
      hct'.eventually (gt_mem_nhds
        (show (|(0 : ℝ)| / (1 - 4*(|r| * |(0 : ℝ)|)))^p < R₁ by
          simpa [zero_pow hp.ne'] using hsmall))
    filter_upwards [hN, hN'] with z hz hz'
    exact local_eq p hp r z s hs hz hz'
  have hEq := hleft.eqOn_of_preconnected_of_eventuallyEq hright hUconvex.isPreconnected hzero hnear
  have hnx : ∀ᶠ z in 𝓝 x, z ∈ U := hUopen.mem_nhds ⟨hx₁, hx₂, hx₃⟩
  exact hnx.mono fun _ hz => hEq hz

/-- Differentiation introduces the linear weights in the transformation. -/
private theorem weighted_identity : type_of% @OMA.S_mo_446886.main := by
  intro p hp r c A B s hc _ hreal hseed htrans
  obtain ⟨R₁', h₁, hs⟩ := hseed
  obtain ⟨R₂', h₂, ht⟩ := htrans
  let R₁ : ℝ≥0 := ⟨R₁', (abs_nonneg _).trans h₁.le⟩
  let R₂ : ℝ≥0 := ⟨R₂', (abs_nonneg _).trans h₂.le⟩
  have hR₁ : 0 < R₁ := (show 0 < R₁' from (abs_nonneg _).trans_lt h₁)
  have hR₂ : 0 < R₂ := (show 0 < R₂' from (abs_nonneg _).trans_lt h₂)
  let d := c+4*r
  have hd : d ≠ 0 := by
    intro hd
    change 0 < c / d at hreal
    simp [hd] at hreal
  let x := 1/d
  let V (z : ℝ) := 1 - 4*(r*z)
  let v := V x
  let u := 1/c^p
  let a := A/(p : ℝ)
  let b := B - 2*r*(a-2*B)/c
  let F := evalSeries s
  let G := evalSeries (transform p r s)
  have hv_eq : v = c/d := by
    dsimp [v, V, x]
    field_simp [hd]
    dsimp [d]
    ring
  have hv : 0 < v := hv_eq ▸ hreal
  have hxv : x/v = 1/c := by
    rw [hv_eq]
    dsimp [x]
    field_simp [hc, hd]
  have hu_eq : (x/v)^p = u := by rw [hxv, div_pow, one_pow]
  let q := (R₁ : ℝ) ^ ((p : ℝ)⁻¹)
  have hq : 0 < q := Real.rpow_pos_of_pos (by exact_mod_cast hR₁) _
  have hqp : q^p = R₁ := Real.rpow_inv_natCast_pow (by positivity) hp.ne'
  have hqx : |x| < q*v := by
    apply (div_lt_iff₀ hv).mp
    rw [← abs_of_pos hv, ← abs_div]
    by_contra! h
    have hle := pow_le_pow_left₀ hq.le h p
    rw [hqp, ← abs_pow, hu_eq] at hle
    exact (not_le_of_gt h₁) hle
  have he : G =ᶠ[𝓝 x] (fun z => V z ^ (-(1/2) : ℝ) * F ((z/V z)^p)) :=
    eventually_identity p hp r s R₁ R₂ hR₁ hR₂ hs ht hq hqp hv h₂ hqx
  have hG : G x = v ^ (-(1/2) : ℝ) * F u := by
    have hh := he.eq_of_nhds
    change G x = v ^ (-(1/2) : ℝ) * F ((x/v)^p) at hh
    rwa [hu_eq] at hh
  have dV : HasDerivAt V (-4*r) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).const_mul r).const_mul 4)
    change HasDerivAt V (0 - 4*(r*1)) x at h
    simpa only [mul_one, zero_sub, neg_mul] using h
  have drat : HasDerivAt (fun z => z/V z) (1/v^2) x := by
    have h := (hasDerivAt_id x).div dV hv.ne'
    have hn : (1 : ℝ)*v - x*(-4*r) = 1 := by dsimp [v,V]; ring
    change HasDerivAt (fun z => z/V z) ((1*v-x*(-4*r))/v^2) x at h
    rwa [hn] at h
  have du := (drat.pow p)
  have dF : HasDerivAt F (deriv F u) ((x/V x)^p) := by
    change HasDerivAt F (deriv F u) ((x/v)^p)
    rw [hu_eq]
    exact ((series_ball s R₁ hR₁ hs).analyticAt_of_mem (mem_ball h₁)).differentiableAt.hasDerivAt
  have dP := dV.rpow_const (p := -(1/2 : ℝ)) (Or.inl hv.ne')
  have dPG := (dP.mul (dF.comp x du)).congr_of_eventuallyEq he
  have hG' : deriv G x = (-4*r) * (-(1/2) : ℝ) * v ^ (-(3/2) : ℝ) * F u +
      v ^ (-(1/2) : ℝ) * (deriv F u * ((p : ℝ) * (x/v)^(p-1) * (1/v^2))) := by
    have h := dPG.deriv
    change deriv G x = _ at h
    simpa only [Function.comp_apply, Pi.pow_apply, show V x = v from rfl, hu_eq,
      show -(1/2 : ℝ) - 1 = -(3/2 : ℝ) by norm_num] using h
  have hm : x * ((p : ℝ) * (x/v)^(p-1) * (1/v^2)) = (p : ℝ)*u/v := by
    have hpower : (x/v)^p = (x/v)^(p-1)*(x/v) := by
      conv_lhs => rw [show p = p-1+1 from by omega, pow_succ]
    rw [← hu_eq, hpower]
    field_simp [hv.ne']
    <;> ring
  have hB : a*(2*r*x) + b*v = B := by
    rw [hv_eq]
    dsimp [b, x]
    field_simp [hc, hd]
    dsimp [d]
    ring
  have hA : a*(p : ℝ) = A := by
    dsimp [a]
    field_simp [Nat.cast_ne_zero.mpr hp.ne']
  have hP : v ^ (-(1/2) : ℝ) = v * v ^ (-(3/2) : ℝ) := by
    rw [show (-(1/2) : ℝ) = 1 + -(3/2) by norm_num, Real.rpow_add hv, Real.rpow_one]
  have hK : v ^ (3/2 : ℝ) * v ^ (-(3/2) : ℝ) = 1 := by
    rw [← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero]
  have hxsum := weighted_sum (x := x) (R := R₂) h₂ ht a b
  have husum := weighted_sum (x := u) (R := R₁) h₁ hs A B
  refine ⟨A*u*deriv F u+B*F u, a*x*deriv G x+b*G x, ?_, ?_, ?_⟩
  · simpa only [u, one_div, one_mul, inv_pow, div_eq_mul_inv] using husum
  · simpa only [x, d, a, b, one_div, one_mul, inv_pow, div_eq_mul_inv, add_sub_assoc] using hxsum
  · change A*u*deriv F u+B*F u = (c/d)^(3/2 : ℝ)*(a*x*deriv G x+b*G x)
    rw [← hv_eq, hG, hG', hP]
    have hcomb : a*x*((-4*r)*(-(1/2) : ℝ)*v^(-(3/2) : ℝ)*F u +
        v*v^(-(3/2) : ℝ)*(deriv F u*((p : ℝ)*(x/v)^(p-1)*(1/v^2)))) +
        b*(v*v^(-(3/2) : ℝ)*F u) =
        v^(-(3/2) : ℝ)*((a*(2*r*x)+b*v)*F u + a*v*deriv F u*
          (x*((p : ℝ)*(x/v)^(p-1)*(1/v^2)))) := by ring
    rw [hcomb, hB, hm, ← mul_assoc, hK, one_mul]
    have hscale : a*v*deriv F u*((p : ℝ)*u/v) = (a*(p : ℝ))*u*deriv F u := by
      field_simp [hv.ne']
      <;> ring
    rw [hscale, hA, add_comm]

end OMA.P_mo_446886

theorem OMA.solution : type_of% @OMA.S_mo_446886.main :=
  OMA.P_mo_446886.weighted_identity
