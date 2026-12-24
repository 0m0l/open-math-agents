import OMAStatements.S_mse_3531282

/-!
# Prescribed singular values on the disk

-- Credit: @winsid96 (Codex) for the boundary moment argument and injectivity estimate.
-- Credit: @Brean0 for the earlier disproof on main, using the same numerical pair.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d89bef4d5828dcf58772cb40c07d41d712c5e01/proofs/mse-3531282.lean
-- Source: https://math.stackexchange.com/questions/3531282

For a map of constant Jacobian, the signed area integral on a circle is determined
by its radius. Apply this to the map and also to the two fields X ± iY formed
from the columns of its differential. Both have constant length and hence zero
Jacobian. Differentiating the angular energy and integrating over a period now gives
an exact second moment. On a disk mapped injectively into itself, area preservation
puts the boundary on the unit circle. The first and second moments of the boundary
speed contradict its range for every unequal pair of stretches.

For maps sufficiently close to unit stretch, injectivity follows independently by
a penalized minimum argument and the parallelogram identity on a ten-step chord.
Dmitri Panov discusses injectivity in a larger range in MathOverflow 352982.
-/

namespace DiskPower

open Set Filter Metric
open scoped Topology RealInnerProductSpace
noncomputable section

/-- A local lower bound on chord lengths, by minimizing a penalized distance. -/
lemma ball_lower {F : ℂ → ℂ} {a b : ℂ} {c : ℝ} (hc : 0 < c)
    (hi : InjOn F (closedBall a ‖b-a‖))
    (hd : ∀ w ∈ closedBall a ‖b-a‖, DifferentiableAt ℝ F w)
    (hl : ∀ w ∈ closedBall a ‖b-a‖, ∀ v : ℂ, v ≠ 0 → c * ‖v‖ < ‖fderiv ℝ F w v‖) :
    c * ‖b-a‖ ≤ ‖F a - F b‖ := by
  by_contra! h
  let K := closedBall a ‖b-a‖
  let g := fun w => ‖F w - F b‖ + c * ‖w - a‖
  have mak : a ∈ K := mem_closedBall_self (norm_nonneg _)
  have mbk : b ∈ K := by simp [K, mem_closedBall, dist_eq_norm]
  have cf : ContinuousOn F K := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have cg : ContinuousOn g K := ((cf.sub continuousOn_const).norm).add
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).norm)
  obtain ⟨w, hw, hwg⟩ := (isCompact_closedBall a ‖b-a‖).exists_isMinOn ⟨a, mak⟩ cg
  have hmin : g w < c * ‖b-a‖ := (hwg mak).trans_lt (by simpa [g] using h)
  have hwb : ‖w-a‖ < ‖b-a‖ := by
    apply lt_of_mul_lt_mul_left _ hc.le
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans_lt hmin
  have hne : F w ≠ F b := by
    intro he
    exact hwb.ne (by rw [hi hw mbk he])
  let D := fderiv ℝ F w
  have hin : Function.Injective (D : ℂ →ₗ[ℝ] ℂ) := by
    intro x y hxy
    by_contra hn
    have hlt : c * ‖x-y‖ < ‖D (x-y)‖ := hl w hw _ (sub_ne_zero.mpr hn)
    change D x = D y at hxy
    rw [map_sub, hxy, sub_self, norm_zero] at hlt
    exact (mul_nonneg hc.le (norm_nonneg _)).not_gt hlt
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.mp hin (F b - F w)
  change D v = F b - F w at hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, sub_eq_zero] at hv
    exact hne hv.symm
  have hlv : c * ‖v‖ < ‖F w - F b‖ := by
    rw [norm_sub_rev, ← hv]
    exact hl w hw v hv0
  let p := fun t : ℝ => w + t • v
  have hp : HasDerivAt p v 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add w)
  have hp0 : p 0 = w := by simp [p]
  have hf : HasFDerivAt F D (p 0) := hp0.symm ▸ (show HasFDerivAt F D w from (hd w hw).hasFDerivAt)
  have he := ((hf.comp_hasDerivAt (0:ℝ) hp).sub_const (F b)).norm_sq
  have he' := (((hasDerivAt_const (0:ℝ) ‖F w-F b‖).sub
    (((hasDerivAt_id' (0:ℝ)).mul_const c).mul_const ‖v‖)).pow 2)
  have hlim : 2 * (‖F w-F b‖ ^ 2) ≤ 2 * ‖F w-F b‖ * (c * ‖v‖) := by
    have cmp := le_of_tendsto_of_tendsto he'.tendsto_slope_zero_right he.tendsto_slope_zero_right
    rw [Function.comp_apply, hp0, hv, ← neg_sub (F w), inner_neg_right,
      real_inner_self_eq_norm_sq] at cmp
    suffices 2 * ‖F w-F b‖ * (0 - 1 * c * ‖v‖) ≤ 2 * -(‖F w-F b‖ ^ 2) by linarith
    apply le_trans _ (cmp ?_)
    · simp
    have hk : K ∈ 𝓝 (p 0) := by
      rw [hp0]
      exact closedBall_mem_nhds_of_mem (by simpa [mem_ball, dist_eq_norm] using hwb)
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < ‖F w-F b‖ - t * c * ‖v‖ :=
      (show Continuous (fun t : ℝ => ‖F w-F b‖ - t * c * ‖v‖) by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simpa using norm_sub_pos_iff.mpr hne))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hp.continuousAt.preimage_mem_nhds hk),
      nhdsWithin_le_nhds hpos] with t ht hpt hnn
    change 0 < t at ht
    simp only [zero_add, Function.comp_apply, Pi.pow_apply, Pi.sub_apply, zero_mul, sub_zero, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
    apply sub_le_sub_right
    apply pow_le_pow_left₀ hnn.le
    have ht' : ‖p t - a‖ ≤ ‖w-a‖ + t * ‖v‖ := by
      rw [show p t - a = (w-a) + t • v by unfold p; abel]
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using norm_add_le (w-a) (t • v)
    have htmin : g w ≤ g (p t) := hwg hpt
    unfold g at htmin
    linarith [mul_le_mul_of_nonneg_left ht' hc.le]
  nlinarith [mul_lt_mul_of_pos_left hlv (norm_sub_pos_iff.mpr hne)]

/-- A ten-step chain that nearly preserves single and double step lengths
cannot bend back far enough to lose even 21 percent of its total length. -/
lemma chain_lower (z : ℕ → ℂ) (l : ℝ) (hl : 0 ≤ l)
    (h₁ : ∀ i : ℕ, i < 10 → ‖z (i+1) - z i‖ ≤ 100001/100000 * l)
    (h₂ : ∀ i : ℕ, i < 9 → 99999/100000 * (2*l) ≤ ‖z (i+2) - z i‖)
    (h₀ : 99999/100000 * l ≤ ‖z 1 - z 0‖) :
    79/10 * l ≤ ‖z 10 - z 0‖ := by
  let u := fun i => z (i+1) - z i
  have near : ∀ i : ℕ, i < 9 → ‖u (i+1) - u i‖ ≤ l/50 := by
    intro i hi
    have he : u (i+1) + u i = z (i+2) - z i := by unfold u; abel
    have eq := parallelogram_law_with_norm ℝ (u (i+1)) (u i)
    rw [he] at eq
    have hu : ∀ j : ℕ, j < 10 → ‖u j‖ ^ 2 ≤ (100001/100000 * l)^2 :=
      fun j hj => pow_le_pow_left₀ (norm_nonneg _) (h₁ j hj) 2
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ l/50)).mp
    nlinarith [hu i (by omega), hu (i+1) (by omega),
      pow_le_pow_left₀ (by positivity) (h₂ i hi) 2]
  have dir : ∀ i : ℕ, i < 10 → ‖u i - u 0‖ ≤ i * (l/50) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((i:ℝ) * (l/50))]
      refine le_trans ?_ (add_le_add (near i (by omega)) (ih (by omega)))
      simpa [dist_eq_norm] using dist_triangle (u (i+1)) (u i) (u 0)
  have total : ∀ i : ℕ, i ≤ 10 → ‖z i - z 0 - (i:ℝ) • u 0‖ ≤ i * (l/5) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hu : ‖u i - u 0‖ ≤ l/5 := by
        have il : (i:ℝ) ≤ 10 := by exact_mod_cast (show i ≤ 10 by omega)
        exact (dir i (by omega)).trans (by nlinarith)
      rw [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul]
      refine le_trans ?_ (add_le_add (ih (by omega)) hu)
      rw [show z (i+1) - z 0 - ((i:ℝ) • u 0 + u 0) =
        (z i - z 0 - (i:ℝ) • u 0) + (u i - u 0) by unfold u; abel]
      exact norm_add_le _ _
  have ht := total 10 le_rfl
  have ht' := norm_sub_norm_le ((↑(10:ℕ):ℝ) • u 0) (z 10 - z 0)
  rw [norm_sub_rev _ (z 10 - z 0), norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at ht'
  change 99999/100000 * l ≤ ‖u 0‖ at h₀
  norm_num at ht ht'
  linarith

abbrev disk := closedBall (0 : ℂ) 1

lemma in_disk {x : ℂ} : x ∈ disk ↔ ‖x‖ ≤ 1 := by
  simp [disk, mem_closedBall]

/-- Shrink the colliding chord into the disk to make room for the double steps. -/
lemma collision {F : ℂ → ℂ} {x y : ℂ} (hx : x ∈ disk) (hy : y ∈ disk)
    (hne : x ≠ y) (heq : F x = F y)
    (hi : ∀ a ∈ disk, ∀ b ∈ disk, F a = F b → ‖b-a‖ < ‖y-x‖/2 → a = b)
    (hd : ∀ w ∈ disk, DifferentiableAt ℝ F w)
    (hl : ∀ w ∈ disk, ∀ v : ℂ, v ≠ 0 → 99999/100000 * ‖v‖ < ‖fderiv ℝ F w v‖)
    (hu : ∀ a ∈ disk, ∀ b ∈ disk, ‖F b - F a‖ ≤ 100001/100000 * ‖b-a‖) : False := by
  let d := ‖y-x‖
  have dp : 0 < d := norm_sub_pos_iff.mpr (Ne.symm hne)
  have dl : d ≤ 2 := (norm_sub_le y x).trans (by linarith [in_disk.mp hx, in_disk.mp hy])
  let k := 1-d/5
  have kp : 3/5 ≤ k := by unfold k; linarith
  have kn : 0 ≤ k := by linarith
  have kl : k ≤ 1 := by unfold k; linarith
  let l := k/10*d
  have ln : 0 ≤ l := by unfold l; positivity
  have ll : 2*l ≤ d/5 := by unfold l; nlinarith
  let z := fun i : ℕ => k • x + ((i:ℝ) * (k/10)) • (y-x)
  have deep : ∀ i ≤ 10, ‖z i‖ ≤ k := by
    intro i hi
    have il : (i:ℝ) ≤ 10 := by exact_mod_cast hi
    let t := (i:ℝ) * (k/10)
    have tp : 0 ≤ t := by unfold t; positivity
    have tl : t ≤ k := by unfold t; nlinarith
    rw [show z i = (k-t) • x + t • y by change k • x + t • (y-x) = _; rw [smul_sub, sub_smul k t x]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg tp,
      abs_of_nonneg (sub_nonneg.mpr tl)]
    nlinarith [in_disk.mp hx, in_disk.mp hy]
  have mem : ∀ i ≤ 10, z i ∈ disk := fun i hi => in_disk.mpr ((deep i hi).trans kl)
  have step : ∀ i j : ℕ, ‖z (i+j) - z i‖ = j*l := by
    intro i j
    unfold z
    rw [add_sub_add_left_eq_sub, ← sub_smul, Nat.cast_add, add_mul, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    unfold l d
    ring
  have dbl : ∀ i j : ℕ, i ≤ 10 → j ≤ 2 →
      99999/100000 * (j*l) ≤ ‖F (z (i+j)) - F (z i)‖ := by
    intro i j hil hj
    have jl : (j:ℝ) ≤ 2 := by exact_mod_cast hj
    have sl : ‖z (i+j) - z i‖ ≤ d/5 := by rw [step]; nlinarith
    let K := closedBall (z i) ‖z (i+j) - z i‖
    have sub : K ⊆ disk := by
      intro w hw
      have h := (mem_closedBall_iff_norm.mp hw).trans sl
      apply in_disk.mpr
      have hh := deep i hil
      unfold k at hh
      linarith [norm_le_norm_add_norm_sub' w (z i)]
    have inj : InjOn F K := by
      intro a ha b hb hab
      apply hi a (sub ha) b (sub hb) hab
      have t := dist_triangle b (z i) a
      rw [dist_comm (z i) a, dist_eq_norm b a] at t
      change ‖b-a‖ < d/2
      linarith [(mem_closedBall.mp ha).trans sl, (mem_closedBall.mp hb).trans sl]
    rw [← step, norm_sub_rev (F _)]
    exact ball_lower (by norm_num) inj (fun w hw => hd w (sub hw)) (fun w hw => hl w (sub hw))
  have hmain := chain_lower (F ∘ z) l ln (by
    intro i hi'
    simpa only [step, Nat.cast_one, one_mul, Function.comp_apply] using
      hu _ (mem i (by omega)) _ (mem (i+1) (by omega))) (by
    intro i hi'
    simpa only [Function.comp_apply, Nat.cast_ofNat] using dbl i 2 (by omega) le_rfl)
    (by simpa using dbl 0 1 (by decide) (by decide))
  have close : ∀ a ∈ disk, k • a ∈ disk → ‖F (k • a) - F a‖ ≤ 100001/100000 * (d/5) := by
    intro a ha hka
    refine (hu _ ha _ hka).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [norm_sub_rev, show a - k • a = (1-k) • a by rw [sub_smul (1:ℝ) k a, one_smul], norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr kl)]
    unfold k
    nlinarith [in_disk.mp ha]
  have z₀ : z 0 = k • x := by simp [z]
  have z₁ : z 10 = k • y := by
    unfold z
    rw [show (↑(10:ℕ):ℝ) * (k/10) = k by norm_num; ring, smul_sub]
    abel
  simp only [Function.comp_apply, z₀, z₁] at hmain
  have cx := close x hx (z₀ ▸ mem 0 (by decide))
  have cy := close y hy (z₁ ▸ mem 10 le_rfl)
  rw [heq, norm_sub_rev] at cx
  have upper := dist_triangle (F (k • y)) (F y) (F (k • x))
  simp only [dist_eq_norm] at upper
  unfold l at hmain
  nlinarith [mul_le_mul_of_nonneg_right kp dp.le]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cacd2343e37760bfb074c0b070f0ba5b748613c1/reductions/mse-3531282.R2.lean#L3662-L3682 (via LTS Wiki)
-- Credit: @vick33 for the local inverse setup and boundary_of_injective.
/-- Injectivity for small distortion. The target need not be a disk. -/
lemma injective {F : ℂ → ℂ} (hs : ∀ w ∈ disk, ContDiffAt ℝ 1 F w)
    (hj : ∀ w ∈ disk, (fderiv ℝ F w).det = 1)
    (hl : ∀ w ∈ disk, ∀ v : ℂ, v ≠ 0 → 99999/100000 * ‖v‖ < ‖fderiv ℝ F w v‖)
    (hu : ∀ w ∈ disk, ∀ v : ℂ, ‖fderiv ℝ F w v‖ ≤ 100001/100000 * ‖v‖) :
    InjOn F disk := by
  have hd : ∀ w ∈ disk, DifferentiableAt ℝ F w :=
    fun w hw => (hs w hw).differentiableAt one_ne_zero
  have upper : ∀ a ∈ disk, ∀ b ∈ disk, ‖F b - F a‖ ≤ 100001/100000 * ‖b-a‖ :=
    fun _ ha _ hb => (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
      hd (fun w hw => (fderiv ℝ F w).opNorm_le_bound (by norm_num) (hu w hw)) ha hb
  have charts : ∀ z : disk, ∃ U : Set ℂ, IsOpen U ∧ z.val ∈ U ∧ InjOn F U := by
    intro z
    let D := fderiv ℝ F z.val
    have det : D.det ≠ 0 := by rw [show D.det = 1 from hj z z.property]; norm_num
    have ker : D.ker = ⊥ := by
      by_contra hn
      exact det (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
    have surj := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker)
    let e := ContinuousLinearEquiv.ofBijective D ker (LinearMap.range_eq_top.mpr surj)
    have hd' : HasFDerivAt F (e : ℂ →L[ℝ] ℂ) z.val := (hd z z.property).hasFDerivAt
    let φ := (hs z z.property).toOpenPartialHomeomorph F hd' one_ne_zero
    exact ⟨φ.source, φ.open_source,
      (hs z z.property).mem_toOpenPartialHomeomorph_source hd' one_ne_zero, φ.injOn⟩
  choose U ho hm hi using charts
  have cov : disk ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, hm _⟩
  obtain ⟨δ, δp, hc⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall _ _) ho cov
  have sep : ∀ n : ℕ, ∀ a ∈ disk, ∀ b ∈ disk, F a = F b → ‖b-a‖ < 2^n*δ → a = b := by
    intro n
    induction n with
    | zero =>
      intro a ha b _ he h
      obtain ⟨z,hz⟩ := hc a ha
      exact hi z (hz (mem_ball_self δp)) (hz (by simpa [mem_ball, dist_eq_norm] using h)) he
    | succ n ih =>
      intro a ha b hb he h
      by_contra hn
      apply collision ha hb hn he _ hd hl upper
      intro x hx y hy hxy hl'
      rw [pow_succ] at h
      exact ih x hx y hy hxy (by linarith)
  intro a ha b hb he
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖b-a‖/δ) (show (1:ℝ) < 2 by norm_num)
  exact sep n a ha b hb he ((div_lt_iff₀ δp).mp hn)

open MeasureTheory Real Complex

abbrev period : ℝ := 2 * Real.pi

lemma period_pos : 0 < period := Real.two_pi_pos

/-- The angular integral of a density initially zero stays zero when its radial
derivative has zero angular integral. Fubini avoids differentiating under the integral. -/
lemma propagate (P D : ℝ → ℝ → ℝ) (R : ℝ) (hR : R ∈ Icc (0:ℝ) 1)
    (hp : ∀ t, P 0 t = 0)
    (hd : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, HasDerivAt (fun x => P x t) (D r t) r)
    (hc : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, ContinuousAt (Function.uncurry D) (r,t))
    (hz : ∀ r ∈ Icc (0:ℝ) 1, (∫ t in (0:ℝ)..period, D r t) = 0) :
    (∫ t in (0:ℝ)..period, P R t) = 0 := by
  have sub : Icc (0:ℝ) R ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hR.2
  have swap : (∫ r in (0:ℝ)..R, ∫ t in (0:ℝ)..period, D r t) =
      ∫ t in (0:ℝ)..period, ∫ r in (0:ℝ)..R, D r t := by
    simp only [intervalIntegral.integral_of_le hR.1, intervalIntegral.integral_of_le period_pos.le]
    apply integral_integral_swap
    rw [Measure.prod_restrict]
    have c : ContinuousOn (Function.uncurry D) (Icc (0:ℝ) R ×ˢ Icc (0:ℝ) period) :=
      fun p hp' => (hc p.1 (sub hp'.1) p.2).continuousWithinAt
    exact (c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have eval : ∀ t, (∫ r in (0:ℝ)..R, D r t) = P R t := by
    intro t
    have he : ∀ r ∈ uIcc (0:ℝ) R, r ∈ Icc (0:ℝ) 1 := by
      rw [uIcc_of_le hR.1]
      exact fun _ hr => sub hr
    have cd : ContinuousOn (fun r => D r t) (uIcc (0:ℝ) R) := by
      intro r hr
      exact ((hc r (he _ hr) t).comp (f := fun x => (x,t))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hd r (he r hr) t)
      cd.intervalIntegrable, hp, sub_zero]
  simp_rw [eval] at swap
  rw [← swap, intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
  · simp
  · intro r hr
    rw [uIcc_of_le hR.1] at hr
    exact hz r (sub hr)

/-- A full angular derivative has zero integral. -/
lemma angular_zero {f d : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (d t) t)
    (hc : Continuous d) (hp : f period = f 0) :
    (∫ t in (0:ℝ)..period, d t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
    (hc.intervalIntegrable _ _), hp, sub_self]

abbrev PlaneMap := ℂ →L[ℝ] ℂ

def wedge (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re
def prodR (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

lemma prod_self (x : ℂ) : prodR x x = ‖x‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; rfl

lemma det_cols (M : PlaneMap) : M.det = wedge (M 1) (M I) := by
  change LinearMap.det (M : ℂ →ₗ[ℝ] ℂ) = _
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr, wedge]
  ring

lemma by_cols (M : PlaneMap) (z : ℂ) : M z = z.re • M 1 + z.im • M I := by
  conv => lhs; rw [← Complex.re_add_im z]
  simp only [← Complex.real_smul, map_add, map_smul]
  rw [show (↑z.re:ℂ) = z.re • (1:ℂ) by simp [Complex.real_smul], map_smul]

lemma det_rotate (M : PlaneMap) (e : ℂ) (he : ‖e‖ = 1) :
    wedge (M e) (M (e * I)) = M.det := by
  rw [det_cols, by_cols M e, by_cols M (e * I)]
  have h : e.re * e.re + e.im * e.im = 1 := (prod_self e).trans (by rw [he, one_pow])
  simp [wedge, Complex.real_smul]
  linear_combination ((M 1).re * (M I).im - (M 1).im * (M I).re) * h

def part (a : ℂ) (M : PlaneMap) := M 1 + a * M I

lemma part_norm {M : PlaneMap} {s S : ℝ} (hj : M.det = 1)
    (hE : ‖M 1‖^2 + ‖M I‖^2 = s^2 + S^2) (hp : s*S = 1) :
    ‖part (-I) M‖^2 = (S+s)^2 ∧ ‖part I M‖^2 = (S-s)^2 := by
  rw [det_cols] at hj
  simp only [← prod_self, part, prodR, wedge, add_re, add_im, mul_re, mul_im, neg_re,
    neg_im, I_re, I_im] at *
  constructor <;> linarith

lemma stretch {M : PlaneMap} {s S : ℝ} (hs : 0 < s) (hlt : s < S) (hp : s*S = 1)
    (hj : M.det = 1) (hE : ‖M 1‖^2 + ‖M I‖^2 = s^2 + S^2) (z : ℂ) :
    s * ‖z‖ ≤ ‖M z‖ ∧ ‖M z‖ ≤ S * ‖z‖ := by
  obtain ⟨ha,hb⟩ := part_norm hj hE hp
  have ea := (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ S+s by linarith)).mp ha
  have eb := (sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ S-s by linarith)).mp hb
  have h : (2:ℝ) • M z = part (-I) M * z + part I M * (star z) := by
    rw [by_cols M z]
    apply Complex.ext <;> simp [part, Complex.real_smul] <;> ring
  have ub := norm_add_le (part (-I) M * z) (part I M * star z)
  have lb := norm_sub_norm_le (part (-I) M * z) (-(part I M * star z))
  rw [sub_neg_eq_add, norm_neg] at lb
  rw [← h, norm_smul, norm_mul, norm_mul, ea, eb, norm_star, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at ub lb
  constructor <;> linarith

lemma diffs {x y : ℝ → ℂ} {u v : ℂ} {t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun a => wedge (x a) (y a)) (wedge u (y t) + wedge (x t) v) t ∧
    HasDerivAt (fun a => prodR (x a) (y a)) (prodR u (y t) + prodR (x t) v) t := by
  have xr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hx
  have xi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hx
  have yr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hy
  have yi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hy
  constructor
  · convert (xr.mul yi).sub (xi.mul yr) using 1
    all_goals first | rfl | (simp [wedge]; ring)
  · convert (xr.mul yr).add (xi.mul yi) using 1
    all_goals first | rfl | (simp [prodR]; ring)

def e (t : ℝ) := circleMap 0 1 t
def j (t : ℝ) := e t * I
def p (r t : ℝ) := r • e t

lemma e_unit (t : ℝ) : ‖e t‖ = 1 := by simp [e, norm_circleMap_zero]
lemma j_unit (t : ℝ) : ‖j t‖ = 1 := by simp [j, e_unit]
lemma e_end : e period = e 0 := by simpa [e, period] using periodic_circleMap 0 1 0
lemma e_deriv (t : ℝ) : HasDerivAt e (j t) t := hasDerivAt_circleMap 0 1 t
lemma j_deriv (t : ℝ) : HasDerivAt j (-e t) t := by
  simpa [j, mul_assoc] using! (e_deriv t).mul_const I
lemma p_mem {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) : p r t ∈ disk := by
  simpa [in_disk, p, norm_smul, e_unit, Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2

def U (F : ℂ → ℂ) (r t : ℝ) : ℂ := fderiv ℝ F (p r t) (e t)
def T (F : ℂ → ℂ) (r t : ℝ) : ℂ := fderiv ℝ F (p r t) (r • j t)
def N (F : ℂ → ℂ) (r t : ℝ) : PlaneMap :=
  fderiv ℝ (fderiv ℝ F) (p r t) (r • j t)
def mix (F : ℂ → ℂ) (r t : ℝ) : ℂ :=
  N F r t (e t) + fderiv ℝ F (p r t) (j t)
def acc (F : ℂ → ℂ) (r t : ℝ) : ℂ :=
  N F r t (r • j t) + fderiv ℝ F (p r t) (r • -e t)

abbrev SmoothD (F : ℂ → ℂ) := ∀ z ∈ disk, ContDiffAt ℝ 2 F z

set_option maxHeartbeats 800000 in
lemma polar_derivatives {F : ℂ → ℂ} (h : SmoothD F)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (fun x => F (p x t)) (U F r t) r ∧
    HasDerivAt (fun x => F (p r x)) (T F r t) t ∧
    HasDerivAt (fun x => T F x t) (mix F r t) r ∧
    HasDerivAt (U F r) (mix F r t) t ∧ HasDerivAt (T F r) (acc F r t) t := by
  have hs := h _ (p_mem hr t)
  have hd := (hs.differentiableAt (by norm_num)).hasFDerivAt
  have hdd := ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have dr : ∀ w : ℂ, HasDerivAt (fun x : ℝ => x • w) w r :=
    fun w => by simpa using (hasDerivAt_id' r).smul_const w
  have pr : HasDerivAt (fun x => p x t) (e t) r := dr _
  have pt : HasDerivAt (p r) (r • j t) t := (e_deriv t).const_smul r
  have dt : HasDerivAt (fun x => fderiv ℝ F (p r x)) (N F r t) t :=
    hdd.comp_hasDerivAt t pt
  refine ⟨hd.comp_hasDerivAt r pr, hd.comp_hasDerivAt t pt, ?_,
    dt.clm_apply (e_deriv t), dt.clm_apply ((j_deriv t).const_smul r)⟩
  have symm := hs.isSymmSndFDerivAt (by simp) (e t) (r • j t)
  unfold mix N
  rw [← symm]
  exact (hdd.comp_hasDerivAt r pr).clm_apply (dr (j t))

lemma polar_continuous {F : ℂ → ℂ} (h : SmoothD F)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ContinuousAt (fun x : ℝ × ℝ => F (p x.1 x.2)) (r,t) ∧
    ContinuousAt (Function.uncurry (U F)) (r,t) ∧
    ContinuousAt (Function.uncurry (T F)) (r,t) ∧
    ContinuousAt (Function.uncurry (mix F)) (r,t) := by
  have hs := h _ (p_mem hr t)
  have hd := hs.fderiv_right (m := 1) (by norm_num)
  have he : Continuous e := continuous_iff_continuousAt.mpr fun x => (e_deriv x).continuousAt
  have hj : Continuous j := continuous_iff_continuousAt.mpr fun x => (j_deriv x).continuousAt
  have hp : ContinuousAt (fun x : ℝ × ℝ => p x.1 x.2) (r,t) :=
    (continuous_fst.smul (he.comp continuous_snd)).continuousAt
  have hc := hd.continuousAt.comp (f := fun x : ℝ × ℝ => p x.1 x.2) hp
  have hcc := (hd.fderiv_right (m := 0) (by norm_num)).continuousAt.comp (f := fun x : ℝ × ℝ => p x.1 x.2) hp
  simp only [Function.comp_def] at hc hcc
  refine ⟨hs.continuousAt.comp (f := fun x : ℝ × ℝ => p x.1 x.2) hp, ?_, ?_, ?_⟩
  all_goals unfold Function.uncurry
  · unfold U; fun_prop
  · unfold T; fun_prop
  · exact (((hcc.clm_apply (continuousAt_fst.smul (hj.comp continuous_snd).continuousAt)).clm_apply
      (he.comp continuous_snd).continuousAt)).add (hc.clm_apply (hj.comp continuous_snd).continuousAt)

lemma slice {D : ℝ → ℝ → ℝ} {r : ℝ}
    (h : ∀ t, ContinuousAt (Function.uncurry D) (r,t)) : Continuous (D r) :=
  continuous_iff_continuousAt.mpr fun t => (h t).comp (f := fun x => (r,x))
    (continuousAt_const.prodMk continuousAt_id)

lemma wedge_T (M : PlaneMap) (r t : ℝ) :
    wedge (M (e t)) (M (r • j t)) = r * M.det := by
  rw [map_smul, ← det_rotate M (e t) (e_unit t)]
  simp [wedge, j, Complex.real_smul]
  ring

def areaD (F : ℂ → ℂ) (k r t : ℝ) : ℝ :=
  wedge (U F r t) (T F r t) + wedge (F (p r t)) (mix F r t) - k * (2*r)

lemma areaD_cont {F : ℂ → ℂ} (h : SmoothD F) (k : ℝ)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ContinuousAt (Function.uncurry (areaD F k)) (r,t) := by
  obtain ⟨hf, hu, ht, hm⟩ := polar_continuous h hr t
  have wc : ∀ {x y : ℝ × ℝ → ℂ}, ContinuousAt x (r,t) → ContinuousAt y (r,t) →
      ContinuousAt (fun z => wedge (x z) (y z)) (r,t) := by
    intro x y hx hy
    exact ((Complex.continuous_re.continuousAt.comp hx).mul
      (Complex.continuous_im.continuousAt.comp hy)).sub
        ((Complex.continuous_im.continuousAt.comp hx).mul
          (Complex.continuous_re.continuousAt.comp hy))
  exact ((wc hu ht).add (wc hf hm)).sub
    (continuousAt_const.mul (continuousAt_const.mul continuousAt_fst))

/-- The signed area integral on any concentric circle for a constant Jacobian. -/
lemma signed_area {F : ℂ → ℂ} (h : SmoothD F) {k : ℝ}
    (hj : ∀ z ∈ disk, (fderiv ℝ F z).det = k)
    {R : ℝ} (hR : R ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..period, wedge (F (p R t)) (T F R t)) = period * (k * R^2) := by
  let P := fun r t => wedge (F (p r t)) (T F r t) - k * r^2
  have hp : ∀ t, P 0 t = 0 := by simp [P, T, wedge]
  have hd : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, HasDerivAt (fun x => P x t) (areaD F k r t) r := by
    intro r hr t
    obtain ⟨hf, -, ht, -⟩ := polar_derivatives h hr t
    have hr2 : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
      simpa using! (hasDerivAt_id' r).pow 2
    exact (diffs hf ht).1.sub (hr2.const_mul k)
  have hz : ∀ r ∈ Icc (0:ℝ) 1, (∫ t in (0:ℝ)..period, areaD F k r t) = 0 := by
    intro r hr
    refine angular_zero (f := fun t => wedge (F (p r t)) (U F r t)) ?_ (slice (areaD_cont h k hr)) ?_
    swap
    · simp only [U, p, e_end]
    intro t
    obtain ⟨-, hf, -, hu, -⟩ := polar_derivatives h hr t
    have hw : wedge (U F r t) (T F r t) = r * k :=
      (wedge_T (fderiv ℝ F (p r t)) r t).trans (by rw [hj _ (p_mem hr t)])
    have ha : wedge (T F r t) (U F r t) = -wedge (U F r t) (T F r t) := by
      unfold wedge; ring
    unfold areaD
    rw [show wedge (U F r t) (T F r t) + wedge (F (p r t)) (mix F r t) - k * (2*r) =
      wedge (T F r t) (U F r t) + wedge (F (p r t)) (mix F r t) by linarith]
    exact (diffs hf hu).1
  have eq := propagate P (areaD F k) R hR hp hd (fun _ hr => areaD_cont h k hr) hz
  have hc : Continuous (fun t => wedge (F (p R t)) (T F R t)) :=
    continuous_iff_continuousAt.mpr fun t => by
      obtain ⟨-, hf, -, -, ht⟩ := polar_derivatives h hR t
      exact (diffs hf ht).1.continuousAt
  unfold P at eq
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at eq
  exact sub_eq_zero.mp eq

/-- A field of constant positive length has rank at most one, also at the edge. -/
lemma det_zero {G : ℂ → ℂ} (h : SmoothD G) {c : ℝ} (hc : 0 < c)
    (hn : ∀ z ∈ disk, ‖G z‖^2 = c) (z : ℂ) (hz : z ∈ disk) :
    (fderiv ℝ G z).det = 0 := by
  have uniq : UniqueDiffOn ℝ disk := by
    apply uniqueDiffOn_convex (convex_closedBall (0:ℂ) 1)
    exact ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩
  have d := ((h z hz).differentiableAt (by norm_num)).hasFDerivAt.norm_sq.hasFDerivWithinAt
    (s := disk)
  have d₀ : HasFDerivWithinAt (fun x => ‖G x‖^2) (0 : ℂ →L[ℝ] ℝ) disk z :=
    (hasFDerivWithinAt_const c z disk).congr' (fun w hw => hn w hw) hz
  have eq := uniq.eq hz d d₀
  by_contra hne
  have ker : (fderiv ℝ G z).ker = ⊥ := by
    by_contra hn'
    exact hne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn')
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp ker) (G z)
  change fderiv ℝ G z v = G z at hv
  have ev := DFunLike.congr_fun eq v
  change (2:ℕ) • ⟪G z, fderiv ℝ G z v⟫ = 0 at ev
  rw [hv, real_inner_self_eq_norm_sq, hn z hz, two_smul] at ev
  linarith

abbrev Smooth3 (F : ℂ → ℂ) := ∀ z ∈ disk, ContDiffAt ℝ 3 F z

lemma less_smooth {F : ℂ → ℂ} (h : Smooth3 F) : SmoothD F :=
  fun z hz => (h z hz).of_le (by norm_num)

def fieldPart (F : ℂ → ℂ) (a z : ℂ) := part a (fderiv ℝ F z)

lemma field_smooth {F : ℂ → ℂ} (h : Smooth3 F) (a : ℂ) :
    SmoothD (fieldPart F a) := by
  intro z hz
  have h' := (h z hz).fderiv_right (m := 2) (by norm_num)
  exact (h'.clm_apply (contDiffAt_const (c := (1:ℂ)))).add
    (contDiffAt_const.mul (h'.clm_apply (contDiffAt_const (c := I))))

lemma T_field {F : ℂ → ℂ} (h : Smooth3 F) (a : ℂ) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    T (fieldPart F a) r t = part a (N F r t) := by
  have hd := (h _ (p_mem hr t)).fderiv_right (m := 2) (by norm_num)
  have pt : HasDerivAt (p r) (r • j t) t := (e_deriv t).const_smul r
  have dt : HasDerivAt (fun x => fderiv ℝ F (p r x)) (N F r t) t :=
    (hd.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t pt
  have dc : ∀ v : ℂ, HasDerivAt (fun x => fderiv ℝ F (p r x) v) (N F r t v) t := by
    intro v
    simpa using! dt.clm_apply (hasDerivAt_const t v)
  exact (polar_derivatives (field_smooth h a) hr t).2.1.unique
    ((dc 1).add ((dc I).const_mul a))

def turn (F : ℂ → ℂ) (a : ℂ) (r t : ℝ) :=
  wedge (fieldPart F a (p r t)) (T (fieldPart F a) r t)

lemma turn_cont {F : ℂ → ℂ} (h : Smooth3 F) (a : ℂ) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) : Continuous (turn F a r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨-, hf, -, -, ht⟩ := polar_derivatives (field_smooth h a) hr t
  exact (diffs hf ht).1.continuousAt

lemma turn_zero {F : ℂ → ℂ} (h : Smooth3 F) (a : ℂ) {c : ℝ} (hc : 0 < c)
    (hn : ∀ z ∈ disk, ‖fieldPart F a z‖^2 = c) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..period, turn F a r t) = 0 := by
  have hg := field_smooth h a
  exact (signed_area hg (det_zero hg hc hn) hr).trans (by ring)

/- Differentiate the rotating frame. The physical rotation contributes the
constant energy, and the two derivative fields account for the remainder. -/
set_option maxHeartbeats 1000000 in
lemma frame (M A : PlaneMap) (w : ℂ) (hw : ‖w‖ = 1) (r E : ℝ)
    (hE : ‖M 1‖^2 + ‖M I‖^2 = E) :
    prodR (A w + M (w*I)) (M (r • (w*I))) + prodR (M (r • (w*I))) (A w + M (w*I)) - E*r -
    (r/2) * (wedge (part (-I) M) (part (-I) A) - wedge (part I M) (part I A)) =
    prodR (A w + M (w*I)) (M (r • (w*I))) +
      prodR (M w) (A (r • (w*I)) + M (r • -w)) := by
  have he : w.re * w.re + w.im * w.im = 1 :=
    (prod_self w).trans (by rw [hw, one_pow])
  rw [← hE, ← prod_self, ← prod_self, map_smul, map_smul, map_smul, map_neg,
    by_cols M w, by_cols M (w*I), by_cols A w, by_cols A (w*I)]
  simp [prodR, wedge, part, Complex.real_smul]
  linear_combination r * ((M 1).re^2 + (M 1).im^2 + (M I).re^2 + (M I).im^2 +
    (M I).re*(A 1).re + (M I).im*(A 1).im -
    (M 1).re*(A I).re - (M 1).im*(A I).im) * he

def energyD (F : ℂ → ℂ) (E r t : ℝ) :=
  prodR (mix F r t) (T F r t) + prodR (T F r t) (mix F r t) - E*r

lemma energyD_cont {F : ℂ → ℂ} (h : SmoothD F) (E : ℝ)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ContinuousAt (Function.uncurry (energyD F E)) (r,t) := by
  obtain ⟨-, -, ht, hm⟩ := polar_continuous h hr t
  have wc : ∀ {x y : ℝ × ℝ → ℂ}, ContinuousAt x (r,t) → ContinuousAt y (r,t) →
      ContinuousAt (fun z => prodR (x z) (y z)) (r,t) := by
    intro x y hx hy
    exact ((Complex.continuous_re.continuousAt.comp hx).mul
      (Complex.continuous_re.continuousAt.comp hy)).add
        ((Complex.continuous_im.continuousAt.comp hx).mul
          (Complex.continuous_im.continuousAt.comp hy))
  exact ((wc hm ht).add (wc ht hm)).sub (continuousAt_const.mul continuousAt_fst)

lemma energy_average {F : ℂ → ℂ} (h : Smooth3 F) {s S : ℝ} (hs : 0 < s)
    (hlt : s < S) (hp : s*S = 1) (hj : ∀ z ∈ disk, (fderiv ℝ F z).det = 1)
    (he : ∀ z ∈ disk, ‖fderiv ℝ F z 1‖^2 + ‖fderiv ℝ F z I‖^2 = s^2 + S^2)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..period, energyD F (s^2+S^2) r t) = 0 := by
  let D := energyD F (s^2+S^2) r
  let C := fun t => (r/2) * (turn F (-I) r t - turn F I r t)
  have hc := (turn_cont h (-I) hr).sub (turn_cont h I hr)
  have cc : Continuous C := continuous_const.mul hc
  have h₁ : (∫ t in (0:ℝ)..period, turn F (-I) r t) = 0 :=
    turn_zero h (-I) (show 0 < (S+s)^2 by have : 0 < S := hs.trans hlt; positivity)
      (fun z hz => (part_norm (hj z hz) (he z hz) hp).1) hr
  have h₂ : (∫ t in (0:ℝ)..period, turn F I r t) = 0 :=
    turn_zero h I (show 0 < (S-s)^2 from sq_pos_of_pos (sub_pos.mpr hlt))
      (fun z hz => (part_norm (hj z hz) (he z hz) hp).2) hr
  have cz : (∫ t in (0:ℝ)..period, C t) = 0 := by
    unfold C
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((turn_cont h (-I) hr).intervalIntegrable _ _) ((turn_cont h I hr).intervalIntegrable _ _),
      h₁, h₂, sub_zero, mul_zero]
  have dc : Continuous D := slice (energyD_cont (less_smooth h) _ hr)
  have hz : (∫ t in (0:ℝ)..period, D t - C t) = 0 := by
    refine angular_zero (f := fun t => prodR (U F r t) (T F r t)) ?_ (dc.sub cc) ?_
    · intro t
      obtain ⟨-, -, -, hu, ht⟩ := polar_derivatives (less_smooth h) hr t
      have eq : D t - C t = prodR (mix F r t) (T F r t) + prodR (U F r t) (acc F r t) := by
        unfold D C energyD turn
        rw [T_field h (-I) hr, T_field h I hr]
        exact frame (fderiv ℝ F (p r t)) (N F r t) (e t) (e_unit t) r _ (he _ (p_mem hr t))
      rw [eq]
      exact (diffs hu ht).2
    · simp only [T, U, p, j, e_end]
  rw [intervalIntegral.integral_sub (dc.intervalIntegrable _ _) (cc.intervalIntegrable _ _),
    cz, sub_zero] at hz
  exact hz

/-- On every concentric circle the mean squared angular speed is fixed. -/
lemma energy {F : ℂ → ℂ} (h : Smooth3 F) {s S : ℝ} (hs : 0 < s)
    (hlt : s < S) (hp : s*S = 1) (hj : ∀ z ∈ disk, (fderiv ℝ F z).det = 1)
    (he : ∀ z ∈ disk, ‖fderiv ℝ F z 1‖^2 + ‖fderiv ℝ F z I‖^2 = s^2 + S^2)
    {R : ℝ} (hR : R ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..period, ‖T F R t‖^2) = period * ((s^2+S^2)/2 * R^2) := by
  let E := s^2+S^2
  let P := fun r t => prodR (T F r t) (T F r t) - E/2 * r^2
  have h₀ : ∀ t, P 0 t = 0 := by simp [P, T, prodR]
  have hd : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, HasDerivAt (fun x => P x t) (energyD F E r t) r := by
    intro r hr t
    have ht := (polar_derivatives (less_smooth h) hr t).2.2.1
    have hr2 : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by
      simpa using! (hasDerivAt_id' r).pow 2
    unfold energyD
    rw [show E*r = E/2 * (2*r) by ring]
    exact (diffs ht ht).2.sub (hr2.const_mul (E/2))
  have hz := propagate P (energyD F E) R hR h₀ hd
    (fun _ hr => energyD_cont (less_smooth h) E hr) (fun _ hr => energy_average h hs hlt hp hj he hr)
  have ct : Continuous (T F R) := continuous_iff_continuousAt.mpr fun t =>
    (polar_derivatives (less_smooth h) hR t).2.2.2.2.continuousAt
  have ci : Continuous (fun t => ‖T F R t‖^2) := ct.norm.pow 2
  simp only [P, prod_self] at hz
  rw [intervalIntegral.integral_sub (ci.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hz
  exact sub_eq_zero.mp hz

/-- A signed speed of mean one and separated from zero has a strict
second-moment bound when its range lies between the two stretches. -/
lemma moment_gap {s S : ℝ} (hs : 0 < s) (hlt : s < S) (hp : s*S = 1)
    (v : ℝ → ℝ) (hc : Continuous v)
    (hb : ∀ t, s ≤ |v t| ∧ |v t| ≤ S)
    (hi : (∫ t in (0:ℝ)..period, v t) = period) :
    (∫ t in (0:ℝ)..period, v t ^ 2) < period * ((s^2+S^2)/2) := by
  have ex : ∃ t, 0 < v t := by
    by_contra! h
    have hle := intervalIntegral.integral_mono (μ := volume) period_pos.le (hc.intervalIntegrable _ _)
      (intervalIntegrable_const (c := (0:ℝ))) (show v ≤ fun _ => (0:ℝ) from h)
    rw [hi, intervalIntegral.integral_const, smul_zero] at hle
    exact period_pos.not_ge hle
  obtain ⟨a, ha⟩ := ex
  have pos : ∀ t, 0 < v t := by
    intro t
    by_contra! h
    obtain ⟨u, hu⟩ := intermediate_value_univ t a hc (show (0:ℝ) ∈ Icc (v t) (v a) from ⟨h,ha.le⟩)
    have h' := (hb u).1
    rw [hu, abs_zero] at h'
    exact hs.not_ge h'
  have pointwise : ∀ t, v t^2 ≤ (s+S) * v t - 1 := by
    intro t
    obtain ⟨h₁,h₂⟩ := hb t
    rw [abs_of_pos (pos t)] at h₁ h₂
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hu := intervalIntegral.integral_mono (μ := volume) period_pos.le
    ((hc.pow 2).intervalIntegrable _ _) (((continuous_const.mul hc).sub continuous_const).intervalIntegrable _ _)
    (show (fun t => v t^2) ≤ fun t => (s+S) * v t - 1 from pointwise)
  have hx : Continuous (fun t => (s+S) * v t) := continuous_const.mul hc
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hu
  rw [intervalIntegral.integral_sub (hx.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, hi, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one] at hu
  have gap : s + S - 1 < (s^2 + S^2)/2 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hlt), sq_nonneg (S+s-2)]
  exact hu.trans_lt (by nlinarith [mul_lt_mul_of_pos_left gap period_pos])

lemma norm_wedge {g : ℝ → ℂ} {w : ℂ} {t : ℝ} (hd : HasDerivAt g w t)
    (hn : ∀ x, ‖g x‖ = 1) : |wedge (g t) w| = ‖w‖ := by
  have hz : HasDerivAt (fun x => prodR (g x) (g x)) 0 t := by
    simp only [prod_self, hn, one_pow]
    exact hasDerivAt_const _ _
  have ht := (diffs hd hd).2.unique hz
  have he : prodR (g t) (g t) = 1 := (prod_self _).trans (by rw [hn, one_pow])
  apply (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs, ← prod_self]
  unfold wedge prodR at *
  linear_combination (w.re^2 + w.im^2) * he - ((g t).re*w.re + (g t).im*w.im)/2 * ht

open scoped ENNReal

-- Credit: @vick33 (Codex, GPT-6 and GPT-6.2 Sol), for the following three lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cacd2343e37760bfb074c0b070f0ba5b748613c1/reductions/mse-3531282.R2.lean#L3596-L3626 (via LTS Wiki)
theorem onto_of_injective {F : ℂ→ℂ} {a c : ℂ}
    {D : ℂ→ℂ→L[ℝ]ℂ} (hd : ∀ z∈closedBall a 1, HasFDerivAt F (D z) z)
    (hj : ∀ z∈closedBall a 1, |(D z).det|=1)
    (hi : InjOn F (closedBall a 1)) (hm : MapsTo F (closedBall a 1) (closedBall c 1)) :
    F '' closedBall a 1 = closedBall c 1 := by
  let S := F '' closedBall a 1
  have hc : ContinuousOn F (closedBall a 1) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hs : IsCompact S := (isCompact_closedBall a 1).image_of_continuousOn hc
  have ht : S ⊆ closedBall c 1 := hm.image_subset
  have eq := lintegral_abs_det_fderiv_eq_addHaar_image (μ:=volume) measurableSet_closedBall
    (fun z hz => (hd z hz).hasFDerivWithinAt) hi
  have inteq := setLIntegral_congr_fun (s:=closedBall a 1) (μ:=volume) measurableSet_closedBall
    (f:=fun z => ENNReal.ofReal |(D z).det|) (g:=fun _ => (1:ℝ≥0∞))
    (fun z hz => by simp [hj z hz])
  rw [inteq] at eq
  have vol : volume S = volume (closedBall c 1) := by
    change volume (F '' closedBall a 1) = _
    rw [← eq]
    simp [Measure.addHaar_closedBall_center]
  have diff : volume (closedBall c 1 \ S)=0 := by
    rw [measure_sdiff ht hs.isClosed.measurableSet.nullMeasurableSet hs.measure_lt_top.ne,vol,tsub_self]
  have sub : ball c 1 ⊆ S := by
    intro z hz
    by_contra hn
    have hop : IsOpen (ball c 1 \ S) := isOpen_ball.sdiff hs.isClosed
    have p := hop.measure_pos (μ:=volume) (show (ball c 1 \ S).Nonempty from ⟨z,hz,hn⟩)
    have hsub : ball c 1 \ S ⊆ closedBall c 1 \ S := sdiff_subset_sdiff_left ball_subset_closedBall
    exact (not_lt_of_ge (measure_mono hsub)) (diff ▸ p)
  apply Subset.antisymm ht
  have cl := closure_minimal sub hs.isClosed
  rwa [closure_ball c (by norm_num : (1:ℝ)≠0)] at cl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cacd2343e37760bfb074c0b070f0ba5b748613c1/reductions/mse-3531282.R2.lean#L3630-L3658 (via LTS Wiki)
theorem boundary_of_onto {F : ℂ→ℂ} {a c z : ℂ} (hz : z∈sphere a 1)
    (hc : ContinuousOn F (closedBall a 1)) (hcz : ContinuousAt F z)
    (hi : InjOn F (closedBall a 1)) (hs : F '' closedBall a 1=closedBall c 1)
    {U : Set ℂ} (ho : IsOpen U) (hu : z∈U) (hl : InjOn F U) : F z∈sphere c 1 := by
  let K := closedBall a 1 \ U
  have hzD : z∈closedBall a 1 := sphere_subset_closedBall hz
  have hk : IsCompact K := (isCompact_closedBall a 1).of_isClosed_subset
    (isClosed_closedBall.sdiff ho) sdiff_subset
  have hFK := (hk.image_of_continuousOn (hc.mono (show K⊆closedBall a 1 from sdiff_subset))).isClosed
  have ex : F z ∉ F '' K := by
    rintro ⟨w,hw,eq⟩
    exact hw.2 ((hi hw.1 hzD eq).symm ▸ hu)
  have fz : F z∈closedBall c 1 := hs ▸ mem_image_of_mem F hzD
  rw [mem_sphere]
  apply le_antisymm fz
  by_contra! h
  have mem : ball c 1 \ (F '' K) ∈ 𝓝 (F z) := (isOpen_ball.sdiff hFK).mem_nhds ⟨h,ex⟩
  have pre := hcz.preimage_mem_nhds mem
  have nb : closedBall a 1 ∈ 𝓝 z := by
    filter_upwards [ho.mem_nhds hu,pre] with w hw hfw
    have inS : F w∈F '' closedBall a 1 := hs.symm ▸ ball_subset_closedBall hfw.1
    obtain ⟨u,hud,eu⟩ := inS
    have huu : u ∈ U := by
      by_contra hn
      exact hfw.2 ⟨u,⟨hud,hn⟩,eu⟩
    exact (hl huu hw eu) ▸ hud
  have int := mem_interior_iff_mem_nhds.mpr nb
  rw [interior_closedBall _ (by norm_num : (1:ℝ)≠0)] at int
  exact (ne_of_lt int) hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cacd2343e37760bfb074c0b070f0ba5b748613c1/reductions/mse-3531282.R2.lean#L3662-L3682 (via LTS Wiki)
theorem boundary_of_injective {F : ℂ→ℂ} {a c : ℂ} {D : ℂ→ℂ→L[ℝ]ℂ}
    (hd : ∀ z∈closedBall a 1, HasFDerivAt F (D z) z)
    (hj : ∀ z∈closedBall a 1, |(D z).det|=1)
    (hs : ∀ z∈sphere a 1, ContDiffAt ℝ 1 F z)
    (hi : InjOn F (closedBall a 1)) (hm : MapsTo F (closedBall a 1) (closedBall c 1)) :
    MapsTo F (sphere a 1) (sphere c 1) := by
  intro z hz
  have hzD := sphere_subset_closedBall hz
  have det : (D z).det ≠ 0 := by intro e; simpa [e] using hj z hzD
  have ker : (D z).ker=⊥ := by
    by_contra hn
    exact det (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  have linj := LinearMap.ker_eq_bot.mp ker
  have surj := LinearMap.injective_iff_surjective.mp linj
  let e := ContinuousLinearEquiv.ofBijective (D z) ker (LinearMap.range_eq_top.mpr surj)
  have hd' : HasFDerivAt F (e : ℂ→L[ℝ]ℂ) z := hd z hzD
  let φ := (hs z hz).toOpenPartialHomeomorph F hd' (by norm_num)
  apply boundary_of_onto hz (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (hd z hzD).continuousAt hi (onto_of_injective hd hj hi hm) φ.open_source
    ((hs z hz).mem_toOpenPartialHomeomorph_source hd' (by norm_num))
  exact φ.injOn

/-- For every distinct pair, an injective solution on the closed disk is impossible. -/
theorem no_injective {F : ℂ → ℂ} (h : Smooth3 F) {s S : ℝ} (hs : 0 < s)
    (hlt : s < S) (hp : s*S = 1) (hj : ∀ z ∈ disk, (fderiv ℝ F z).det = 1)
    (he : ∀ z ∈ disk, ‖fderiv ℝ F z 1‖^2 + ‖fderiv ℝ F z I‖^2 = s^2 + S^2)
    (hm : MapsTo F disk disk) : ¬ InjOn F disk := by
  intro hi
  have bd : MapsTo F (sphere (0:ℂ) 1) (sphere (0:ℂ) 1) :=
    boundary_of_injective (D := fderiv ℝ F)
      (fun z hz => ((h z hz).differentiableAt (by norm_num)).hasFDerivAt)
      (fun z hz => by rw [hj z hz, abs_one])
      (fun z hz => (h z (sphere_subset_closedBall hz)).of_le (by norm_num)) hi hm
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hn : ∀ t, ‖F (p 1 t)‖ = 1 := by
    intro t
    have hpt : p 1 t ∈ sphere (0:ℂ) 1 := by simp [p, e_unit]
    simpa [mem_sphere] using bd hpt
  let v := fun t => wedge (F (p 1 t)) (T F 1 t)
  have hc : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨-, hf, -, -, ht⟩ := polar_derivatives (less_smooth h) h₁ t
    exact (diffs hf ht).1.continuousAt
  have hv : ∀ t, |v t| = ‖T F 1 t‖ :=
    fun t => norm_wedge (polar_derivatives (less_smooth h) h₁ t).2.1 hn
  have hb : ∀ t, s ≤ |v t| ∧ |v t| ≤ S := by
    intro t
    rw [hv, T]
    have hz := p_mem h₁ t
    simpa only [one_smul, j_unit, mul_one] using stretch hs hlt hp (hj _ hz) (he _ hz) (j t)
  have ha : (∫ t in (0:ℝ)..period, v t) = period :=
    (signed_area (less_smooth h) hj h₁).trans (by ring)
  have bad := moment_gap hs hlt hp v hc hb ha
  have hq : ∀ t, v t ^ 2 = ‖T F 1 t‖ ^ 2 := fun t => by rw [← hv, sq_abs]
  simp_rw [hq] at bad
  rw [energy h hs hlt hp hj he h₁, one_pow, mul_one] at bad
  exact lt_irrefl _ bad

open OMA.S_mse_3531282

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cacd2343e37760bfb074c0b070f0ba5b748613c1/reductions/mse-3531282.R2.lean#L4774-L4800
-- Credit: @vick33 for planeIso, liftDifferential and the column conversion, adapted here.
private noncomputable abbrev planeIso := Complex.orthonormalBasisOneI.repr
private noncomputable def liftDifferential (L : R2→L[ℝ]R2) : ℂ→L[ℝ]ℂ :=
  planeIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.comp planeIso.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem convert_jacobian (L : R2→L[ℝ]R2) : (liftDifferential L).det=(matrixOfCLM L).det ∧
    ‖liftDifferential L 1‖^2+‖liftDifferential L Complex.I‖^2=
      ∑ i : Fin 2,∑ j : Fin 2, (matrixOfCLM L i j)^2 := by
  let D := liftDifferential L
  have P (z : ℂ) : planeIso (D z)=L (planeIso z) := planeIso.apply_symm_apply _
  have E : planeIso (1:ℂ)=EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [planeIso,EuclideanSpace.single]
  have J : planeIso Complex.I=EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [planeIso,EuclideanSpace.single]
  have h0 := P 1
  have h1 := P Complex.I
  rw [E] at h0
  rw [J] at h1
  have r₀ : (D 1).re=matrixOfCLM L 0 0 := congrArg (fun x : R2 => x 0) h0
  have i₀ : (D 1).im=matrixOfCLM L 1 0 := congrArg (fun x : R2 => x 1) h0
  have r₁ : (D Complex.I).re=matrixOfCLM L 0 1 := congrArg (fun x : R2 => x 0) h1
  have i₁ : (D Complex.I).im=matrixOfCLM L 1 1 := congrArg (fun x : R2 => x 1) h1
  change D.det=_ ∧ ‖D 1‖^2+‖D Complex.I‖^2=_
  constructor
  · rw [det_cols, wedge, Matrix.det_fin_two, r₀, i₀, r₁, i₁]
    ring
  · simp only [Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_two,r₀,i₀,r₁,i₁]
    ring

/-- No maps at all in a nonempty interval just above unit stretch. -/
theorem near_unit {s S : ℝ} (hs : 0 < s) (hlt : s < S) (hp : s*S = 1)
    (hS : S ≤ 100001/100000) {W : Set R2} {f : R2 → R2}
    (ho : IsOpen W) (hw : closedDisk ⊆ W)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f W)
    (hm : MapsTo f closedDisk closedDisk)
    (hd : ∀ x ∈ closedDisk, let M := matrixOfCLM (fderiv ℝ f x)
      M.det = 1 ∧ (∑ i : Fin 2, ∑ k : Fin 2, (M i k)^2) = s^2+S^2) : False := by
  let F := fun z : ℂ => planeIso.symm (f (planeIso z))
  have hin : ∀ z ∈ disk, planeIso z ∈ closedDisk := by
    intro z hz
    change dist (planeIso z) 0 ≤ 1
    rw [dist_zero_right, planeIso.norm_map]
    exact in_disk.mp hz
  have hmap : MapsTo F disk disk := by
    intro z hz
    have h := hm (hin z hz)
    change dist (f (planeIso z)) 0 ≤ 1 at h
    rw [dist_zero_right] at h
    exact in_disk.mpr ((planeIso.symm.norm_map _).le.trans h)
  have hsmooth : ∀ z ∈ disk, ContDiffAt ℝ 3 f (planeIso z) :=
    fun z hz => (hf.contDiffAt (ho.mem_nhds (hw (hin z hz)))).of_le
      (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))
  have hF : Smooth3 F := fun z hz =>
    planeIso.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      ((hsmooth z hz).comp z planeIso.toContinuousLinearEquiv.contDiff.contDiffAt)
  have diff : ∀ z ∈ disk, fderiv ℝ F z = liftDifferential (fderiv ℝ f (planeIso z)) := by
    intro z hz
    have d := ((hsmooth z hz).differentiableAt (by norm_num)).hasFDerivAt
    have dz : HasFDerivAt F (liftDifferential (fderiv ℝ f (planeIso z))) z :=
      planeIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z
        (d.comp z planeIso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
    exact dz.fderiv
  have hj : ∀ z ∈ disk, (fderiv ℝ F z).det = 1 := by
    intro z hz
    rw [diff z hz, (convert_jacobian _).1]
    exact (hd _ (hin z hz)).1
  have he : ∀ z ∈ disk, ‖fderiv ℝ F z 1‖^2 + ‖fderiv ℝ F z I‖^2 = s^2 + S^2 := by
    intro z hz
    rw [diff z hz, (convert_jacobian _).2]
    exact (hd _ (hin z hz)).2
  have low : 99999/100000 < s := by nlinarith [mul_le_mul_of_nonneg_left hS hs.le]
  apply no_injective hF hs hlt hp hj he hmap
  refine injective (fun z hz => (hF z hz).of_le (by norm_num)) hj ?_ ?_
  · intro z hz v hv
    exact (mul_lt_mul_of_pos_right low (norm_pos_iff.mpr hv)).trans_le
      (stretch hs hlt hp (hj z hz) (he z hz) v).1
  · intro z hz v
    exact (stretch hs hlt hp (hj z hz) (he z hz) v).2.trans
      (mul_le_mul_of_nonneg_right hS (norm_nonneg _))

end
end DiskPower

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3531282.main) := by
  intro h
  obtain ⟨W, f, ho, hw, hf, hm, hd⟩ :=
    h (100000/100001) (100001/100000) (by norm_num) (by norm_num) (by norm_num)
  exact DiskPower.near_unit (s := 100000/100001) (S := 100001/100000)
    (by norm_num) (by norm_num) (by norm_num) le_rfl ho hw hf hm hd
