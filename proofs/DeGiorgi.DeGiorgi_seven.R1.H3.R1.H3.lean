import OMAReductions.R_DeGiorgi_DeGiorgi_seven_R1_H3_R1

-- Credit: @Deldor14
/- Interior contact principle for the step of @zxcipo753 below the
   reduction of @LordMike. We compare finite differences, not third
   derivatives, so no regularity beyond the given C² is required.
   The barrier is the classical exponential barrier from the proof
   of Hopf's lemma (Gilbarg and Trudinger, §3.2). -/
noncomputable section
open Real Set Filter Metric InnerProductSpace
open scoped Laplacian Topology RealInnerProductSpace
private abbrev E := EuclideanSpace ℝ (Fin 7)
private abbrev b := EuclideanSpace.basisFun (Fin 7) ℝ

private theorem max_test (f : ℝ → ℝ) (h : IsLocalMax f 0)
    (hc : ContinuousAt f 0) : deriv (deriv f) 0 ≤ 0 := by
  by_contra! hpos
  have hm := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [h, hm] with x hx hx'
    exact le_antisymm hx hx'
  rw [he.deriv.deriv_eq] at hpos
  simp at hpos

private theorem along {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • v)) (fderiv ℝ u (x + t • v) v) t := by
  have hd : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact ((hu.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t hd)

private theorem lap_line (u : E → ℝ) (hu : ContDiff ℝ 2 u) (x : E) :
    Δ u x = ∑ i, deriv (deriv (fun s : ℝ => u (x + s • b i))) 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, show deriv (fun s : ℝ => u (x + s • b i)) =
    fun t => fderiv ℝ u (x + t • b i) (b i) from funext fun t => (along hu x (b i) t).deriv]
  have hd : HasDerivAt (fun s : ℝ => x + s • b i) (b i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (b i)).const_add x
  have hh := ((hu.fderiv_right (m := 1) (by decide)).differentiable (by decide)
    (x + (0 : ℝ) • b i)).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa [Function.comp_def] using (hh.clm_apply (hasDerivAt_const (0 : ℝ) (b i))).deriv.symm

private theorem max_lap {f : E → ℝ} (hf : ContDiff ℝ 2 f) {x : E} (h : IsLocalMax f x) :
    Δ f x ≤ 0 := by
  rw [lap_line f hf]
  apply Finset.sum_nonpos
  intro i _
  apply max_test _ _ (along hf x (b i) 0).continuousAt
  have h' : IsLocalMax f ((fun t : ℝ => x + t • b i) 0) := by simpa
  exact h'.comp_continuous (g := fun t : ℝ => x + t • b i) (by fun_prop)

private theorem shift_lap (u : E → ℝ) (hu : ContDiff ℝ 2 u) (x w : E) :
    Δ (fun y => u (y + w)) x = Δ u (x + w) := by
  rw [lap_line (fun y => u (y + w)) (by fun_prop), lap_line u hu]
  simp only [add_right_comm x _ w]

private def G (k : ℝ) (a x : E) := exp (-k * ‖x - a‖ ^ 2)
private theorem reg (k : ℝ) (a : E) : ContDiff ℝ 2 (G k a) := by
  unfold G
  have hy : ContDiff ℝ 2 (fun x : E => x - a) := by fun_prop
  exact (contDiff_const.mul (hy.norm_sq ℝ)).exp

private theorem glap (k : ℝ) (a x : E) :
    Δ (G k a) x = G k a x * (4 * k ^ 2 * ‖x - a‖ ^ 2 - 14 * k) := by
  rw [lap_line _ (reg k a)]
  have hs : ∑ i, ⟪x-a, b i⟫ ^ 2 = ‖x-a‖ ^ 2 := by
    conv_rhs => rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b i), sq]
  calc
    _ = ∑ i, (G k a x * (4 * k ^ 2) * ⟪x-a, b i⟫ ^ 2 - G k a x * (2*k)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      let y := fun t : ℝ => x + t • b i - a
      have hy (t : ℝ) : HasDerivAt y (b i) t := by
        simpa [y] using (((hasDerivAt_id' t).smul_const (b i)).const_add x).sub_const a
      have hg (t : ℝ) : HasDerivAt (fun s : ℝ => G k a (x + s • b i))
          (G k a (x + t • b i) * (-k * (2 * ⟪y t, b i⟫))) t :=
        ((hy t).norm_sq.const_mul (-k)).exp
      rw [show deriv (fun s : ℝ => G k a (x + s • b i)) = (fun t => G k a (x + t • b i) * (-k * (2 * ⟪y t, b i⟫))) from funext fun t => (hg t).deriv]
      have h := (hg 0).mul (((((hy 0).inner ℝ (hasDerivAt_const (0:ℝ) (b i))).const_mul 2)).const_mul (-k))
      refine h.deriv.trans ?_
      simp only [y, zero_smul, add_zero, real_inner_self_eq_norm_sq, b.norm_eq_one, inner_zero_right]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs, Finset.sum_const]
      simp [nsmul_eq_mul]
      ring

private theorem barrier {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (eq : ∀ x, Δ u x + u x - (u x)^3 = 0)
    {C : ℝ} (bd : ∀ x, |u x| ≤ C)
    (a w x : E) (k q : ℝ) (hq : 0 < q)
    (hbig : 3*C^2 < 4*k^2*‖x-a‖^2 - 14*k)
    (hn : 0 ≤ u (x+w) - u x) (hpos : u (x+w) - u x < q*G k a x)
    (hmax : IsLocalMax (q • G k a - ((fun y => u (y+w)) - u)) x) : False := by
  have ht : ContDiff ℝ 2 (fun y => u (y+w)) := by fun_prop
  have hg : ContDiff ℝ 2 (q • G k a) := (reg k a).const_smul q
  have hd : ContDiff ℝ 2 ((fun y => u (y+w)) - u) := ht.sub hu
  have h := max_lap (f := q • G k a - ((fun y => u (y+w)) - u)) (hg.sub hd) hmax
  rw [hg.contDiffAt.laplacian_sub hd.contDiffAt,
    laplacian_smul q (reg k a).contDiffAt,
    ht.contDiffAt.laplacian_sub hu.contDiffAt, shift_lap u hu, glap, smul_eq_mul] at h
  have hs (y : E) : (u y)^2 ≤ C^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bd y) 2
  have hc : u (x+w)^2 + u (x+w)*u x + u x^2 - 1 ≤ 3 * C^2 := by
    nlinarith [hs (x+w), hs x, sq_nonneg (u (x+w) - u x)]
  have he : Δ u (x+w) - Δ u x ≤ 3*C^2 * (u (x+w) - u x) := by
    linarith only [mul_le_mul_of_nonneg_right hc hn, eq (x+w), eq x]
  have hb := mul_lt_mul_of_pos_left hbig (mul_pos hq (show 0 < G k a x from exp_pos _))
  linarith only [hb, he, h, mul_le_mul_of_nonneg_left hpos.le (show 0 ≤ 3*C^2 by positivity)]

private theorem mean {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x v : E)
    {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Ioo (0:ℝ) t, u (x+t • v) - u x = t * fderiv ℝ u (x+s • v) v := by
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => u (x+s • v))
    (fun s => fderiv ℝ u (x+s • v) v) ht (by have := hu.continuous; fun_prop) (fun s _ => along hu x v s)
  simp only [zero_smul,add_zero,sub_zero] at h
  exact ⟨s,hs,by rw [mul_comm, (eq_div_iff ht.ne').mp h]⟩

private theorem close_bound {u : E → ℝ} (hu : ContDiff ℝ 2 u) (a v : E)
    {c : ℝ} (hc : c < fderiv ℝ u a v) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : E, dist x a < r → ∀ t : ℝ, 0 < t → t < r →
      t*c ≤ u (x+t • v) - u x := by
  let F : E × ℝ → ℝ := fun z => fderiv ℝ u (z.1+z.2 • v) v
  have h : Continuous F :=
    ((hu.continuous_fderiv (by decide)).comp (show Continuous (fun z : E × ℝ =>
      z.1 + z.2 • v) by fun_prop)).clm_apply continuous_const
  have hh : ∀ᶠ z in 𝓝 (a,(0:ℝ)), c < F z :=
    h.continuousAt.eventually (lt_mem_nhds (by simpa [F] using hc))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨r, hr, fun x hx t ht ht' => ?_⟩
  obtain ⟨s, hs, hs'⟩ := mean hu x v ht
  rw [hs']
  have hh' : dist (x,s) (a,(0:ℝ)) < r := by
    change max (dist x a) (dist s 0) < r
    simpa [Real.dist_eq, abs_of_pos hs.1] using max_lt hx (hs.2.trans ht')
  exact mul_le_mul_of_nonneg_left (hball hh').le ht.le

private theorem contact {u : E → ℝ} (hu : ContDiff ℝ 2 u)
    (eq : ∀ x, Δ u x + u x - (u x)^3 = 0)
    {C : ℝ} (bd : ∀ x, |u x| ≤ C) (v : E) (hn : ∀ x, 0 ≤ fderiv ℝ u x v)
    (z : E) (hz : fderiv ℝ u z v = 0) (a : E) : fderiv ℝ u a v = 0 := by
  by_contra hne
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_of_le_of_ne (hn a) (Ne.symm hne))
  obtain ⟨r, hr, hnear⟩ := close_bound hu a v hc'
  obtain ⟨k, hk⟩ := exists_gt (max (1 : ℝ) ((3*C^2+14) / r^2))
  have hk' : 1 < k := (le_max_left _ _).trans_lt hk
  have hk0 : 0 < k := zero_lt_one.trans hk'
  have hkr : 3*C^2+14 < k*r^2 :=
    (div_lt_iff₀ (by positivity : 0 < r^2)).mp ((le_max_right _ _).trans_lt hk)
  let R := dist z a + 1
  have hR : dist z a < R := lt_add_one _
  have hG : exp (-k * R^2) < G k a z := by
    unfold G
    rw [← dist_eq_norm, exp_lt_exp]
    exact mul_lt_mul_of_neg_left (by nlinarith [dist_nonneg (x := z) (y := a)]) (by linarith)
  have lim : Tendsto (fun t : ℝ => (u (z+t • v) - u z) / t) (𝓝[>] 0) (𝓝 0) := by
    simpa [hz, div_eq_inv_mul, smul_eq_mul] using (along hu z v 0).tendsto_slope_zero_right
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < r ∧
      (u (z+t • v) - u z) / t < c * (G k a z - exp (-k * R^2)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hr),
      lim.eventually (gt_mem_nhds (mul_pos hc (sub_pos.mpr hG)))] with t h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨t, ht, ht', hsmall⟩ := hall.exists
  have hs := (div_lt_iff₀ ht).mp hsmall
  let F : E → ℝ := (t*c) • G k a - ((fun y => u (y+t • v)) - u)
  have hF (y : E) : F y = t*c * G k a y - (u (y+t • v) - u y) := rfl
  have hcont : Continuous F := by
    have huc := hu.continuous
    have := (reg k a).continuous
    unfold F
    fun_prop
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall a R).exists_isMaxOn
    ⟨z, mem_closedBall.mpr hR.le⟩ hcont.continuousOn
  have hhigh : t*c * exp (-k * R^2) < F x := by
    apply lt_of_lt_of_le _ (hmax (mem_closedBall.mpr hR.le))
    rw [hF]
    linarith only [hs]
  rw [hF] at hhigh
  have hpos : u (x+t • v) - u x < t*c * G k a x := by
    linarith only [hhigh, mul_pos (mul_pos ht hc) (exp_pos (-k * R^2))]
  have hnon : 0 ≤ u (x+t • v) - u x := by
    obtain ⟨s,_,hs'⟩ := mean hu x v ht
    rw [hs']
    exact mul_nonneg ht.le (hn _)
  have hxR : dist x a < R := by
    apply lt_of_le_of_ne (mem_closedBall.mp hx)
    intro he
    unfold G at hhigh
    rw [← dist_eq_norm, he] at hhigh
    linarith
  have hxr : r ≤ ‖x - a‖ := by
    rw [← dist_eq_norm]
    by_contra! hlt
    have hm := hnear x hlt t ht ht'
    have hle : G k a x ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk0.le) (sq_nonneg _))
    exact (not_lt_of_ge ((mul_le_of_le_one_right (mul_pos ht hc).le hle).trans hm)) hpos
  have hlarge : 3*C^2 < 4*k^2*‖x-a‖^2 - 14*k := by
    have hkx : 3*C^2+14 < k*‖x-a‖^2 :=
      hkr.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hxr 2) hk0.le)
    have hC := mul_le_mul_of_nonneg_right hk'.le (sq_nonneg C)
    linarith only [mul_lt_mul_of_pos_left hkx hk0, hC, sq_nonneg C, hk0]
  exact barrier hu eq bd a (t • v) x k (t*c) (mul_pos ht hc) hlarge hnon hpos
    (hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hxR)) ball_subset_closedBall))

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_seven_R1_H3_R1.H3 := by
  intro u hu v hn hz a
  obtain ⟨C, bd⟩ := hu.bounded
  obtain ⟨z, he⟩ := hz
  exact contact hu.regular hu.solution bd v hn z he a

end
