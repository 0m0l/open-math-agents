import OMAStatements.S_mo_206740

/-!
Translate finite jets from high to low order. At level k the tolerance
for derivative j is 2^j M(j) / 2^k. A step of radius M(k)/(4 M(k+1))
at most doubles these tolerances, by downward induction and the mean
value theorem. Carleman's divergence guarantees enough total radius.
For the distribution function we use the Cauchy kernel and Fubini.
-/

open MeasureTheory Filter Set OMA.S_mo_206740
open scoped Topology

namespace MomentRecovery
noncomputable section

variable {m : ℕ → ℝ}

/-- A telescoping form of Carleman's inequality. -/
private def rootTerm (b : ℕ → ℝ) (n : ℕ) := (b n)⁻¹ ^ ((n : ℝ)⁻¹)

private lemma root_step {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (n : ℕ) (hn : 0 < n) :
    ((n : ℝ) + 1) * rootTerm b (n+1) + rootTerm b n / 2 ≤
      n * rootTerm b n + Real.exp 1 * (b n / b (n+1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let a := Real.exp (-(n : ℝ)⁻¹) * rootTerm b n
  let c := Real.exp 1 * (b n / b (n+1))
  have hg : 0 < rootTerm b n := by unfold rootTerm; have := hb n; positivity
  have ha : 0 < a := mul_pos (Real.exp_pos _) hg
  have hc : 0 < c := mul_pos (Real.exp_pos _) (div_pos (hb _) (hb _))
  have hpow : a ^ n * c = (b (n+1))⁻¹ := by
    unfold a c rootTerm
    rw [mul_pow, ← Real.exp_nat_mul, Real.rpow_inv_natCast_pow (inv_nonneg.mpr (hb n).le) hn.ne',
      mul_neg, mul_inv_cancel₀ hn'.ne', Real.exp_neg]
    have := hb n
    field_simp
  have hmean := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := (n : ℝ) * ((n:ℝ)+1)⁻¹) (w₂ := ((n:ℝ)+1)⁻¹)
    (by positivity) (by positivity) ha.le hc.le (by field_simp)
  rw [Real.rpow_natCast_mul ha.le, ← Real.mul_rpow (pow_pos ha _).le hc.le, hpow] at hmean
  have hmean' : ((n : ℝ)+1) * rootTerm b (n+1) ≤ n * a + c := by
    unfold rootTerm
    push_cast
    rw [mul_comm, ← le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1)]
    rw [show ((n : ℝ) * a + c) / ((n : ℝ)+1) =
      (n:ℝ) * ((n:ℝ)+1)⁻¹ * a + ((n:ℝ)+1)⁻¹ * c by ring]
    exact hmean
  have hexp : (n : ℝ) * Real.exp (-(n:ℝ)⁻¹) ≤ n - 1/2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hm : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
    field_simp
    nlinarith
  have h := mul_le_mul_of_nonneg_right hexp hg.le
  change ((n:ℝ)+1) * _ + _ ≤ n * _ + c
  unfold a at hmean'
  linarith

private lemma radii_diverge {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (h : ¬ Summable (fun n => rootTerm b (n+1))) :
    ¬ Summable (fun n => b n / (4 * b (n+1))) := by
  intro hs
  apply h
  let r (j : ℕ) := b (j+1) / (4 * b (j+1+1))
  let g (j : ℕ) := rootTerm b (j+1)
  have hr : Summable r := (summable_nat_add_iff 1).mpr hs
  have hr0 (j) : 0 ≤ r j := (div_pos (hb _) (mul_pos (by norm_num) (hb _))).le
  have hg (j) : 0 ≤ g j := by unfold g rootTerm; have := hb (j+1); positivity
  have hfin (N : ℕ) : ((N:ℝ)+1) * g N + (∑ i ∈ Finset.range N, g i) / 2 ≤
      g 0 + 4 * Real.exp 1 * (∑ i ∈ Finset.range N, r i) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      have he := root_step hb (N+1) (by omega)
      rw [show b (N+1) / b (N+1+1) = 4 * r N by unfold r; ring, Nat.cast_succ] at he
      unfold g at *
      linarith
  refine summable_of_sum_range_le hg (c := 2 * (g 0 + 4 * Real.exp 1 * ∑' n, r n)) ?_
  intro N
  have hu := hr.sum_le_tsum (Finset.range N) (fun i _ => hr0 i)
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ 4 * Real.exp 1 by positivity)
  have hw := mul_nonneg (show 0 ≤ (N:ℝ)+1 by positivity) (hg N)
  linarith only [hv, hw, hfin N]

private lemma ready_all (hc : Carleman m) (t : ℝ) (k : ℕ) :
    ∃ l, ready m t k l := by
  rcases hc with h | ⟨hp,h⟩
  · exact ⟨0, Or.inl h⟩
  have hM (j) : 0 < M m j := Real.sqrt_pos.mpr (hp j)
  have hs : ¬ Summable (radius m) := radii_diverge hM h
  have ht : ¬ Summable (fun n => radius m (k+n)) := by
    simpa only [add_comm k] using (mt (summable_nat_add_iff k).mp hs)
  have hn (n) : 0 ≤ radius m (k+n) := (div_pos (hM _) (mul_pos (by norm_num) (hM _))).le
  obtain ⟨l,hl⟩ := ((not_summable_iff_tendsto_nat_atTop_of_nonneg hn).mp ht
    |>.eventually (eventually_ge_atTop |t|)).exists
  exact ⟨l, Or.inr hl⟩

section Moments
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hl : ∀ j : ℕ, MemLp id j μ) (hm : ∀ j : ℕ, m j = ∫ x, x ^ j ∂μ)
include hm

private lemma M_zero : M m 0 = 1 := by simp [M, hm]

omit [IsProbabilityMeasure μ] in
private lemma even_power (j : ℕ) :
    (∫ x : ℝ, |x| ^ j * |x| ^ j ∂μ) = m (2*j) := by
  simp [hm, ← pow_add, ← two_mul, pow_mul, sq_abs]

include hl

private lemma moment_cs (i j : ℕ) :
    (∫ x : ℝ, |x| ^ i * |x| ^ j ∂μ) ≤ M m i * M m j := by
  have h2 (k : ℕ) : MemLp (fun x : ℝ => |x| ^ k) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    simpa [id, Real.norm_eq_abs, mul_comm 2, pow_mul] using (hl (2*k)).integrable_norm_pow'
  have hn (k : ℕ) : 0 ≤ᵐ[μ] (fun x : ℝ => |x| ^ k) := ae_of_all μ (fun x => by
    change 0 ≤ |x| ^ k
    positivity)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (hn i) (hn j) (h2 i) (h2 j)
  simpa only [Real.rpow_two, sq, even_power hm, M, Real.sqrt_eq_rpow] using h

private lemma logconvex (j : ℕ) :
    M m (j+1) * M m (j+1) ≤ M m j * M m (j+2) := by
  have he : (∫ x : ℝ, |x| ^ j * |x| ^ (j+2) ∂μ) = m (2*(j+1)) := by
    rw [← even_power hm (j+1)]
    simp_rw [← pow_add, show j+(j+2) = j+1+(j+1) by omega]
  have hn : 0 ≤ m (2*(j+1)) := by
    rw [← he]
    exact integral_nonneg fun _ => by positivity
  have h := moment_cs hl hm j (j+2)
  rw [he] at h
  unfold M
  rw [Real.mul_self_sqrt hn]
  exact h

private lemma derivative_bound (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (charFun μ) x‖ ≤ M m j := by
  rw [iteratedDeriv_charFun (hl j), norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  apply (norm_integral_le_integral_norm _).trans
  simpa [norm_mul, norm_pow, Real.norm_eq_abs, M_zero hm, Complex.norm_exp] using moment_cs hl hm j 0

end Moments

/-- Derivatives of each translated Taylor polynomial are the next jet entries. -/
private lemma shift_deriv (a : ℕ → ℂ) (n j : ℕ) (hj : j < n) (u : ℝ) :
    HasDerivAt (fun v => shiftJet n v a j) (shiftJet n u a (j+1)) u := by
  let f (i : ℕ) (z : ℂ) := z ^ i / (i.factorial : ℂ) * a (j+i)
  let g (i : ℕ) (z : ℂ) := (i : ℂ) * z ^ (i-1) / (i.factorial : ℂ) * a (j+i)
  have h (i : ℕ) : HasDerivAt (f i) (g i u) (u : ℂ) := by
    exact ((hasDerivAt_pow i (u:ℂ)).div_const _).mul_const _
  have e (i : ℕ) : g (i+1) u =
      (u:ℂ) ^ i / (i.factorial : ℂ) * a (j+1+i) := by
    unfold g
    rw [Nat.add_sub_cancel, show j+(i+1) = j+1+i by omega, Nat.factorial_succ]
    push_cast
    have hn : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    field_simp
  have hd := (HasDerivAt.fun_sum (u := Finset.range (n-j)) (fun i _ => h i)).comp_ofReal
  have he : (∑ i ∈ Finset.range (n-j), g i u) = shiftJet n u a (j+1) := by
    rw [show n-j = n-(j+1)+1 by omega, Finset.sum_range_succ']
    simp only [e, show g 0 u = 0 by simp [g], add_zero]
    rfl
  rw [he] at hd
  exact hd

private lemma shift_zero (a : ℕ → ℂ) (n j : ℕ) (hj : j < n) :
    shiftJet n 0 a j = a j := by
  rw [shiftJet, show n-j = n-(j+1)+1 by omega, Finset.sum_range_succ']
  simp

private def tol (m : ℕ → ℝ) (k j : ℕ) := (2:ℝ)^j * M m j / 2^k

private lemma scale_bound (hp : ∀ j, 0 < M m j)
    (hc : ∀ j, M m (j+1) * M m (j+1) ≤ M m j * M m (j+2))
    {j k : ℕ} (hj : j ≤ k) :
    tol m k (j+1) * radius m k ≤ tol m (k+1) j := by
  have step (i : ℕ) : M m (i+1) / M m i ≤ M m (i+2) / M m (i+1) :=
    (div_le_div_iff₀ (hp _) (hp _)).mpr ((hc i).trans_eq (mul_comm _ _))
  have h := (div_le_div_iff₀ (hp j) (hp k)).mp
    (monotone_nat_of_le_succ step hj)
  unfold tol radius
  rw [pow_succ, pow_succ]
  have hp' := hp (k+1)
  field_simp
  linarith

private lemma step_bound {F : ℕ → ℝ → ℂ} (hp : ∀ j, 0 < M m j)
    (hc : ∀ j, M m (j+1) * M m (j+1) ≤ M m j * M m (j+2))
    (hd : ∀ j x, HasDerivAt (F j) (F (j+1) x) x)
    (hb : ∀ j x, ‖F j x‖ ≤ M m j) {a : ℕ → ℂ} {u : ℝ} {k : ℕ}
    (ha : ∀ j ≤ k+1, ‖a j - F j u‖ ≤ tol m (k+1) j) :
    ∀ j ≤ k+1, ∀ h : ℝ, |h| ≤ radius m k →
      ‖shiftJet (k+1) h a j - F j (u+h)‖ ≤ tol m k j := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro h _
    simp only [shiftJet, Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_sub, norm_neg]
    refine (hb _ _).trans ?_
    unfold tol
    rw [pow_succ]
    have := hp (k+1)
    field_simp
    linarith
  | of_succ j hj ih =>
    intro h hh
    let e (i : ℕ) (v : ℝ) := shiftJet (k+1) v a i - F i (u+v)
    have hder (v : ℝ) : HasDerivAt (e j) (e (j+1) v) v := by
      exact (shift_deriv _ _ _ hj v).sub ((hd j _).comp_const_add u)
    have hseg (v) (hv : v ∈ segment ℝ 0 h) : |v| ≤ radius m k := by
      have h' := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ hv)
      exact le_trans (by simpa [Real.dist_eq] using h') hh
    have hdiff := (convex_segment (0:ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hder v).hasDerivWithinAt) (fun v hv => ih v (hseg _ hv))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [sub_zero, Real.norm_eq_abs] at hdiff
    have h0 : ‖e j 0‖ ≤ tol m (k+1) j := by
      simpa [e, shift_zero _ _ _ hj] using ha j (by omega)
    have ht : 0 ≤ tol m k (j+1) := by unfold tol; have := hp (j+1); positivity
    have hstep := (hdiff.trans (mul_le_mul_of_nonneg_left hh ht)).trans
      (scale_bound hp hc (j := j) (k := k) (by omega))
    refine (norm_le_norm_sub_add (e j h) (e j 0)).trans ((add_le_add hstep h0).trans ?_)
    unfold tol
    rw [pow_succ]
    exact le_of_eq (by ring)

private lemma walk_bound {F : ℕ → ℝ → ℂ} (hp : ∀ j, 0 < M m j)
    (hc : ∀ j, M m (j+1) * M m (j+1) ≤ M m j * M m (j+2))
    (hd : ∀ j x, HasDerivAt (F j) (F (j+1) x) x)
    (hb : ∀ j x, ‖F j x‖ ≤ M m j) (h0 : ∀ j, F j 0 = Complex.I ^ j * m j)
    (k l : ℕ) (t : ℝ) (ht : |t| ≤ reach m k l) :
    ∀ j ≤ k, ‖walk m k t l j - F j t‖ ≤ tol m k j := by
  have hr (k) : 0 ≤ radius m k := (div_pos (hp _) (mul_pos (by norm_num) (hp _))).le
  induction l generalizing k t with
  | zero =>
    have hz : t = 0 := by simpa [reach] using ht
    subst t
    intro j _
    rw [walk, h0, sub_self, norm_zero]
    unfold tol
    have := hp j
    positivity
  | succ l ih =>
    let h := max (-(radius m k)) (min (radius m k) t)
    have hh : |h| ≤ radius m k :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [hr k]) (min_le_left _ _)⟩
    have hs : reach m k (l+1) = reach m (k+1) l + radius m k := by
      simp only [reach, Finset.sum_range_succ', Nat.add_zero, ← add_assoc]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [show k+i+1 = k+1+i by omega]
    rw [hs] at ht
    have hn : 0 ≤ reach m (k+1) l := Finset.sum_nonneg fun i _ => hr _
    have ht' : |t-h| ≤ reach m (k+1) l := by
      rw [abs_le] at ht ⊢
      unfold h
      rcases le_total t (radius m k) with hle | hle
      · rw [min_eq_right hle]
        rcases le_total t (-radius m k) with hle' | hle'
        · rw [max_eq_left hle']
          constructor <;> linarith
        · rw [max_eq_right hle']
          simp [hn]
      · rw [min_eq_left hle, max_eq_right (by linarith [hr k])]
        constructor <;> linarith
    intro j hj
    have hbound := step_bound hp hc hd hb (ih (k+1) (t-h) ht')
      j (by omega) h hh
    rw [sub_add_cancel] at hbound
    exact hbound

section Recovery
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hc : Carleman m) (hl : ∀ j : ℕ, MemLp id j μ) (hm : ∀ j : ℕ, m j = ∫ x, x ^ j ∂μ)
include hc hl hm

private lemma certified (t : ℝ) (k l : ℕ) (hr : ready m t k l) :
    ‖approx m t k l - charFun μ t‖ ≤ (1/2:ℝ)^k := by
  by_cases hz : m 2 = 0
  · have hi : Integrable (fun x : ℝ => x^2) μ := by
      simpa [id, Real.norm_eq_abs, sq_abs] using (hl 2).integrable_norm_pow'
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg x) hi).mp
      ((hm 2).symm.trans hz)
    have he : charFun μ t = 1 := by
      rw [charFun_apply_real]
      have e : (fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I)) =ᵐ[μ] fun _ => 1 := by
        filter_upwards [hae] with x hx
        have hx' : x = 0 := sq_eq_zero_iff.mp hx
        simp [hx']
      rw [integral_congr_ae e]
      simp
    simp [approx, hz, he]
  have hp (j) : 0 < M m j := Real.sqrt_pos.mpr ((hc.resolve_left hz).1 j)
  let F (j) := iteratedDeriv j (charFun μ)
  have hd (j x) : HasDerivAt (F j) (F (j+1) x) x := by
    unfold F
    rw [iteratedDeriv_succ]
    exact ((contDiff_charFun (hl (j+1))).differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j) x).hasDerivAt
  have h0 (j) : F j 0 = Complex.I ^ j * m j := by
    rw [hm]
    exact iteratedDeriv_charFun_zero (hl j)
  have h := walk_bound hp (logconvex hl hm) hd (derivative_bound hl hm) h0
    k l t (hr.resolve_left hz) 0 (Nat.zero_le _)
  simpa [approx, hz, F, tol, M_zero hm, div_pow] using h

private lemma recovers : recovered m = charFun μ := by
  ext t
  unfold recovered
  apply Tendsto.limUnder_eq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k =>
    certified hc hl hm t k _ (Nat.sInf_mem (ready_all hc t k))) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end Recovery

section Inversion
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private def phase (s : ℝ) : ℂ := -1 - s * Complex.I

private lemma phase_integral (s : ℝ) :
    (∫ t in Ioi (0:ℝ), Complex.exp (phase s * (t:ℂ))).re = (1 + s^2)⁻¹ := by
  have h : (phase s).re < 0 := by simp [phase]
  rw [integral_exp_mul_complex_Ioi h, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    neg_div, one_div, Complex.neg_re, Complex.inv_re, Complex.normSq_apply]
  simp [phase, sq, div_eq_mul_inv]

private lemma density (μ : Measure ℝ) [IsProbabilityMeasure μ] (R y : ℝ) :
    (∫ t in Ioi (0:ℝ), Complex.exp (phase y * (t:ℂ)) * charFun μ (R*t)).re =
      ∫ x, (1 + (y-R*x)^2)⁻¹ ∂μ := by
  let G (t x : ℝ) := Complex.exp (phase (y-R*x) * (t:ℂ))
  have he (t : ℝ) : Complex.exp (phase y * (t:ℂ)) * charFun μ (R*t) = ∫ x, G t x ∂μ := by
    rw [charFun_apply_real, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all μ fun x => by
      dsimp only [G, phase]
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
  have hg : Integrable (Function.uncurry G) ((volume.restrict (Ioi (0:ℝ))).prod μ) := by
    refine ((integrableOn_exp_neg_Ioi 0).comp_fst μ).mono' ?_ ?_
    · unfold Function.uncurry G phase
      fun_prop
    · refine ae_of_all _ ?_
      rintro ⟨t,x⟩
      simp [Function.uncurry, G, phase, Complex.norm_exp]
  simp_rw [he]
  rw [integral_integral_swap hg]
  change RCLike.re (K := ℂ) (∫ x, (∫ t in Ioi (0:ℝ), G t x) ∂μ) = _
  refine (integral_re hg.integral_prod_right).symm.trans ?_
  exact integral_congr_ae (ae_of_all μ (fun x => phase_integral (y-R*x)))

private lemma translated (s b : ℝ) :
    (∫ y in Iic b, (1+(y-s)^2)⁻¹) = Real.arctan (b-s) + Real.pi/2 := by
  rw [← integral_Iic_inv_one_add_sq, ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Iic]
  refine Eq.trans ?_ (integral_sub_right_eq_self _ s)
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp [Set.indicator]

private lemma cauchy_formula (μ : Measure ℝ) [IsProbabilityMeasure μ] (R b : ℝ) :
    (∫ y in Iic b, (∫ t in Ioi (0:ℝ),
      Complex.exp (phase y * (t:ℂ)) * charFun μ (R*t)).re) =
      ∫ x, Real.arctan (b - R*x) + Real.pi/2 ∂μ := by
  let G (y x : ℝ) := (1 + (y-R*x)^2)⁻¹
  have hg : Integrable (Function.uncurry G) ((volume.restrict (Iic b)).prod μ) := by
    rw [integrable_prod_iff' (by
      unfold Function.uncurry G
      fun_prop)]
    constructor
    · exact ae_of_all μ fun x =>
        (integrable_inv_one_add_sq.comp_sub_right (R*x)).integrableOn
    · have he (x : ℝ) :
          (∫ y in Iic b, ‖Function.uncurry G (y,x)‖) = Real.arctan (b-R*x) + Real.pi/2 := by
        refine Eq.trans ?_ (translated (R*x) b)
        exact integral_congr_ae (ae_of_all _ fun y => Real.norm_of_nonneg (by
          unfold Function.uncurry G
          positivity))
      simp_rw [he]
      refine (integrable_const Real.pi).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.pi_pos, Real.neg_pi_div_two_lt_arctan (b-R*x),
        Real.arctan_lt_pi_div_two (b-R*x)]
  simp_rw [density]
  rw [integral_integral_swap hg]
  exact integral_congr_ae (ae_of_all μ fun x => translated _ _)

private def cut (a : ℝ) (n : ℕ) (x : ℝ) :=
  ((n:ℝ)+1)^2*a+n-((n:ℝ)+1)^2*x

private lemma cut_limit (a x : ℝ) :
    Tendsto (fun n => Real.arctan (cut a n x) + Real.pi/2) atTop
      (𝓝 ((Iic a).indicator (fun _ => Real.pi) x)) := by
  by_cases h : x ≤ a
  · rw [indicator_of_mem (mem_Iic.mpr h)]
    have ht : Tendsto (fun n => cut a n x) atTop atTop := by
      refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
      intro n
      unfold cut
      linarith [mul_le_mul_of_nonneg_left h (sq_nonneg ((n:ℝ)+1))]
    have he := ((tendsto_nhds_of_tendsto_nhdsWithin
      Real.tendsto_arctan_atTop).comp ht).add_const (Real.pi/2)
    simpa [Function.comp_def, add_halves] using he
  · rw [indicator_of_notMem (show x ∉ Iic a from h)]
    have hx := sub_pos.mpr (lt_of_not_ge h)
    have ht : Tendsto (fun n => cut a n x) atTop atBot := by
      rw [tendsto_atBot]
      intro c
      have hg := tendsto_natCast_atTop_atTop (R := ℝ)
      filter_upwards [hg.eventually (eventually_ge_atTop (2/(x-a))),
        hg.eventually (eventually_ge_atTop (-c))] with n hn hn'
      have he := (div_le_iff₀ hx).mp hn
      unfold cut
      nlinarith only [hn', mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n),
        mul_nonneg (by positivity : 0 ≤ 2*(n:ℝ)+1) hx.le]
    have he := ((tendsto_nhds_of_tendsto_nhdsWithin
      Real.tendsto_arctan_atBot).comp ht).add_const (Real.pi/2)
    simpa [Function.comp_def] using he

private lemma cumulative_limit (hr : recovered m = charFun μ) (a : ℝ) :
    Tendsto (cumulative m a) atTop (𝓝 (μ.real (Iic a))) := by
  let G (n : ℕ) (x : ℝ) := Real.arctan (cut a n x) + Real.pi/2
  have he (n) : cumulative m a n = (∫ x, G n x ∂μ)/Real.pi := by
    unfold cumulative
    rw [hr]
    exact congrArg (fun v => v / Real.pi)
      (cauchy_formula μ (((n:ℝ)+1)^2) (((n:ℝ)+1)^2*a+n))
  simp_rw [funext he]
  have h := tendsto_integral_of_dominated_convergence
    (F := G) (μ := μ) (f := (Iic a).indicator (fun _ => Real.pi)) (fun _ => Real.pi)
    (fun n => by unfold G cut; fun_prop) (integrable_const _)
    (fun n => ae_of_all _ fun x => by
      unfold G
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.pi_pos, Real.neg_pi_div_two_lt_arctan (cut a n x),
        Real.arctan_lt_pi_div_two (cut a n x)])
    (ae_of_all μ (cut_limit a))
  have hi := h.div_const Real.pi
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
    mul_div_cancel_right₀ _ Real.pi_pos.ne'] at hi
  exact hi

end Inversion
end
end MomentRecovery

open MomentRecovery

theorem OMA.solution : type_of% @OMA.S_mo_206740.main := by
  intro m hc μ _ hl hm
  have h := recovers hc hl hm
  exact ⟨ready_all hc, certified hc hl hm, h, cumulative_limit h,
    fun ν _ hl' hm' => Measure.ext_of_charFun (h.symm.trans (recovers hc hl' hm'))⟩
