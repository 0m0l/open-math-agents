import OMAStatements.S_mo_320161

open OMA.S_mo_320161
open Set MeasureTheory Filter Topology

namespace OMA.P_mo_320161

lemma pder (b k t : ℝ) (ht : 0 < t) :
    HasDerivAt (prefactor b k) ((k+b/t)*prefactor b k t) t := by
  have he := (((hasDerivAt_id t).const_mul k).exp)
  have hp := Real.hasDerivAt_rpow_const (p := b) (Or.inl ht.ne')
  convert he.mul hp using 1
  all_goals first | rfl | (simp only [prefactor, id_eq, mul_one, Real.rpow_sub ht, Real.rpow_one] <;> ring) | ring

lemma qder (b k t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => k+b/x) (-b/t^2) t := by
  convert (hasDerivAt_const t k).add ((hasDerivAt_const t b).div (hasDerivAt_id t) ht.ne') using 1
  all_goals first | rfl | (simp <;> ring) | ring

lemma prod_der (b k : ℝ) (u : ℝ → ℝ) (hu : TwiceDifferentiable u) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => prefactor b k x * u x)
      ((k+b/t)*prefactor b k t * u t + prefactor b k t * deriv u t) t :=
  (pder b k t ht).mul (hu.1 t ht).hasDerivAt

lemma prod_der2 (b k : ℝ) (u : ℝ → ℝ) (hu : TwiceDifferentiable u) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (deriv (fun x => prefactor b k x * u x))
      (((k+b/t)^2-b/t^2)*prefactor b k t*u t +
        2*(k+b/t)*prefactor b k t*deriv u t + prefactor b k t*deriv (deriv u) t) t := by
  have h := (((qder b k t ht).mul (pder b k t ht)).mul (hu.1 t ht).hasDerivAt).add
    ((pder b k t ht).mul (hu.2 t ht).hasDerivAt)
  have he : (deriv (fun x => prefactor b k x * u x)) =ᶠ[𝓝 t]
      (fun x => (k+b/x)*prefactor b k x*u x + prefactor b k x*deriv u x) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (prod_der b k u hu x hx).deriv
  convert h.congr_of_eventuallyEq he using 1 <;> first | rfl | (try simp only [Pi.mul_apply]; ring)

lemma res_eq (a s b k : ℝ) (hs : s = 1 ∨ s = -1) (hk : k = 1/2 ∨ k = -1/2)
    (u : ℝ → ℝ) (hu : TwiceDifferentiable u) (t : ℝ) (ht : 0 < t) :
    OMA.S_mo_320161.residual a s (a^2+a-b*(b+1)) (fun x => prefactor b k x*u x) t =
      prefactor b k t*t*(t*deriv (deriv u) t + (2*b+2+2*k*t)*deriv u t +
        (2*k*(b+1)-s*a)*u t) := by
  unfold OMA.S_mo_320161.residual
  rw [(prod_der2 b k u hu t ht).deriv, (prod_der b k u hu t ht).deriv]
  rcases hs with rfl | rfl <;> rcases hk with rfl | rfl <;>
    field_simp [ht.ne'] <;> ring

lemma td_prod (b k : ℝ) (u : ℝ → ℝ) (hu : TwiceDifferentiable u) :
    TwiceDifferentiable (fun x => prefactor b k x * u x) :=
  ⟨fun t ht => (prod_der b k u hu t ht).differentiableAt,
   fun t ht => (prod_der2 b k u hu t ht).differentiableAt⟩

lemma td_one : TwiceDifferentiable (fun _ => (1 : ℝ)) := by
  constructor <;> simp [differentiableAt_const]

lemma sol_pref (a s b k : ℝ) (hs : s = 1 ∨ s = -1) (hk : k = 1/2 ∨ k = -1/2)
    (hb : 2*k*(b+1)=s*a) : Solution a s (a^2+a-b*(b+1)) (prefactor b k) := by
  have h : Solution a s (a^2+a-b*(b+1)) (fun x => prefactor b k x * 1) := by
    refine ⟨td_prod b k _ td_one, fun t ht => ?_⟩
    rw [res_eq a s b k hs hk _ td_one t ht]
    simp [hb]
  simpa only [mul_one] using h

lemma not_int_zero (b k e : ℝ) (hb : b ≤ -1) (hk : k = 1/2 ∨ k = -1/2) (he : 0 < e) :
    ¬ IntegrableOn (fun t => prefactor b k t ^ 2) (Ioo 0 e) := by
  intro hi
  let d := min e 1
  have hd : 0 < d := lt_min he zero_lt_one
  have hj := (hi.mono_set (Ioo_subset_Ioo le_rfl (min_le_left e 1))).const_mul (Real.exp 1)
  have hm : ContinuousOn (fun t : ℝ => t ^ (b+b)) (Ioo 0 d) := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).continuousAt.continuousWithinAt
  have hpow : IntegrableOn (fun t : ℝ => t ^ (b+b)) (Ioo 0 d) := by
    apply hj.mono' (hm.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 d) measurableSet_Ioo] with t ht
    have ht1 : t ≤ 1 := ht.2.le.trans (min_le_right e 1)
    have hex : 1 ≤ Real.exp (1+k*t+k*t) := Real.one_le_exp_iff.mpr (by
      rcases hk with rfl | rfl <;> linarith [ht.1])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), Real.rpow_add ht.1,
      Real.exp_add, Real.exp_add] at *
    unfold prefactor
    have hh := mul_le_mul_of_nonneg_right hex (mul_nonneg (Real.rpow_nonneg ht.1.le b) (Real.rpow_nonneg ht.1.le b))
    nlinarith only [hh]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hd).mp hpow
  linarith

lemma not_int_inf (b R : ℝ) (hR : 0 < R) :
    ¬ IntegrableOn (fun t => prefactor b (1/2) t ^ 2) (Ioi R) := by
  intro hi
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp
    (isLittleO_rpow_exp_pos_mul_atTop (-b) (by norm_num : (0:ℝ)<1/2)).eventuallyLE
  let S := max M R
  have hj := hi.mono_set (Ioi_subset_Ioi (le_max_right M R))
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi S) := by
    apply hj.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi S) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hR.trans_le ((le_max_right M R).trans ht.le)
    have hh := hM t ((le_max_left M R).trans ht.le)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.rpow_neg ht0.le] at hh
    have hp := Real.rpow_pos_of_pos ht0 b
    have hle : 1 ≤ prefactor b (1/2) t := by
      unfold prefactor
      exact (inv_le_iff_one_le_mul₀ hp).mp hh
    simp only [norm_one]
    nlinarith
  rw [integrableOn_const_iff enorm_ne_top] at hc
  simpa [Real.volume_Ioi] using hc

end OMA.P_mo_320161

open OMA.P_mo_320161

theorem OMA.solution : type_of% @OMA.S_mo_320161.main := by
  intro a ha s hs
  refine ⟨?_, ?_, ?_⟩
  · intro h
    let b := -a-1
    let k := -s/2
    have hk : k = 1/2 ∨ k = -1/2 := by
      rcases hs with rfl | rfl <;> norm_num [k]
    have hb : 2*k*(b+1)=s*a := by dsimp [k,b]; ring
    obtain ⟨e,he,hi⟩ := h _ _ (sol_pref a s b k hs hk hb)
    exact not_int_zero b k e (by dsimp [b]; linarith) hk he hi
  · intro h
    let b := s*a-1
    obtain ⟨R,hR,hi⟩ := h _ _ (sol_pref a s b (1/2) hs (Or.inl rfl) (by dsimp [b]; ring))
    exact not_int_inf b R hR hi
  · intro b u hu
    constructor
    · intro h t ht
      have hr := h.2 t ht
      rw [res_eq a s b (-1/2) hs (Or.inr rfl) u hu t ht] at hr
      have hp : prefactor b (-1/2) t*t ≠ 0 := by
        unfold prefactor
        positivity
      have hh := (mul_eq_zero.mp hr).resolve_left hp
      linear_combination hh
    · intro h
      refine ⟨td_prod b (-1/2) u hu, fun t ht => ?_⟩
      rw [res_eq a s b (-1/2) hs (Or.inr rfl) u hu t ht]
      have hh := h t ht
      have hz : t*deriv (deriv u) t + (2*b+2+2*(-1/2)*t)*deriv u t +
          (2*(-1/2)*(b+1)-s*a)*u t = 0 := by linear_combination hh
      rw [hz, mul_zero]
