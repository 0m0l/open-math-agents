import OMAReductions.R_oeis_a383856_R1

/-!
Give the cube the product density with one-dimensional factor `max 0 (1 - |x|)`.
Along a ray this density is convex and decreasing as a function of the squared radius.
For a polynomial with sign pattern `(s-a)*(b-s)*P(s)^2`, the secant through `a`
and `b` bounds the signed integral. A bound on its first radial moment then compares
the integral with the density at radius `sqrt a`, whose spherical average is the
desired probability.

The Cartesian moments are rational. They are recovered as polynomial coefficients
from the one-dimensional triangular moments. The six certificates use integer
evaluations in a base large enough to recover each coefficient without carries.
-/


open scoped BigOperators
open MeasureTheory Set Metric
open OMA.S_oeis_a383856 OMA.R_oeis_a383856_R1

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private noncomputable def angular {d : ℕ} (r : ℝ) (x : Euc d) :=
  ∏ i, max 0 (1-r*|x i|)

private theorem angular_norm (d : ℕ) (x : Euc d) :
    angular ‖x‖ (‖x‖⁻¹ • x) = angular 1 x := by
  by_cases hz : x = 0
  · simp [hz, angular]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hz
  apply Finset.prod_congr rfl
  intro i _
  change max 0 (1 - ‖x‖ * |‖x‖⁻¹ * x i|) = _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn), ← mul_assoc, mul_inv_cancel₀ hn.ne']

private theorem angular_vanish {d : ℕ} (u : sphere (0 : Euc d) 1) {r : ℝ}
    (hr : 0 ≤ r) (h : (d : ℝ) < r^2) : angular r (u : Euc d) = 0 := by
  have hn : ‖(u : Euc d)‖ = 1 := by simpa using u.property
  have hsum : ∑ i, |(u : Euc d) i| ^ 2 = 1 := by
    have hn2 : ‖(u : Euc d)‖^2 = 1 := by rw [hn, one_pow]
    simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs] using hn2
  obtain ⟨i, hi⟩ : ∃ i : Fin d, 1 ≤ r * |(u : Euc d) i| := by
    by_contra! hlt
    have hle (i : Fin d) : (r * |(u : Euc d) i|)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀
        (mul_nonneg hr (abs_nonneg ((u : Euc d) i))) (hlt i).le 2
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
    simp only [mul_pow, ← Finset.mul_sum, hsum, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hh
    linarith
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact max_eq_left (by linarith)

private theorem angular_fit (l d : ℕ) (hd : 0 < d) :
    (∫ u : sphere (0 : Euc d) 1, angular ((l:ℝ)/10) (u : Euc d) ∂volume.toSphere) =
      fitProbability l d * (volume.toSphere (E := Euc d)).real univ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs : 0 < (volume.toSphere (E := Euc d)).real univ := by
    letI : NeZero (volume.toSphere (E := Euc d)) := ⟨Measure.toSphere_ne_zero volume⟩
    exact measureReal_univ_pos
  apply (div_eq_iff hs.ne').mp
  symm
  rw [measureReal_def, ← normalized_ball_direction volume]
  unfold fitProbability
  dsimp only
  congr 1
  apply setIntegral_congr_fun measurableSet_ball
  intro x _
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  change 1 - _ = 1-((l:ℝ)/10)*|‖x‖⁻¹ * x i|
  rw [abs_mul, abs_inv, abs_of_nonneg (norm_nonneg x)]
  ring

private theorem weighted_rays (d : ℕ) (hd : 0 < d) (Q : ℝ → ℝ)
    (hI : Integrable (fun x : Euc d => angular 1 x * Q (‖x‖ ^ 2)))
    (R : ℝ) (hR : 0 ≤ R) (hRd : (d : ℝ) ≤ R^2) :
    (∫ x : Euc d, angular 1 x * Q (‖x‖ ^ 2)) =
      ∫ u : sphere (0 : Euc d) 1, (∫ r in 0..R, r^(d-1) * (angular r (u : Euc d) * Q (r^2))) ∂volume.toSphere := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let μ : Measure (Euc d) := volume
  let H := fun (y : Euc d) (r : ℝ) => angular r y * Q (r^2)
  have he (x : Euc d) : H (‖x‖⁻¹ • x) ‖x‖ = angular 1 x * Q (‖x‖^2) := by
    simp [H, angular_norm]
  have hdim : Module.finrank ℝ (Euc d) = d := by simp [Euc]
  have hp : Integrable (fun p : sphere (0 : Euc d) 1 × Ioi (0 : ℝ) => H p.1 p.2)
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (Euc d) - 1))) := by
    rw [← μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (Homeomorph.measurableEmbedding _)]
    simp only [Function.comp_def, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, he]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : Euc d)).compl).mp hI.integrableOn
  simp_rw [← he]
  rw [radial_product μ H, integral_prod _ hp, hdim]
  apply integral_congr_ae
  filter_upwards with u
  rw [radial_measure_integral (d-1) (H u), intervalIntegral.integral_of_le hR]
  let f := fun r : ℝ => r^(d-1) * H u r
  change (∫ r in Ioi (0:ℝ), f r) = ∫ r in Ioc 0 R, f r
  rw [← integral_indicator measurableSet_Ioc]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
    (f := (Ioc 0 R).indicator f) (by
      intro x hx
      exact indicator_of_notMem (fun h => hx h.1) _)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  by_cases hb : r ≤ R
  · simp [Set.indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr, hb⟩)]
  · have hrR : R < r := lt_of_not_ge hb
    have hz := angular_vanish u (le_of_lt hr) (hRd.trans_lt ((sq_lt_sq₀ hR (le_of_lt hr)).mpr hrR))
    simp [f, H, hz, Set.indicator_of_notMem (show r ∉ Ioc 0 R from fun t => hb t.2)]
private theorem angular_anti_sqrt {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (s : Finset (Fin d)) :
    Antitone (fun t : ℝ => ∏ i ∈ s, max 0 (1-Real.sqrt t * |u i|)) := by
  intro t v htv
  apply Finset.prod_le_prod (fun _ _ => le_max_left ..)
  intro i _
  exact max_le_max_left 0 (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htv) (abs_nonneg _)) 1)

private theorem angular_convex_sqrt {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ (Ici 0) (fun t => angular (Real.sqrt t) u) := by
  classical
  have ih' (s : Finset (Fin d)) : ConvexOn ℝ (Ici 0)
      (fun t : ℝ => ∏ i ∈ s, max 0 (1-Real.sqrt t * |u i|)) := by
    induction s using Finset.induction_on with
    | empty => simpa using convexOn_const (1:ℝ) (convex_Ici (0:ℝ))
    | @insert j s hj ih =>
      let g := fun (t : ℝ) => max 0 (1-Real.sqrt t * |u j|)
      let h := fun (t : ℝ) => ∏ i ∈ s, max 0 (1-Real.sqrt t * |u i|)
      have hg : ConvexOn ℝ (Ici 0) g := by
        have hc := ((Real.strictConcaveOn_sqrt.concaveOn.smul (abs_nonneg (u j))).neg).add_const 1
        apply (convexOn_const (0:ℝ) (convex_Ici (0:ℝ))).sup
        change ConvexOn ℝ (Ici 0) (fun t : ℝ => 1 - Real.sqrt t * |u j|)
        have he : (fun t : ℝ => 1 - Real.sqrt t * |u j|) = fun t : ℝ => -(|u j| * Real.sqrt t)+1 := by
          funext t; ring
        rw [he]
        exact hc
      have ag : Antitone g := by
        simpa only [Finset.prod_singleton, g] using angular_anti_sqrt u {j}
      have hh := hg.mul ih (fun _ _ => le_max_left ..)
        (fun _ _ => Finset.prod_nonneg (fun _ _ => le_max_left ..))
        ((ag.antitoneOn _).monovaryOn ((angular_anti_sqrt u s).antitoneOn _))
      change ConvexOn ℝ (Ici 0) (fun t => g t * h t) at hh
      simpa only [Finset.prod_insert hj, g, h] using hh
  exact ih' Finset.univ

private theorem signed_secant {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f)
    {a b s w : ℝ} (ha : 0 ≤ a) (hb : a < b) (hs : 0 ≤ s) (hw : 0 ≤ w) :
    f s * ((s-a)*(b-s)*w) ≤
      (f a + ((f b-f a)/(b-a))*(s-a)) * ((s-a)*(b-s)*w) := by
  by_cases hsa : s = a
  · simp [hsa]
  let t := (f s-f a)/(s-a)
  let v := (f b-f a)/(b-a)
  have he : f s = f a+t*(s-a) := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr hsa]
    ring
  have hcomp : 0 ≤ (v-t)*(b-s) := by
    rcases le_total s b with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hf.secant_mono ha hs (ha.trans hb.le) hsa hb.ne' h))
        (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf.secant_mono ha (ha.trans hb.le) hs hb.ne' hsa h)) (sub_nonpos.mpr h)
  change _ ≤ (f a + v*(s-a)) * _
  rw [he]
  nlinarith only [mul_nonneg (mul_nonneg hcomp (sq_nonneg (s-a))) hw]

private theorem angular_secant_integral {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (a b R : ℝ) (ha : 0 ≤ a) (hb : a < b) (hR : 0 ≤ R) (Q : ℝ → ℝ) (hQ : Continuous Q)
    (hw : ∀ s ∈ Icc (0:ℝ) (R^2), ∃ w : ℝ, 0 ≤ w ∧ Q s = (s-a)*(b-s)*w)
    (hm : a * (∫ r in 0..R, r^(d-1)*Q (r^2)) ≤ ∫ r in 0..R, r^2*(r^(d-1)*Q (r^2))) :
    (∫ r in 0..R, r^(d-1)*(angular r u * Q (r^2))) ≤
      angular (Real.sqrt a) u * (∫ r in 0..R, r^(d-1)*Q (r^2)) := by
  let f := fun t : ℝ => angular (Real.sqrt t) u
  let v := (f b-f a)/(b-a)
  let K := fun r : ℝ => r^(d-1)*Q (r^2)
  have hv : v ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (angular_anti_sqrt u Finset.univ hb.le)) (sub_nonneg.mpr hb.le)
  have ic : Continuous (fun r : ℝ => r^(d-1)*(angular r u * Q (r^2))) := by
    unfold angular
    fun_prop
  have kC : Continuous K := by unfold K; fun_prop
  have kC' : Continuous (fun r : ℝ => r^2*K r) := by fun_prop
  have zC : Continuous (fun r : ℝ => (f a-v*a)*K r) := by fun_prop
  have vC : Continuous (fun r : ℝ => v*(r^2*K r)) := by fun_prop
  calc
    _ ≤ ∫ r in 0..R, (f a-v*a)*K r + v*(r^2*K r) := by
      apply intervalIntegral.integral_mono_on hR (ic.intervalIntegrable _ _) ((zC.add vC).intervalIntegrable _ _)
      intro r hr
      obtain ⟨w, hwp, he⟩ := hw (r^2) ⟨sq_nonneg _, by nlinarith [hr.1, hr.2, mul_self_le_mul_self hr.1 hr.2]⟩
      have hh := signed_secant (angular_convex_sqrt u) ha hb (sq_nonneg r) hwp
      rw [←he, Real.sqrt_sq hr.1] at hh
      have hh' := mul_le_mul_of_nonneg_left hh (pow_nonneg hr.1 (d-1))
      simp only [Pi.add_apply, K, v, f]
      nlinarith only [hh']
    _ = (f a-v*a)*(∫ r in 0..R, K r) + v*(∫ r in 0..R, r^2*K r) := by
      rw [intervalIntegral.integral_add (zC.intervalIntegrable _ _) (vC.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonpos_left hm hv
      change _ ≤ f a * ∫ r in 0..R, K r
      change v*(∫ r in 0..R,r^2*K r) ≤ v*(a*∫ r in 0..R,K r) at h
      linarith only [h]

private theorem area_even_bound (d k : ℕ) (hd : 0 < d) (h : d = 2*k) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real univ ≤
      (d : ℝ) * ((3.14159265358979323847 : ℝ)^k / (k.factorial : ℕ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hd' : Module.finrank ℝ E = d := by simp [E]
  rw [Measure.toSphere_real_apply_univ, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_even (hd'.trans h) (0:E) 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal
    (div_nonneg (pow_nonneg Real.pi_nonneg _) (Nat.cast_nonneg _)), hd']
  gcongr
  · exact hd'.le
  · exact Real.pi_lt_d20.le

private theorem area_odd_bound (d k : ℕ) (hd : 0 < d) (h : d = 2*k+1) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere).real univ ≤
      (d : ℝ) * ((3.14159265358979323847 : ℝ)^k * 2^(k+1) / (d.doubleFactorial : ℕ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hd' : Module.finrank ℝ E = d := by simp [E]
  rw [Measure.toSphere_real_apply_univ, measureReal_def,
    InnerProductSpace.volume_ball_of_dim_odd (hd'.trans h) (0:E) 1]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, hd', ENNReal.toReal_ofReal
    (div_nonneg (mul_nonneg (pow_nonneg Real.pi_nonneg _) (pow_nonneg (by norm_num : 0 ≤ (2:ℝ)) (k+1))) (Nat.cast_nonneg _))]
  gcongr
  · exact hd'.le
  · exact Real.pi_lt_d20.le
def triMom : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | d+1, k => ∑ j ∈ Finset.range (k+1),
      (k.choose j : ℚ) * (2 / ((2*(j : ℚ)+1)*(2*(j : ℚ)+2))) * triMom d (k-j)

private theorem triOne (k : ℕ) :
    (∫ t : ℝ, max 0 (1-|t|) * (t^2)^k) =
      2 / ((2*(k : ℝ)+1)*(2*(k : ℝ)+2)) := by
  have h := integral_comp_abs (f := fun x : ℝ => max 0 (1-x) * (x^2)^k)
  simp only [sq_abs] at h
  rw [h]
  have ht : (∫ t in Ioi (0 : ℝ), max 0 (1-t) * (t^2)^k) =
      ∫ t in (0 : ℝ)..1, (t^(2*k) - t^(2*k+1)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    congr 1
    funext x
    by_cases hp : 0 < x
    · by_cases hl : x ≤ 1
      · rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hp),
          Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hp, hl⟩),
          max_eq_right (sub_nonneg.mpr hl), ← pow_mul, pow_succ]
        ring
      · simp [hp, hl, max_eq_left (by linarith : 1-x ≤ 0)]
    · simp [hp]
  rw [ht, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
  simp only [one_pow, zero_pow (by omega : 2*k+1 ≠ 0),
    zero_pow (by omega : 2*k+1+1 ≠ 0), sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring

private noncomputable def triFactor {d : ℕ} (x : Fin d → ℝ) (k : ℕ) : ℝ :=
  (∏ i, max 0 (1-|x i|)) * (∑ i, (x i)^2)^k

private theorem triFactorIntegrable (d k : ℕ) :
    Integrable (fun x : Fin d → ℝ => triFactor x k) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold triFactor
    fun_prop
  · apply HasCompactSupport.intro' (K := Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => 1))
      isCompact_Icc isClosed_Icc
    intro x hx
    have hi : ∃ i, 1 ≤ |x i| := by
      by_contra! hn
      apply hx
      exact ⟨fun i => ((abs_lt.mp (hn i)).1).le, fun i => ((abs_lt.mp (hn i)).2).le⟩
    obtain ⟨i, hi⟩ := hi
    unfold triFactor
    rw [Finset.prod_eq_zero (f := fun i => max 0 (1-|x i|)) (Finset.mem_univ i) (max_eq_left (by linarith : 1-|x i| ≤ 0)), zero_mul]

private theorem triOneIntegrable (k : ℕ) :
    Integrable (fun t : ℝ => max 0 (1-|t|) * (t^2)^k) := by
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · apply HasCompactSupport.intro' (K := Icc (-1 : ℝ) 1) isCompact_Icc isClosed_Icc
    intro x hx
    have hh : 1 ≤ |x| := by
      by_contra! hn
      exact hx ⟨(abs_lt.mp hn).1.le, (abs_lt.mp hn).2.le⟩
    rw [max_eq_left (by linarith : 1-|x| ≤ 0), zero_mul]

private theorem triFactorMoment (d k : ℕ) :
    (∫ x : Fin d → ℝ, triFactor x k) = (triMom d k : ℝ) := by
  induction d generalizing k with
  | zero =>
    cases k <;> simp [triMom, triFactor, measureReal_def, volume_pi]
  | succ d ih =>
    let term (j : ℕ) (x : ℝ × (Fin d → ℝ)) : ℝ :=
      (k.choose j : ℝ) * ((max 0 (1-|x.1|) * (x.1^2)^j) * triFactor x.2 (k-j))
    have termInt (j : ℕ) : Integrable (term j) := by
      exact ((triOneIntegrable j).mul_prod (triFactorIntegrable d (k-j))).const_mul _
    have step : (∫ x : Fin (d+1) → ℝ, triFactor x k) =
        ∫ x : ℝ × (Fin d → ℝ), ∑ j ∈ Finset.range (k+1), term j x := by
      rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm.integral_comp']
      congr 1
      funext x
      simp only [triFactor, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk,
        Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold term triFactor
      ring
    rw [step, integral_finsetSum _ (fun j _ => termInt j)]
    simp only [triMom, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div,
      Rat.cast_ofNat, Rat.cast_add, Rat.cast_one]
    apply Finset.sum_congr rfl
    intro j _
    unfold term
    rw [integral_const_mul, Measure.volume_eq_prod ℝ (Fin d → ℝ), integral_prod_mul (μ := volume) (ν := volume)
      (fun t : ℝ => max 0 (1-|t|) * (t^2)^j) (fun x : Fin d → ℝ => triFactor x (k-j)), triOne, ih]
    ring

theorem triMoment (d k : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d), (∏ i, max 0 (1-|x i|)) * (‖x‖^2)^k) =
      (triMom d k : ℝ) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  simpa only [triFactor, Function.comp_def, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using
    triFactorMoment d k

theorem triMomentIntegrable (d k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      (∏ i, max 0 (1-|x i|)) * (‖x‖^2)^k) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  simpa only [triFactor, Function.comp_def, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using
    triFactorIntegrable d k
private noncomputable def packPoly : List ℕ → Polynomial ℕ
  | [] => 0
  | x::xs => Polynomial.C x + Polynomial.X * packPoly xs

private theorem packPoly_coeff (l : List ℕ) (k : ℕ) :
    (packPoly l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [packPoly, List.getD]
  | cons x xs ih => cases k <;> simp [packPoly, Polynomial.coeff_X_mul, ih, List.getD]

private theorem packPoly_eval_one (l : List ℕ) : (packPoly l).eval 1 = l.sum := by
  induction l <;> simp [packPoly, *]

private def packValLinear (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x + (packValLinear w xs <<< w)

private theorem packValLinear_eq (w : ℕ) (l : List ℕ) :
    packValLinear w l = (packPoly l).eval (2^w) := by
  induction l with
  | nil => simp [packValLinear, packPoly]
  | cons x xs ih => simp [packValLinear, packPoly, Nat.shiftLeft_eq, ih, mul_comm]

private theorem pack_split (w n : ℕ) (l : List ℕ) :
    packValLinear w l = packValLinear w (l.take n) + (packValLinear w (l.drop n) <<< (w*n)) := by
  induction n generalizing l with
  | zero => simp [packValLinear]
  | succ n ih =>
    cases l with
    | nil => simp [packValLinear]
    | cons v vs =>
      simp only [packValLinear, List.take_succ_cons, List.drop_succ_cons, Nat.shiftLeft_eq]
      rw [ih vs, Nat.shiftLeft_eq, Nat.mul_succ, pow_add]
      ring

private def packBlock (w : ℕ) : ℕ → List ℕ → ℕ
  | 0, l => l.headD 0
  | k+1, l =>
      let m := 2^k
      packBlock w k (l.take m) + (packBlock w k (l.drop m) <<< (w*m))

private theorem packBlock_eq (w k : ℕ) (l : List ℕ) (h : l.length ≤ 2^k) :
    packBlock w k l = packValLinear w l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp [packBlock, packValLinear]
    | cons a l =>
      have hz : l = [] := by simpa using h
      simp [hz, packBlock, packValLinear]
  | succ k ih =>
    rw [packBlock,
      ih (l.take (2^k)) (by simp),
      ih (l.drop (2^k)) (by rw [List.length_drop]; rw [pow_succ] at h; omega),
      ← pack_split]

private def packVal (w : ℕ) (l : List ℕ) : ℕ := packBlock w (l.length.log2+1) l

private theorem packVal_eq (w : ℕ) (l : List ℕ) :
    packVal w l = (packPoly l).eval (2^w) := by
  rw [packVal, packBlock_eq _ _ _ Nat.lt_log2_self.le, packValLinear_eq]

private theorem pack_digit (p : Polynomial ℕ) (B k : ℕ) (h : p.eval 1 < B) :
    (p.eval B / B^k) % B = p.coeff k := by
  have step (q : Polynomial ℕ) (z : ℕ) :
      q.eval z = q.coeff 0 + z*q.divX.eval z := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, add_comm] using (congrArg (Polynomial.eval z) (Polynomial.X_mul_divX_add q)).symm
  induction k generalizing p with
  | zero =>
    have hc : p.coeff 0 < B := by rw [step p 1] at h; simpa using lt_of_le_of_lt (Nat.le_add_right _ _) h
    simp [step p B, Nat.mod_eq_of_lt hc]
  | succ k ih =>
    have hu := step p 1
    simp only [one_mul] at hu
    have hc : p.coeff 0 < B := by omega
    have hb : 0 < B := by omega
    have hd : p.divX.eval 1 < B := by omega
    rw [pow_succ', ← Nat.div_div_eq_div_mul, step p B, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt hc, zero_add, ih _ hd, Polynomial.coeff_divX]

private def packPow (a m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n+1 => (packPow a m n * a) % m

private theorem packPow_eq (a m n : ℕ) : packPow a m n = a^n % m := by
  induction n with
  | zero => simp [packPow]
  | succ n ih => rw [packPow, ih, pow_succ, Nat.mod_mul_mod]

private def packedCoeff (l : List ℕ) (d w N k : ℕ) : ℕ :=
  let base := 1 <<< w
  let packed := packPow (packVal w l) (1 <<< (w*(N+1))) d
  (packed >>> (w*k)) % base

private theorem packedCoeff_eq (l : List ℕ) (d w N k : ℕ)
    (hB : l.sum^d < 1 <<< w) (hk : k ≤ N) :
    packedCoeff l d w N k = ((packPoly l)^d).coeff k := by
  rw [Nat.one_shiftLeft] at hB
  unfold packedCoeff
  simp only [packPow_eq, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, pow_mul, packVal_eq]
  let B := 2^w
  have he : N+1 = k + (N+1-k) := by omega
  have hd : B ∣ B^(N+1-k) := dvd_pow_self B (by omega : N+1-k ≠ 0)
  change (((packPoly l).eval B)^d % B^(N+1) / B^k) % B = _
  rw [he, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, ← Polynomial.eval_pow]
  exact pack_digit _ _ _ (by simpa [packPoly_eval_one, B] using hB)

open Finset

theorem triMom_packed (d k D : ℕ) (A : Polynomial ℕ) (hD : 0 < D)
    (hA : ∀ i ≤ k, (A.coeff i : ℚ) =
      (D : ℚ)/(((i+1).factorial : ℚ)*(2*(i : ℚ)+1))) :
    triMom d k = (k.factorial : ℚ) * ((A^d).coeff k : ℚ)/(D : ℚ)^d := by
  induction d generalizing k with
  | zero =>
    cases k <;> simp [triMom, Polynomial.coeff_one]
  | succ d ih =>
    rw [triMom, pow_succ' A, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik := Finset.mem_range_succ_iff.mp hi
    rw [Nat.cast_mul, hA i hik, ih (k-i) (fun j hj => hA j (by omega)),
      Nat.cast_choose ℚ hik, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
      pow_succ (D : ℚ)]
    have hDi : (D : ℚ) ≠ 0 := by positivity
    field_simp <;> ring
private def linForm (mom : ℕ → ℚ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | q :: qs, k => q * mom k + linForm mom qs (k+1)

private noncomputable def pval : List ℚ → ℝ → ℝ
  | [], _ => 0
  | q :: qs, x => q + x * pval qs x

private theorem pcontinu (p : List ℚ) : Continuous (pval p) := by
  induction p with
  | nil => exact continuous_const
  | cons v vs ih => exact continuous_const.add (continuous_id.mul ih)

private theorem integrate_poly {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w f : X → ℝ) (M : ℕ → ℚ)
    (hi : ∀ k : ℕ, Integrable (fun x => w x * (f x)^k) μ)
    (hm : ∀ k : ℕ, (∫ x, w x * (f x)^k ∂μ) = (M k : ℝ))
    (p : List ℚ) (k : ℕ) :
    Integrable (fun x => w x * (f x)^k * pval p (f x)) μ ∧
    (∫ x, w x * (f x)^k * pval p (f x) ∂μ) = (linForm M p k : ℝ) := by
  induction p generalizing k with
  | nil => simp [pval, linForm]
  | cons v vs ih =>
    have he : (fun x => w x * (f x)^k * pval (v::vs) (f x)) =
        fun x => (v:ℝ)*(w x*(f x)^k) + w x*(f x)^(k+1)*pval vs (f x) := by
      funext x
      simp only [pval,pow_succ]
      ring
    rw [he]
    obtain ⟨ih₁, ih₂⟩ := ih (k+1)
    exact ⟨((hi k).const_mul _).add ih₁, by
      rw [integral_add ((hi k).const_mul _) ih₁, integral_const_mul, hm, ih₂]
      simp [linForm]⟩

private def rayMoment (d : ℕ) (R : ℚ) (k : ℕ) : ℚ :=
  R^(d+2*k)/((d+2*k:ℕ):ℚ)

private theorem radial_poly (d : ℕ) (hd : 0 < d) (R : ℚ) (hR : 0 ≤ R) (p : List ℚ) (k : ℕ) :
    (∫ r in (0:ℝ)..R, r^(d-1) * (r^2)^k * pval p (r^2)) =
      (linForm (rayMoment d R) p k : ℝ) := by
  have hr : (0:ℝ) ≤ R := by exact_mod_cast hR
  rw [intervalIntegral.integral_of_le hr]
  apply (integrate_poly (volume.restrict (Ioc (0:ℝ) (R:ℝ))) (fun r => r^(d-1))
    (fun r => r^2) (rayMoment d R) ?_ ?_ p k).2
  · intro n
    exact ((show Continuous fun r : ℝ => r^(d-1)*(r^2)^n by fun_prop).intervalIntegrable 0 R).1
  · intro n
    simp only [← pow_mul, ← pow_add]
    rw [← intervalIntegral.integral_of_le hr, integral_pow]
    have he : d - 1 + 2*n + 1 = d + 2*n := by omega
    rw [he, zero_pow (by omega : d+2*n ≠ 0), sub_zero]
    simp [rayMoment, Nat.cast_sub (by omega : 1 ≤ d)] <;> ring

private theorem certificate_bound (l d : ℕ) (hd : 0 < d) (t R a b area : ℚ) (q : List ℚ)
    (hq : ∀ s : ℝ, ∃ w : ℝ, 0 ≤ w ∧ pval q s = (s-a)*(b-s)*w)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hc : ((l : ℚ)/10)^2 = a) (hb : a < b)
    (hR : 0 ≤ R) (hRd : (d : ℚ) ≤ R^2)
    (hArea : (volume.toSphere (E := Euc d)).real univ ≤ (area : ℝ))
    (hm : 0 < linForm (rayMoment d R) q 0)
    (hm1 : a * linForm (rayMoment d R) q 0 ≤
      linForm (rayMoment d R) q 1)
    (hn : t * area * linForm (rayMoment d R) q 0 ≤
      linForm (triMom d) q 0) :
    (t : ℝ) ≤ fitProbability l d := by
  let Q := pval q
  let M := (linForm (rayMoment d R) q 0 : ℝ)
  let A := (volume.toSphere (E := Euc d)).real univ
  have hQ : Continuous Q := pcontinu _
  have liftLE {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
  have hM : 0 < M := Rat.cast_pos.mpr hm
  have hA : 0 < A := by
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    letI : NeZero (volume.toSphere (E := Euc d)) := ⟨Measure.toSphere_ne_zero volume⟩
    exact measureReal_univ_pos
  have croot : Real.sqrt (a:ℝ) = (l:ℝ)/10 := by
    have hc' := congrArg (fun x : ℚ => (x:ℝ)) hc
    push_cast at hc'
    rw [← hc', Real.sqrt_sq (by positivity)]
  have iz : (∫ r in (0:ℝ)..R, r^(d-1)*Q (r^2)) = M := by
    simpa [Q,M] using radial_poly d hd R hR q 0
  have io : (∫ r in (0:ℝ)..R, r^2*(r^(d-1)*Q (r^2))) = (linForm (rayMoment d R) q 1 : ℝ) := by
    simpa [Q, mul_assoc, mul_left_comm, mul_comm] using radial_poly d hd R hR q 1
  have bound (u : Euc d) :
      (∫ r in (0:ℝ)..R, r^(d-1)*(angular r u*Q (r^2))) ≤ angular ((l:ℝ)/10) u * M := by
    rw [← croot, ← iz]
    apply angular_secant_integral u a b R (by exact_mod_cast ha) (by exact_mod_cast hb)
      (by exact_mod_cast hR) Q hQ
    · intro s _
      exact hq s
    · rw [iz, io]
      simpa [M] using liftLE hm1
  have hit (k : ℕ) : Integrable (fun x : Euc d => angular 1 x*(‖x‖^2)^k) := by
    simpa [angular] using triMomentIntegrable d k
  have hmt (k : ℕ) : (∫ x : Euc d, angular 1 x*(‖x‖^2)^k) = (triMom d k : ℝ) := by
    simpa [angular] using triMoment d k
  obtain ⟨hi, hv⟩ := integrate_poly (volume : Measure (Euc d)) (angular 1) (fun x => ‖x‖^2)
    (triMom d) hit hmt q 0
  simp only [pow_zero, mul_one] at hi hv
  have hub : (linForm (triMom d) q 0 : ℝ) ≤ fitProbability l d * A * M := by
    rw [← hv, weighted_rays d hd Q hi R (by exact_mod_cast hR) (by simpa using liftLE hRd),
      ← angular_fit l d hd, ← integral_mul_const]
    apply integral_mono
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      dsimp [Function.uncurry,angular,Euc]
      fun_prop
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      dsimp [angular,Euc]
      fun_prop
    · exact fun u => bound u
  have hl : (t:ℝ)*area*M ≤ (linForm (triMom d) q 0 : ℝ) := by simpa [M] using liftLE hn
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht
  exact (le_of_mul_le_mul_right · hA) ((le_of_mul_le_mul_right · hM)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hArea ht') hM.le).trans (hl.trans hub)))

private theorem linForm_agree (m v : ℕ → ℚ) (p : List ℚ) (k N : ℕ)
    (h : k+p.length ≤ N+1) (hv : ∀ j ≤ N, m j = v j) :
    linForm m p k = linForm v p k := by
  induction p generalizing k with
  | nil => rfl
  | cons q qs ih =>
    simp only [linForm,List.length_cons] at *
    rw [hv k (by omega), ih (k+1) (by omega)]
private theorem packLin_div (p : List ℚ) (k : ℕ) (f : ℕ → ℚ) (z : ℚ) :
    linForm (fun j => f j / z) p k = linForm f p k / z := by
  induction p generalizing k with
  | nil => simp [linForm]
  | cons a as ih =>
    simp only [linForm, ih]
    ring

private def packedTerms (N D : ℕ) : List ℕ :=
  (List.range (N+1)).map fun i => D / ((i+1).factorial * (2*i+1))

private def packedDenOK (N D : ℕ) : Bool :=
  (List.range (N+1)).all fun i => D % ((i+1).factorial * (2*i+1)) == 0

private theorem packedTerms_coeff (N D j : ℕ) (h : packedDenOK N D = true) (hj : j ≤ N) :
    (((packPoly (packedTerms N D)).coeff j : ℕ) : ℚ) =
      (D : ℚ) / (((j+1).factorial : ℚ)*(2*(j:ℚ)+1)) := by
  have ha := (List.all_eq_true.mp h) j (List.mem_range.mpr (show j < N+1 by omega))
  have hd : (j+1).factorial*(2*j+1) ∣ D := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp ha)
  rw [packPoly_coeff, packedTerms, List.getD, List.getElem?_map,
      List.getElem?_range (show j < N+1 by omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [Nat.cast_div hd (by positivity)]
  push_cast
  rfl

private def triExplicit (d N w D : ℕ) (p : List ℚ) (k : ℕ) : ℚ :=
  let u := packPow (packVal w (packedTerms N D)) (1 <<< (w*(N+1))) d
  let base := 1 <<< w
  let v := linForm (fun i => (i.factorial : ℚ) * (((u >>> (w*i)) % base : ℕ) : ℚ)) p k
  v / (D : ℚ)^d

private theorem triExplicit_eq (d N w D : ℕ) (p : List ℚ) (k : ℕ)
    (h : k+p.length ≤ N+1) (hD : 0 < D) (hcheck : packedDenOK N D = true)
    (hb : (packedTerms N D).sum ^ d < 1 <<< w) :
    linForm (triMom d) p k = triExplicit d N w D p k := by
  let c := fun i => (i.factorial : ℚ) * (packedCoeff (packedTerms N D) d w N i : ℚ)
  have hv (j : ℕ) (hj : j ≤ N) : triMom d j = c j / (D:ℚ)^d := by
    rw [triMom_packed d j D (packPoly (packedTerms N D)) hD
      (fun i hi => packedTerms_coeff N D i hcheck (hi.trans hj))]
    unfold c
    rw [packedCoeff_eq _ d w N j hb hj]
  rw [linForm_agree (triMom d) (fun j => c j / (D:ℚ)^d) p k N h hv, packLin_div]
  rfl
private def alternateCast : List ℕ → ℚ → List ℚ
  | [], _ => []
  | n::ns, sign => sign * n :: alternateCast ns (-sign)

private theorem alternate_val (l : List ℕ) (sign : ℚ) (x : ℝ) :
    pval (alternateCast l sign) x =
      (sign : ℝ) * (packPoly l).eval₂ (Nat.castRingHom ℝ) (-x) := by
  induction l generalizing sign with
  | nil => simp [alternateCast, pval, packPoly]
  | cons n ns ih =>
    simp only [alternateCast, pval, Rat.cast_mul, Rat.cast_natCast, ih, Rat.cast_neg,
      packPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Nat.coe_castRingHom]
    ring

private noncomputable def fullPoly (l : List ℕ) (A D B E : ℕ) : Polynomial ℕ :=
  (Polynomial.C A + Polynomial.X * Polynomial.C D) *
    (Polynomial.C B + Polynomial.X * Polynomial.C E) * (packPoly l)^2

private theorem full_given_weight (l v : List ℕ) (w A D B E : ℕ) (a b : ℝ)
    (hB : (A+D)*(B+E)*l.sum^2 < 1 <<< w) (hv : v.sum < 1 <<< w)
    (he : packVal w v = (A+(D <<< w))*(B+(E <<< w))*(packVal w l)^2)
    (ha : a*D = A) (hb : b*E = B) (s : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ pval (alternateCast v (-1)) s = (s-a)*(b-s)*t := by
  let q := fullPoly l A D B E
  have eval (z : ℕ) : q.eval z = (A+D*z)*(B+E*z)*(packPoly l).eval z^2 := by
    simp only [q, fullPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
    <;> ring
  rw [Nat.one_shiftLeft] at hv hB
  have hq : q.eval 1 < 2^w := by simpa only [eval, mul_one, packPoly_eval_one] using hB
  have he' : (packPoly v).eval (2^w) = q.eval (2^w) := by
    simpa only [eval, packVal_eq, Nat.shiftLeft_eq] using he
  have hpoly : packPoly v = q := by
    ext k
    have h₁ := pack_digit (packPoly v) (2^w) k (by simpa only [packPoly_eval_one] using hv)
    have h₂ := pack_digit q (2^w) k hq
    rw [he'] at h₁
    exact h₁.symm.trans h₂
  refine ⟨(D:ℝ)*E*((packPoly l).eval₂ (Nat.castRingHom ℝ) (-s))^2, by positivity, ?_⟩
  rw [alternate_val, hpoly]
  dsimp only [q, fullPoly]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_pow, Nat.coe_castRingHom, Rat.cast_neg, Rat.cast_one]
  rw [←ha, ←hb]
  ring
private def expandDigits (p q : ℕ) (xs : List (ℕ × ℕ × ℕ)) : List ℕ :=
  xs.map fun x => x.1 * p^x.2.1 * q^x.2.2
set_option maxRecDepth 100000 in
private def mag5 : List ℕ := expandDigits 32 81
  [(211242083895,0,12),
   (11627095355261,1,11),
   (199680676817149,2,10),
   (1551228327805940,3,9),
   (6424228747655466,4,8),
   (15668432823562224,5,7),
   (754570748538329,7,6),
   (24509312418065040,7,5),
   (520599775555801,9,4),
   (235084789491314,10,3),
   (67782365440240,11,2),
   (11308813435216,12,1),
   (831490405936,13,0)]

set_option maxRecDepth 100000 in
private def digits5 : List ℕ := expandDigits 32 81
  [(128140449866912653790029301925,0,25),
   (37695187247958799807923071089095060,0,23),
   (54991070539128763130892782435605417,2,22),
   (45111074938406320881747206222675162972,2,21),
   (22638031811157654835943245195575137547,4,20),
   (7876650149701379649484268621531436056468,4,19),
   (61083633723607437812756732032197749236184,5,18),
   (350730622490627685954082622250796623197552,6,17),
   (47926452088876762043591675666057714688635,8,16),
   (5220200544597198326954418451509382403786448,8,15),
   (439760694904411817828450730906069915309173,10,14),
   (29744424366582202107944943605757134741853,12,13),
   (1671872585313981927564796262624202166052264,12,12),
   (75081718128310832942641987638805233728782,14,11),
   (88787946877203065941499105792006708661062,15,10),
   (86706431989647164039677284666097991278307,16,9),
   (70016839318087114012806854618671846236934,17,8),
   (46705989499825297284985210823987971287340,18,7),
   (25644701119770758310807523007372868836696,19,6),
   (11512499114868346590629845011387413477808,20,5),
   (130652341224343410311188864550966215615,22,4),
   (37772216731576237797307201350479982216,23,3),
   (265209063365786461746387599043883311,25,2),
   (1427908055317807245942158422838453264,25,1),
   (5288626714194133790849261546449796,27,0),
   (4860269258727354361161657042425,28,0),
   (2109913010142865185657031250,29,0)]

private def den5 : ℕ := 1324998077109673720161418533376229376000000
private def kernel5 := alternateCast digits5 (-1)
private def witness5_0 : ℚ := 5053215026045436204584687497086531729492037247901452657783518373395373778901508132630331482763844911/778663626548327468748800
private def witness5_1 : ℚ := 339528622646173799647441443816372003121242151017024737212491310335094781218881736977110557773278999787/43238733144801242970521600
private def witness5_2 : ℚ := 12555126899632047130002961439762469094009598221367130611586694398192228591193911375363713059917984690763000483/6631785266186184068694643348309875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad5_0 : linForm (rayMoment 5 (9/4)) kernel5 0 = witness5_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad5_1 : linForm (rayMoment 5 (9/4)) kernel5 1 = witness5_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num5 : linForm (triMom 5) kernel5 0 = witness5_2 := by
  rw [triExplicit_eq 5 26 701 den5 kernel5 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case5 : (1/100 : ℝ) ≤ fitProbability 11 5 := by
  rw [show (1/100 : ℝ) = ((1/100 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 11 5 (by decide) (1/100) (9/4) (121/100) (1922317/1000000) (5*(22/7)^2*2^3/15) kernel5 (full_given_weight mag5 digits5 280 121 100 1922317 1000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_odd_bound 5 2 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad5_0]
    decide +kernel
  · rw [rad5_0, rad5_1]
    decide +kernel
  · rw [rad5_0, num5]
    decide +kernel

set_option maxRecDepth 100000 in
private def mag6 : List ℕ := expandDigits 8 25
  [(72909601289,0,40),
   (591062946209748,0,39),
   (13688128184624113,2,38),
   (141549677883327914,4,37),
   (6707568341780135347,5,36),
   (205937942854729796602,6,35),
   (551854248166484462933,8,34),
   (8689852413169338276676,9,33),
   (104270960684805941901054,10,32),
   (122547930565471571242061,12,31),
   (922870182070781069932853,13,30),
   (708197665285741881372810,15,29),
   (28767811853856973410552996,15,28),
   (122280069152107348171285964,16,27),
   (54939693287029904838044870,18,26),
   (21051640572344999348884987,20,25),
   (443462863048782681128771172,20,24),
   (126145330683190125339193331,22,23),
   (249344500784126436133911716,23,22),
   (6717281696072404382263645,26,21),
   (81091675485562141134511682,26,20),
   (107384255058062372920877638,27,19),
   (125033043374382396623667916,28,18),
   (16021080613270584642631998,30,17),
   (14467071074390838279010902,31,16),
   (1438366874243556161906407,33,15),
   (1006887535802387398302895,34,14),
   (619331843517303760926324,35,13),
   (333896844542510258231332,36,12),
   (19653079161430154326646,38,11),
   (1005575334812865671253,40,10),
   (355593047733487354317,41,9),
   (13469203487990995121,43,8),
   (27684631012654423340,43,7),
   (743320327343946165,45,6),
   (130964499860973237,46,5),
   (737138411983166,47,5),
   (1990932924630692,48,3),
   (19377819175585,50,2),
   (967822807818,51,1),
   (23281191748,52,0)]

set_option maxRecDepth 100000 in
private def digits6 : List ℕ := expandDigits 8 25
  [(1654236916476003441991389495564,0,80),
   (26873748546063045916267723254914971,0,79),
   (746616047716968282620237578127890327,1,79),
   (44163483321378194287391275105521390502742,1,77),
   (924241498485265260428014988991478859219777,3,76),
   (101126921609979082347619724500993440920809459,4,75),
   (982486675629568512350082495326817428795540882,6,74),
   (894769728492455871726676595718383645787058756,9,73),
   (2600450989349181497622699588636613803660711392372,8,72),
   (11831852327298241421333466918726759434587594525221,10,71),
   (352905462423237852239499977047254856413932212070022,11,70),
   (43894096540237167036815703392688721422988818890769,13,70),
   (23097980753873262018726482567297771027034127378883029,14,68),
   (416386612653115700850424223859017752200081223195398514,15,67),
   (6494781695098692463015282495357648486258237267598898124,16,66),
   (88430572623308572148232038521942457384577639429286147772,17,65),
   (5295460498865011423268015180092894388525545621467788531,19,65),
   (21938272298541866210539232649341532595667865368723577723,22,63),
   (13264883303988761788116425814895114805245620249775902173892,21,62),
   (14028385163801703860875069302741679590080585387415995778774,23,61),
   (106788605369031390147768828976472093032587845854680082916206,24,60),
   (91816025551312343028722527610497797066509842180666772714511,26,59),
   (572839818317383621775403921429888765830121665715857484608724,27,58),
   (3253031249859925282863696379526752506264838311872021028872266,28,57),
   (84338531635352315040254669491254874092646230867776386905654,30,57),
   (10011473621958484669363972753430395227038698095960675416231143,31,55),
   (43645323768730005248563985656385438080196778078609221165011362,32,54),
   (175118520736884028233629438045878897862759754847931558766743674,33,53),
   (81012267665979146080096233071966093033699240651563661564030515,35,52),
   (277111394080067421304977194626055626169889296613252332558753570,36,51),
   (109716328787026720991912248293094025351521250899084806615985084,38,50),
   (322346966402867235912154877441681765315804216704669297662516394,39,49),
   (879837539206743532655895525041201779788980417711641306736803684,40,48),
   (2234253931825301606335639671763439742278897002220233386179828438,41,47),
   (660686760438059476805575773058809415515312359170767929029955227,43,46),
   (1457787531093750384615222871748799661822094007002170217865527021,44,45),
   (3003409623592531608490304623031575980791474805048617667358405476,45,44),
   (722934386503346512800716549323454179653889440358097435324337911,47,43),
   (1302319924662139488497310515468477898965003107381970410143693796,48,42),
   (274562784053892691603367786211519130606795424390026357695680662,50,41),
   (433873548875294402835413414567632598740052289819681514666227830,51,40),
   (642787709979476126796017151433110521439199662926846453006127302,52,39),
   (111661702624572722334782093324356138482132528066861485331356613,54,38),
   (1165057658719416830982115383274584879858031902187346408945881820,54,37),
   (22290346617544645625009711255549493031568972630936821010821899,57,36),
   (205063251416249403360897813420469556175419369461641049492488306,57,35),
   (3461162106911258354307281612744805922658428292107788643645657,60,34),
   (28101291386144143911944233697819850261525587366269653026676094,60,33),
   (26796227280758408435195938902138456198808381781904065065484964,61,32),
   (24007766027842020601850868917755627500929815390775212510884684,62,31),
   (315749316340659905355251799097138966392562656355499080217999,65,30),
   (1997194826378715572821538673252730163787698618564421783152204,65,29),
   (185362675157912573275689259124607659671100336355996254323310,67,28),
   (129200505344423851807697940474322094073322062079948026844327,68,27),
   (84500670880497003560775611204021818939405474925380150033412,69,26),
   (6478569972846080375135017040467447463407668886431357411937,71,25),
   (3724021344576318430662106137181117048158744406621922322468,72,24),
   (2004603272443265227036689777624130310780550118087332453682,73,23),
   (126194687452081793386557782799044538428958662338357037829,75,22),
   (59397986609810912448213492433109213279325936114838225116,76,21),
   (26097830893773712621110959500764052216182148463716604012,77,20),
   (1336127840137842135977923140409635339841896595440359797,79,19),
   (509327631169453402435934394478772388877498176610338180,80,18),
   (180377299251586247749912772520193490315808205038562588,81,17),
   (7403270642959792783973583632823302484038529977349167,83,16),
   (2248484591178361730030244866781797549361493967293338,84,15),
   (78748838870093012409417918289187300424782890529223,86,14),
   (2536593381548606687830137046802089169794707584399,88,13),
   (4792524329837455574972217834049690952503831183026,88,12),
   (1033115241697682074476516269685513863865013353324,89,11),
   (25289843637260772733280564867857602089286531228,91,10),
   (4474220867548297692918081900949221710914509455,92,9),
   (710394804897705517261346123785912898027062372,93,8),
   (100424142556546651015178899638090335738480260,94,7),
   (1564668499563270647932834705952048403011460,96,6),
   (169893896074176050834525815272417701971374,97,5),
   (1977977936112538174898623743226867169933,99,4),
   (154849924584779777837403100521003718283,100,3),
   (1238684837028073548715059779707840306,102,2),
   (497779889658184846487611596678066916,102,1),
   (2300772701568023156617415291335786,104,0),
   (89089365403402665458949636422,105,1),
   (338758680754464559690,107,4)]

private def den6 : ℕ := 37045479260605134341404429286793335936750562754217926901248244856340168781251453381329525236714570720992164323198987202598662334496587172115773600563200000000000000000000
private def kernel6 := alternateCast digits6 (-1)
private def witness6_0 : ℚ := 957903019914663421239618839030675259466066730872786638454170612899683630829363127971102724265057572759707279194060335325263048915597524808618334901666457881219685077667236328125/113596918919647672896619889991763968
private def witness6_1 : ℚ := 62761827052440484476738109985593581975182884167709003698785368079162475891942002533895075569547284070791734838835303632423876675277421371100528002529017612687312066555023193359375/5168659810843969116796204994625260544
private def witness6_2 : ℚ := 1598180346631215876068709697962222403412429190149678128989280706804325130953506311602144619549793157148214782334273890296149911489453257159279709848674095098945561748187931188820674856904848480638295437743839967820988235650835225269907756685583598255074000442176901/552689842759448014104365466649493054291350325351300018888837641727510589123067073114319509130767235714388933869226619259375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad6_0 : linForm (rayMoment 6 (5/2)) kernel6 0 = witness6_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad6_1 : linForm (rayMoment 6 (5/2)) kernel6 1 = witness6_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num6 : linForm (triMom 6) kernel6 0 = witness6_2 := by
  rw [triExplicit_eq 6 82 3382 den6 kernel6 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case6 : (1/100 : ℝ) ≤ fitProbability 12 6 := by
  rw [show (1/100 : ℝ) = ((1/100 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 12 6 (by decide) (1/100) (5/2) (36/25) (8644219/5000000) (6*(22/7)^3/6) kernel6 (full_given_weight mag6 digits6 556 36 25 8644219 5000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_even_bound 6 3 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad6_0]
    decide +kernel
  · rw [rad6_0, rad6_1]
    decide +kernel
  · rw [rad6_0, num6]
    decide +kernel

set_option maxRecDepth 100000 in
private def mag8 : List ℕ := expandDigits 128 529
  [(292201234307,0,54),
   (429871200724939,1,53),
   (133354854929790002,2,52),
   (18760009110901341976,3,51),
   (1524254864219302572200,4,50),
   (80860446499044676494128,5,49),
   (3019040128962867014174304,6,48),
   (652235617500426803937096,8,47),
   (13863283522271488198465294,9,46),
   (1820089673371892740591219,11,45),
   (3164979336505711575197114340,11,44),
   (35389719971474275391586989136,12,43),
   (2582570919259693575815809099,14,42),
   (2611718049856528616504878791840,14,41),
   (137798851043125538526463400670,16,40),
   (802740687693140595069262935447,17,39),
   (4065456837728671756772625960948,18,38),
   (18022323052228403780317089767416,19,37),
   (70351032503901380434469394362904,20,36),
   (243086717480238348433917522974160,21,35),
   (746930296700893029726618935755104,22,34),
   (2049190291333203028510214808528704,23,33),
   (39354896578554379285886736779797,25,32),
   (86955718546263278657410397256986,26,31),
   (173158963582462711574502317429476,27,30),
   (311497333476020982484948464352480,28,29),
   (507216800851974358419154387640336,29,28),
   (748845108841517404839469945149984,30,27),
   (1003800651463464660592742121905984,31,26),
   (9554814513643343227038189630996,33,25),
   (10589756327435331905604849877278,34,24),
   (10682117045405557888073436802452,35,23),
   (9809430927974926001047118306616,36,22),
   (8200293329886397207376500882512,37,21),
   (6238356845184229741895154960480,38,20),
   (33719252597742259186587707773,40,19),
   (21195812972081665774218168945,41,18),
   (12089193847285850512148991162,42,17),
   (6245490335505651498591279348,43,16),
   (2916140354648137639617503960,44,15),
   (1227294256327572961659679680,45,14),
   (3625268246841920848514229,47,13),
   (1226457033892093908339310,48,12),
   (369440722477593357169616,49,11),
   (98495271433530309728972,50,10),
   (23070849534232486574020,51,9),
   (4704447860431514707608,52,8),
   (825508468494365310224,53,7),
   (959404752797036740,55,6),
   (15183013266165112384,55,5),
   (11858615048529481,57,4),
   (920949047600364,58,3),
   (52121363350604,59,2),
   (1912059145112,60,1),
   (34120974688,61,0)]

set_option maxRecDepth 100000 in
private def digits8 : List ℕ := expandDigits 128 529
  [(56260081416122765517076047140327,0,108),
   (21221201806385015603633517360245399324,0,107),
   (22255401955419999913158101033646860892956,1,106),
   (10695884437399211953910331962298708094022580,2,105),
   (2983859967844151963633267767616254256327567908,3,104),
   (549975168282944204747301494363742277544270467424,4,103),
   (72448217158287288577878331804320080639719868282704,5,102),
   (7187821442995053079107840395079445291496563810499264,6,101),
   (4356279888898060181182080936431723039137309713361582,8,100),
   (271791176228461373175134390466432809521840198845029950,9,99),
   (13940949086843371187827848235158913497559071318442995038,10,98),
   (598350720587915197886887449065566389344576632841692988512,11,97),
   (21803667354915216141140329123043643343715205933887496711672,12,96),
   (682797418546813322797536210373864136734424660752786113400608,13,95),
   (18566515222200320923138669082872016826380948245244174036792928,14,94),
   (3455408862368693862346359367879449274246180088129158034648604,16,93),
   (72674594277082864903364838571383444235769360222739578911420980,17,92),
   (1358704744537868345825995298989095911812183968373386021279919408,18,91),
   (22716634175992840221572593106062456312613115300209156037435465392,19,90),
   (341486307932061301254725121160221665478142020271255192906616239456,20,89),
   (4637750258671773420261827832762386268478574449395857251594632963424,21,88),
   (446504356845532713431183264102136310031656237772473525635449601234,23,87),
   (641610043638610992341169154291948844245987769235196425072666576358080,23,86),
   (51447391957022770325499966024929101475391570435574120634141687232818,25,85),
   (484348059122294576437241414409695116166794988424602918435259037261988,26,84),
   (4195183261299881101725187723235604814052552005556665964808430343320168,27,83),
   (33523238263044245112899238424134091209598621530526426682696400508725968,28,82),
   (247771810487342738324612809038974570562748761614677230231143695806851360,29,81),
   (1697831232588830454218484645893551765362010956196001214622560727719968032,30,80),
   (84452903015811126674998143336653931979814398478088719709767264079517124,32,79),
   (500627740923601316659157550189329473821548407393828335201857499099513670,33,78),
   (2768259964808938520217744643448671091463572927853080032067007100088205720,34,77),
   (14303941858525853996491554421415249628522016401454541732003169302207622404,35,76),
   (69179195590637020309947637511127809573236211988637935718107520628405503824,36,75),
   (313641225994199631611237480047672800731763393905516571411213966701105961440,37,74),
   (2523461026939577402762796348988054235776149278320065006305895712441260096,38,74),
   (41725979261960070211405064564518906193717321081625848714489761608285081293,40,72),
   (157131184723592080265427567015213664511455878950985555385698993154650879634,41,71),
   (557598850169193685090266341000109068256083534192882884245004576326676469454,42,70),
   (1866658446541899091612346400416952479157927080423887154704702381401245828600,43,69),
   (5901211151482933771454271659403988548977583457127029838788499736604624096616,44,68),
   (17634873687878486437322441944971543703938571036855194563035979206585161597664,45,67),
   (49860145147490131924469114403096450349642841318327341495358760703686717583392,46,66),
   (1042905158915034103700965396135996815009874215244147253182575422968487402376,48,65),
   (2646138398289259673297791548709032562319933178253759770213096692196919664901,49,64),
   (6367527025772809509784753662463788032989925774191737170786948829856531299984,50,63),
   (14541936275013792992025503966308307966028520963692322710122104958534691590028,51,62),
   (31539096627949199805298707138710874481153814492600924231564596172583768607328,52,61),
   (65000213224438643940653898985671034509061044429030844321847732995912050997712,53,60),
   (995068971586518374624720015869056562215828470037146931834879933754018038549,55,59),
   (237421903670794774091189834070561605540421967997011456262327076450007622281280,55,58),
   (3290689067337749748001166659025839809028627693336561872153041603604697736680,57,57),
   (5558706470638417439792310033787132918393752796508007951815990787116221748704,58,56),
   (8944328634995278626466379614113723656903996497764914637103255231052809444080,59,55),
   (13714164716841561952282458493159225766491865942023190696051102967493847843640,60,54),
   (20043967589534966246899007066937897778342710150533376509469356399728640253792,61,53),
   (27933205854804423366443178548043250892513630365225198978755619767069058727072,62,52),
   (290058702094485895692111947177658757639346699264008046991608516201994048140,64,51),
   (367789750589377838996576669951434107314295677265110488712085682130911861081,65,50),
   (444977626577840214331006654678555286056739712896361416902407027406074043756,66,49),
   (513775519595974153342001833680027181453943103158005159092230018066265547048,67,48),
   (566190879093970184048513339154349867975415319357321831188723955630975427120,68,47),
   (595593304021637021135345069969932346342009609698685279547810449758196386640,69,46),
   (4672541090894975940875427994183817915276616284885047268613744803868095913,71,45),
   (573346465984535062577275362191603020467199884518598808443573584561090899520,71,44),
   (4099224382161115060780274823671793311994991549110498958701394244030659286,73,43),
   (3581141840366235439725854711291914982384400402584138437056950921304939778,74,42),
   (2986319639743364394887227498371112723501405657318770254298267586469009304,75,41),
   (2376840518601158044770433940710339302253950105027384116782535886114551272,76,40),
   (1805305896776066898093032012142544130639695446324009779977708969072224320,77,39),
   (1308308108848616669070060870033723920520010333538287488315640621924942688,78,38),
   (7065974507765723098685123599594788938755502120298411821829378107499487,80,37),
   (4658469434206669997916905086336904126149065218797158789126813732217410,81,36),
   (2928069088838260425236655892863107370577119397928447658191443920420840,82,35),
   (1754019156998035632365488513018509662382291582633495001686308109711156,83,34),
   (1000989735595616015645346195795868199651575024671457015153322082093280,84,33),
   (543967040798397938379947748901606582057419824984932401527096911413840,85,32),
   (2198038528360993667792307649326661674041673266019845007305459569567,87,31),
   (138421897661935783757772297566958317189010045106820927561924258975680,87,30),
   (505791569371976521870541879387577605516391295825506202342491686208,89,29),
   (224733156086004904051792123673611319055378620627750397488631132950,90,28),
   (94787689216976794892906997430967747230391673909820327175511875296,91,27),
   (37919489377859517960451885831650857582294291625718578041154603840,92,26),
   (14374685143574304817505666603342416289894881003219071736527818272,93,25),
   (5158441440016712968689930990703171350277788602768790005562670528,94,24),
   (13674998013616946126658196590376822948976058114453264535871341,96,23),
   (4382372714675165399584814248285519558655484689713675447676380,97,22),
   (1324537347382699718280594459422857391770477092180104134517292,98,21),
   (376998598223700021244247818394523120973946457298535708007080,99,20),
   (100882089201974893708331209205980855703534588734164112012336,100,19),
   (25332992852855332603962409249171082763195241085930452833056,101,18),
   (46543213082347569208221530452741061500783829296774397602,103,17),
   (1309059641934724031112013186687426281584824679115467101504,103,16),
   (2094314724530698467023392417178448043208482888596071356,105,15),
   (398547450069491547953238105428046644808976306900660250,106,14),
   (70249796073454780406814298226669240831412002491144224,107,13),
   (11426730791759362170724728661644867186638716722245880,108,12),
   (13342868017558063061247837570390638175343964323303,110,11),
   (1823501555099470355264905284374643770339980971290,111,10),
   (226560752557859438919189218695289343508354831731,112,9),
   (25417677736360578089669760309974890463457478417,113,8),
   (2554061970281634493366225996313807019371182640,114,7),
   (227604470179996755026164743861146990454389164,115,6),
   (17768942080405215583444433562060692072470896,116,5),
   (1196480167197244348299107205060571468313152,117,4),
   (531884634564600970163430703231544049605,119,3),
   (3183179191571039054522203733707448533312,119,2),
   (917349106268718709816276095523526176,121,1),
   (25032533312287768734843349855509962,122,0),
   (849214898763148551951787471600,123,0),
   (14211925215565633512500000,124,0)]

private def den8 : ℕ := 13889549211084962443005742279127467419772212211924233854206753760215392310947797984578248365059509868642802984009590851873254997383619166826092296652214966458922776973365121106892875953087935979421291315709000600780800000000000000000000000000
private def kernel8 := alternateCast digits8 (-1)
private def witness8_0 : ℚ := 1648683323481942943286268804732192661596720034590995436412488215885923030517329996458875183707237308732269176935717282686429534064227600096479343170903103111426943437856129967093382723709426427976155230624927715721430936645622756886083740012519310405502028810954155757875696953493566567798405470264067090050547737801941554265016066206227724308208872704848723816644362623186826577073/69726697068245379698284476553086429792184449747564625920
private def witness8_1 : ℚ := 297202753284707059027792317473207222152043926101383843487147425041170839604022889536037936221404173859250485419129549726580477032568281749486311246186401726038156127594226774013447853536113443759415042411878211845044711133366771157748485145170500308606700634543255188142365417279248753915961001912320227193753615238570844074106587329286608326385080101377362139360991011310818528696609/7437514353946173834483677498995885844499674639740226764800
private def witness8_2 : ℚ := 378551225570121347181874481709840370253739198039342418344563702723634225032986751146406756039606862093899142680422991570042764939691751244852335597160056920874073171434861726382980102638360569919596851191011332815272077711040926187585502286155881432315261701481300685553715073700533184421916663037948172762887554894009774256479542697932509524246225269471377766098480415137354986377326228086323304957126710174326524902921851858773684300506355865229626547788499451563342513869354564927899321981475810641/95902723097824743284653870188314393436950356240667800858508124941359125918305735178525236465572684516801102266926156944516793664538628468088923609498065824776586200521353515625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad8_0 : linForm (rayMoment 8 (23/8)) kernel8 0 = witness8_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad8_1 : linForm (rayMoment 8 (23/8)) kernel8 1 = witness8_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num8 : linForm (triMom 8) kernel8 0 = witness8_2 := by
  rw [triExplicit_eq 8 110 6411 den8 kernel8 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case8 : (1/200 : ℝ) ≤ fitProbability 13 8 := by
  rw [show (1/200 : ℝ) = ((1/200 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 13 8 (by decide) (1/200) (23/8) (169/100) (3898967/2000000) (8*(22/7)^4/24) kernel8 (full_given_weight mag8 digits8 1180 169 100 3898967 2000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_even_bound 8 4 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad8_0]
    decide +kernel
  · rw [rad8_0, rad8_1]
    decide +kernel
  · rw [rad8_0, num8]
    decide +kernel

set_option maxRecDepth 100000 in
private def mag9 : List ℕ := expandDigits 2 9
  [(2428464619211,0,50),
   (2882826515523057,0,49),
   (66550043176827477,4,48),
   (12398865119756287179,4,47),
   (39124573710192316365,6,47),
   (6755332310366782483159,8,45),
   (46700012470894546743589,11,44),
   (973309519677431264551735,12,43),
   (877881372685970558580565,14,43),
   (51242591262655544738923785,16,41),
   (15050931094756933611691655,19,41),
   (296705172287991875812323681,22,39),
   (4366697157792121894064350995,22,38),
   (6824139522887381045866327697,25,37),
   (36589732709252103984984625725,26,36),
   (84840051953910432797896455455,28,35),
   (85681350180676831664037664373,31,34),
   (18962154546789565405171482559,36,33),
   (26299942578274191989212603193,35,33),
   (654071116684932352879157755477,36,31),
   (803498997926285465481505883491,38,30),
   (48931133911162480690490251745,41,30),
   (864132135975263387539431729767,42,28),
   (380423855211927839501067365577,45,27),
   (9414522212460334646825512319,52,26),
   (13436110170462024659582126479,53,25),
   (138435724543636051366545735697,51,24),
   (161077765662628401884657673199,52,23),
   (21182710816120140660749267327,56,22),
   (34997942302296215458765429,63,22),
   (17355883024797531220258787307,58,20),
   (6757636032110679118245923725,60,19),
   (2378358053736980527964682237,62,18),
   (23621685834822064844224587,69,17),
   (216633655622574815137673287,66,16),
   (55878561565262275332363007,68,15),
   (12940656564958224131312381,70,14),
   (335300864951602026276455,75,13),
   (495786143628288684533191,74,12),
   (81324611849549506433603,76,11),
   (11770253267637606860067,78,10),
   (746155756408930613355,81,9),
   (164259726942416346707,82,8),
   (15517985263883135161,84,7),
   (154971225849028713,89,6),
   (82126201110614489,88,5),
   (4389273615976885,90,4),
   (11365210418317,96,3),
   (5479029960555,94,2),
   (13350265231,99,1),
   (505433825,99,0)]

set_option maxRecDepth 100000 in
private def digits9 : List ℕ := expandDigits 2 9
  [(147420670926492698966137112182879,0,101),
   (351260572244524658121297127500864521,0,100),
   (37778408721256150594597104955824143433,0,100),
   (20047400216489740493869826368406790426991,0,99),
   (1912113078045714836537944130833498938736575,5,97),
   (454057487115880365289137221465106374605146533,5,96),
   (20036913259209002761922192320164119863840721093,7,95),
   (1370704524556294741154784799494974812363968493841,8,94),
   (18740507404231874239329426948234292515816807179845,11,93),
   (93225519298255567451465344152410044082895551156471,12,93),
   (979265953500524903579939234712698694799348996575721,18,91),
   (27539034247869933093197986653294449684719114559151079,16,91),
   (840904223642625765646901164507779418478365724325167645,20,89),
   (19792078824860485414235854783717052058348990458590576933,21,88),
   (203839315689867088394294098511709771768205554867798167839,23,87),
   (3703761039756065079488909442503644839172724640075254610469,24,86),
   (14944451811703945629070500451909981331080129193743819929541,27,85),
   (23951576202473018677861809775156862039308800933163840486945,28,85),
   (698512409981218620339951470176405703490733514782057318140083,31,83),
   (908368010838834766197483592714463068139960603534117826859407,32,83),
   (21694360803599335192696772934151096987517991509755243641776791,35,81),
   (104835664123601338393097327980359130239350184935007801340313643,37,80),
   (462935591665658229135594631496598682642067235964031584151246251,39,79),
   (1874146282602989494358587926542858486410974419423593424206595847,41,78),
   (6976844016957365238342778816862487895227405311268949833026572269,43,77),
   (47897357560099234676636572079343845822809444236154572563259590813,44,76),
   (37996234252929554258156188584674475567019844838715613243526645901,48,75),
   (223429500325625870894573599505167089108346557885407184666238642589,49,74),
   (304999881497618007170916464962261704185392478020416082881931967791,52,73),
   (3099112421438835799861380660287611414141048718235144260508709378109,52,72),
   (3669275807832340822361671133402360352159989954588631142516377588313,55,71),
   (16226641496005123366445756279887069741682645457714435119624276277615,56,70),
   (8389383487741896346518737336431312872260243511396414571193731414815,60,69),
   (32502336343643666331826621160374029838292885966357326316825398273163,61,68),
   (6561841130016930935643819698179469130111016512763829603163823568459,63,68),
   (12597842488112033131560112766949059765811713576824716559837593766853,68,66),
   (80865962277339674528296901290742452669237715692700368958659703700623,68,65),
   (244336926145606393229017595635498758010214946985068522446794546483231,69,64),
   (347876728335506376961622996848645309490667530113240463030200258091743,71,63),
   (934464562605431354812295415189915252212217103172033819798012561233015,72,62),
   (592530505246866088698127357612018730448304919825830045529059252915237,75,61),
   (1420236889828435160221297657300445271743639884337342716525171249025353,76,60),
   (804894417785914467902606566167043813585941613882773701227877491049401,79,59),
   (863487910061778834013450861429136625293712169278328816082578415711779,81,58),
   (438682715466822767196037893922386122245917675791031812186061207008047,84,57),
   (1689728437474795153785053967650377537521814967616303926271101531468721,84,56),
   (48217996808415307340025686054209265126324366247688535995288597430497,91,55),
   (74267303535907588550612399520349180539147245158899550709537659393489,89,55),
   (549709086596951749702011060981189427265971606163760333902687797879685,91,53),
   (214669796555914467197853149884331968904705980312520529712375126445403,94,52),
   (318580298822688533672995279569009411992049989661459975988389949969355,95,51),
   (224668973075337200498266203964358148206834143430808337942742283864887,97,50),
   (75315040438417660260824552205234180361069963282991824886677254870119,100,49),
   (96038464096203659262931096528882393366607759142088526661793580369463,101,48),
   (719053997029290290439155744853758077675804849525557290821282032047,103,49),
   (67209584176782441534083995092673535251682455467614080359852255831615,104,46),
   (9224599490088956922284161528989851970971774700005726524252886713459,108,45),
   (2409718829999872098220568697313079824555138477182116334263906708743,111,44),
   (4792711697459637321929305124140545278664578301258173621637180178121,111,43),
   (1134039963124821778720915588743243264247529323814178375594564434069,114,42),
   (31923152829884188106848134846844545782291819693030856400136767297,120,41),
   (875757082486418416260769569654072990553094466987084661051110060465,116,40),
   (178613276264962461427704457662587214374831659090634356211402368369,119,39),
   (138646411315743692698034101363788913786923889804692448401402621115,120,38),
   (1421997746087498100940943051632611470161226407692542162351397543,124,38),
   (17977312766580791670534139895008623678603174098995807857114721469,124,36),
   (1500722063436003019249989384302083904012042167341710682188169651,128,35),
   (952658445646055402737911989810578205634501090157261229695988827,129,34),
   (287310627173541008862957747809816325915053829974542075123731541,131,33),
   (164594400994246949318863712787258113682771454440354681639138175,132,32),
   (2797258386734986512495125756488920142605963673590473149138407,138,31),
   (11546531430091935578157130450152954460788761817289595243485207,136,30),
   (1412242907159860333310017249883933321715888703168797202220059,139,29),
   (898015443062932964257102606416606709034210496230960752179,140,31),
   (71828646375975807873151232815403583923754742151506124911747,143,27),
   (1656678836156155314761712504023733484261856577241522934257,145,27),
   (2924904715555305422600464986424146870521401197251150474819,147,25),
   (1083317356756758435575826648403803478573099516527391471867,148,24),
   (94581845742499074567772351646770319148193805761459705991,151,23),
   (31104054945507535918778716234137907533740736655777508581,152,22),
   (300566061006190633458858453988310085223981743465271843,158,21),
   (698011776808831887424488308318406938371136116251926147,156,20),
   (11867307326105783793379880931932091536608870994442043,161,19),
   (3019007940776171556611793334529465322547712162583303,162,18),
   (716639892312560322689819355985877530425944898986473,163,17),
   (158330297070367796763170594424885114160331038746325,164,16),
   (8116235387729809368979402125816409237872826502467,167,15),
   (1539531549609244820911142630634418466921977083583,168,14),
   (33644559045817585871569291937478927995077447813,172,13),
   (5398525666411562333328609982139440430799395981,173,12),
   (395568921022424181507065820811974909133990645,175,11),
   (5849081590097317048631164018757246150431297,176,11),
   (789846085455498887817516553511432861386513,180,9),
   (18849938038487194644048910638583257087491,180,9),
   (4035254147652862752443853734676446109319,183,7),
   (167998896660722319794761078582520376865,185,6),
   (1506646610765015029191585076998130019,189,5),
   (365023541778374743452558816767378555,188,4),
   (283588518825566650848921170697187,195,3),
   (44457225495925086853098291443325,194,2),
   (160967491033378617054234290625,198,1),
   (6127266565811186662056734375,198,0),
   (99790371661769775390625,205,0)]

private def den9 : ℕ := 8238414784592372931273926153801786114121134930471593186952928726892150514468772404932771361050994877950434883073152424767166101762120148953140103791195520114159039123726307940342510294050212413440000000000000000000000000
private def kernel9 := alternateCast digits9 (-1)
private def witness9_0 : ℚ := 4182531705284542055710271606695552319328851227767726889485812546485170241920475341069212634487150813846668026470586191608211859227326184228653508734951833037997007737302997680214959907006221101597441192413952168088/6864288893108356658847152468529276327954785374967995411100185341872721625270344261587125
private def witness9_1 : ℚ := 630597197701425992244132607283495666879068408663025516626286117997489852086636732456460300388623172569484552409075097662942490658203459157148629939410003437076459577392341530073639797430303930005097194691143410648/528022222546796666065165574502252025227291182689845800853860410913286278866949558583625
private def witness9_2 : ℚ := 1650767455774259840754744604412722826111460596479585205433888102861497393229122775742182197220734351615967490523296520340096056258703487487697638748806101547800711992808326604826643372117371617261693197840360332768730289424704174345635642656495603754767059479849574557349686523640438166127031/44382469652101025818539180364226147971852094037538602792673832541904097887279342007949011191453212275880427574437284262439284863165933529477943820101919143439257812500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad9_0 : linForm (rayMoment 9 (3)) kernel9 0 = witness9_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad9_1 : linForm (rayMoment 9 (3)) kernel9 1 = witness9_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num9 : linForm (triMom 9) kernel9 0 = witness9_2 := by
  rw [triExplicit_eq 9 102 6578 den9 kernel9 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case9 : (1/500 : ℝ) ≤ fitProbability 14 9 := by
  rw [show (1/500 : ℝ) = ((1/500 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 14 9 (by decide) (1/500) (3) (49/25) (4591359/2000000) (9*(22/7)^4*2^5/945) kernel9 (full_given_weight mag9 digits9 505 49 25 4591359 2000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_odd_bound 9 4 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad9_0]
    decide +kernel
  · rw [rad9_0, rad9_1]
    decide +kernel
  · rw [rad9_0, num9]
    decide +kernel

set_option maxRecDepth 100000 in
private def mag11 : List ℕ := expandDigits 128 729
  [(184843220953,0,135),
   (3522057724741294,1,134),
   (8816712722935088246,2,133),
   (8851704384508779495920,3,132),
   (4782673402511687833748752,4,131),
   (1617547211586070272937243216,5,130),
   (2933934799863693803526309887,7,129),
   (497554007546517839902624201531,8,128),
   (64439554669459244469943591945959,9,127),
   (6590111182273699123469588187132892,10,126),
   (546162932514352088895490580728328628,11,125),
   (37447592349846419591915735314997783776,12,124),
   (2160342288064303241781274617747009907920,13,123),
   (106341001289634042023907061629513148638048,14,122),
   (4519469042949213422479707824302040157602368,15,121),
   (1308743140753633904008687293332370364271141,17,120),
   (42678342877693973722955618379133863525456866,18,119),
   (1233786300729251011017007685127245304917245004,19,118),
   (31831588857492388985486560409418461819049430080,20,117),
   (5760099371341303498124512556529281362325490987,22,116),
   (15412935879839979085542608260272933855865281177888,22,115),
   (2282708462258939613876902259034176537765689859628,24,114),
   (39411241942396537046046356048238529680997738461574,25,113),
   (622122987935226691763159837094619858525414665235450,26,112),
   (9010735786005885705783163303878653829044760696213364,27,111),
   (120138460104938170556764484630105389419519616212403416,28,110),
   (1478890175649570745948213298831607740020013693239820592,29,109),
   (16854419536261442207364461255154261986416886256019349152,30,108),
   (1392857618182094359042308146061454490623131020270371355,32,107),
   (13707378013814570947341498750323559816359147672066204658,33,106),
   (125774812006425300029853737585075663852870686730333189638,34,105),
   (1078215924709409969371553079032912796094526859085870163748,35,104),
   (8651916423503676605337697108923791685571429400030449547480,36,103),
   (508593968341327067409320653097092290560987465456245733229,38,102),
   (460077443071159937281610562989928997254540563643759553056544,38,101),
   (23896006742420182628792495854355898112794170205112658685120,40,100),
   (149663803189012708598247459800465209809639002698728326379210,41,99),
   (884280214371202948508296056482593063116962262014996706573008,42,98),
   (4935195773993198227886003174138880383294004724519503154881820,43,97),
   (26048790406029905153037218747199684874294096045478535926763440,44,96),
   (130177772044278743025134112254771454523525118266677849677581504,45,95),
   (4817389884444418310658104585790942087785853790946599620745165,47,94),
   (21650903048579769630113523962410791811214602397995171055714385,48,93),
   (92414248663463207073942357279218138392455409830581426920793110,49,92),
   (374970687135534382338579618535780740060407484267953166222581876,50,91),
   (1447526983636691449320889235576159840932710091110194009257228112,51,90),
   (5320868489999730057219634470069147166442218432923310271476383128,52,89),
   (18638099422311231674229900860854539839991307101541596103108796848,53,88),
   (486399351865930700596092983580072692823093154282547794638661492,55,87),
   (198467199679141907665823519917831464647397941192656362334717310400,55,86),
   (4719927597825822298059089263509230321099949165297940151354399993,57,85),
   (13728842702723022867843476772774830211449890516244426417527078768,58,84),
   (38179607491827446168497877404830103633667098990467446775400827228,59,83),
   (101571338987224316919245195117935384288718620630972246657996939472,60,82),
   (258632619412986630787047029238308240972133328464401878529375274528,61,81),
   (630645890167394907531039025269213180000928751381986311192400394720,62,80),
   (1473274930806315665017749170556976736039537627987202950848388434880,63,79),
   (25772844962974451028337185090800246827720349487529643923163261903,65,78),
   (55338135118163335610758328244853982954188382761305709648599693966,66,77),
   (113981143147519876877423349681926861488189861350688486543161190592,67,76),
   (225294340162422847155333708450956044063755352796427651117821732944,68,75),
   (427492872040952337702182673332142302973833899525557622909544139920,69,74),
   (778953846987703304380226900231242124149569348862116831637635844384,70,73),
   (1363428680487120102713160317881398126324044171639539725954932054848,71,72),
   (17914534232574310787056935749967459199860479964750339126072112142,73,71),
   (28957869980583917752135700579188290775208168277378549048821087046,74,70),
   (45000023336451282493037599592502422693446785837067343702988349276,75,69),
   (67242279159168241182358610254226283657041823132769207985714690616,76,68),
   (96637543104726148574101587705713480826422672093399575815307611968,77,67),
   (133599589301766430939337369546401065324286238155057175850877036384,78,66),
   (1388302580722125012788428825476430801881363926713795032337438415,80,65),
   (1776923814037798696952916824097121608246834841094873012578522345,81,64),
   (2188805844799358957584159834463523340906332262350034224444313588,82,63),
   (2595073284391285800436002349668539042491461785346064284032547984,83,62),
   (2961681447968192885688984248884631134406952427035214880512663200,84,61),
   (3253928152701525225223897038830801756302999727579221035911372000,85,60),
   (3441796723298920609548101339453535764782698201460148141590729920,86,59),
   (27382875216343710909311338037315499658887714298263805448090394,88,58),
   (26848522717349899366744376307513027027043020023883544755042892,89,57),
   (25345585409400432147536958661140193628956878921635088420086572,90,56),
   (23036676405462937916027508343582694575235938531346035461461576,91,55),
   (20158568223863962183474628941198910975631011643463304160596752,92,54),
   (16982451986699502333309053335024182450069188072886279449936976,93,53),
   (13772474039265420443262307404769354036794111276034607908938656,94,52),
   (10751169514756891107837067509400629622058489891788530177217856,95,51),
   (63106499783643333272216610842651445663596086158483146784408,97,50),
   (45627883347563362302036584452731683320393555527551298662088,98,49),
   (31743021215703043330535227319169397521322427262474655609964,99,48),
   (21244766738388174975721916495893103911623564133070477885144,100,47),
   (13675883122897306856982330663417793836849727044613219896480,101,46),
   (8465681009269902233659968645513537640776904917110976245600,102,45),
   (39359898306528098870898304310988642212047142723349739867,104,44),
   (22512951818959256848236427458893385144195868707215033528,105,43),
   (12372464535699786978771814855247754289106980438889165306,106,42),
   (6531027015568327154477695931514431899444374590227562656,107,41),
   (3310175659305195375019719233718463550641652480537786800,108,40),
   (12580085526328272025170476917087444108270397994737541,110,39),
   (751489130210292487283541767707308616207529009636112224,110,38),
   (336307186769218700261364209092316733025339465948623168,111,37),
   (1126949817853103229521080654633086363790980452730365,113,36),
   (463031295138073575085289205628729248042424970112222,114,35),
   (182132025785991451632490144038577941992341296573044,115,34),
   (68541602764526306285611890365104744352883397175056,116,33),
   (24661139757905400895955346561687976495092262223552,117,32),
   (8476904520446063868253680287487398578944143154592,118,31),
   (21730223672530443166609818725002617197084081271,120,30),
   (6800361203624016086350093852570075391799837676,121,29),
   (2027761069383292114669442830255678294873473960,122,28),
   (575531948973432519253970375047343130577961596,123,27),
   (155310875175441930106333789126424911155682040,124,26),
   (39799978991117933829267796241443612636097760,125,25),
   (9672374517113448282314433523869322266878944,126,24),
   (2225971817493429262791500711055207299780160,127,23),
   (3783895675759675763424255724650970557966,129,22),
   (777051604451988230054438444607395854694,130,21),
   (150315077914251198677515131701530988128,131,20),
   (27331858428442535608277960452510569304,132,19),
   (4660359448427133648232434922236741616,133,18),
   (743197710174272297893506701563744736,134,17),
   (863428341193133075304440311692960,136,16),
   (119331080986246385559635317766653,137,15),
   (15269655489539420141269225870682,138,14),
   (1801236182993728872232334924316,139,13),
   (194897983359557292373282757976,140,12),
   (19231445842350842178756196896,141,11),
   (1718728133071682384421283104,142,10),
   (137986732636546707717782976,143,9),
   (76979508745774992013005,145,8),
   (4829389573174498493760,146,7),
   (2047270520637125135,148,6),
   (12048815832573513144,148,5),
   (456435814642392176,149,4),
   (13677483241830336,150,3),
   (18553170422,153,2),
   (34798071223,153,1),
   (252162394,154,0)]

set_option maxRecDepth 100000 in
private def digits11 : List ℕ := expandDigits 128 729
  [(7397348902048287164023462657413,0,270),
   (36088167850760925396834673643182649556,0,269),
   (434277264436860168526622856033477645471204,1,268),
   (1813936649460840989515085583144285080215365744,2,267),
   (3940063223442232549561465697522913453416738299872,3,266),
   (7263424183126904698038730818437464919029476079984,4,266),
   (4853993667852083855414459970898465021876512702941979984,5,264),
   (25269671793510216387127821629477209638108738332898330669,7,263),
   (12806839236915330866459356413856435141198450417083432927882,8,262),
   (5107348157441886290701217668856668150380753499610829005847006,9,261),
   (1645887301468081214258474156603276249267423414247681954103422624,10,260),
   (437842849918302238256324469701775158595717983323606217370139742568,11,259),
   (97846455901100180937102180946281397046928332441146625721439786319640,12,258),
   (18638766370322040287026777013547389957940839614389519871801212904539840,13,257),
   (3064061029241360635697130185293864957185563419079542335079688117045227968,14,256),
   (3432182254448536912505729440284248623200991513616026267325428537391709921,16,255),
   (433145105437139197010554249038988243714953864890270242920983867006262565338,17,254),
   (48501102617512613658120958954821576046183607845627514775526764951542955220860,18,253),
   (4852721193927632957399303473682398271853728802814145811929900001432089860381212,19,252),
   (436565289416622114765965142786810110326474311410412827379524732390399556687024192,20,251),
   (35511296792459245106141885531532365909241096023697803195213288002156585596461866464,21,250),
   (2624902296973918691738663901366190847352690739822732887472114877624304235481287279680,22,249),
   (177113979596484449076634052243113644217680212979691880810071578940148586762474228565056,23,248),
   (85576902171510929891171471747028705153178997126503999846581537389662635974539775792220,25,247),
   (4869297565648498230504032222650750167953195284681557868110825889060335753002282825304744,26,246),
   (255773443873260574067573891977498350694987646413272447872874074548512098389479607031811624,27,245),
   (12441862387762697170279592102181666273091138793380056478596654889241046177610948535719146696,28,244),
   (562095284581641176966343878270745204376796549714210936359603259937578725204088278833225766848,29,243),
   (23647618763077510643923246379013235436666097583855733277420402964725826558142463418057226839392,30,242),
   (7255729485386726018192207058627146936527213219684594291575853343315009984287362932714434560669,32,241),
   (266629377041744950311018173702910798221989294231019758600622410999239917791821588928514860346979,33,240),
   (9187279583430427156842628789925107580061042414533412821438646183466566908850594172735620891981024,34,239),
   (297430153167040185919749351905399782051765357475219609633163797622174052688908967778291741191702676,35,238),
   (9063867439682333812145218943851106959760117659032959504414330059628898177913685698730066117763676848,36,237),
   (260455399080643286208090996869033112733812464227401030781883751841586861015757055965368239427665147248,37,236),
   (55226717336755275291278405652986227261344853328236921903360977197441075634765934414256056462786289154,39,235),
   (181494631599866050492156522547909381049293034936277473509353190867011748870245401108104133789811669293120,39,234),
   (34488272071440554507822700096633385899895492503823471801482587654727044244088613320862940308668294680054,41,233),
   (795794827233370357178851068035407982874164349214311687728552350229697901781080864661730396515753789530992,42,232),
   (17442527692844670412354209260489762056833246794938353188494098700631906691625182732692062350520175121682416,43,231),
   (363607677647398721778927975385156100531597428344128091173054481375391322746325716743339288843260795668402128,44,230),
   (7217404491988938029727557995027546427756503461213501862563557266920786491754501480666532146518445232302405696,45,229),
   (136564217617995751510245937870490691667445575393936488844424176713239145813196498507624367716358516547566881440,46,228),
   (19264178256934353718439581896322769441413344474969935855698397396435787649374844147150246476885864494850710355,48,227),
   (332261055971990576641864160378427670296530144385538562593449340994792306494491191139708745956711403133907191748,49,226),
   (5479375379406133297950434450578067940504825230927905233073901661244824912243354306000515293961003232380368059672,50,225),
   (86477563819443580999236112593452935486989893946483958205572562939378212309412938382330651767694978466780352023888,51,224),
   (1307304856802912678264393490756733594152215587033141641079261670189060361481021094232056695040560029881011172725680,52,223),
   (18945884421531041647203804437844867878599430873783834000754053384122237151466355261271824829687488232227196646436368,53,222),
   (263430078982444016121232888023378147570687282137724914827079059994452047451093236824417578050596514031072415189034432,54,221),
   (3516912061041571660044603749719187375818817194761260265994491095393772015047765559782746174469708137534852500000098880,55,220),
   (352462365733322376419680746343205801837207726414247381673276094935853246191923721219058456905424160258757778311955352,57,219),
   (4347558569109821526923168361624607934588886981992443497844101232785202027743379257743731536791222449299299913835574790,58,218),
   (51599297276445296006020950050384596064716051953905965306429012697566157625239600203590287311173424181895872547962679504,59,217),
   (589644741909207986430437212531145487119154666089346401800704348233155320705244470993177772092730037424181083626519576376,60,216),
   (6491680188948669937288066474794356831846071665389561932828310207764958500980356866307216235218212598392314193491818225088,61,215),
   (68897789822453134921460291424342480276686436173109690874980114616935049587541722334036235173755338569872623795888220952032,62,214),
   (5510318195814164418292082581806803413215201905226237249778999376061623858230819529532885315077280444577790939474349957060,64,213),
   (54441950526745931348519386390494250688797828266322411884743574911772356894964560314559258072299257736698672079171693272948,65,212),
   (519397688085473000456205032892993309706468764573903812793467095504295010642519259866065002512385154748004422196818916724040,66,211),
   (4787414849338137679509439573277777460569626530936629121450282131488237212472840608453603927459781617797678214965007156799320,67,210),
   (42653463245664573022488194292991712721108957735984653663085232264192824480708211440896985803417458727970372484814579769187344,68,209),
   (367510434738427818122662538813481248605293978364988427596694397033151071764400868814099084538085380330713197865807654919717872,69,208),
   (23935362510241869740603629053524019600731806981874059484641332582170206949075632911323732022465118355995238468279162045137569,71,207),
   (24722431417542799340231115616763382161096644832859005015472153534789779084259019729939727961830828830077000400476706679593907520,71,206),
   (1509290260293103268131950410983123984094978563719288091245026072409380370976392175226626521136255033230605885740146376973410548,73,205),
   (11426097643786169507255175463419309137536040835143869219258638159396911364185491825228180443955234816295512055871147231554648826,74,204),
   (83836667547401479517600546416571664923575717724602130660693176064134089971680480049857482659010578649511946393361487619501997888,75,203),
   (596420597327860666564211725946673828964282506587099270825970759252540964407700805149284419201897002111679812565407333718937104160,76,202),
   (4115475451623667591320403908101287204974532659412435816175593227509755644635753565112311454579508778329154366433225849749912961344,77,201),
   (27554793389145190269714062740776273189304801933547161758824374539036246353176635968962377611967813046978044157080625063586140593504,78,200),
   (1399039950523938743473921117743116801676705565328817734676653398154034813398220315179761105351345128721076082300718401494638830123,80,199),
   (8828564007904020787990313949081434715862120159928122194147103993990175606036757100422093597076318530184155472211126721946154403708,81,198),
   (54114507228762447255216109045458050609262389988676432391766599815275923581648324974927455905912176105304920849880037955509626922472,82,197),
   (322287368023865838931868183683654374366749124065317834063839244633743987794648071228364186241672208799661299595793620895009504977288,83,196),
   (1865592635012355826616503584088179493885048918841332302574633257963054001576228971593842675050366916132703926812068348630794695889296,84,195),
   (10499491457741791061369474072890522994673643317588134207948535370830772897307896855836407972119210338742637872662712756619783739955488,85,194),
   (57468208440177764933596382839297645835339495932479386409860671413447650712208067708849449658982063329677619846166316472383242772994112,86,193),
   (305999887362198651080845640794719162180222782744649311207698044789064426999038983063916763732279971589558550293040515095107578776133440,87,192),
   (12386874996653836674489577175584001394221140653333360286536173943940696740023043483275704035286031951542421677726741502429824092791910,89,191),
   (62472400868258354174998094916516254469642676849734381202993597211682266817943384971773122286656628341868709384077909902730279641318080,90,190),
   (306765403833711602317280944701650241611893966244129272188833404633500970820746196550762733638388487605026226472826584198366583621005712,91,189),
   (1466995569628713932960622802741624384369963234676385538758301966847545973130873326562117350420393498341309889979577642843003127552612448,92,188),
   (6833840160273150562514102437627134539929011588299759121200223580153951194894493615557172899187831901197921769477668132383158568297868320,93,187),
   (31018495843120677206957765255431472646851417958867615973557137039961979075839696187907366255778726923595868291732684926070229931686329152,94,186),
   (1071988081637292530284412162254993340374705422360642047995192871032034952609807946501055096992006099439961010935361743112363491253022760,96,185),
   (4622670661818494742906407363271526840790547645062925131543794729669486605262905707122169968604769345895257962155518658680105848721515640,97,184),
   (19436476267574199943304451588084531187795864697221340436865407041236917923433715987601941265557790249692581887304803331475667977827769548,98,183),
   (79700089132145193624403327327434030258428377609855226674624069586788158445014176110589576565231062385539496892991041212241307218832406816,99,182),
   (318793392017877670845271867019368035522802883850274030382110632810206181587092679140710388849314052590305592821886398173559498285711316672,100,181),
   (1244110841789735860915506535820033308499158453414691328863734547629810098626299230094521582710425658945480445386617531235318219671248321216,101,180),
   (37015680262264089274552386248952459196069936089791730286554981349406122580876262472639175922832820385612346060489592539437768345708752631,103,179),
   (137592411675629071972346093502603383184444891031686465609895683732457897851099829840814416608801412976934001208590221267573386879194331979,104,178),
   (3900752052561371992297692472550828857049228484855693896131172132924215301673442293502093967323939391761159423039841893979173270094746749,106,177),
   (1769122802380759982534437903483996085141308830339320868348949559694401513442978939166267211797029598678801966672487287081076994721779073374,106,176),
   (6121700368027479824485982863468104681590409456047573469392131985851211046203498410449355971148832696650485690849855168838192118699278960824,107,175),
   (20690790167185932396354936168711741314335963647810380075442449058497106008236923053232105454532105285199148809802855276553843373081901132584,108,174),
   (533749509857735532495008566005335587185517182988269816676045046366576311058360931387304288661406954545665591893798449819689539776136819255,110,173),
   (1722049847114225919792436868151230677379515987200936195206551548131730799316585967499167832169013572900437354971193066744421603539571765157,111,172),
   (5429531223278458443131876792377891243072398962784271922051642704351906505482151260342477529657120430641253219333722767524367942270256306865,112,171),
   (16732313654301876143076964218287695005429036936720876116767492593486802359619240717644811411357957916221042129498808764306204545154861389393,113,170),
   (50407310932042168899427321789608827516601106800901438543471368999983112361245703932800328673386048368234643182096725063293913436167274510664,114,169),
   (148470431531010855709963520657079312702163663346577318339529298840240358773042090148417347495670184318077118090295747939938835353912135504620,115,168),
   (427620595166189632125105846656536286209006171366126435981903923903050609647943289420200320455827112578974069262269952077846337254243969820880,116,167),
   (9410248252307383338604300194015562670427721859704438575146877543569455075725361204981727493215231536071640111296500510805683950502859507003,118,166),
   (3318617597270997240617062608034403502386427471462851732323164128625411406975665647119582879810433319165881961937878174462320021964412028907072,118,165),
   (8944486350857443156981031473015253679866298108471442154105959431466568190612183336578476320197475474433331217150337182654295681247556221328576,119,164),
   (184269044800027924213759571852988201066090306946364696586265348537089706604430231381566213579597936426299523321273345439944828054325717026586,121,163),
   (475470152411664919520426631127451974104431957343990878334698209609582564189692377282139986714240389169276376378314684807594155624023577394076,122,162),
   (1200636978835523076117260250800232944582230387201522495788312412600770952002790678115180863220171452104783466879985508278538227488055699588472,123,161),
   (2967357846427970441403117202745705404809900683873573241212413285129188963128146572916572914478177253017792030486830820698183999811406222227120,124,160),
   (7178746209363549171776807680141399772422646692854570189511793131241113096337193944145536887681856008101298746479443963212706097205652783659360,125,159),
   (17001883674562415748124915799011023346999018140003489030869297867818623287348246592999374620725432761431544529270835667854595997043065429197088,126,158),
   (308001742687624108276823431942345541323168373832532374031703415094626241627226225391779483568268123869439743246306144640732800634764234277317,128,157),
   (699332111717862138098942090267899771395305869526303187210576737541324866067608600546196217063374378798103564286186493249568887710805964582779,129,156),
   (2133023411773666707699110936552061248011547545537605957327782528204499452866261071421766903782582366832257903681994742226513033195050611768,130,156),
   (3386227143714391689363037494269474432710223604518044939800325032876613908526394580932844533534162423899479311844823529968529865122914865889300,131,154),
   (7222787846227312084617351377836717912745535224219731219376763643066631251798517817070108100017105696784493413899026815162422099776837527289888,132,153),
   (15091443283297805251076573320496636570464609623507705458256836550203385068371155719327539908644003923704136787746446867179058225454150113015216,133,152),
   (30891137438695776836271001497932719532334787624363173372275051443062794511871433538557700625468304264705840870435342799935858729638897167553344,134,151),
   (483997472631887812565978240496770451069226237984536949517652378406716315182981553200845862557034114087143224550579972951194388991969145981273,136,150),
   (951077534344224620409981951880899856151046863370901389475824299291586125177185183060755431690082397460220856575099706406163539033800162579176,137,149),
   (1831381635652108628128501761752308150875685834394288617642648084882369223185049340148667852288979367664520079691906475935544177142503641586600,138,148),
   (3455947647068664510862094664777182110962310692998312682830092292334428004098785392680445473383957568768917661338877868501115879632897256012968,139,147),
   (6391678694525702885005048752558533280821781313368489865994011046462185932957938083199293573308672387559772974834995040051537046395190331548376,140,146),
   (90520136640923714018756665596368358998883215879686453787082633006587307601864567549552999577716965645552080157277121441267614584723679981461,142,145),
   (20588263301146656115623063826314126881493644778179197787426115517223459976263618755512229106993895289956637201785087271503635986539068647279584,142,144),
   (280174974416545623134415024564688255507398706571324159153106485148207700664112886308518771564607546877817771465120521173778204567755221005299,144,143),
   (478446788500406753975952099775257545521895658005661202728685065407920162727197873312343774565843437811171815086581079232339552763240946724817,145,142),
   (801034506968940322091731977634469277578393829040406205586053940711553100137730241524043433178081050817490145199713828306502348973761081254172,146,141),
   (1314951059783459500423650509892799835254303882664396703263711453638870290609939256721761001932272634580516481970893640746143349057905929006536,147,140),
   (2116582426353099068145603223238515694554675613823542620760729175373124303732981282326078813946267389146888685923033982865548393994994829649904,148,139),
   (3340822628276026192911850095535644305487070364705173146060696518459621869589699186435879353477274391734345743049926123091561132316054052027056,149,138),
   (40399750902377199198257809962215296020011845593280760796954601775987586568407900727135263082219183795595832002255240835585882555539037143802,151,137),
   (7849902196968957846378711001930947672829219832463238004426696031761183056187930197128165935401026208119185684705071983866730180153478545380160,151,136),
   (91304576072368169123754865290439399335396509901555336160650417072637489249984883990249386261480532558662731847097895950467387538232611830080,153,135),
   (133325988790324263414621586573444908929755781659615887163439633520150019462217885458406329142097184687875394801273551861797702895176187362658,154,134),
   (1491871558935468731146410839785541204467988944170886108191787530378557402841513692129009103193826671824174397001683907985160899795836577201,156,133),
   (268282068538871803275514836098058603506418468462531878670173988182524154237194145650268895652534207429191879500137741928479401259542208972128,156,132),
   (2888510242007906417445886292071201815990241621171762683818850431363353176332916863732843188286658008355893038121740398913751535369724595523,158,131),
   (499845137563562520207581350390138636161191471354241158026467751263601071828749189005253185569003622060291753175404483496882672546021536641120,158,130),
   (5179082554784198833461004547511515105829426366733917768347843415340948106341465509500817880626410705960699178987463373245554830865797072703,160,129),
   (6738625521020854892379276855763917952206050038411694683113249625539597992613277520198326349348421393077560351924485061898172970678044004674,161,128),
   (8601920347760839090349060589018459603991571181613459986355894018291970205010083399312348359779629999955649432453509301431442977492947954168,162,127),
   (10773048172344618949723885142332895891161455187073528013688786070529067152090521070756437002927362196662651730965741502573105973925623515692,163,126),
   (103419737782283514033705366728969549171558620406514745017268613864367826948508817455257491931178929221947793697287547912953540425471920806,165,125),
   (15959944717757232526327479461466843070663423398244288641133528256676052747771742975784064345309859802182612825937874299643293991497083366976,165,124),
   (18880050539637950459741950028160902174533173963953637008652859356737895836650283516158304869412679388601515659333741073421766431536988664384,166,123),
   (171209710883070253067247163004538151181670145990626426756269931961236969389627056557852597039940296496641206602055013858488597011686265047,168,122),
   (195000507788551544956399693641126419417764573291384253555673408270781798902812709104839828164090341801795790276828891591673398563367965982,169,121),
   (217932985281505442079566684852461272634755333755538673850335286386390306784466593936756275651707765125032151067745678445899105571946669660,170,120),
   (238999423559694654979700169377245864101893851500474135998201034814847934836992485224363714990372892032575618755064101215257624156670154096,171,119),
   (257195415344357045870660115228475146154890688226432842048085837367896383597335556705521133688775668361320561838808611023253073025680482336,172,118),
   (271598232087995199631596819571108130997991182558414426759986368096863707157110416353495003174779973288643963269030054468315131114999827104,173,117),
   (2198780772354408093825209854794194126565405846685136988123506097876966970441137712148074321802832335588982091419409338483684714471437751,175,116),
   (2235893273442993395568214680145971813635940394866255184493811364740989064139994516087122628350460944860014809710375816708704794069688721,176,115),
   (2231137552170767648728288789453233602908552879536195862981401147493345851300040318934693118069619307646595197310069025290919220514077258,177,114),
   (2184785193593235123285191423598938041215141790883857343443584766283965529623347279126989425836969381936994316432842010946074610097066308,178,113),
   (2099414854630332648287168865069278378787243717915708331955814502898328791029745713122777295342097381647904472152781319852829026999601592,179,112),
   (1979675123316951908260275331647770909920605452828520667024660060411129745278380166593555990455386270477589017042234293529350722306976096,180,111),
   (1831866173762993218983778245633230952488004491408581534347559223084349270534361332584814116397192325197230637667399502081348521173728928,181,110),
   (12995253797327869213696720845521903430824170285536207098115837833143926437312146878261228235215346327055295888683634427528622829745431,183,109),
   (11579316863790483955036434713975200282595427881927327434465711576712174614416016956589863612317770908887231593190341281050254275334803,184,108),
   (10124492848095903402089840135218860659861282763365327491273670453739020520020491316452826229850555209464874345738766443340696664864442,185,107),
   (11915772755322813428615318787375445642127359265034149324527622320449707978743192260325839733074300179043131504372154054355322790964,186,107),
   (57134084433331531888543322498365843253505212698568126455579384051581773026081095048841255938932878577675963297954116694332077341034,188,105),
   (6041317290194378111231045217902134250143196890671664006867203026369891101651522566479495939016624353737719150103855159062319260105672,188,104),
   (4896883254279919149523098830910964552183779218544145618503833717778510843050208449595591880282264789929031107574943156669736962442432,189,103),
   (3894567874010513996672118118491822362861051407706039711783242934320753200919023177924398446702448035731263593350769036471394351974752,190,102),
   (23742633320840565035787154589897026470834188321800090303336226710777838210467333834258356933834009613957295644536443404044727720938,192,101),
   (18177578801428437643891460597902948864858489652302242907247789244797161420843661897646191526177962386307743951830537460282855959171,193,100),
   (13653913830096612733726463862049421847108844034395147368007135733173066783677681364505357170172907444404969035860285479241716113680,194,99),
   (10061842340011501431462764089556211314264387656281465634181750024178478517683890310282595652783410298080495674147680731881801778952,195,98),
   (7274132138387590247200646129744813846845920596688308038503836875171016753661475732019669224384659746090758009610656951129837188048,196,97),
   (5158828759426798646569556867776446607767023484223119630188547493975380868381190663318285536836067127345295387372780617332965306048,197,96),
   (38461968793795096983184954693634224560069045263407710092152543186516900699817072226607860273120722604324804969329095509041767,199,96),
   (2449149965330576281485645137977143493378314864899624024621325383692872534174147953012894893567173492313340670936547239128547052992,199,94),
   (12807356821436703421897370862535283832911087373506486836080997117048586488919685454647735368729725447516656081332893187078636760,201,93),
   (8408128351168699030406990142509706311293735956899783079305533645752160112120322724034748092157770591922621312621957343358932698,202,92),
   (5413792135333812547286589904490141579849060035122524814524888387516229210143753736622731287719133195367690121858635666497669712,203,91),
   (3418547513971716289475124981479226139261254145116230029156327697012007063914398173997229942905671354124751398936980376442490912,204,90),
   (2116866613718887886386453203474514298643322142200990522771842156334263763725031353590728328696381995677592763046085598453457504,205,89),
   (1285374995199525861089323614566629668684979102922315980756286045078609028993054047324971319781948884556101699721467475953006496,206,88),
   (5978771465453695303726291520593306381868708423769534567660124963343029210564058069375524658590584392391230020828723327291473,208,87),
   (3490033116786762697599177556748460956192607221399933132988952586232605004397066656582644783265988069876122969219406814134386,209,86),
   (1997289323979398011269443534275391057875593374823377951777831158802635950576628226756529146121185200552374725509435610230380,210,85),
   (1120503076571850639739165704532283725535512546178050134253719110968981570599419448566714662769164879580339843694614242513632,211,84),
   (616184845712528079069130905102708989149038972143609563406229754521050787447727994895230835912345017534774078259574240207536,212,83),
   (332122662352717141076284817576079235389165742788433985906393886560399941671616477118735173450437659826557822221600380658032,213,82),
   (1370653206210243452827942795549732749234000462399094374949148215861142510837463803731510079785013444715305958193355250819,215,81),
   (709542646792259331258713585954563835004748624498157359845250258658860333529636181630306548735783752541779491128349250047,216,80),
   (359914946869602917621520865521956137722339093353525834333611752673327150443009966849273853569551075091965856915075974628,217,79),
   (178874539109920047496512903839728797642064652128204303819393025629971385373176130109825024473095627033898014236037343604,218,78),
   (87092228475220021346649522176032704148406916528402921909072840366004687687992010516646217527039523551919264819745447968,219,77),
   (41537999567522828841619388007668844578704140724818426197075617607192279450760987072441203263776921461703307857249092112,220,76),
   (19404308134658746790912673714685704757345667946239717138316999929020649301081527794266694272025912033344976558769423040,221,75),
   (8877409434792594371116497070168524072694415986154602685040179435523869494645348826527076881230912028610706521883953952,222,74),
   (31070402345329313076666684099276195520049619892584891905716261961032975983058549914342321160880425892032130999763804,224,73),
   (13628398688751568945163844179813573243756516181512165103332542471420339450398720911030667773235309047209477940507607,225,72),
   (5852113696685022271597907813302605735867209728811276783460977315020694900440344929669789207830890405912633825290100,226,71),
   (2459749929582930307767781953887223265803995858999160525708772075564829674376607273759411642102097589686862807417868,227,70),
   (1011852814983172486827992117772460128025001624119786169116246325448507800913038341698978336278782494966041969108160,228,69),
   (407312129014538579609340135677065166851635680526987950871142585117820470713177969348121675717200105901927203251664,229,68),
   (160418259500082555304932590833131566745532852376933463999615667168873458178511410789035882413600195893660884981312,230,67),
   (61805466140213764730536918661921768638218045314642035965233429664258758187806353432629638932084956722413694288448,231,66),
   (181955010385565484251587430820529429652141106688416628395053859236299381918730408885306623755086266393481335110,233,65),
   (67051674746196001746640006999741313115431358283974103588253426119255709085759756300790100767185257073177108492,234,64),
   (24158792657437122826465736941538346888468208485629746935168271080137452154262479828096401770266096243240634456,235,63),
   (8509012202655725096040299136899705824883190020020614284794377158782592944758334187251735421146839299565467952,236,62),
   (22883712422546911209872585730099533914470797769968796434271486423782624982593792241071581889598596566006977,238,61),
   (985277993262969324808007590205973510583370705653997672758123467607772772195549418745749985692355613547890336,238,60),
   (2529555674522692595969386216597896839302094738065510965596195409215618732966428543990424500193204084752050,240,59),
   (811927228083662130682150924466682475398996349862192308217634777764976865638643726532427137443206858603894,241,58),
   (254488305592162355684464461342987273807554246154021531848820186868363657544390103577353053113879780749444,242,57),
   (77874047620535638418457297582732057068469127620616200611109930349040882147496923604113484823096009921752,243,56),
   (181707950591809039846655767153667158784248026536932119699081885910599284437429278998977890039051564297,245,55),
   (6778425350494742212804031198815139070212789071182315426175396229637169115664400892453387658579671268288,245,54),
   (15055678451989336065635954103622908373042756951720014336015973277153544454195647403643475845616351111,247,53),
   (534325828804107972026505365297223901075923963635086758984906092808521430223478278037049883655124326592,247,52),
   (1128441444444444342392111504004032387072895346559787531075144574151657014411411543719016918339483884,249,51),
   (297314350997985321540457003667961497288428647967617757312057337320640122963773241950276124168102578,250,50),
   (596290629798200625409826199980020340493512026627990274091301315630012359583422343299183371569269,252,49),
   (19084919773880058154405413505564274395161987830032239215308403868738913213479923357906417281808112,252,48),
   (4646560295767456307891335898371180376879938274982540993039556854191320372352536598220399074688480,253,47),
   (1101116639091428576541447313043400894694038152045605931126602799782643298408592664649508499291808,254,46),
   (1983444064893058390067473215247002259357064576192709487446467180264436846791029059456086172393,256,45),
   (444772568211312928252979560810063400667108784885020724660098132803062463506519270076004273201,257,44),
   (96960711569590925898330840810304633977260082164183768156514818321690617026085595972412504408,258,43),
   (20540116473021824060354914837424972209881386639248511337086340784136339906844346025432240184,259,42),
   (4226291960692151964616710393142217014207212097101026445450190459934221364219577989402023584,260,41),
   (844220225500559728717888161294106447339236703399010725695396192867893119993564686210958896,261,40),
   (163633098760417883841557974047579219488658464573068922460843867661132273165356317960066496,262,39),
   (240305525942826357184352005321855057393883151450222990191913018674780553507790767753225,264,38),
   (43783374576157075749662679237247151272797043236942674232099078550787908301850961992630,265,37),
   (7727519697732816658430232078382042439721368607174073244226819872269950466546246496430,266,36),
   (1320336730361880388949664463508437098327833795334558519234158432240460512940191091192,267,35),
   (218250828959675839397952139678102227864746642402251279319507092971261895506870859608,268,34),
   (34877874929806059893070776302148079024841463894935982124401480488396106152427204448,269,33),
   (5384499573266509522765377023082253240928758224720117210912928360148907978943476960,270,32),
   (6268890235962246101295253102224129439174817532926370728884840212890186095055751,272,31),
   (901038512260091355264011783713896313989724470234552014051059863674465873571186,273,30),
   (124798001870965770323736734750063276939471830694992916508208003572298589800980,274,29),
   (22826782771279432310862173095746561379487429206749125665439722833599378772,275,29),
   (16672010659725961179631207314500345159214378510604404728706289712181624432,277,27),
   (262914650736608969559725891733860513001957446961910473973800397751624037648,277,26),
   (31082701473961303485425424996969521621567409171635899943852117799868572864,278,25),
   (3521828180574393998426358059624473557237023555934035548584553673155889088,279,24),
   (2983797780602075097370700297160256937735633503840225081902193457856300,281,23),
   (309251510698679478878163603552226718610855596974639523587716723273894,282,22),
   (30584570026706047641070220052071496508386035595589922130446385171024,283,21),
   (2881366972309268217867543199594831399450939393492798704551351571552,284,20),
   (258101623921527844881580935067756332004558455831571389432202184160,285,19),
   (21937776574484025974114057507809762978083937884241361310455137248,286,18),
   (13791775420642247149515753502641677117248664854716665825514414,288,17),
   (1048137001210565290139046406087458766694457170286605192768451,289,16),
   (75021066981278677930781164845287269107597535754934122786268,290,15),
   (5041790702780513471854625167990029824130352641968973801540,291,14),
   (317050836348177422281601612502279188627839775998723283376,292,13),
   (18583482478159250911978975723063283107529379063731694144,293,12),
   (7896710707086150862986479902336847307839296086434439,295,11),
   (396548172175583721120321336027082247200558312121112,296,10),
   (18276792621743542434226547333997867853968245718216,297,9),
   (767790755808290040100034388153026899204676798634,298,8),
   (29156234391883777038610195972819973582612564976,299,7),
   (990858575671187102543461579383587399205179544,300,6),
   (232535540726836515520871690806574338587258,302,5),
   (777974884390242757102583265311806793445312,302,4),
   (135411713405801122327605276798455339454,304,3),
   (2500156813303584688896556737336100458,305,2),
   (36725717588572857188498011324603020,306,1),
   (402389790958274555778803440273188,307,0),
   (4009843538205871624121989312,308,0),
   (19870585296191011250000,309,0)]

private def den11 : ℕ := 896461252092284836111802634259266626672474264467039349767239344143268692130069622684437253681778495064704893536676197229119366214335258885196684829817861921808463791023241940324814731288101833549085924857821942714033631620392157042447816965791231376059604303454365453074209011493274954935691039301880953596097349132510757489664696114253587692100179829557203465298643630656841108875362906482756167605957833933122000167669604724357956840672357099982285935750619964935226577839094777710300743314005165156420985777742253812639480481742992763985299769398231906519495007566402483703402073662419295465665579844478361823901136042533330220545474560000000000000000000000000000000000000000000000000000000000000000000
private def kernel11 := alternateCast digits11 (-1)
private def witness11_0 : ℚ := 11972303614671309332067458006023745293357786548099197081723457244234871671871332747101754574856328140627174573284866347974456526977272061849017921348250059420450890370890214079938838663295583723894254498351000976365704005877731404876097429014973133893109867256930145366077852246566256395431010452941381663265438550482881265403741216978050560258243120507341864397652065228235600133698388942983222212177894244514328700261298300238460563360989447702724877124317607083253470240599167120779970362622530770479839359420966986056444633892023176942478366241903583831249583208049285744734001756688549155998407292004556219998020327082580991391440830185732879642079510122982884061237303035133592921552923302401044636266490115748246049371978051957549612300861692415217230771664541264252513865917089913469666031746022100542043737608072723019849444976600300434104926511107278086524617219267999306101272282778191786682108642267219680575600685020172867563113614577266614770122798720807022456544137168978108110598194359486647797226929508405168173065763406132058749/10976130546047937730891980728788977123283073816954033572189211188418725123301734103160398985955408994162911989901036889801830865356324073117919151835196660790451869437740405564168925050686188695639357035428201410947253116260548679487717376000
private def witness11_1 : ℚ := 6721922065687160836969977980418441618601744355619286628581993482977159452420818179134774445312537089265280229207830900537969856461279851353562373214698040286115386842066127529004897597744791487361920637480356798587853221146679820111145280945218143919460910738384638565603829304622938718048354484666344746046925839434557843087539924999817810178719278963966529734583882665414372333172753616131662993001360593465967506903705807692117606202127643461086912318231024086228258189172781337111509873233883114966969694303859555202512007854555823191727393145807050471027342447480862516015471426253038310304842786103588753420227881823409076712042387464923750142282196032782892972408375134797879150471708527611572782990393485920414960643550580676706149361337075929611335548789606051265778908968535456668550244313347586754862502046018182249097781337271295030106110602949719146862726799122692400794909096761141446205233110411075624516233372390751693223317563794451246340712198097360132834867255697549689669184937892096484919073597710177781648611201900995768486537501/2738939711938618189615861303139086195435565107987441721469807003113254992368221521166233321359368938767436406311945141333589666817555683909553073472347633947006197692015989842860456881448028782355062597192611667282133753619192275284647043137536000
private def witness11_2 : ℚ := 7076844308165459546507849685436851993756031317227338591462285265650364600589819778547485413358191827192863310276483769120862927646214395673861787783193459347648384356241015776132375094287996102540583057272955853332564270707711847147782550462753254759905667529676887478803947943306997868549721785923447462953933631355634605968819471246152273077779615496032888789768267621672979293059832787597853617480380162998113211265691725687248977855146327390004515463275456498849464405686707516468581427229018292653942634037900091016267114230618577383966161929688213960396798984993400532309445749624953671523150111611696133054077454937394217079978815581792950429504227525056164658447423873830214203484665712450094344838794673076298955343758319971868031105176438115274317365478509989984034395453349504954934340050935952267834276832680926366966125667558236123790572233661966604091750200605448359166506883497229903207397004261497497509320102136773107935183831900696853526630061986914691132266385882719273046653215901583284999465703323769591828692250660153741297069420767876327548285014545854962708609737816690693834287742399797537188418569922620124408587863243473364515269351474174177335835677809434692021525195236738037232773810387710647057685020931907954916388911448836452022736348133831369583/306717914997748289181680502834465012718009168257541194599413612983852468571416317610762077210025495215466594974175165945586006714802557631139591411267793435338308853289732560804225815968538007138704217879016877426385902958303486307320957078886259132501764522338293415432725226981462772421504733256449058539030426141075456508441312513702410748482622734440063799069364305998950950396243642040962281432613852754759230598018714864381916810213147657577210422704157320157508544921875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad11_0 : linForm (rayMoment 11 (27/8)) kernel11 0 = witness11_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad11_1 : linForm (rayMoment 11 (27/8)) kernel11 1 = witness11_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num11 : linForm (triMom 11) kernel11 0 = witness11_2 := by
  rw [triExplicit_eq 11 272 25763 den11 kernel11 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case11 : (1/1000 : ℝ) ≤ fitProbability 15 11 := by
  rw [show (1/1000 : ℝ) = ((1/1000 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 15 11 (by decide) (1/1000) (27/8) (9/4) (24056173/10000000) (11*(22/7)^5*2^6/10395) kernel11 (full_given_weight mag11 digits11 2886 9 4 24056173 10000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_odd_bound 11 5 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad11_0]
    decide +kernel
  · rw [rad11_0, rad11_1]
    decide +kernel
  · rw [rad11_0, num11]
    decide +kernel

set_option maxRecDepth 100000 in
private def mag12 : List ℕ := expandDigits 8 49
  [(105482581887,0,240),
   (34272764808246956,0,239),
   (4407130914743468601,3,238),
   (116166005362379305623522,3,237),
   (25672365801194697918915391,5,236),
   (28306285061080391800675787141,6,235),
   (21340402746604538743427769818490,7,234),
   (11706985282004267265666025315637660,8,233),
   (610955413292422085789744067003476618,10,232),
   (25101373889233099459367502691354286569,12,231),
   (53355160552010741489440559166477157920924,12,230),
   (1463171411318571202154265520868389013925147,14,229),
   (269689031207360621832870515559735180837728346,15,228),
   (42371276517694894461386694056727996049938513924,16,227),
   (718024445767758754942103744760172816856583052375,18,226),
   (84877071535397712500867517633304304255914298493852,19,225),
   (8828081548782097743349652883107067520450463827842164,20,224),
   (101791238877602326770261297520336776114107925657327990,22,223),
   (1048180156927127099005592975141001189487559209180303406,24,222),
   (620733200707940691831566809663033556441668286786679662524,24,221),
   (5189823469278723565710017182909772536013880629613084247547,26,220),
   (39401260986602920231097734756011848730155113524023778307770,28,219),
   (2182782514848448982127374336290597386179324604432550976655059,29,218),
   (110745678761038070608397205880039954995861365352947505687304939,30,217),
   (5164951176285594350105654235510487502331766439552799626797579308,31,216),
   (222177259286983097039405511810793600066712389939456967557034231724,32,215),
   (1105320113487472052406265328191252107516273492727097980531030284314,34,214),
   (5102311699740678470928175574545453243317979270501085740460720624954,36,213),
   (175298362279740075418240908704079266690666984210212932965032090063855,37,212),
   (5616924148092205508834985432249204257655486570246136722300577946089615,38,211),
   (168237198197944163235093596440030346313587890069686791019007329907754188,39,210),
   (590043288143144048440746194079493754735033167051974872158578651129136717,41,209),
   (1942401175504603356469585528907510085805048561355137047778989730489956626,43,208),
   (48104646437962525087054724877932401833564178468470737480464819709666900538,44,207),
   (140283976106780831456263860947262492766646270611971649354557372975918132582,46,206),
   (24705086592474403149410186897832593789726574076129508935731277797420122847230,46,205),
   (8030541255409220587581587211401510605919826566550561949752361549140453781625,49,204),
   (1264905229482795453512732161644083874504085046854300851965930399084124792029187,49,203),
   (23602914971118588044500384176319086511150935465902455832294505989471648222222230,50,202),
   (417950883967996653716587033438492185234555688363125343266405013096510515062290078,51,201),
   (7031930345086265261617626833999569813959047010490322968408459107781336295791336772,52,200),
   (14068048294599937600553851344222169903432824524447690180903139488378961771382123479,54,199),
   (26802659314810602649930114354128173483696573624963514847410167423459190060753093533,56,198),
   (3115643520011145639338142146263646409640162501932237264412294858833602421749526679124,56,197),
   (5400359095332306603124403210139220917500224051827812738567957865672793935994439689507,58,196),
   (71530469743881143025569318649319845110226649014507380686210117883009307872597696807934,59,195),
   (905863030430162765592290469990868560748935309925081382623696841220476457912412843701740,60,194),
   (1372235241211615804067339188155077367032677167479771946038683549048820170269594476577359,62,193),
   (15926997736117140679157322634566983240503242662902133656256868816938437893792052451348908,63,192),
   (22148669874686093857960266118792049440951167525541135185930788802077457735606904517169297,65,191),
   (236365452931415625755144854260871518127196368165772622555349784276629200687279485189308346,66,190),
   (2421437966123755591250620002982981629958503434887641699199412572077060495113449419531220804,67,189),
   (23829940895353942829412203302359537419616571793596605263043937694999006582269487293636647052,68,188),
   (28179792821522348622428018563766541818874977722187955510850961001255619758600896718108744922,70,187),
   (32054654417120742809372074824373503941504774870509600908086454135980964862042612030526510846,72,186),
   (2246131103656353083923071186178975063770030002176501832178295022721394836093848543490380896500,72,185),
   (296061334617857121167435906916873948585552938852423252792852336239578653682636317822305079447,75,184),
   (19254078347583799451502532483375672197380684992975875482898355472710953185592528508426097859620,75,183),
   (150917933072289844891658470475754682323067496576970459125573147965933051446783354798604770426572,76,182),
   (2911210592901083027360348972806815151579599861120712773986222980175847312073271116696723430238,78,182),
   (1041152823275029971002876454859794133630247101988618136047577015902502162802499237394335935027926,79,180),
   (917302065546443211332404568566280941256996428329726032118658681663980428885563944461890681395937,81,179),
   (780841449685927815177433905638380732021272428409252400337156009454068828044401141941976343664562,83,178),
   (41119527116855878826595892890475062281575066979256657571969926500170743324681655787284709059131884,83,177),
   (32719254919458814043125706914637657194885037483557063501932728374360610978175704014700015968253601,85,176),
   (201505670417428875996795507043778034468941173800309508104917025941349517972777798662425087699071066,86,175),
   (1201135311165252996561269235685365472995204459477936743863639181376218774221225097214369144736811988,87,174),
   (6932558167402982440357082567108535463809876263135833892118166615946829447104898725307895109781769844,88,173),
   (4844760956427117499203821070991300822624206287236982747816572913459292645659093975931924280971654234,90,172),
   (26246604728284729499515415079824477714859598930984766181037040727029417266476613048426025372813713306,91,171),
   (17229602606067896882189052271866491392588362696592360093076674011825506034789198759161399689338945602,93,170),
   (87743098541237299751869382974744083509639562233723692087493268610409431308912317462208854651029748247,94,169),
   (433456565707660485369986394594324039370308144910455529222623455554454494601174071568900198507240763902,95,168),
   (259733351660495555490642272978002398809314346742026951988877205152921421451083043296552747390743532681,97,167),
   (1208591069920055549998386965143371893606540358954706370221787381128692956904219105072690917548396128309,98,166),
   (5460673878971427667244632237733307234066571392315553632459051934475416891432378455504450179617325929468,99,165),
   (23964023629765648918968387872937452648142160594035231514445555130874896022440323726135104383506392469436,100,164),
   (12771951698221855260316786097416190608561776805426011844053746690653245876817223316441015191141207236164,102,163),
   (52922732401009726791001664689532625559643366462028585239828361611709629742108607630317283365001191653692,103,162),
   (213178992488282924612734723373340412163457443622451970930556698405608313251175511868133131069077871498620,104,161),
   (104373380556900021592739945586318343348919971775078265273439736548289845687487660244991308308976587736850,106,160),
   (397622334728391712853724113572530566723310303504796230797733216171030048339007510279496252080163615966554,107,159),
   (1473691494937222103481366628916137194520558955116213171919789400849021141703142410470056833957700821629380,108,158),
   (13558664059691314899644592855224638475596690486507465338447342444028730468087583286901045324360033479548,110,158),
   (2332236369029633208476374922495406469764474247957021454472165796265288151639503733460118525734708400964404,111,156),
   (7970670519170831750388771743425102362255497679268478377126067146401190072672610936122444019823930809851300,112,155),
   (3315785271102297960314254473703089243356143115547191824064437675024109454268185484769701942082142884850661,114,154),
   (10747829775818752645926718803038126626002553991541860797165381606071122728227042567611377022387939772845478,115,153),
   (33938982385058362931966023335799996827823432136433144707825241137866397047522764741981197205460205002159572,116,152),
   (13053247982036082228245197505991006049429847050731903011690558921970047698594620465163999794208677944258188,118,151),
   (39142222362252649049611402756609087876031907656820667351559198683305182724731763073690688382271692198307310,119,150),
   (14301524767530836462684613736051851463809964360681581904032822967969370133421788893241833398740733531665571,121,149),
   (40755804089245523275856085582277370993390760651181309837841443858627595522856840863143999218878994155626311,122,148),
   (14156788585396818781823999481223488373066115036091453933254246537964433299908130242305632068443945562578721,124,147),
   (306940103515338502837793359965737718053756298734182872592008216658129787952614888635962707852357811740639852,124,146),
   (101430684302071515112531691685121997825115961440842423369827550808452032340194529343997406448839791294291132,126,145),
   (32701132342320311999534071643664525542567436559676206631390925174744339461280778724232127928859419620951990,128,144),
   (82298635407434122945307153411993959378118339668641734768683845333610208448951901573028031014740517373517861,129,143),
   (202132175137321442523762620294753174027363626252153026929885445295894441919749130925997340797338407702635953,130,142),
   (484569066292224358086737680529283365920946143945448216453662302667880551823070790206945479230301998648109628,131,141),
   (141750876492812386286148338123480864483824978225146780038812521357428710887158673277258101048563865093825556,133,140),
   (323881400817871288186656951035894783661655325362768232702647795008635436636500685439726841948441053458090901,134,139),
   (722611530952092129930164035988260345763123928445226292596150479801801815927409597981629547721971529324464724,135,138),
   (24601348313740501767824245124330325939787542639232038985434202013256751242019825044669669427798805560521058,138,137),
   (418844311323861486651074106412468464183306932909666046266429756875089025312654842028606997173091148903702141,138,136),
   (108840079035161524517306037787762737153013530902454009783497970153930799144386407511774087422724813477746011,140,135),
   (1768391783312500481233374144855221106777581088091163317412996073645058320324934459726292340962377019941325892,140,134),
   (438642554878174619115697226927222164137466179998252874032619943963293041922689964549788793998814167963174036,142,133),
   (106319534571207352179630972645032821616557128426766651401885264215710364557738990243427799028708580028602395,144,132),
   (1611799733888475945625539984267965875154905636104521043395999277429076337672451383985954167876307899711135060,144,131),
   (373154659440329355346793670902618815789878627859853238338841060052311571842611674920931441389696679249213979,146,130),
   (675551944591969213277108141696472789138754311508997442583270567648452073365597164871793399482796554279352108,147,129),
   (1195560197470341397148090340458112963094734474089646423142174717189105509913785381938991849054904375986254852,148,128),
   (32321097371249710952790937207972201138477985133054890824378437985220884443846343796297380259419898493343354,151,127),
   (437411448001271489648647189803058219844804812458236401756882021109512307854264464992988417950363297864856628,151,126),
   (90441883935623398338366541121365862670021393687273892512646458376063042362053433634288994652946088353552975,153,125),
   (146294775914535693103216206183197928419598616234729265273323604066497299786232201657385911517095992786164622,154,124),
   (3616018976051198316945949378899292372325165018865193285641371018100512234693270125878262223140391319946566,157,123),
   (44756542864111827120061818601847146754160627522803918335739054256756974893745622079188644323605942418567461,157,122),
   (67729242260509712066828071447241517011648872148909001151534665443686627434514158846902246889096775034626697,158,121),
   (100255476800015762622685465556517762574686867053577768323355130311063932748745292763391962113335610685419630,159,120),
   (18146342858298526902396897428785947681320642456706592473633277540790266527423764433722840965489235252969372,161,119),
   (25705416518295546769865165272382633369873681528906315742187672758764079718354520275429285085878170211418958,162,118),
   (35624494456235296770182258014260467541621308039758686767838663725269019366725929509972795584211909269653658,163,117),
   (6038010617384974782348224016267595347715389706507240981923197814472928680647218446181357661353339338619530,165,116),
   (8010529615898561556358998354164155585412234179379199811721659362110070731757383234178206191944265160081697,166,115),
   (10398734729497584520551878809971370398999582019487705838362738158553221046155814863465028022789632624004218,167,114),
   (13209000810151789353329117863160510575058322283184477606167977352643103819034702425662821357586229247876308,168,113),
   (256546760456066264825525804287677991133649556553354491069377048374625146470916173043174919178854459677716,171,112),
   (2496523218213397439515301762123213843553494541664743684551577537480419864272128161904137657308141658877140,171,111),
   (371485034205350426272153734857850561945179308316297172374134251855836067122008706581264342116168732411234,173,110),
   (432779120244585031756346363651653974940093508852694001677867998876058162410760265006432859180216556810314,174,109),
   (493437121818773263570701353211332897857859111877423936399844980853276158624078540771294255488407164765350,175,108),
   (68826827990396824422465250819947749662185969614027338854358631204807631777964525304214946440744394086981,177,107),
   (75167921237239888530860302845315065272371065130762985742833036795023181737298330690660842365036249875093,178,106),
   (80347661186806783149954027902593103767163295522609653707425391227009808797057122319592434268861132733994,179,105),
   (10507405853540349485447785916242720061560814397431331685579695270396402844688390072896212527530415243337,181,104),
   (1344911030388870100926953364092458264544536564378620780292048349607665447621622536998411516695271477070,183,103),
   (10783262062074432781581626310018950010282721432271976313975825762845393791226555168934134382258014558020,183,102),
   (1322229199986166476443759475622889589385432634490497029508451340874515589271807308910981255713554284834,185,101),
   (1269501446074043011097804763054890773874240418291034550888909522384878696730489253714485837155140212484,186,100),
   (149124168502948841544856931465681173479727596237889960653704334532062941318926037439546028291755185263,188,99),
   (137160241873852789150733042858210666600062842240279013615086071360632996341453109339612244766528042580,189,98),
   (123475097527495249802692472999572652326693095195318678293554180445811078574958996558091586453633776193,190,97),
   (108791632855523043154543377655535084284085313413175503323198147161474096704123564994643596639152029700,191,96),
   (11726790168718790949074495843715957256375479096629227032507604970947166030148170448307622931105656580,193,95),
   (9896949459727092450065920885076431258846687727686706068451305823493085320130849141387891520305312545,194,94),
   (8174507245918830588918535431485914385073049030983203209425349620887637520053209142594687827322207220,195,93),
   (6607661134614709210389747475974049571891047378481755904226061614644738222820693101992620326324981900,196,92),
   (653365553757255010897850297519245628016453432618867738229876198749959402982504794362485423754533886,198,91),
   (505768399817602362963959296841191362629105177647221547716730129273491556701479404561632666327109450,199,90),
   (383113300862261845668214947882617777130956874307135072070951837932499388240463888486060445297692268,200,89),
   (35495580378175861939918717944907658319916189328428477004492507115364460109130743212092354385522658,202,88),
   (25742608027834716354329865429140400674560241548944822686210818828539732622319302105634559274493070,203,87),
   (285410570267853004697865471612391980358150668327290969847679000166729127536162217677400051140643,206,86),
   (1585086551702999447924966107426699161931257776564197586994240587132448621684598187743733147632613,206,85),
   (134563053152755644690333096385716756751966717772075354361286890027509766926333060132806744056449,208,84),
   (89398693331805735369794402607995178199901894099969554751721982243074492812474621561254946914015,209,83),
   (58096468858639688087840773771030477057000883677781362574927170700290042101421521154954570598884,210,82),
   (36927536274879617422128072721519264991309194028063134361272591095678458720137125250841737605300,211,81),
   (2869523671827753951498447205894264385539858573245381571664607631348603180217309777941012586801,213,80),
   (1744507996699275256768068398819670678569288645651934890076422650424176007757073738237975072505,214,79),
   (129635087882443626658420764847690767155769943287726268598678479828700264230207859904965474863,216,78),
   (75352768542012515107032926430282561482264827679351035288758967857225652557704121553605839164,217,77),
   (42822434560827928549220374332611294391617315889474980914604508402646212646202039995497327925,218,76),
   (23790040205846858998403935077868056883656656963048535810189351580737863336373113729630513212,219,75),
   (1614858826175744935331240116610977720198678079287791434999872733830132768897245165201871004,221,74),
   (857079223490647666159437441339251755174648696385782318910583885018833730255280636953686198,222,73),
   (444542641743742217752831323393442276684822075381326424267830837797202091133398924312860172,223,72),
   (28162319784342152566858907394612463821245498102703178178522254037686658190966809224989551,225,71),
   (1743089952487681376342606441696089429156943474184382665061416634287219893485833576674423,227,70),
   (6745103966859264147528770167274880242245731794968448504696928036334329406582221887737164,227,69),
   (3186715702707717431526591688526584552269859725369362037307070756335110805940903647220908,228,68),
   (183788869825380392787111273148939745087970619679500568371876092849213156125135531014646,230,67),
   (82799677477632835378605111719698528320585046444857909683777607765523036728559601157822,231,66),
   (4552195219858115392541740631061932614708020029942415646995696709406224249270262612417,233,65),
   (1954347694457192114682464183915854719414303420400612800897309228136250647383687771261,234,64),
   (818849455867848301342870058011512665783875182543831557845709981214288420204885196098,235,63),
   (334770043450442345462986834819847088884009843117727071961655626458826499614118893116,236,62),
   (16689938352185036526458311305923753529712567368320674773541334889718375780232544022,238,61),
   (6492619256849513601516307747968848251503726295843519290129475726483030311434112342,239,60),
   (307871626118742556113824660660953042014710366485957098269404470119264578093995705,241,59),
   (113864182295216028345457642094606294198427948712043663630461311852115216504174619,242,58),
   (5130872130947931992695092329611264460934963636546700709509126958643719956219595,244,57),
   (1802420162610012533190606470405170554151116971448590715355434670298302306569930,245,56),
   (616852116000155539320884687965276507254821990999637406821888310416401666304133,246,55),
   (205612991918271126609431634828168698629767165725529847991032069902282024409318,247,54),
   (8341679188404245647664501751804022860817011335299529331295014287002383186979,249,53),
   (2635379435892848250967183984786987569935954605031380185452488021274135900953,250,52),
   (101276104421492137687832658897825358814274483959589479214082726801692039964,252,51),
   (242312655610039331571606200740259138539607170509550609575391404984829447468,252,50),
   (8809374527723648736001111569307367088806999429765736570306354009803559714,254,49),
   (2490757423271663816622308048681639919904272893972620422584947053804057114,255,48),
   (85545142140569535507857789516199344693808707517009213838487821406072594,257,47),
   (22832270780859606738686525591692270385796962351719433791870386244775229,258,46),
   (5917342012649991390146538496077461401403413399965203590823235727770556,259,45),
   (1488480471045225002426841212809790340698260051376822649264083413204860,260,44),
   (45406096969585235684514649020633346387081819177307283050261744192737,262,43),
   (10745219746790380617958297102587407311351460823176336272396740966266,263,42),
   (2464570971885797432279469382087125747835210526013467025543133148460,264,41),
   (68450325806413337812632270226219035213598721984269537596987987623,266,40),
   (14725116119980656430849422179058330153986713737546016651187495670,267,39),
   (383140948428255998766101936554095217287199030602763096973658106,269,38),
   (77123778561416003489424614579865127173054340229706947687962553,270,37),
   (1875364916766284794791665128699352567350153709197349675619162,272,36),
   (44039480095558917426656864799096408181904321880761846712643,274,35),
   (63873475547189687537928658943151208138357040341177567798957,274,34),
   (11166430827129583471717925115655245906520317612923022016572,275,33),
   (235107115139212902606650005064500457406952222018638864201,277,32),
   (38121806702327268414620961958540081487119439941145955596,278,31),
   (5944848004781712019838505954992411367141254070634699402,279,30),
   (111337860458772451752988698753783275435277954462791445,281,29),
   (2001263229909752990706629048558208126811639848776270,283,28),
   (2207014076966641841677775769243985387885237573150514,283,27),
   (291298434421431626100927960464621587399789014203532,284,26),
   (4595406342829187990502078852814850799437463606399,286,25),
   (553752888960556251747908318930844611441843160730,287,24),
   (7951615772806851716230019278050844804824179993,289,23),
   (108665987644277109433647640830241595923234916,291,22),
   (90282801102959390960312824300451209821111380,291,21),
   (1111085017511823955509960592313726262190839,293,20),
   (103471376735158807992106856196128929701194,294,19),
   (9092061141275425769503740171288325505662,295,18),
   (751768970642806412942321471239286542508,296,17),
   (7289020917884701978555550446118597150,298,16),
   (528574879425509210802288793402918740,299,15),
   (35696168288389316043219751157035836,300,14),
   (279386114736904964206708883204260,302,13),
   (16137245719984853980321342191802,303,12),
   (106844598566003673327359948908,305,11),
   (5153974517778552618645796946,306,10),
   (224552917709490550869384258,307,9),
   (8748452849008470666676396,308,8),
   (37627811457145380182719,310,7),
   (1125657542596942213356,311,6),
   (3585107754556060252,313,5),
   (75640767882413639,314,4),
   (1268709592566306,315,3),
   (15860095413740,316,2),
   (16419405837,318,1),
   (67572746,319,0)]

set_option maxRecDepth 100000 in
private def digits12 : List ℕ := expandDigits 8 49
  [(295688209843100244536393578857,2,480),
   (12298084735374349733010630522397692273,0,479),
   (350986391894768065886682835839069334156501,1,478),
   (35563502954945317868974232363147834666872421970,1,477),
   (3883351565376657447705093517401325098104933667073,4,476),
   (136193831305981757640774086479454678201702414469049126,4,475),
   (51023768151525932691299374800846829189879204343255144443,6,474),
   (888596195427502126255673916715338575823732975078670072303580,6,473),
   (183596840605803835947741439846576918951475048021378449446131018,8,472),
   (29791264031428542093312423688956409071634371479829402017219464022,10,471),
   (31186104152697423707638613235304251708077762057255700702107987266313,11,470),
   (26893295112988061347023670477905439893411538108930452467005695460254899,12,469),
   (2430259569967004261807876977303868343188536754993762133421920351570334357,14,468),
   (11956872686845850622768990396473366351029031563933833266469313412392232860772,14,467),
   (791728601035996372536617510746575033727632814499678059018383538122404639142182,16,466),
   (365119831619030666080470248539960631482555801982407502036257379313024747510577482,17,465),
   (18494387244183575857724549915762185923003160902553073930765077290459406652771888901,19,464),
   (6638896891864162065540202866231232524461760544245519077869180357992207460527072638490,20,463),
   (2126311598688182463456667091153466759489921022668530399452266634706101866824098989186804,21,462),
   (76438395292817472313703417282163488824549319821821852419996320248524046916857788433791643,23,461),
   (19852135229052315526235599548972074854596020159013700909652570948959902431445003103072168436,24,460),
   (4680077842666698954732154839505821650401825944548767216995321694244511650702869539650009909102,25,459),
   (125769432099522991092820432242707853153387675154198751115422752377608347019977754135576783001660,27,458),
   (24761947420971088612928150382777434506131098681659901205991704350520385455943825166034413644914483,28,457),
   (560238711500650517698478270134188279619536308019241444320584892449388384322184329242828166107166215,30,456),
   (748411150710837678396138071882104156175343864664682252253445360998798741376195336148457252920978659476,30,455),
   (14458811345083121960348257869200443337645380389486839827124326853507718464988908399995120099946069204684,32,454),
   (2074515945083193029532598775437269269064059513268529540221953013150329563207528697102494051461534952361922,33,453),
   (34634746018181500588816449965585920234421445655402225609390581948917162325492288389062229158004590602851593,35,452),
   (4317281501176735039501627846383894391092533542194766598132998222102218925739866035091929905188911008023617535,36,451),
   (503449526215994448889002402136241161110277922239534055109496149844951560224052190727476919713608298278747176380,37,450),
   (6880540830869814671978229796991615522143430081568855734537781128748896406989341421814433185616911852874460344772,39,449),
   (706790516813931465300801922597394502942886748311993221124400595656441871257865593254419638360483431512505421924378,40,448),
   (68346046418081481664936703003651277902335751207218920836421033048230767162763300797156913968749706162344774773296706,41,447),
   (779096967219996592458163653172579990596011190349537412724440498594308957350876367785923768701346291728367528123808063,43,446),
   (67119450332941680100674209696682447248819267550809356137980974823259106934520248027108220951718482797359794611992376722,44,445),
   (85489743340862313625792435918401336932151555285256599329231568450196315064193040087594565824894606101232609697003502397,47,444),
   (52832176898193307875587994491176371248454227555529557010357741861718247670182452004849673793608404712642657047203992930578,47,443),
   (60518150106399756651220844412059812421357557760565337053420850587231633309011786288106154997100926065148043501698318316157,50,442),
   (269833246154615785169354223213136733086964849575595852854394890404738714686086628032559778901792717829268021111050924545450782,49,441),
   (279490603421102518436107682012523394625119970845308574193748727070671619936590226051037161737195575038008548901248308957244489,52,440),
   (141208671305152149146169913716079888634205836955613845196988019179896373708742442022591406941050968769148112469965856040165650701,52,439),
   (8505934737997918545955829530950806111149747046709831812509988775401319203640160957925394388137937093751762733607960664037117470228,53,438),
   (7644318443376880427568910323009915520560132366142517557438125557167559058001192546995579828943173347873361527956258320781258206893,56,437),
   (3362158301282653108390716241497676468725361505502237541672844870955449199452385246851658617153589833261761674897941310551810082623374,56,436),
   (22107809497847852041243082965110767761494189424570860199001502321816846176426618819582191733806631875739862792337337096627678332958196,58,435),
   (1113799545470329620472656017290038330858168643405292448109651292556364022506222552546421162265970082532409954452056809504880602209197149,59,434),
   (53790958618412730671207413759136984452056458762092323870173294358486792028774515934006347701901584691106514207990523215439847771557484255,60,433),
   (311560450515979516987700590025277560196538506250991714907787405518856683040429974367194473361029129102274986743960035737065127693237740721,62,432),
   (13862762667034054786774942145274047146277755094742366975088298431127115584710226841443611082037145251163207373105219717189400428842297615978,63,431),
   (592775392522027231386158088379921666048733285717937197974095109457096348857996467393830009956738687251814797670143128660140078782406866890894,64,430),
   (24377977675263577666108457864109738458053632438486848865935115685978643659022212045832882639178870556730240526339568749458009846419005213175074,65,429),
   (15076937972565807198453052327359550441450063473680165934098607118886849972502588017709435927481902179164605561950752453286272926391188738614323,68,428),
   (4598272559369488608642389001879205336339793010534545416071549933690469581709739028500517073884901074286306804687024847382217519981736542334089238,68,427),
   (168957979793929881920684138506041116173083118568412658407586274284898957428367674785116229590115379363606258488427078430617260055512725232262347100,69,426),
   (748428322348106636255643756935638455666082509231982895694700496630635859254131746682735509849063045500230772289968401834351518814876000496126112078,71,425),
   (25595503249621403388456846650691375082745951199203447186910406129514249438118137186709246220604914716137415261304483622246354878103872741456241491676,72,424),
   (105658285338447760182868716149989384006080045345557438392755911508961393569644292464727280024798275388871980782531831107328847292542990904396421839687,74,423),
   (3371357470402286165468847814748558883118622063230279206262968616311293485728160133279173073586555350307187866184344680556489423009204727170619756797721,75,422),
   (103997617802478918810366394665372032140355790290920897864951056515835045530630338215571292445385193885788906485011799081200676456791622784901085138852931,76,421),
   (387888386761869043093786749321247165084545771082264196871553838226806186143253732184947094244408408370259809899302924201081046650412601151131865275932705,78,420),
   (11201193126314463347302148994521241586822120623747881501654245554619537559186514885596550091977266153531917680660031498097727591418604474971940110533568270,79,419),
   (313204208212302134792232653001152606902758731323585564431622582313777232321401670258002683278716899136700441315852265297222716265869368834383391808316653340,80,418),
   (8484202681449238982557020165071933340208039036766913034882431379922053560138009642015774342868219664400445550180733245990052034870738857049104443922893315716,81,417),
   (27844025658359793791207396634794977958528740541757338844571762329202380990535071464401528665387036473677945402055520055083775364437243244915953394483008525905,83,416),
   (708877664285090832448157227162500709939987924375783165940870683789038094882307990907182131937568371444153804895632173663828418194877042956271704455422737901068,84,415),
   (17507869043701406859443611806297806298921196239148674010203115068597181651213085143934118585788337911806032829570961807592644893134701364425001730881922664530204,85,414),
   (52458569097605118172415143847919273204563665890073626509570652943641027966446201101563311908625831648678101456365747353130529462387924473129184278802367299847657,87,413),
   (1220909223301934481533984840647532065959423925963324940024502179185301917338151608111496698323435219846754475589994432603414995660813260178149217743483002556427260,88,412),
   (27600774109071034116329528179347236694427428087323190302358189960082779398462709285818131253649842910356627144149092991822755285970540973152927219606752319808206132,89,411),
   (75790019335765936686722762698977881934714803723053507728167510648943936892737531039865756698640646783455983367323563690024213623769997584660234727501100678467925663,91,410),
   (1618461917318142886135618576705585983325387306463910907582794122524050285393565850030756603447353971263476018820573999422757912930169658061694405641855741510819060370,92,409),
   (33609707492675817966204251563660460758318776178619378418581729537715044056138984311534953015557609204332417897036647538462863580062392028478835782494819045565245452980,93,408),
   (10609043536438886879731541655419355294646925367047156473701347949291146353918218045410153466391360280383691634092242802213569211852826773359886329989285434344593660351,96,407),
   (1668552742531378824485738474192038213627347736820634810987608324574358049929616341765614293057862585165002702001517120086638875313721595310981357038903542725905107245916,96,406),
   (31933365356956920541282358285488878843341154042691512585279390059559959073955274837072124798914908972520209024308949717939975939022918886353968551482556926994042579106228,97,405),
   (74393535193822651173617393191401330501579356302599270329443595985550613449669385797168763626020946182110663002814433304482109875980731832306438103842381242243955210823874,99,404),
   (1350617087156498919662402250805227567228093067323333002945423659332241685880726014879653377280090097198791803886540363329462867394600052434660791330159353062270168405605492,100,403),
   (23893671179653789769981122340854916942491905122041811961801800270843716899154208522621220607613678580225649792868800572667607142369420062850436913844312518419615298117728308,101,402),
   (412022153473077442249051374720086168388549167944295313570177119337923644259130042253097326837566052238519315116803493560807949267450786792150694124015694932558296312222945804,102,401),
   (865934969860962354557016261470502164918211250442763655743085972027059857595091086406179849928837227955429056598679491942642901340370785017221485960672520936121402889731822378,104,400),
   (14199845517238319014128006243677438098458205405694486945307709122481066709658085629430328781347700927015029265636959873864602016677733136272178275504824085315660666212955368526,105,399),
   (28396121859643097262421328294098378936751958923951148909290029911000692638672010885667841573261318525997689181652617516121319745086625465764442171667265059005671294109805304676,107,398),
   (443314364188938117139058507109255976782310540401820262871330938348322733512341869625394471740080971263354275482260325529052226084863806116642370733517510667764869476790428045251,108,397),
   (844460407860270705390596250104812060954799649335034533961283571775631913864299305132533054189845634891478002926185920079742342985700987974655808041548845373219646581760961724708,110,396),
   (12564809963835658339695605368360650905623638629020780971960164205047143417296990537415203339214749276210174233322169812874870826487132500825592772496939762201965018755318937989863,111,395),
   (182584281354249265219093494659661857481458106814439044812439792749190238996143204975046481876809443017944508257587405264528387976830716983606160042565784893935406966495959022636524,112,394),
   (2591854831014123568084551775103211008055126189978416782476178646795436247262201321016080980212871711905810502056800486920740606551047192574801576079559634133215489799623809000671530,113,393),
   (4493804808941197134194627730270891873300531841475978614068985813296506928173464734408912954520027408501398290504479311966285679896080268822346743815034089822326284782628933158862929,115,392),
   (60919714960718151927296432313081050652347267526716183970664192831526900328065270516178551449219192110990966086843083200563866928254044596423935000206725071979385089615945162759350849,116,391),
   (807333832804194387905336733434170801994034690616742875936862105524885408671016420872240650174367468436863993785565972880903422214836710703916408593506287839310566445136000259910088348,117,390),
   (10461627034939430872111319186385501469645017862010337091951842204386610684641650194011312268714225795842704065763547311667453385614243275111997498600631112478583760845211139389802873164,118,389),
   (16573071978494229536999902173616096983648216960502944474845740535282319888025306264782371229383734993697505487747591604353275896792953000466654772909018772856174644928046097676822920762,120,388),
   (205465634197343374588810722007780450905228487117632601412588664396633277820642208107052296402403644081187418394314074711673490957630353506764617896324888501948945159973780223911131228002,121,387),
   (311544716140897152406267594923197083369452041202231991559598900591309526084376738573784076219528827745441047298603128281473923338166492589459350051203241157442054781441899355248126718443,123,386),
   (3698427723715066572594279396169572872067446506619863648892841808977634971751079307598595848883829842439008720030950521792709298902317875961414003455772427371284055082291026971697714921257,124,385),
   (5372025048976038317856383246854763584308944773215660868551492328709847267314956263181444476937126985811737989747572106077903703266756522447101897728280617710012177249237770375627634891762,126,384),
   (61115264302158420895820360591854865193566793441619206584542035815890960942945140139617369503573888639783036630839140739501854637570188653163131693162569602261262413101488132887502468276439,127,383),
   (680842932713492864856162644167435999597265422677661862839142005554347107494020291070444027076259926212294418884608206580728788863489565718570868320126085820250585035397757460848337553581258,128,382),
   (7428698480780251985318592205154321612552162822581017672432532907128365883204641685412579411417389951953209769823143492244577923147704978218122813200692017488109100859413294326136951834509156,129,381),
   (9925178658241968292595569699780575402144087135607036486595005862580123609625164450522392707087632085616950629242439669543714406579225820737240793985825000903654782663556418271716365032764620,131,380),
   (103940127859982686962307857211781692782717144242212201385939580092578011998633982455466591344130535842343076581198571423951423344366584420535048096154765311147955921303025127322436110022251750,132,379),
   (1066682992587360471971802320695014552192042550654118763005763008281927461662188368083110594880908536783215245275287406210589681495510465059919187566898335530589323298695172714191759198407208772,133,378),
   (1341161266353908093211228129434718591118718793778127426547795586166246713640995586553356085011308199531144898365782526527264277117574916300773096845835038383854231762358813616444601492113281733,135,377),
   (13224365534800605897593863087518750627140052946222971014122674706110436291152941645052574547547374336845452448582406017927508944210386794584436955544449615889366121965273068711403807926450354786,136,376),
   (2609180064116090828712989349928719690862436895191071179326090682710290115686168533753069302037394356870661467624928209149981976062756347995328889115126403155623065878496030302155189989064137878,137,376),
   (151509067939245687046518273360097036704723308995579847579770685718816975181411458262270602591840905647334802392001974102645551340340509895326157820797717310896117142992580308906759404609368288866,139,374),
   (1408771732460905053181751738977829381501765426720414125128485991572866384040045580323292215295375835521748100897650862491514803092680673691163459363935166912719791839315895979115702927888103640614,140,373),
   (1606183285708583533005181367937605490614497601395169860226445172952587434435930681141212345317582440049456032127829196622888151006626231068062961710675963395835636816402692425827131465435399193281,142,372),
   (14373072275487677214102608906804679516600987712296873603229191311864743323927475547452216262035573826399664547904798640426515763099262463317124759719740296039817945776965929399963215068626576869263,143,371),
   (1971970734228468393685365699983441453906658931710040770269640528116079240574664649799123851247301884806846753120256087505736191941591435991606450810551435392522781142984618952971157886855338851187,146,370),
   (1087558408067347042524913571145238934316460587943918283279493150312763227033102900678021003116340428659966726851238149950011381828083600503962175572901451899220199824026002073811163720869550226039962,145,369),
   (1149846401605595078675626260123259119546244030954048429497554787375487642560568768873000123018166472754975840764153334617037577898258083608787379907473494195832856473088584090292017181601923022318486,147,368),
   (9547390318190637867736848239065716218036872781555274889231620924460414530757638751596021202170196011601603575779689393117992842047890752326771908618916248658883320621860243713277993757267613558684738,148,367),
   (9729007169893188462924267251704038516419665912529525345412146747194011407389240370370512616883894630579800517005542865503440621673606254840997981954632067559942260037413681624431366748915083884367979,150,366),
   (9735125854602648480906332100706341566116606853452841233335190418402130822759587675682469959356608301460508731160252067077548085772928991154263761102851928646085980936235208924193587491475720658006198,152,365),
   (76533733949321019898298829928191970304167779229652168270969299252385955371762935866745006629674675342697865965722461775534123883164364736694712125189254542479264100221539110882425776618825189055591525,153,364),
   (4727815549961477255556700720616371993757706431348527156937286088964097920513858792502225944747186968827121241378646328437623790791878021483299898552212671387622277242972395255161675824955949804368046670,153,363),
   (1867064228431489113116392277853263264463188747713775834199201237399635207550159017702602288776143766368642700833849721593271783425490022667566438185717847478101508665265088540603980156341434787870459,155,364),
   (33408074726138663943892021052103390713051851958974915498585353899594033972414971211387565122461002578333724371846680532129019745970561083448658539567590909562425909072754843617931197532480789460155514446,156,361),
   (477810357170600698164568254578407813053535866776380468135264849392030060721913330898302566424953485219884172550698715494985040625076714146210593857368205031288384006206623473387779406450885617369667710,160,360),
   (1760465584783120095987147825906718781714238306939761257430859349940531055662560784156956221099611047610706599953151026247171722181005240971363094463517248865044214332891306392723425581111100089664712900500,158,359),
   (1556397270452701781473117934454606285615680057725913428542107641151054193663594449279826794121483097730850905813824363756354008289988015691575215473951218668897483611358577400805348441341601598055673149538,160,358),
   (169066002771549184206163702720726552124362929581187613506899951859587326154132226398441133724462528548078839895032957508793834362400917845697870185006305651180879498821315059603828360117557598276843293433,163,357),
   (9243704285488936704436240174956983516991376814948302304421441604283597294730071354572808044297681171093874039085409829272962865448333478087464178491378180443859253410913727957018736169915266439313216195591,163,356),
   (62112638140209965982403703486846915157179295544118258154717300072715184062099378895066821329479242313612699249481857045026329964081866418935110471399916877073588092409765907463025302683467670253858533243554,164,355),
   (410390575708940522842730600779175031065750804479062177529595448361603524458611560296412638208097251731080736941914323240403475765561161324489242555615507931431644592015155834734831018343792634161557858930756,165,354),
   (333316430330729645816478019209561349223503830444943649092001163496671114243872597676775748049745006230670559635399696831641553069184453401888147296688627669216578338118886205034848852878450918693484778275362,167,353),
   (266253675264334433019580944928087593473797768601422930083396043049626779439579453948731421130944240030980495139896980153951742418318094235883406282204284836514821463269967941536935328931379256381193496616631,169,352),
   (13388774376919620379154183176770366913126201918708087396861608947694648832499378293000763871678641193185289051999024584512491133453289535020568540947163419512151917891077465507872481665888996360652416967693204,169,351),
   (10348524037868326737726901188271553191092218897481627265227615704103863894095366325301843132712163542315774301130118728712946127029975996689620776186263276417954794137318042080307167337097035307301228832320445,171,350),
   (62954033969635442345986001272501919094305865520766894747851564346795059262723688573292937347490648304677602232537855962229696316015317394237741913420279363511340023242968738597897618216379857823701396070846156,172,349),
   (376817226325970896487275777687291991678016263181764252051133218073208259857704806008121048704938384968901170653716844009114136533254102620050435795366528654819008410082453247697682252334302091210301569489853564,173,348),
   (277430171622808545309407607745870067512265049889322489376331908478947894478591876521193779623616686287392447465221573090350647783521970039399978759406929419508669129334167975572382269071976186793757501604579842,175,347),
   (1608108489291055826163555961443252569033291217903306365168695229513537342066389964086166534974778374313467708538474058303796541225758276433907272612520192504487338273243115672963009991495862232854262246170293366,176,346),
   (9174195460632202276062817711041558162388958868687098238869344555861398031770188943429954127924909939334504077077701680920498222569435716642052178072286929970382008029695719987545967330824440467129195774583615298,177,345),
   (6439663894910279505465017361473563793103613061629870705236942836957359914611882366350454112069717631849100593684046118307625268615073102889842110502948252252506187742341366217793853524579984333589902682637199362,179,344),
   (556213928765774005886786647752159268817910136236318583541050435080131877138159479749147835926158534703156647583028488425005278857245448727480008909982525629751327143383545627002546548793155919178175164975842090,182,343),
   (3027011956715345924957509214449371041124681687038981435443236023358870129688840635490130806586626833430424860714463728093822479099996440634226006239989742344973770683136043530362404036167531720885477710820405261,183,342),
   (1038053125009279354504050524608485469758954657648409309161968002420669402903161851717645686335834454862196311855045554677602353135448183844388638857063087095867608642358823630208683722597942611862123988458467011540,182,341),
   (85577023489161273354787340672141446890586006891747169875495477234682449416330472599581229459026902207415707970622539035228659664477877742957437568924785467613598625302170822845637638713284834896634041041072873796,185,340),
   (3557092116295726180345424426357632656137592655473327174304401637304185511880042677188188569088888817184300830385532242963722969543041210179027587802903359506620575680876661575007542055898681328251636464731409467556,185,339),
   (284401001957004498728779448165896643249977414608515113027195318245239730978358060905051770264813014947274886149243400363076344737939652516604524071479342529207338152492459314638483775605838925075348452890457287839,188,338),
   (11466798523664274245266496575274894383307422984666501892526200071953713234250747409704175711457537110938556735894808708058772295792012613886848565143097406299175298600522483470579133513453171192996347531575393032861,188,337),
   (56925231101442258746158338101592426681250897972880351103410981770453848151006724356726432144812791831077442455768273606630618429388236629826813746450805391323769371739477096951406025236251186047916124018874278060068,189,336),
   (278384369898163918955330203966491938476172079914592497856087810511807140193559051450659023573407516532040586627911695609739879206053063989241090605620260837918646654594900710507760807026056528707734004766908538658388,190,335),
   (167651574855957893247688354181164603300071999293285610736339938004492064088403266179582763149109686053855099833909007104164647242580827150353335500921465312867515082662235504694902091709879090382711700081819671672358,192,334),
   (12434488287462758346791989578176005349235283619377774466708233358380393385306424153461837134779707981200766632164876047455989649490072197100443045466211771919522866386906659883004904136906582917404002802017394025057,195,333),
   (465264411117052626170196461429698033673861716747330840358002132988607168713791852959447193027294440234377779085901434161153026035481306986589275813361607178881340325996162966706587599961285640906732471796095331796978,195,332),
   (2144357035064264417210996929512824600464333419781956835436634535833116595633462920012973616815206401931805692003357233685744609760890907571611409738572460798166047420776507473419371523139051612054080887717993365119399,196,331),
   (1217454774402843003224188925646556821286025808022249619773882796974258184124810495673444178068661268504385786471892084936113224543853987182496803468460132993141193169090212412231047884336305982114526310472916536038559,198,330),
   (5449788395077702748426570220958056019749953550116753005885199171917994462069529892485641747517352536110712499499923357284621948044246290665242798654520294171904215755423697668218610125846167105811377357189500290391724,199,329),
   (24044714240790525744614133385844437486457076825597450768287859347351957222777912057718779592694386776987030922605874661991776940687352845607574131693641946267933759619472360706686604872918441898685936279288901503945796,200,328),
   (104569343238654578759603683237732944454026433931157945729294770445653428989633914565650005893484323405628053778204940381141048592065167307530476729831850002275006737352506223955124577687418280789460190151768230146203658,201,327),
   (56037021726814956850602153769445876795204820533595350383762985895119606682385918869968363552752034429302639079176165739179061193879222528544161254234165527919192443653437372635912350779476396163438158571719906650150485,203,326),
   (236833000914031592234694793238803543405889762884393816092652068573720446148758365168192577238388682182699196093816693453146641771224201157717545381606410724805166958862062936872712782377813219995450913550636879798944642,204,325),
   (986838461724828530377931137727580209811094632944599252083846210191847483219693101719733664020915022337918739123964491896989259315066147819678978941507208129180189071898024667752302635327956068399794984026309445933215612,205,324),
   (506787971062588112198776274936365646636902912888684952940407628945234666520784378612241140799812361429271574415090164451118742894194809232984513714257282150651309100008203418753352045685475474526050929986402459529742346,207,323),
   (2053014974503657100665204149646842086568564663419614168847483589470876975921890568882376338018819970558389089960580857364910908362414076760212654466790456521943404949992370035636048141344662024460855641086151198028932118,208,322),
   (8201292898060881481178728871144471503245550798577864221708461704302465703452053001833583391851716341258091502133365686485760513748785571474419709209435260041349855652103326209122633954421687108710505478777224907991747454,209,321),
   (82421248789055465400922698065812902703294817556286449583296006055716483330270338961877770282198244673098179447586815623056625567203759295318335644838788418959266666738276414937205064134701736628084047545930126115805489,211,321),
   (15691297064077285460494428292657563311127261133377328317128082132615868873246126313060592062930936589176069449093817871939371334052342928711791013375972337059364628599502715694609110797746837828672545120633539369832769402,212,319),
   (60129908146294076533582204335258656301279693118334905411968194472594704615016997362384615766548887726338706836253105401245805122966746820923163114768251617263661108520586026510809609207684766027413334659655810788350759860,213,318),
   (227278011858568413411157975439925638982450354087983597884439084515796600936089036385411451913978397029834608213843679468798507833544861582578138028395097876449923671491723065275868278402124947245064026639265686971909257652,214,317),
   (13240554250660469528451642844622151886400071782817520607886788407411070898184444518787454788830920782858756788064858142058018898871946759487939255877271929687500244887948015027267298222491859717446593347362218311097888923,217,316),
   (389594619675630261030905136602577202371834922788053306442138437333264228059648219647981619381348483814921674077701010691545309277522207925594572575984286058979234822551492507630767628848332493153720801468964410595720370754,217,315),
   (176706973693746513653013248784312839577739319736709664532097230849076623937074634610204718309306164613445744825494517380399829061798242113505083268146481693576078698717151835818389610435084644182500539030136001651425019129,219,314),
   (79074018097657805776834082181781070768850477669393184878391247171221873078722457161431534552440403664980000839873865963916064874666246396344328905118455753818717973160152173054421836319654159718051882869649627531250326082,221,313),
   (279298343510197009906863510952811933964712280253752044878195977622398563224096658647105440185576904547781606787374823134480536528356597840199498220157003833547016417303839102127785502509478432346726079753075304591093242722,222,312),
   (973401575491317883382479523784161477005482926933281137320860453251409995093967538100754341045757505248499251934811499659507166066598445650092206147732353578870154313612680030871464172410668179685646856474361031197409182595,223,311),
   (3347566198703457454415977742616677301764562684882823896122982807934372382351095104853209061920035103649987642200557975732859921270981184530740089649685864681582883035383307898175121043495988752544019084066118119347096241430,224,310),
   (11360663345554197987945664423078412397345454847518572904939981235650582565730799321384215382125640333962805388825204019899979881693183596972679302900491060607749473433658590089776621081476412882402634307196993304972601029022,225,309),
   (4756080392904123859616275704060088631406246459382818503087623006136077401183101580907464934144116267142155221007942181035078346028907369654304622210428335434207192161865319198967488824888415349096549560205238968780219605745,227,308),
   (15720590677039545211324312331449763648112400219373754621291184601688604947807473912937427153938495729200774882023565664253452602033383068546525928695091499751734844261335137648053628464004548134507977299305082865175087655039,228,307),
   (6410702241146282077186472525568342307784642680030563066713537495864115606144715444822597783280524897692985074954849006071165906547004265849223967113489214274276407804041065477881637024507391150963389319646886022186307334511,230,306),
   (165139858516984466083873394974394267775340864137793273967269207754451228234355753216681802113990251321769153160621386403785298556798347877438674609253356298218177673119662621153683503271247602045479860585428374285351145034188,230,305),
   (65609994472223218067108698512705318774196523740246288122630374926113032746511042718473893609114533178903481913405604114708471670803164639849311293548000821783420219612982157538396694218271813778659154708263438539902115629324,232,304),
   (205850388132256222029787560562672801201012630567011897198577486487395845937332147833635803852200481934812175978117698600352344060427679433587403149147676141594064911439370490572603933691170122326410009360165727421952649132390,233,303),
   (79696365105676896271406082598210259141635189810905542529835938046089075930749208957448276519270964160628739543813118979342651550462982738459089739569505986461789250393597952166198201663183240830187417026664142735406378534170,235,302),
   (3807602979680676347137439522915850545726691015311423583492457625815900083592859383668674746986359966683398425932914982132136235462180579030229618333538310624646847694602071096788094024130808484015917684630478765517606920427,238,301),
   (735634214440446588365543818917876137146082554182062761270982534194006162187030989747353390588390196575577688579881701292929988854859313484701476170538564316729137868179422907832594687117901766284961297292384843069016296218588,237,300),
   (2192552106235041014852560094753853129029301174275920999630517256870634948147044385311602190384558399343944118315173283687602593243458570317548246139504059282836807724512984650984951729061102926912891724588354032393892043192652,238,299),
   (806539952696876399692946082601791548038037121533560237322960564555667787245769411165174408282845418670789053070808310572614456007908071460594420708536688525526624707682421498081865862881108156234711999783685240239149093402994,240,298),
   (292954191118246022542159204282393337904323404981771221427262393562656479031073981550524941708485744927056023017155770682440811662196895998879647845461722058587885719364750272889939185275145398457825486932212384862691242750834,242,297),
   (840583802671660566832100096572499847099545550748812276453775173543217608442699406613115456659217975248008898703148398429957413642932686271459106143581321327310110999270134684038376159504617449686677997426143529377963126451853,243,296),
   (2381766151980739160862346102548925410816867411510050217678001913641705282299951422825494869057642270263830379267492373843336555971963861425737496744782823444771016961868895793812330210040431087356569274047214454456864011801397,244,295),
   (833072987175381108664117958706741844920390263410134319104633338374591499998135621593005618208412900248324397367382274984805397887571345304148143099334034687116221652522499985377781366985212827821350366809393888342063803627844,246,294),
   (2302138865079993322260359131241389904616078682459345812844909358412207547702766812521596507498595225432115984272088798955847614726513054156861299996988056712450497240480261396583523432670858837022511455269292885233552660283897,247,293),
   (12271651117413996102527913511190475292371447577452456939330657059923622077882522877779863288796830085713824363905753496416334468680327870583752598596301877280571281096678081871563151795782723418759624846779397428985578902685,251,292),
   (16936572862305727534194777759076121010274897678565522954908031180576668073095879553181517359043853149531748741310189891339507099584261359122192985287240897844193909588774443703777296884240187906759478587614271238473132533857102,249,291),
   (704574843867292232977915360237912468985135008351303281388026488525525585366870095191314193824508165782093046672652744725379890037242308922284630068015956887610639662935576972912946556538305538727898014294771784398261608892089,252,290),
   (1852914129883830631535780566171316645579745377811999291908821110323581479520044782279271733549045919930267128987465998964996867426242643359307362205197183993697820893983553999270727527914401332826237731891031423438635255961082,253,289),
   (4813349039859444191976399482389989479269460509688144352396032593065229650531552250920599460710832732581864245172685342281383032061381475639795459812699663973591674520466263354577367922669050069846252393924350424881902378466450,254,288),
   (12351518793379004484829808183982585057224554305215111597031884814548346538281974845593866887091139031027879022309646045171249821298807446059603605653721885777420204576598080868440557062661380381897579995571611375603079214614422,255,287),
   (31310578452349764025051598156201482467129503815617067806681767744248236508123980218860333745366950532669696839968134889985885621964459901180655238835650514536263696831428937345584319510635810097390703449884988486897914433449134,256,286),
   (78410829420126567587486927672079107703474788174154051793809866609138641180018406302184281739686530259798104839357211233944857601082122834092754580018336676910313574404609438751609436907565491900069061925781366673115035894743700,257,285),
   (3031178463770863524549888287209784399981706609247348163729126369002759865192440152812547239617421817099488088654402435555979309430727029383866755804320612101848801665259012166545406644490422962559382549433135713614396857078926,260,284),
   (59273884669096699457181886054627521012516342133102962329494090044778427986300495535017904508493547986171495255290445496938139355993017539068560104210816886839435269085204422919717920750155406680631013672140495376632611019949037,260,283),
   (143148725031989105968652997669362973156973746429053234320082746763795361839619859965812576061552949355867195433933601782593166618475938781738151614503878413669328363901620613290686075479033182431101319354598971065494601948257204,261,282),
   (42697187243868097760663289082473580845107562995196163900733788644827711773960754763581054422394842772700772875539731544052542469436538567165017498279488168910352242307956358656134617735662256959316269991172276945635002205686353,263,281),
   (100668579044993454407776049672070318168442371907563937380978026360160211894106349604419891490877876246178368826004190987414669202071215112518420730727467139394474481437244152431587075608067384482367295856006450204821235702065564,264,280),
   (234528969743104024123060607578524792589658719553913072348758246822068090849648181366526882298745137320455732353726830344023039203775816738500794089940657105756439158416660413834363405715188450416133149519748110438769372962908524,265,279),
   (172165298488319520091148805597512436079582935937593550372763850395098172482072462306892063113433905393296014405414862275874045654361096166711950396369574526461298740218524366506654218549210881848994530247074448433394405728390,268,279),
   (153530257992230693281137117391188282990378945068051624307973519439686418970123322703582250666028112182105057094139587581841297677123218603018048601047856256281743080536465418935421480890752484854161915921846315527438322293068269,268,277),
   (345149812205907219524732703240286750475489200097590818756619342657244503004247032760588725217358189752321158150232009763868770121364669892142472658980361736073482617637331105983323055490002917219239227010423332285639485227278948,269,276),
   (95851011886247028105094670976229274166923651052651780382373808625698083991117391868219475524209127432455863163908437903275886718553237197852533989281923971389398246725260413731310867552539305830792467873100568576991004603517503,271,275),
   (3288326586026315759686198245750367196683791549638692097594285387212139438145503331087208024659839065223386713313387079265041498773185722154749893433261748046192234290981463566093604776940924011684722185379279255159953245580900,274,274),
   (57084192814839201040728925494615255209476085324178021795180200836311341055459009265194548104859475535281115136671107724202093895850790626817042832597467740267341210733425547725203670354211077300851405387973929960989124180153357,274,273),
   (122425767637454477015204748819302918672586473252632743067227797448543722928435626787208628887727927749060257456725022484952138318083218344957049600351651307624537574946318061111319713130379124650005491024867561801678421132239461,275,272),
   (259506916286290930586745898143269372686260218669005924990143804809637092167279389045672046035395083623155661093858208795567465323763468324674335462222057332799018438933089592752189359598449829775855455040119169217699017576592263,276,271),
   (543697122241338041260625048900932418031452574102628582497760371936335749771036869512959322099228676571858620378441588964321967126164531467468134772346354958067124995072077981946814013152001285549536208572613679290224590035477388,277,270),
   (140740724932338263805200785418379580324859191434957911852335322222359918789162872842732727910312744600540938730753792497911829267275563197856860285257349442426684370599583992484840779018273710846044788979807812930602388690365660,279,269),
   (36011365840503609765414511237296843869830648850853078442427642702568154225730988877836418404308362500702756465430779541985463949712788753505081516412324980219007745822578242520573065930365040497332693478846203751247785653901438,281,268),
   (582919575968721690161242040367051171089859019592889012241678113902806860641215870215452498601267166110612134399269680541115500529594559659987651950535007989790674517188567661855456050876896346867622092874843506156166743068329254,281,267),
   (145740065571899535618405824060355678063292936529933847298914107719576804131325443208274958772224593874659285793256690546675983811912449147003990914230963302837495447344972246519723368705345257491925162771797257283379956871053081,283,266),
   (288159063988812290847726429086998457454472021479333616800668232759145469176460907005161402992592332122886513452344242688911825281878184549904818533497805900268298857574432840643997684303340669254316059689843531606364716084923398,284,265),
   (563235709674527712850660534788625426603125898371772003006937978319894239457290972046364407097155381810488714488611773551193474830249394315931842091200881428751416298666856300851881964567577013648839012667586194947075102443340076,285,264),
   (136042313346627121636086892500719448897823897001437984863578024233857808257649180716645942458490163170316289346114904996518291456225447656182910050697708658995958646506215199802317191797880903940702749556968278230171170139394666,287,263),
   (259881205563679076050422460573858489615217416602484572113288699545466084231820391936928005035053790602784827162528034317190547852596442814747871153147653411089179877428482507608075966333549275443985146019714885205063567473920100,288,262),
   (490810351530922713815806202960856040596694230639222940156082361803723485332069045140639068692808335929980351390106336685131111869199548755329334124215504606438838157103414630244362168523903504951924196131530815687002489359318622,289,261),
   (114554265080209875001527012859431524305546807715334069147386797126796052683737821517387309034155261101790845749767733859093564777862006078529556542490476265743225485683370251789158753120389738042402945564101079989247396402258289,291,260),
   (211474501644073075151010916181833763814423392794049529570947542793040272797352111218634303177792787045464036118754158266440327205122398372946401110382606696797523024528205813740235292532367255420793646896012275531309454215689091,292,259),
   (48248552734403289365951794417783871006851594573742897607650224070915471356976999118298828522549247493991109129118291851097395607572247388973668995974915063105193498816308008555930467817806033162021964091758836658877590813770025,294,258),
   (87072334435155512324338636151449615858566601954200679102207722334177523834843664297262908461705373080418246003556785594437944238242778218098579290989802181865841911321430772302971314764206686427477177489800665241842747267140265,295,257),
   (155369448476027782389390380009232492358580945529212461904342864833474263687726658033750296110712237402915443977797706591987702769331454399869064994810108716985579390553212086122801629387510558697161103372464126824872366431428722,296,256),
   (274126050038436790049474556404155025120078532430341213728056401923712795712601835939741731743694514113790656701253938894465762722535294726616097897035148878667173396597191356955794644657524283527690532231202705223202581774345354,297,255),
   (59779704765629954110359670398409637779520565979533037925327008077432082729475971916971588439069291086889248434569471492740635053694497266774397606666227924652469286903914269246369719624507458939448473821761208260219383709489439,299,254),
   (103125314719558466587722811357827540931131523552810807730350422771942970682242379265412919019378165941620537788170135573913554598461888425576751622583438912670825561781651748646001068040128588618362218087305477469617779854505958,300,253),
   (21989432370522073752790654521896777969223309277183809641885959519184223096436027058987407131386283472972287754062666540740782327503599322900767521593576141621889869879956071252314539729025031968507691659697902712130972081388481,302,252),
   (37092735513347832130570062836318509688378310744340527253908378764925873612874042846472597461993586649467682237184360133471986277442754359247897157062241676315856387286383463548862776303289547222084953567349923527768184434432721,303,251),
   (61874053359371457314966697537514556398760139343115874334539247764654969848712632744551555403417322621567898659562696059984138710114027598879203476606400578157099748807887482982025639026096273922902952006554949286825762621837170,304,250),
   (102066136756056157627862361155566073822314744705088833763900552306443786022285393106648477702490423049040236040123472580719642347899863253084710050534412971230514959959816423962825992691062294996653121124914982238292944123093476,305,249),
   (20812610563215273128785078087566118696013097799542061095610000224003872296992411452612197920537717874342515640373226854236898645743483410570649227139680223407317841835782071827375695251433935098249080568554827943294956001087018,307,248),
   (33576185066193784805495209511995539006805276496719343740098697328596993353868707576129746877098181424402951265731060654453036244972233984027608658419257462782925853263448261707597436590126590072113859503098520472092746096995914,308,247),
   (6696132769682470932785910304030123504072501257638605554214545176663224008905361664510654473168343966336561571238359603824703218343442779028075070037924858401767094318355742153955150781360618608664799966909433096591227586408591,310,246),
   (10565558064001610345310586024934192914454897495319710897117291538934504479770059076110087830394056348371194226419639501344996347794063956768865991638834152066001013567168466203821491510766037123828421813975022962291924179295766,311,245),
   (16487473945877433451067992100927592556096040710858569424215745098726426259958637607507713179658883399207926433745607209935206703952584630559662780579507037689884935996841264350114053933769914632071421638818240282723737057581050,312,244),
   (25445824030702381989794721745599321260300471457011200154269628380393125601130682228723245214386531129580129446014522613166013940360284816455809922448931380965247753304301531163051385138259650869158427026950075791391102749662540,313,243),
   (4855085490498029270336519908915852817485308901166268773788578829723115881272559638298054909351215413316942310629592246942256106772901401840734255958588270300042731178531779639760191719564262348276342196662177793483922462471412,315,242),
   (7329633089087460623622096366934877293155212302990628374238269380135126373284915210172110820254227781899019442775346536808817734350262841059526942301673233766214117448815788874424708977743021905513857989022557407767872132047633,316,241),
   (1368042143290022621100789622566373250522428484248718765281164296135329431139405629601694400742692201792841491640985334012276356431387982789847867424311690817561581373295831975377024668306488072801069861663730350415059385478295,318,240),
   (16163122152705864861899441729414142285546062139488017272951692346382284721431091344689906481146625960903667100188117278907354210655376558989822917077163190924842808966056987146176887064633591345630756683498896654372661676820804,318,239),
   (368906361827249151894302299969092652748468739237661120560077737481611539360138478725051208445644846052905449976485148257120677719327862603423241424293566011140684361292435302923109567657361863663346709731460247593882637645245,321,238),
   (533001471724712389332708073217898201336928693538274091216602352280426162008621719811806429875934573842247859563681386109613077175972547826106114483302077733117294304472187173262592279546098891651338072122054122861446024299569,322,237),
   (761707479811464933145158836416532127252360727847761285133654218245519900837011845113270198394132850472392595016670979767274579238767045238619459817762295239424685772170296291150312620592298818492402526578396491407132107449681,323,236),
   (1076716953034949476247969930298367591741455784719691015357091811463478424543017086152546637433988762753332641618755213272941003196803034577854929823821259587650882635739118643088930624719136676285189025456650202007933150295074,324,235),
   (23523081795603258774207153701092895079560544320690011128464849164638889360439292734324246766197398489930460761240526125787972621664399767998588659962156387073729453909236928342784037260282803489347862909151047590626481450361,327,234),
   (2082148783762576355377799837224615467982141325802578720297212196474253787357366824650708393421652584948678640026220779301493617364448027561626483970608689034041810322780776610764963168562533861262536895843095582829396853246308,326,233),
   (356065341289152522700033557365965204823394729033588594029580573105389123165911825997228618575990945046313391555222150211535442294984999835256428257809602463831906508894454550133152326204853325436599781543632897299065723401348,328,232),
   (7528930394873525736622226734315929965101116334748116415731469160681221642137682447068612015108550482613317151354069598358176699867383116839599840347938365107854566404918750759543528887562099506582689434025953815641776176786,331,231),
   (10078538170395391326287368168180796890378056794215346654401305705725678144895994144281464537789857544260550617130590048715072016710762039949572431415918248428758181355335057909438273244373329149044131519490243335479546552433,332,230),
   (106767091857940294548190115374278873023271080413636130153742934881845993040874434485196348441434645486840273879515242082976783190902529798465622884785923694443002532240301822432139854758466840853354238239318818112714809279005,332,229),
   (139854887473166963845678325076845407338178952475369364382220642438954396972877979927403311951745956745968478269760752245944913397678640954812043512237534211457743760471592483407261633458725000766027340631341330862776445094484,333,228),
   (181222783023110426817973786274548545704995823121298424755264146454471795633717201003543078805570193394717407242278317338200095921074872321979442252917767294731499896930473821301779964727860882237042198455638901777992842747892,334,227),
   (29037368351170170845651154171320727380293112987293794940750019119801588695165814272544830571900065343694905342422971180078579785707834846447401500222634839773304761736116541950848182073439167860018966920174241209152742008814,336,226),
   (36820968532353412170184850227128579938317915411479817309421077825839726707486355968755782961735443817749934567621356479753205397780004620382030297752585746497435853131793559838195426897062872644561685948397427646970297764710,337,225),
   (5773653557492139979417566852271740389596281217588391819588965319251903699201536782312895965760171500154407759060155440002068968381346166603797260270248393730432568906395600137982212640854721822197221525627156421293979796607,339,224),
   (7164858701354073246983664646846018492810548521046409979033664014974047681557515403146546660345499995153062293052376599374457155431438761603339593056875343914018404591369088647336905917884777127894356559025885708954540187090,340,223),
   (1099485866990255301263828619416987863301310636076809611374632308723009906279210459076171206413278430509327439689113492775293137869638562404316541798167498415227978613423190661351286049646387868647680638614909605907090184659,342,222),
   (166913047970511189767902033626293868967666487704969912931403263201105816562300584393539162063368200009656024231156919099326514180243437594276858933229734605700605243836976315126625382463448019227987355090038413243542359607,344,221),
   (200540858552964921520646004087991567990428848015877731493644671663188968748490593397604808327140134566993223088349163803736675569827595548259427952197533850921239410304950608753259026114326993221729456791174741914816209262,345,220),
   (238363953797586936841496220137510253402355661238068642024500642730548332257729407328044680122402386453907854859507472343463173150828252170762863703141178360675868404018059026754970609505570292801124219698364230389729284484,346,219),
   (280289233918638131319801817497414477764279182145461612373103015658808661111325073567018506808227927578587824226791367415233465706694570206164758478160965625146338055188513293710629385331123559211427554533896796502107020994,347,218),
   (40758032814703437612786824802636453050733504424062987533030834613935739019267597933891239194063155019284308410719597765531897953728078713092568883364682738625420107150214256681176239560513778861178139833872853863883148172,349,217),
   (46907641709721874830600138342988709941207786118127444962641133637675668883439647205853566031646484253533290999024628678207035018271643451628244003104844743252461684216878464716168534990541716473623378352023776244830773361,350,216),
   (427267685140253452547135742106504400498066549774878868430367955101180853932281725131456979166331151368041445465111253872599623574432967636478953596421841913975633718892633086838975696208473981994850691057862612600658413260,350,215),
   (60160980132008729757353480187092536082195788566654419574869417431755029459792934508816512670076666932621015932587370797617307785501253562083048009130675382265755812204188716351039781806977333129450589666635913156008559332,352,214),
   (8380506548039583642157803577983267854428208982547636772497661641336193888328002569552833217767512157174078844357550301372000436201028932358071172066429790777425510516489009786268272846142481578388535780397310513337634260,354,213),
   (9239704702855561264116509463673045581171603087698910502714550511951511668553744670350714160602357396877559898130399087437015178181754078356387642721030260098760891494383912852990729256699357217462077628085385261377001109,355,212),
   (10078366897357862407510877541719785204331118521507558988832858773391031927217863908728712504582738597739619569235195989420610808640595863887275897417849660858215985227385718692943340893419215910711234445860251355661185869,356,211),
   (10875972420021223831579549889453728091641945423441126348430563566336361869736171063158157587787132811254614699718420267279099106394798842624129953020248386158033732308396637892926133764852285648269754297078755271280365564,357,210),
   (11611633648616259885657170563081340598304268918598761312027957284210876838606612617189954826239421389678786974492415967423644594426697451145820638365302854589945821244454150924774886084946722437655670583491181193811443180,358,209),
   (1533123427905929259947765246398255860539728832775548775420023750162265127470867516601263500275645735230206616321045924025567252760880833996203006971891879960756610465383409816898247801289402001121543357193892325886136852,360,208),
   (200267535917334194951227697770859409673163875595606607115929150321792615057372544816340303932835570172201488313982658773616935278316857473492815070685350777691631429849690877991931846501206030531014237146739615129361837,362,207),
   (207054428547176169914914310970646810795935418795428895820543056174695408710270832028862905156128814809050082700535635854981689791389075358774299145547758774983724934853005322193623376107675796511685000280439981697749730,363,206),
   (211792108965497486807152653030358564284356974839412488820260760657544577117942664374870873663105461037352183855265859212836116615902351096246658819902664132917688112244133642473329172995517944019190398017153209160590658,364,205),
   (214331925154449508456956591397266696145210586010388861111520614336166654437831315355480685966507210477358831144166080993702773941194444620976051755612179880871029317336274187476375284015884904335658382048876821094050324,365,204),
   (26824163439802848529605950373168599734252474843317816709819774157383722287721801076945287328934233318319079269885327036503302547426623323567073764045569252446283918788354178608898225358640888904674983942125306329875853,367,203),
   (3321375132815871519742358194021742770747049157944181341933603103701073169524251850276035003535102949136865786892940656776407263231646980881156501153343601080181502975792751780479864105258897964363103970933439460792469,369,202),
   (26040066741351725227238261255461925946705030062749478608444465863719447012470406668967314274409230877238164443029467482673877774419328738371933342466789948916971219744868347545600294063168156062800780478306225771355660,369,201),
   (3156011479729754917795297212137860850211030941101213661490720018979907686248163888796893637790395936980961379236405028910253858527176153816096327608593530977713590145543116225620068437844351985465174463413286986472884,371,200),
   (3027450151966771020581448108019814259324815365565110367445480814884692561396687455685908209369246227209807532192858197567349169834350923217254460320436968732451578919787958499950440044202093955479628929830201262037630,372,199),
   (359150839543110638006210597945493843773586235968716064505082017650436663362979312197808758599805186534779497629852147103345924105902551734588969807839792551564248233851582142258469939619312695721894070890164115461028,374,198),
   (337223249247172210236514039712236521238942756033923320312126304470231511718589525104715851634604213580868696861870820622422879443970477498263906675834995700454958195276898023675161271638503433521231876986842573733516,375,197),
   (313262209029259484032007610459006518669043285941072348459873316711505491941882248353560368461993885936556248163171667890448315982330462118843154149968705615311666340322021245234920673345965092379929585020507242120202,376,196),
   (287903748883111971246478809462669556068627938245254596879623747636696151793090050323553077035778567494800917564155022369716863253109854142590922680857477086385431392227584793066826969936153388144607124431162508859236,377,195),
   (32722330102916961812978291083935380813037827256329922739915889637744839112959599684530819796461557109322086368910622040167625567981598503748040651464047451231875924801831719419706384540792693600047190000239319104835,379,194),
   (29435895908213684329026555933706847736998130025240470937937270443647699665336163672375805701587273164119435205995756602150287991483715977071655136754888980191572664026304318284619852654072461376483853938559100344661,380,193),
   (26197197404149361802572767093287536373545923702484074036052911020219074457679778410345194814239685508403736701443433888996055255379688946174108652549278891357447489411697842665195118029494314843423018092612060749724,381,192),
   (2883268978154473528612358571406396439983359109722105148954241672582024968133609446805920458337494621398493666579330904054326072287393767308172732806606791211514464621601368176316867681321910371381267332200499210670,383,191),
   (2511575439045911049326487638491608726348319535839195507352453025009042159778197336448961743207653786264439661948505996183556800051875747045066999064762191875635651693964264223281937321979948389110102131448808673746,384,190),
   (2164441620076113657007931661628457376522698562304787511738429107517917593101920218698115271418657444792591218744096105092119209993176773287071808038736287088934360977265143754113850173348133138801113870101797103436,385,189),
   (28833792523708035526990688716650550205286488599732277411158645233169536937277395140876716977052402092658932021416985361152748395466729007108586544470947945961622482278892701233723297942629391416951465464697474710,388,188),
   (194563462498846749678376342256796617072961662169987860644160068181410665263822338578114388357192447764692261315881082438340963531691369724919132057200441263730294812691059817390622580006228388392495775010638907765,388,187),
   (162353529427559747745051073455729371274412999674800969882930837452206468288713962554241667364681547755577647513635614872275913536126854898286534083721212295384777739684225401590403346087477160985958128140658932436,389,186),
   (16753292568939977569181066126369268129537847194236747510495008210847389139200884775593346822992540653870577168310806908472682744034027264825681410396868980843379196846704744484934649290498531721901470587690792870,391,185),
   (1710265183051591600935963968056961576543814917389643111667005808247886739942664194933195692631051841993765120261663055908890973428231229388068375283326997518282395693393347079961896692253256301158518821478449579,393,184),
   (11054223035907063156473057469883222679647018376880102307847987784796111507111370603754778146635131815890214963731675212779031912994786443942393902017785971106536183022109543278142633004430449162737936018737609182,393,183),
   (1104411706000803472124338559823927083181007564374997282772712461305725155321452870149355516770736389193392276844387291817651805205741639653260559058697454022646820948339670634373864649938815846907807063182396998,395,182),
   (873248850869987604794871891179684086590624606850757428440333907677444725645411831250217706168582179796853185757396836279891348071036911207252641442910988384725099877089505114212470388160358000651811766082127516,396,181),
   (85381815503673843998397061981085253070271331868533191488703949970922883754754613624568911485417631906401375528433454791554118208234964046841946974678983730733507856161132207549640949558569421982004627627431985,398,180),
   (528541287217251318296815277881788066712597146850038939197681405317468654524693213552284221854873536918038828647097223346700456289938284349321355570222849871716581046161404826375701107332033134356488336541598100,398,179),
   (50572490139923466729550821196631505130205912621432824053912039493981593523617631769443548244591984741383190211503036767870253920192573924585551615756764218643434435997837385178993909004191278440730876302497650,400,178),
   (38294558413221633936933096533285368728481042717463908747976976873953693423748595100251085680883770200003606937853589186957548326974281336961064720762551991520682073027931044385348080430795659451545483099875702,401,177),
   (448200555661882756261725938027016458002649386098589375970213906841628378908969114261769811540973620941176481361296886972453141199026719127403989841813014681686341611990918051620598723917401225288516588736146,404,176),
   (2656839313150266592683763214700106350552170471457041302069818625881873891996103639040306977222487681903848131394656805972113973777402469685960086712365637048802150086221754007191797300536500686333956630145874,404,175),
   (1947379717756000714521924790999066536437329964567919717467863802536441999344883404740333051105891463785728964738999299230193224694033264133868249283784955035527563650942105414568319320928365871266674498261068,405,174),
   (1411929637413164863294342382428867407282338629451655117519067375668438401488023433308336506374032872957161146108018996412692711877127358819952088231691482478879913088331139663101383352942399450964145003594916,406,173),
   (126577623750374744772018959649989225246355966907890223094088152806909069095810006079674895621009416823561427396733271503483814031229286903553164443209538470021099145749363306498376162005823099051292996377402,408,172),
   (89795888235194257889242456401099338065451172890097674018709120668245672065923117318271850169612358035288393233005566241797660614901794987744678312602415330996624006462259709134487980408623362383451620918260,409,171),
   (7876360400549732891086532235609263631560098509825674588719652144448493334784326110304085451648927709591805870394211828317727644318471653691477641268857936688482773926406965726632973367014363371497855656538,411,170),
   (5466861110280872187387435902318975008838733222488995022072359906083239995646445882049860596106927562417408207128485294164872563328645578368674134334787257146385988503937991693440934390591494793661740242507,412,169),
   (3753162430932432120337801811477915725967443341017449420864764006292269144912983581837894680270389485360744364738868952343828756091819498992435258682079308428563086150904003411324208134102017637259693899348,413,168),
   (318571441852871545822233653248437845027138596857342591315154165776782062141256429227691601380192312484844082785965623514918495492004354264961100455824215800786715650024766001683432633209100255076799238589,415,167),
   (213963412208168416122837893201392591935356020909879856503933301352323289959194129658077644633925867030150182708772003093343672216995713314969244964925542670881669670345384117227080442594952351718701385666,416,166),
   (17766759969621855100464095710440928473159465539155044662703498588933475512882582758136302997770827830502479281853688225516474134176705579252563073034371367307011349883142628411239757887670401532786856444,418,165),
   (11673082793231982728300313169602935183197169619193321104289887741451949733963035831631220128858676964567978731946175597057610373479346996707881755597938891776174700123759246495123921430025015440961262453,419,164),
   (7585319429520290919064161149445459791592314191570358638186657296721211943983788298993832302861490844080155927691739138989130094590067571605453161217796036796108021075024978991055464721439162206590784900,420,163),
   (609361885751750861706671299875699196068339494491102950477478932523944321888387487794238635000387042381234115013576597523581493681707342228753115401316532610204050646086983273320481017836345800936822499,422,162),
   (387312618325498213610214780384706186538190639200658770520428505667295735789324456855780939044246087746066979856927264321498048341445842785434218743254926028844884993022307531042080201078757577247563921,423,161),
   (243463908190057445823687088470925738451560563216235639019656509972159942055692078065579143003870566991565381111635640301810944098240885552995836158151156954741730081063582899189055705929324446068379718,424,160),
   (2364860433723068974348613147113752204600682342455886079312644801343256530142672460909302788546865311821673165680506671552541469808114329598236737311592844186867648411542896550061705759590684127687182,427,159),
   (11630957791458088671695718806859268240701165242284400310155464034328249466099828677451038976107628023451665440160582781079838187889639345146315555313591333512097896056078864182329310280287333245993567,427,158),
   (7071237095286315292622354260382639928063610959439931300702660260656229551147560870355154205495184997087618176182817572348816427599201480565447712729293625566347955152615439946785577225811641430515763,428,157),
   (4251340260755683151947004660932875904485866743188820084149283363266823556694827742875904631900307841033637691283991123837180597126394929214052132240445437608675273251560250727785863741808094007439988,429,156),
   (315941905993485249387015257709514424132707776764097033884141062503132836378105878770962990778166329986463802757139391042147129681417924753294003791126098605700410058363271355835799054257948886346382,431,155),
   (185741758514577633612160950667300452049853345107642666669920203584179758424063786065494840903195136708275649272343023269535979430760269166678027350931544395640249966102155900757265877995688498994786,432,154),
   (107977344028964588150394693028461964358574353527996948448122102178374950923223643623215813232792863482019718582509769075494244351660687711688601873496852662911458614263759365848470017319494253760900,433,153),
   (7758469204819270497576857952110128609310381371350325935577370303538486266749490805002042544778779974380816520413316452511543767065222241474565357759678593968779640463490419624697254248781309952580,435,152),
   (4409699333520395472962170815328487208207576086229882574889062329237697637806489878011651340417690592692700750277482862480813797643728388039476759444006732829218993486522106458030699226028973218257,436,151),
   (38721347710015315268604430559280440389056074622207379925652515271441586064130722610969568531170056062074496707024061034122430800074471652940007174743991727523560462624294243412815003144492353076,439,150),
   (172123082896187747243436145776744235523255862859093294396737476952065887034086342310830601700900824619216872420706550127251896185290816050993372336470606015753587100327233961571511376117491921382,439,149),
   (94559110449687451807936838303493110119188214099152623670086260959644735419702549429949392553071291197085853179180552105348820753279213016516172987634394747607831235483361838820870957770121404222,440,148),
   (51359564746175565170655676765481104101312059766943651720773825444241585881777496425965585434665815218682697930413842971411075142766501701394671956105930233599135863375334090032676655354360327124,441,147),
   (430924125868639491843994948796532195386630027346220824010492027796765714046791592411746186173601096773613255419764924736149009536661586741424678379780745741376979277452869203741055712047841381,444,146),
   (1830118579271307916371988448835731057645461067955830703743480028908809921565212560882760931569616131135463134409968398888390807099703428872294044285755547514262245545206847214751291280999862282,444,145),
   (960470060787237742452472265793250439157893115032156290870363127703555597666983081843325162098042233388819899187771965291630007893049700425111222571621970388701341469016973775192908138606490932,445,144),
   (62287583679173873094491289216358074245551925552938771615130633011808857088828996687352625081564551712707231883739898666595263128339663464854941692816002302376027808869189854104304004337070900,447,143),
   (3993086529089315630735168109651352378701139624405206499738033061344614644043907669644936206994718179330388347134397777418519721484793068927524413993061808173839082169095704509794492258921873,449,142),
   (16194656579251697884394164757188325502944983203041450553458086761140758212029975734000852694452374841499404920263110828816404597473115406378842923685790431167344948557447415485413966364010252,449,141),
   (1014416941459651077006480995769496680440633394184548892543102997882248197598121749532713877255836634347797430034139916636754534648201887402493778046361401805144185476734577705157061695399149,451,140),
   (502456526340801993853131383542819742759472721713839815689252032492968889938773386944822936511301818747053623577426531722784539205347332422777224826306442524949235717836417107473868002711620,452,139),
   (245987458106060072712378308407980295056547590948416900582906194375765912310546509280764222239622391652395021035666062884380408364794894552170925658159839487356504329455524461923710549685932,453,138),
   (14878350756050536940540539498529577289795977015248700384918179549090606523174386457412915428403078235302948855173490475325999465322974300152741352263135024315743523369487323645070301010716,455,137),
   (7115222124788852781051475138680401021462184061189877938847988609882099013943465891927874526789870072685383915519217320288407922032705911335292127714618217659112327006501967770621756357292,456,136),
   (3362854972231618651638844767610887918106732504398039546615497729087549192886281560513035672700067059249419359569421395321377914136944689990287392839753749437149460278994312820463875728710,457,135),
   (24542433902730320396721292582350215159251354733976309295648877188615522270167663823885350901376492446561977754283910121079614264248997968573384744464400871036932026614279504938030793098,460,134),
   (90625472322528908438848655374306160026526897303227701517027637729261247737806371192466061007308457241648265771202731880819010553157312024838527284487821830317201570336693495107947344262,460,133),
   (41336069418572525518709125191304570859120795310235045862720917998682069326470812182279886389364905594773399302235486904752716614538942278530826557163458495492288446701045852635194590500,461,132),
   (18630604289844303118650621238394246168245663846013572573374870171334103600810738709425858204687407387608792986335102701421423985268791131247720204803078895620994212442805734051066376652,462,131),
   (1037136291220913832866749837506948654512256475757818087546390410534280277274770589746513004505670811603254421783775302016341706187928694488919521195864629277188329487668616812167292844,464,130),
   (57046325285323956454748963196150827960129185923849601695825626783264188633205738172553487636776275940518029920785976578115760450490228342361245005964126427847968829924123432183106039,466,129),
   (24801267995087665221508780051254301004765045552093187268022420555081212940146448149002148246774432744493118828622410833583364141227703893245191422545889123957129873478065895282423799,467,128),
   (10652842013420819399594815942927541882809375226127986679410367268519703309942008357431036020267485201341728780699344630861572208268572946333445942552809555227304567961260213886381347,468,127),
   (4520464436564594729617684651664463884788262548257102322295503321766052547140849363348769795407699613853820047687786935590114451675104441355939493447654026652612550570199778257444660,469,126),
   (1894989201397055805165158719714387541059017609564492135020206128099097186894058374251325493329176946160269322016427792056873992597678322889632756777955009499658038436929998220835388,470,125),
   (98090340684581829618770752759811304601646635984278801650792508609353860355699727161010488427004736755778490101940996654387103193851091811498260166266969461448834410844017007475646,472,124),
   (40123682136590632194149831800065350154010297224561750348177801214021589698499592739529653124206980546742344976674394503421985971243224418964106275307294990113739142975644197653822,473,123),
   (2026418561940587285772209598872885206045721824292035027849080789019170126089105533114979101591841773697386882111238251507536585065412044055341246012566865078754668508091672836479,475,122),
   (808666843650386996679517611138650437050632099680964303485430068777037051779626203709155901658895077549299330996110072253859088220636585978698769227311072217839896430557564027218,476,121),
   (318720540293111651522256546189894972773986564864302235000777721275842593324313963945502018130210370692502288526113761040999823202417376794963408587948159766745188034159326998388,477,120),
   (124058840980279932259458770980356278215155845227488059056326928130549831605591681045444154600449030274431727094792893048092134790066962175083723979726214383483967049852763522276,478,119),
   (745108419497278506635669684974175406608901277838712723475605725729294791964490564372360608781109508977663774416212402838340047869526801810456869737293699287164102108835940169,481,118),
   (2262619528901802160018543158297061373359802867640210176360500628890707249890958455879671195004297773493083594457484537226982748968895602950123934765680992626770459025237500764,481,117),
   (106005823430180561362912336469870600544964768762587944980804545393776436254113219192045707967388378136070628201460594270910185634773103254222539918014424589065694908205033372,483,116),
   (39230082772784169885273647608878390648930383678349051665456835919520482106816502196400313586334517968821732193752769024658913968536287159232359754219496474024519300283159319,484,115),
   (1791738879271388580669661795655536990002163503694132535609100306029380574857176575892947188842531856141412544223766515767299136261100160433488533485301846603912374339734703,486,114),
   (646323975969125735550128142835192033300856258458700795636291852223622934433741084810289838901762658918665310622438523973588186576387774827184020160105035829473959269983675,487,113),
   (230159757551082276865757273240665815734500933779846808634079253703343983182341599832053727717066861738141837988235356216628990580611308995165791672515456092330166389480354,488,112),
   (80906795643324966691033364023909504582890898048585286599191148823732830673162199258482983259436472669572736357436550080557616267150924433778750661853948163013164727365988,489,111),
   (3509129589044565120437855446819354403466408452062289778288170511022556226489739658520012004317544854008917867510495307951566908972136648633044518455790036879839344637861,491,110),
   (1201778010382437073415905171840894757630757597238350666131073153623216191501737303613929271077309908078727470327938359482822859892255415376707092915162003118005191616799,492,109),
   (406200620473832866347974392821792293252652316326523025395650026270943552612409062077384347232218635273281177940407520957133613407483541175846687634775617793705179495612,493,108),
   (135493594458596385406386100616603846841086942343636382969015925815780726049907024868959649631060262350014745561745418047198911463880659772328350192192894080193523794460,494,107),
   (5574918277425522189893335703527764273656474904287313347693481080710132165406816872485679494418887347848873565983898749538392649741563975827889604019005697476104427514,496,106),
   (1810709504342873801244258584085660586127565166747288850005319961633118084283321098075280562143515353720350745885564512989175702144200975373042521307656928227551146092,497,105),
   (9066672313761745380512215088915156884557445635094245342683074768874979779056417858720460905805571112661039925704061934866961000852063217566021544503505627816988311,500,104),
   (22932606302940417534727598645108593332253745934079132263987844597028320397831219114259304235297321679431155891619928418739559338183508352617693425234176782827534771,500,103),
   (7152734894568927350335328853617485862484783109474799541532566231080423679004100928190408262992810268184811131592911975666752907135139337321926666503821683128494948,501,102),
   (275087020276588502792800625762806875968477216129657945433066696850308766212083040462216331442597270716011106396368768988691000607902694782821816302999691868946753,503,101),
   (83481942733169863871168976874279468175199051555488998515539912834339780928588524340310019656923752696398724556363849545268765880330927313114886796901232539637642,504,100),
   (24986988642312866103805059738813980853589126720578493763661978697583456767155712176712101471908971102674830699341579274893903975046113075921253740685177100005942,505,99),
   (921950970730491310315991656901397031047791657728747066415505424451778693251439376609361088792800566370299062778198625401199674027378615430261926145709206317271,507,98),
   (268359501982151499146495254194893457514249261866158296856350512340362325161029306739633067152128244573063102306442966271168065012827483913808837267951278868038,508,97),
   (77021724428052507535951321764468393788827643555187523116226348039800788944647873026895934606131824698279374182406507238708953423314544578127514548830682738028,509,96),
   (21795033846947988384265446276080598858877912428595692341408486163502735667909120854373860515711314721449654759005939993491552667528971931290772734948565909292,510,95),
   (760011078325644850662933609603656072261448083571514423243156268643904618893555660650300671057967119384829805353945405374751773207199815449386936503469940644,512,94),
   (26124584164095742399776704105298536308580437176357934722757946169278822496743245608128945928335304123318704032567747461033184575475342083147885643358148957,514,93),
   (885123720475117773557626697548637322944617610312503039201415714828432650626562824476333749225830108660734043476504443590517587214895769693789546096116279,516,92),
   (1891562485450952314382222001866940050843738902870941801387536007350259495666824885539823021480658166286061058901859464487587619484078502276729626303929833,516,91),
   (62243719170664424520323268415866246170869699298678976186117835744951811612009661858689715190673463405284452897056217311057745658430792980925450228319557,518,90),
   (16145568268143747833620510429023741633754367262731262304005242353431750135448116194857078443000104737701546111882102916771949610729668734610126423000465,519,89),
   (4126271970164769534745600839156527141226897395229434402563626628986530059229369277390261596090595279646568528019075625857345901392668624887864573202206,520,88),
   (1038871085732530856681798655557338568541028116308023218844767295080473365924800852669510885366561877362392906628809446237063009450850413479623770015390,521,87),
   (32205211669868135717580330429428557312289399823905658386547106056780091494435289697121218932520628584030886458139149654755435374827498494236553919610,523,86),
   (7866498490434070468625516216781797220509345704280544040649219352781596537688561034465973660522873905258771068504814997630034587820562278571679889157,524,85),
   (236535573557269740848393449695389075217120696608498490899167399847563939682833315504089986756599190598152640245148231875985585825053668873146010294,526,84),
   (448217350068994922080387579932496978417428781248148025968261332609410541474880046007507901488012518354765079792334271390409044632309426128023326468,526,83),
   (13066048979590195970804350223415923462576299898311741057208231984244674642217569886149944430617401146693464217789349979029043139224710009567598884,528,82),
   (2999701470616069452786638166915570332196367718174564100948323784951081773942945443463341724982821561180381815420723880141193897882994511502479454,529,81),
   (84733128457753332806123682692898792389341481640931004416027727600229775286638890979663496998466858917499149117347095776608140309379105737476766,531,80),
   (18844804805360497597838093859672736153308112555598604488739232615453195217467803572756811109449200696805204854401583553486371523512032853477245,532,79),
   (515529434330746193788904975921330797135083124207326420695035654611800768530781451526583485084829701737481244910890169705755034828107240648467,534,78),
   (888070083605711188847256690353877075641323602166036491997056915182456890725666316477111006197719648421681652507079235345365268973352404290124,534,77),
   (2939408241166816344979526695889056276165715807064838355934928085218965528346101180810298409448665529781668763569352493376672819051094151910,537,76),
   (612458303492630146939776533354370706279753817667474525705964566818764407283140091440902602835994204266663995962327385513385436982362351918,538,75),
   (125501936794107975611803512796510450683231631344303056965933450413175374752358275636477717638170561795092026302179087230479281801446794789,539,74),
   (25287914979850543658155905989616961323647215342547338408017208032800783416697387889874927917208183029000076898351919291933371491072558263,540,73),
   (5009492815089990176640545040818423766559774415597144252893562152020137318558820524943084241440054741684904301807611097612833166317214436,541,72),
   (15241933564464815688298735598281968915599699591970250248572854235683156403086887574966601290960629176307964731818257503258779087417556,544,71),
   (23336039727914772851370604415307383527044821087222274687673922297769781985478219995701989747455885925036840833469252206278225709925486,544,70),
   (548565086725246868403013138561688951944080879000287775591155993622889355173081555013411917720303989207948044695148643166363581185743,546,69),
   (101352347726863075429287895941899739507793261531045996173388558303552084954113816971420750391821370266291513099463290320188338244356,547,68),
   (18393843208356282967184353382149738184379622922887708301436076789843521809637812643038445233440029041985020299748332456735860258553,548,67),
   (409798191886055057977855879463999416413448439192092141974676865158929675473740115636187673072310833961821717128772635941796612003,550,66),
   (71716602825106484837635126270635099910717264656932961297883843669359126739891315796246878352133644493527368843822801624587947244,551,65),
   (1540111070293921973695477706598016317290238441632540546214719761329424314812879398140922728714308903272781161849627640919473783,553,64),
   (259689677513154326394105812297574176227739980694012193043139222214063698540868998362910279091450098517357674041461535896929726,554,63),
   (42967724339036429820393825136238074259027160641710112266101772584424980151405336321364792408868669490330428333527199686988100,555,62),
   (6974556935914392021079781577292202371608995930373900530514714802210169600316878583414036063027998478514587333679373064848330,556,61),
   (138798839555667855966516519722607658709092691045397392961778662265612898478209757491427497180786453794411302824320959372572,558,60),
   (173346411207271920316027617720427502819780284683804900537742983249716467905172339369787052495323262809294439319312498825220,558,59),
   (3316156828551952936225695270292492418678101776311050519265178100973498935395045059212346969518106587199482020236085514362,560,58),
   (497397941396696290632716031079733298813576499836247328443229501517357936234608135101112031314001617516170101112113642748,561,57),
   (142772740904076330736244965502508539638407972458790655465255450387369797596340454015989693426709861461797527602849332,565,56),
   (164425203109740128106304920910586854964701460053256730735034633539629131874927208403820164295835126812799101006032069,565,55),
   (185433595806994263810251563877181763829155032203278348298145688515770557211066352970942718066002185528493021624737612,565,54),
   (522263712092164925752286081284424989549945398734827313154828344202722671779112395387438995108563424659577443747028,566,54),
   (432042633183229999992536455868271045070174275262161274411907813584475211681084684612198536862630955766066525724330,568,52),
   (57088810242267029184817496079728008716730026049620317147669959502086567318012468125288267832678554300385503685994,569,51),
   (922219521226956677685868774684627456096640814717006539618583105824178918420733578529801410867748098660966012508,571,50),
   (116521489858055120748600417284564188966554616416340610181892579479727049030585120719180363199982520702562450355,572,49),
   (14388636035428845920948651011422388636966818947938491025178024136922005590988428880574341217721672347579354996,573,48),
   (1735849987694308922514500871233431330888588996929260459454090511178023696631125163410648387622609596494789380,574,47),
   (3195464979874276158836573505191341711799181746008819394249854289148719731504409286763130703875319625200238,577,46),
   (2940074314314186573310630104110941697783494962473848629512216024234659558024193366073853449479123521615468,577,45),
   (5155377812785642258516618801962853975963564786918886941616778706120366119014969899891404006507706151483,580,44),
   (4514274022721092685116784494835868002720060014611952000390815059116506447470749404969842761998317723498,580,43),
   (1228834088770867457507776173841696733064198368771315360596077347848974037911024482209559411274583983,582,43),
   (782589761172394549466226423351065579154073437739404053509097699104118457385480537689665492111527527,584,41),
   (633989335959516857969228221723829661782083604520116533478705735743290363825243930516283614892121406,584,40),
   (7811631434714501259608499115730258906178973173659630012351615026136406557811711050787895000069198,586,39),
   (749102319688943230381669985176714005702764199652717761512504123193535185771484031460857435984191,587,38),
   (69845048164267726932662325247235420351936926834710133914851437431587369271589336336012825497842,588,37),
   (790983732642869057874817812089270301532505495121404247156767913770350784487539235472557125076,590,36),
   (556705005254482451632778858779576376081751807635713963254096985739623141425912351330778988524,590,35),
   (5940888095319250971847999531673353477584595103353066078432776117984442020526618898760258276,592,34),
   (491816075609359372308171644959913429179490785408849580211485940500757794050092936103672582,593,33),
   (4931372004114260146234582792355785502034195811549533044299163540576410284685678710512340,595,32),
   (382979558830764907069392118969874129114849202593889888594593353847304317577201812703812,596,31),
   (3596451017885369680660817906680355412038776218238117136781177082804828700764408318396,598,30),
   (261124829011318159086592629474160814886713339294362783630272125489696557461845089718,599,29),
   (18305730796797055046480837248756240152674289588855291516191373594410151332012533012,600,28),
   (1237777021469511702277958357995618558471594626610274410348439619078166931316432346,601,27),
   (10079641665323335695605226619253662221105511869009713966949644241290123358900551,603,26),
   (78989989749226014917409326515060448149579076906910959904764538900511186103363,605,25),
   (4759514520139832002759313741967432804923943083124123416853325708123943165698,606,24),
   (2202035840347770212800547354096612419754104842987342273587349972904116537636,606,23),
   (15256256481132008541551898155080687884675169242841922995796289338231143922,608,22),
   (101139687115301527616324819628347787454102870437446462055579349525037558,610,21),
   (640463243884955967598883113917575542488905364614506497061276918063129,612,20),
   (247472870818491285123974581859308582786528052261272356862093214659378,612,19),
   (11372531028100753352259742957812567314388795430155626715604618917916,613,18),
   (496124220528805777393565963052485576915620008989783601626270978460,614,17),
   (2561851417244742430239984874576828713589643188778704022793871110,616,16),
   (99937029927188470535267333810109333580663060343860846795222286,617,15),
   (458763611837722814784425698085981812917735560617836336747245,619,14),
   (15805913826475799526725886681893535757302816554534166908381,620,13),
   (63612443971213884655660762207572806209404516202474988226,622,12),
   (1905483964815842676334467594427456097104317699619502295,623,11),
   (52832510093631279920942404267742831871227062100560082,624,10),
   (1347894534554114697057475172572057721205631159834180,625,9),
   (3927862346100034674505508812653360892817333532015,627,8),
   (82981545563794949440957451937400836134714511545,628,7),
   (4012307432019805947476395827813762420714886,630,7),
   (26415621337366032146066918836437473410411740,630,5),
   (48372343700796478517963939871341361663252,632,4),
   (605504845419548146182415416069814268882,633,3),
   (98383257967345307481026202304528393,636,2),
   (6527281213904403297904262336050119,636,1),
   (40473019024497510875285825522676,637,0),
   (3403812911559406639355393700,638,0),
   (2229529297842048828125,641,0)]

private def den12 : ℕ := 2291231142584187445845741852128689228326824857680205320246092554535953758717874626779783708711495101504412287217106460957940843692804592696440427467325090196118289897202136619206498794505597515719138703604899128884189637646889247214498470070007124184089826716790882869379172010138519584859717358016284730408697525312734966832917057762175688928799497614955519955364118599214918379230775796357673850467472940988310016296236742455025024964295467790479175554050494767710119114672584501076449108274435469189688127076619957281552471276570009935937184612028471741278061720613169133682012587579452142542625778724777557640458423649771280154739974991896151031488581347445769943024340875492262608255894438198590701556138612527317167305782859737366429744889871030446952454962736268332138572240548774321723704659169327011120855705279677968934446565136674804475926229734570675951702511262597203626957735287457121022977214844681489744955377005693741369337625812153548529700476856293858844844573951522936217715876508491648202965804570554447771950686809365630075706268247920296308077340901174999477555205122241132454446581252243278959094435213892697232172030105629589309312325332562269594425856958003733932211714955936058765327641853451718471978079380052843587174400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def kernel12 := alternateCast digits12 (-1)
private def witness12_0 : ℚ := 118850860868401564770259597782529899962776417276839355392675483738895346704736885595253625597832316133321136758030685745148643502240710346032043304062249334476900882419855620306145489639288919180020542833022249221495433604790820997940699439223647153482590733403658506806523324640070276113742154321267392379868228873719412043141058034135473409746258426307851354685103660430866660328989463385149530731044739526909330006723718853701040881847126979776322034043364544472006913856578030985887740856718845484099383625566439160918713117478618274691064902666997897581046407848420400084233669963045992202781188535024662874193397736883521543041874975627235206890587389560607570118475657068090838022854399893215751241992289807795885043067810961579410979734512031388007443103818613603180490991167068977255393018284763806792635280361149796239954960857279027021973896769364429451656662221659464342725314308529775145126123236990935652847214731272247359264229932938367391983067809055884685555965731677442507819089419756857644700346210553650905204375929519875677346555087/272911692176680258043852728526976166098102398849889563059829479006395811583701668483974589948633344862319354976428216377239408111045792324206028050171666353698992605529521197314621547705820038782361557077196800
private def witness12_1 : ℚ := 306130576085376306102882451772526947226739642367736516571490799657618364983225762281149658134577368648095714881263112543218721295943267650539759284263400914752871147741684697209725589240234821475302892213050362866102216308239998208276236585013457203918156104714134263520327483944865270599770814596540823485926006708626500271692339346389438675217317002560832723639772717082953588450257006815782796797783752796600777395584826786073380678762232343454720908035543925496114131519794438108695508309699750748653194538749173635328442221859107869521651866068239021497912000279766872258004673877569634844749460555463661116765823639151811992363205129352400577883155412785452420225059460328425009280122629038095878018497191821151520712985199985227453703340757042014082297559650005778492282084986632295040737094107132924899579066360738718681164163774372617958366342235286252065907596222961961619941060407890511952031219772537454703806867808617751502217440042768969657774919377691675081415745057537214973403248265935757005686985569201952882765060715884608257096928848847/274591148743921367324122591471757557889475336688965806524813045031050555039601371059260587425240319292241320237821620785714727545575304892354988222788107377414063329255856712375019218768625085174868397428441088000
private def witness12_2 : ℚ := 50461700234077748985434953440668565374658632842264148426862834232861616246690983315655268495136019724467439700097755957405058100118697185568611228601745199265185073534969435178997927792644765770343397498934939231969712193054673101592043447400094377028082757462054770022959899495646428621425549719248570403154853967749998480860061607985041595589974168464221887207242577716664391643104078104630961317245880420174346206366552105548263914168878805154916776264005092922919327912936952576605486818891593555070871642012793112745090399653515519914869910488626394152928358285316351649918291469227720809455208242326570010250632743441938362499519631295910203152650689332685457633134496101652707645996393729435368625215854436783342197308219563490347736571565699410708214793719092764644161358044449699255528798405816754547440586521091270542410866608565664197217114443615111553211032743924778724637058275050753329870433552581869352835275133142973820638290299840966656524181076057552342140832752524441088903141461613963691073831819895954312759412969243951919835039580861795805944282178417051391672321099713129041943900039789249135540543142976329608876653394121833382218134059324688906710792921023200662323395582336239749326483438334345923397218684677786055456748014452148885158420533740313330813639644549545422111637664537123473335990550874033266032441134131835193945520572995822430549857058159404638227495782724703964198986725165631949262721238316756028843461122014077499296062521610318063437476911795361382130320975006951390691315342454885291128673683760245956945450995992703119446377387763398497825877761622678737417766017154812005725677316912001496901384910366213697492601647830845742306883882597190316598564981983848186795068668843013001298256926/18010844574350982608501429948546231051660059836013213390089497064018493148848099960645913741689020146979139641525214949886205601021208884577569721673588122384050840314864551789772096586617820290383208833525637137752560172663369050535336229483903328744604207312986461149052606123889147254068581339225496294965446438134936079465550294820035825928696390493998705442373533497494457829150897209737460978394356770282298116690752638797989600965136809138560858064748590997433925371728963728768227957782202858531092673966859476437514967120642275955105927210124152212573079837557023336746427077707710581471728873614902630366221891387903523282784299881419823729862864851697877942715007523481746697583862186855062862883415074290807828466546324751339966033125703749978515651482307336692831060645505055514300294981512136917513651670781047067306070816932492250163468666628167001913816502262532320201873779296875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad12_0 : linForm (rayMoment 12 (7/2)) kernel12 0 = witness12_0 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rad12_1 : linForm (rayMoment 12 (7/2)) kernel12 1 = witness12_1 := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem num12 : linForm (triMom 12) kernel12 0 = witness12_2 := by
  rw [triExplicit_eq 12 482 54431 den12 kernel12 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem case12 : (1/2500 : ℝ) ≤ fitProbability 16 12 := by
  rw [show (1/2500 : ℝ) = ((1/2500 : ℚ) : ℝ) by norm_num]
  apply certificate_bound 16 12 (by decide) (1/2500) (7/2) (64/25) (26574953/10000000) (12*(22/7)^6/720) kernel12 (full_given_weight mag12 digits12 3174 64 25 26574953 10000000 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hh := area_even_bound 12 6 (by decide) (by decide)
    refine hh.trans ?_
    norm_num [Nat.factorial,Nat.doubleFactorial]
  · rw [rad12_0]
    decide +kernel
  · rw [rad12_0, rad12_1]
    decide +kernel
  · rw [rad12_0, num12]
    decide +kernel

theorem OMA.solution : OMA.R_oeis_a383856_R1.H1 := by
  exact ⟨case5, case6, case8, case9, case11, case12⟩
