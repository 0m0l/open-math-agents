import OMAStatements.S_mo_163709

namespace OMA.S_mo_163709
open Filter MeasureTheory
open scoped Topology Real

lemma E_bound {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp u - 1 - u - u^2/2| ≤ |u|^3 := by
  have h := Real.exp_bound hu (n := 3) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have h3 : 0 ≤ |u|^3 := by positivity
  have : Real.exp u - 1 - u - u^2/2 = Real.exp u - (1 + u + u^2/2) := by ring
  rw [this]
  calc _ ≤ |u| ^ 3 * ((3 + 1) / (6 * 3)) := by convert h using 3; ring
    _ ≤ _ := by nlinarith

lemma tendsto_E (w : ℝ) : Tendsto (fun s : ℝ => s^2 * (Real.exp (w/s) - 1 - w/s - (w/s)^2/2))
    atTop (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ => |w|^3 / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (max 1 |w|)] with s hs
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hs0 : 0 < s := by linarith
  have hw : |w| ≤ s := le_trans (le_max_right _ _) hs
  have hu : |w/s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs0, div_le_one hs0]; exact hw
  have := E_bound hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ s^2)]
  calc s^2 * |Real.exp (w/s) - 1 - w/s - (w/s)^2/2| ≤ s^2 * |w/s|^3 := by gcongr
    _ = |w|^3 / s := by rw [abs_div, abs_of_pos hs0]; field_simp


noncomputable def hh (c u : ℝ) : ℝ := Real.exp u + Real.exp (-c*u)/c - (1 + 1/c)

lemma hh_lower {c : ℝ} (hc : 0 < c) (u : ℝ) : min 1 c / 2 * u^2 ≤ hh c u := by
  unfold hh
  have hm1 : min 1 c ≤ 1 := min_le_left _ _
  have hm2 : min 1 c ≤ c := min_le_right _ _
  have hu2 : 0 ≤ u^2 := sq_nonneg u
  rcases le_total 0 u with hu | hu
  · have e1 := Real.quadratic_le_exp_of_nonneg hu
    have e2 := Real.add_one_le_exp (-c*u)
    have : (-c*u + 1)/c ≤ Real.exp (-c*u)/c := div_le_div_of_nonneg_right e2 hc.le
    have h3 : (-c*u+1)/c = -u + 1/c := by field_simp
    nlinarith
  · have e1 := Real.quadratic_le_exp_of_nonneg (x := -c*u) (by nlinarith)
    have e2 := Real.add_one_le_exp u
    have : (1 + -c*u + (-c*u)^2/2)/c ≤ Real.exp (-c*u)/c := div_le_div_of_nonneg_right e1 hc.le
    have h3 : (1 + -c*u + (-c*u)^2/2)/c = 1/c - u + c * u^2/2 := by field_simp; ring
    nlinarith

lemma exp_quad_bound {f : ℝ → ℝ} {a b m : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
    (hf : ∀ x, f x ≤ a * |x| - m * x^2 + b) (x : ℝ) :
    Real.exp (f x) ≤ Real.exp (b + a^2/(2*m)) * Real.exp (-(m/2) * x^2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := hf x
  have h2 : a * |x| - m/2 * x^2 ≤ a^2/(2*m) := by
    rw [le_div_iff₀ (by positivity)]
    have := sq_nonneg (m * |x| - a)
    have hx : (m * |x| - a)^2 = m^2*x^2 - 2*a*m*|x| + a^2 := by
      rw [sub_sq, mul_pow, sq_abs]; ring
    nlinarith
  nlinarith

lemma integrable_of_quad {f : ℝ → ℝ} {a b m : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
    (hcont : Continuous f)
    (hf : ∀ x, f x ≤ a * |x| - m * x^2 + b) : Integrable (fun x => Real.exp (f x)) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := m/2) (by positivity)).const_mul
    (Real.exp (b + a^2/(2*m)))) (by fun_prop) ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_quad_bound hm ha hf x

lemma hh_limit {c : ℝ} (hc : 0 < c) (v : ℝ) :
    Tendsto (fun s : ℝ => s^2 * hh c (v/s)) atTop (𝓝 ((1+c)/2 * v^2)) := by
  have h1 := tendsto_E v
  have h2 := (tendsto_E (-c*v)).div_const c
  have h3 := (h1.add h2).const_add ((1+c)/2 * v^2)
  simp only [zero_div, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have : -c*v/s = -c*(v/s) := by ring
  rw [this]
  unfold hh
  field_simp
  ring

lemma laplace {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (fun s : ℝ => ∫ v : ℝ, Real.exp (d*(v/s) - s^2 * hh c (v/s))) atTop
      (𝓝 (∫ v : ℝ, Real.exp (-((1+c)/2) * v^2))) := by
  set m := min 1 c / 2 with hm_def
  have hm : 0 < m := by positivity
  have hb : ∀ s : ℝ, 1 ≤ s → ∀ v : ℝ,
      d*(v/s) - s^2 * hh c (v/s) ≤ |d| * |v| - m * v^2 + 0 := by
    intro s hs v
    have hs0 : 0 < s := by linarith
    have e1 : d*(v/s) ≤ |d| * |v| := by
      calc d*(v/s) ≤ |d*(v/s)| := le_abs_self _
        _ = |d| * |v| / s := by rw [abs_mul, abs_div, abs_of_pos hs0]; ring
        _ ≤ |d| * |v| := div_le_self (by positivity) hs
    have e2 : m * v^2 ≤ s^2 * hh c (v/s) := by
      have := hh_lower hc (v/s)
      calc m * v^2 = s^2 * (min 1 c / 2 * (v/s)^2) := by rw [hm_def]; field_simp
        _ ≤ _ := by gcongr
    linarith
  apply tendsto_integral_filter_of_dominated_convergence
    (fun v => Real.exp (0 + |d|^2/(2*m)) * Real.exp (-(m/2) * v^2))
  · filter_upwards with s
    apply Continuous.aestronglyMeasurable
    unfold hh
    fun_prop
  · filter_upwards [eventually_ge_atTop 1] with s hs
    refine Filter.Eventually.of_forall (fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_quad_bound (f := fun v => d*(v/s) - s^2 * hh c (v/s)) hm (abs_nonneg d)
      (hb s hs) v
  · exact (integrable_exp_neg_mul_sq (b := m/2) (by positivity)).const_mul _
  · refine Filter.Eventually.of_forall (fun v => ?_)
    apply (Real.continuous_exp.tendsto _).comp
    have h1 : Tendsto (fun s : ℝ => d*(v/s)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := d*v)).div_atTop (tendsto_id (α := ℝ))
      refine this.congr' ?_
      filter_upwards with s
      simp [mul_div_assoc]
    have := h1.sub (hh_limit hc v)
    convert this using 2
    ring

lemma momentFn_integrable {A c d t : ℝ} (hA : 0 < A) (hc : 0 < c) (ht : 1 ≤ t) :
    Integrable (momentFn A c d t) := by
  have hm : 0 < A * (min 1 c / 2) := by positivity
  refine integrable_of_quad (f := fun x => d*x - A*(t*Real.exp x + Real.exp (-c*x)/c))
    hm (abs_nonneg d) (by fun_prop) (b := -(A*(1+1/c))) ?_
  intro x
  have h1 := hh_lower hc x
  unfold hh at h1
  have h2 : Real.exp x ≤ t * Real.exp x := le_mul_of_one_le_left (Real.exp_pos x).le ht
  have h3 : d * x ≤ |d| * |x| := by rw [← abs_mul]; exact le_abs_self _
  nlinarith

lemma momentFn_succ (A c d x : ℝ) (n : ℕ) :
    momentFn A c d ((n:ℝ)+1) x = momentFn A c d 1 x * kernel A x ^ n := by
  unfold momentFn kernel
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

lemma part_pos {μ A c d : ℝ} (hμ : 0 < μ) (hA : 0 < A) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    0 < coeff μ A c d n := by
  unfold coeff
  rw [if_neg (by omega)]
  apply mul_pos (pow_pos hμ n)
  unfold moment
  have : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact integral_exp_pos (momentFn_integrable (d := d) hA hc this)

lemma kernel_bd (A : ℝ) (hA : 0 < A) (x : ℝ) : 0 < kernel A x ∧ kernel A x ≤ 1 := by
  unfold kernel
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_le_one_iff]
  have := Real.exp_pos x
  nlinarith

lemma int_succ {A c d : ℝ} (hA : 0 < A) (hc : 0 < c) (n : ℕ) :
    Integrable (momentFn A c d ((n:ℝ)+1)) :=
  momentFn_integrable hA hc (by have := n.cast_nonneg (α := ℝ); linarith)

lemma int_one {A c d : ℝ} (hA : 0 < A) (hc : 0 < c) : Integrable (momentFn A c d 1) :=
  momentFn_integrable hA hc le_rfl

lemma norm_bd {A c d : ℝ} (hA : 0 < A) (w : ℝ) (n : ℕ) (x : ℝ) :
    ‖w^(n+1) * momentFn A c d ((n:ℝ)+1) x‖ ≤ |w|^(n+1) * momentFn A c d 1 x := by
  have hp : ∀ t, 0 ≤ momentFn A c d t x := fun _ => (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp _), momentFn_succ]
  have := kernel_bd A hA x
  have hk : kernel A x ^ n ≤ 1 := pow_le_one₀ this.1.le this.2
  have : momentFn A c d 1 x * kernel A x ^ n ≤ momentFn A c d 1 x := by
    have h1 := hp 1; nlinarith [pow_nonneg this.1.le n]
  exact mul_le_mul_of_nonneg_left this (by positivity)

lemma pointwise_sum {A c d : ℝ} (hA : 0 < A) (w : ℝ) (hz : |w| < 1) (x : ℝ) :
    momentFn A c d 1 x * w / (1 - w * kernel A x) =
      ∑' n : ℕ, w^(n+1) * momentFn A c d ((n:ℝ)+1) x := by
  have hK := kernel_bd A hA x
  have hwK : |w * kernel A x| < 1 := by
    rw [abs_mul, abs_of_pos hK.1]
    calc |w| * kernel A x ≤ |w| * 1 := mul_le_mul_of_nonneg_left hK.2 (abs_nonneg _)
      _ < 1 := by simpa using hz
  have : ∀ n : ℕ, w^(n+1) * momentFn A c d ((n:ℝ)+1) x =
      (w * momentFn A c d 1 x) * (w * kernel A x)^n := by
    intro n; rw [momentFn_succ]; ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hwK]
  have : 1 - w * kernel A x ≠ 0 := by
    have := (abs_lt.mp hwK).2; linarith
  field_simp

lemma part_sum {μ A c d : ℝ} (hA : 0 < A) (hc : 0 < c) (z : ℝ) (hz : |μ*z| < 1) :
    HasSum (fun n : ℕ => coeff μ A c d n * z^n) (generating μ A c d z) := by
  obtain ⟨w, hw⟩ : ∃ w, w = μ*z := ⟨_, rfl⟩
  rw [← hw] at hz
  let F : ℕ → ℝ → ℝ := fun n x => w^(n+1) * momentFn A c d ((n:ℝ)+1) x
  have hF_int : ∀ n, Integrable (F n) := fun n => (int_succ hA hc n).const_mul _
  have hF_sum : Summable fun n => ∫ x, ‖F n x‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
      (f := fun n : ℕ => |w| * moment A c d 1 * |w|^n) (fun n => ?_) ?_
    · calc ∫ x, ‖F n x‖ ≤ ∫ x, |w|^(n+1) * momentFn A c d 1 x :=
            integral_mono (hF_int n).norm ((int_one hA hc).const_mul _) (fun x => norm_bd hA w n x)
        _ = |w| * moment A c d 1 * |w|^n := by
            rw [integral_const_mul]; unfold moment; ring
    · exact (summable_geometric_of_lt_one (abs_nonneg w) hz).mul_left _
  have H : HasSum (fun n => ∫ x, F n x) (∫ x, ∑' n, F n x) :=
    hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have e1 : ∀ n : ℕ, coeff μ A c d (n+1) * z^(n+1) = ∫ x, F n x := by
    intro n
    simp only [F]
    rw [integral_const_mul]
    unfold coeff moment
    rw [if_neg (Nat.succ_ne_zero n), hw, mul_pow]
    push_cast
    ring
  have e2 : generating μ A c d z = ∫ x, ∑' n, F n x := by
    unfold generating
    congr 1
    funext x
    rw [← hw]
    exact pointwise_sum hA w hz x
  have H2 : HasSum (fun n : ℕ => coeff μ A c d (n+1) * z^(n+1)) (generating μ A c d z) := by
    rw [e2]
    rw [show (fun n : ℕ => coeff μ A c d (n+1) * z^(n+1)) = (fun n => ∫ x, F n x) from funext e1]
    exact H
  have := HasSum.zero_add (f := fun n : ℕ => coeff μ A c d n * z^n) H2
  have h0 : coeff μ A c d 0 * z^0 = 0 := by simp [coeff]
  rw [h0, zero_add] at this
  exact this
lemma moment_formula {c : ℝ} (hc : 0 < c) (A d t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hsA : s^2 = A * t^(c/(1+c))) :
    moment A c d t = Real.exp (d*(-Real.log t/(1+c)) - A*(1+1/c)*t^(c/(1+c))) *
      (s⁻¹ * ∫ v, Real.exp (d*(v/s) - s^2 * hh c (v/s))) := by
  have h1 : (∫ v, Real.exp (d*(v/s) - s^2 * hh c (v/s))) =
      s * ∫ u, Real.exp (d*u - s^2 * hh c u) := by
    rw [Measure.integral_comp_div (fun u => Real.exp (d*u - s^2 * hh c u)) s, abs_of_pos hs,
      smul_eq_mul]
  rw [h1, ← mul_assoc s⁻¹, inv_mul_cancel₀ hs.ne', one_mul, ← integral_const_mul]
  unfold moment
  rw [← integral_add_right_eq_self (momentFn A c d t) (-Real.log t/(1+c))]
  congr 1; funext u
  unfold momentFn hh
  rw [← Real.exp_add]; congr 1
  rw [hsA]
  have e1 : t * Real.exp (u + -Real.log t/(1+c)) = t^(c/(1+c)) * Real.exp u := by
    rw [Real.rpow_def_of_pos ht]
    nth_rewrite 1 [← Real.exp_log ht]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have e2 : Real.exp (-c*(u + -Real.log t/(1+c))) = t^(c/(1+c)) * Real.exp (-c*u) := by
    rw [Real.rpow_def_of_pos ht, ← Real.exp_add]; congr 1; field_simp; ring
  rw [e1, e2]; field_simp; ring

end OMA.S_mo_163709

open Filter MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_163709.main := by
  intro μ ρ σ hμ hρ hρ1 hσ hσ1 g c A d
  have h1σ : 0 < 1 - σ := by linarith
  have hc : 0 < c := div_pos hσ h1σ
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ hρ1
  have hA : 0 < A := mul_pos (by linarith) hσ
  have hcs : c/(1+c) = σ := by
    simp only [c]; field_simp; ring
  have hAc : A*(1+1/c) = -Real.log ρ := by
    simp only [A, c]; field_simp; ring
  have hd : ∀ l : ℝ, d*(-l/(1+c)) = l*(g+σ/2) := by
    intro l; simp only [d]; field_simp; ring
  refine ⟨fun z hz => OMA.S_mo_163709.part_sum hA hc z hz,
    fun n hn => OMA.S_mo_163709.part_pos hμ hA hc n hn, ?_⟩
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  refine ⟨(∫ v : ℝ, Real.exp (-((1+c)/2) * v^2)) / Real.sqrt A,
    div_pos (integral_exp_pos (integrable_exp_neg_mul_sq (by positivity))) hsA, ?_⟩
  have hS : Tendsto (fun n : ℕ => Real.sqrt A * (n:ℝ)^(σ/2)) atTop atTop :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hsA
  have := ((OMA.S_mo_163709.laplace hc d).comp hS).div_const (Real.sqrt A)
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hSpos : 0 < Real.sqrt A * (n:ℝ)^(σ/2) := by positivity
  have hsq : (Real.sqrt A * (n:ℝ)^(σ/2))^2 = A * (n:ℝ)^(c/(1+c)) := by
    rw [mul_pow, Real.sq_sqrt hA.le, hcs, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  simp only [Function.comp]
  unfold OMA.S_mo_163709.coeff
  rw [if_neg (by omega), OMA.S_mo_163709.moment_formula hc A d n _ hn0 hSpos hsq, hcs, hAc, hd]
  set L := ∫ v : ℝ, Real.exp (d * (v / (Real.sqrt A * (n:ℝ)^(σ/2))) -
    (Real.sqrt A * (n:ℝ)^(σ/2))^2 * OMA.S_mo_163709.hh c (v / (Real.sqrt A * (n:ℝ)^(σ/2))))
  set X := (n:ℝ)^σ
  have e : Real.exp (Real.log n * (g + σ/2) - -Real.log ρ * X) =
      (n:ℝ)^g * (n:ℝ)^(σ/2) * ρ^X := by
    rw [Real.rpow_def_of_pos hn0 g, Real.rpow_def_of_pos hn0 (σ/2), Real.rpow_def_of_pos hρ X,
      ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [e]
  have : (0:ℝ) < (n:ℝ)^g := by positivity
  have : (0:ℝ) < (n:ℝ)^(σ/2) := by positivity
  have : (0:ℝ) < ρ^X := by positivity
  have : (0:ℝ) < μ^n := by positivity
  field_simp
