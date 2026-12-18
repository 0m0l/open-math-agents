import OMAStatements.S_mo_145154

open Filter Topology Set Finset Asymptotics Complex
open OMA.S_mo_145154

namespace OMA145154

lemma cond {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a (SummationFilter.conditional ℕ)) :
    Tendsto (fun N : ℕ => ∑ i ∈ range N, f i) atTop (𝓝 a) := by
  simpa only [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff, Function.comp_def] using h

lemma term {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a (SummationFilter.conditional ℕ)) :
    ∃ C : ℝ, ∀ n, |f n| ≤ C := by
  have h₁ := cond h
  have h₂ := h₁.comp (tendsto_add_atTop_nat 1)
  have h₃ : Tendsto f atTop (𝓝 0) := by
    simpa only [Function.comp_def, sum_range_succ, add_sub_cancel_left, sub_self] using h₂.sub h₁
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h₃ 1 zero_lt_one
  refine ⟨(∑ n ∈ Finset.range N, |f n|)+1, fun n => ?_⟩
  by_cases hn : n < N
  · exact (Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_range.mpr hn)).trans (by linarith)
  · have hb := hN n (by omega)
    rw [Real.dist_eq, sub_zero] at hb
    linarith [Finset.sum_nonneg (s := Finset.range N) (fun i _ => abs_nonneg (f i))]

lemma b_bound (v : ℝ) (hv : v ≠ 0) (hs : Real.sin v ≠ 0) (b : ℕ → ℝ)
    (h : ∀ m : ℕ, 0 < m → HasSum (fun n => b n * kernel v m n) (1 / (m:ℝ))
      (SummationFilter.conditional ℕ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |b (n+1) / ((n:ℝ)+1)^2| ≤ C := by
  obtain ⟨B₁,h₁⟩ := term (h 1 (by decide))
  obtain ⟨B₂,h₂⟩ := term (h 2 (by decide))
  have hB₁ := (abs_nonneg _).trans (h₁ 0)
  have hB₂ := (abs_nonneg _).trans (h₂ 0)
  refine ⟨max (max |b 1| (|b 2|/4)) ((B₁+B₂)*|v|/|Real.sin v|), ?_, ?_⟩
  · positivity
  intro n
  rcases n with _ | _ | n
  · norm_num
  · norm_num [abs_div]
  · have hn : ∀ m : ℕ, m ≤ 2 → m ≠ n + 3 := by omega
    have aux (m : ℕ) (hm : m ≤ 2) (B : ℝ) (hB : 0 ≤ B)
        (hh : |b (n+3) * kernel v m (n+3)| ≤ B) :
        |b (n+3) / ((n:ℝ)+3)^2 * Real.sin (v*((m:ℝ)-((n:ℝ)+3)))| ≤ B*|v| := by
      have hn₁ : (m:ℝ) < (n:ℝ)+3 := by exact_mod_cast (show m < n+3 by omega)
      have hn₀ : (0:ℝ) ≤ m := by positivity
      have hsq : (m:ℝ)^2 < ((n:ℝ)+3)^2 := by nlinarith
      have he : b (n+3) / ((n:ℝ)+3)^2 * Real.sin (v*((m:ℝ)-((n:ℝ)+3))) =
          (b (n+3) * kernel v m (n+3)) * (v*((m:ℝ)^2-((n:ℝ)+3)^2)/((n:ℝ)+3)^2) := by
        rw [kernel, if_neg (Ne.symm (hn m hm)), Nat.cast_add]
        norm_num
        field_simp [hv, sub_ne_zero.mpr hsq.ne, show (n:ℝ)+3 ≠ 0 by positivity]
      rw [he, abs_mul (b (n+3) * kernel v m (n+3)), abs_div, abs_mul v,
        abs_of_neg (sub_neg.mpr hsq), abs_of_pos (by positivity : 0 < ((n:ℝ)+3)^2)]
      apply mul_le_mul hh _ (div_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (by positivity)) hB
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show 0 ≤ |v| * (m:ℝ)^2 by positivity]
    have ha := aux 1 (by decide) B₁ hB₁ (h₁ (n+3))
    have hb := aux 2 (by decide) B₂ hB₂ (h₂ (n+3))
    norm_num at ha hb
    push_cast
    rw [show (n:ℝ)+1+1+1 = (n:ℝ)+3 by ring]
    apply le_max_of_le_right
    rw [le_div_iff₀ (abs_pos.mpr hs), ← abs_mul]
    let x : ℝ := v * (2 - ((n:ℝ)+3))
    let y : ℝ := v * (1 - ((n:ℝ)+3))
    let d := b (n+3) / ((n:ℝ)+3)^2
    have he : v = x-y := by dsimp [x,y]; ring
    change |d * Real.sin v| ≤ _
    rw [congrArg Real.sin he, Real.sin_sub, mul_sub, ← mul_assoc, mul_comm (Real.cos x), ← mul_assoc]
    calc
      _ ≤ |d * Real.sin x * Real.cos y| + |d * Real.sin y * Real.cos x| := abs_sub _ _
      _ ≤ B₂ * |v| * 1 + B₁ * |v| * 1 := by
        rw [abs_mul (d * Real.sin x), abs_mul (d * Real.sin y)]
        rw [abs_mul d, abs_mul d]
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
      _ = _ := by ring

lemma split_row (v : ℝ) (hv : v ≠ 0) (b : ℕ → ℝ) (m n : ℕ) :
    b (n+1) * kernel v m (n+1) - (m:ℝ)^2 * (b (n+1) / ((n:ℝ)+1)^2 * kernel v m (n+1)) =
      Real.cos (v*(m:ℝ)) * (b (n+1) / ((n:ℝ)+1)^2 * Real.sin (v*((n:ℝ)+1)) / v) -
      Real.sin (v*(m:ℝ)) * (b (n+1) / ((n:ℝ)+1)^2 * Real.cos (v*((n:ℝ)+1)) / v) := by
  have he : b (n+1) * kernel v m (n+1) - (m:ℝ)^2 * (b (n+1) / ((n:ℝ)+1)^2 * kernel v m (n+1)) =
      -(b (n+1) / ((n:ℝ)+1)^2) * (Real.sin (v*((m:ℝ)-((n:ℝ)+1))) / v) := by
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    rw [kernel]
    split
    · next h => subst m; push_cast; field_simp; simp
    · next h =>
      have hh : ((m:ℝ)^2 - ((n:ℝ)+1)^2) ≠ 0 := by
        rw [show (m:ℝ)^2 - ((n:ℝ)+1)^2 = ((m:ℝ)-((n:ℝ)+1))*((m:ℝ)+((n:ℝ)+1)) by ring]
        apply mul_ne_zero _ (by positivity)
        apply sub_ne_zero.mpr
        exact_mod_cast Ne.symm h
      push_cast
      field_simp
      ring
  rw [he, mul_sub, Real.sin_sub]
  ring

lemma row_tail {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a (SummationFilter.conditional ℕ)) :
    Tendsto (fun N : ℕ => ∑ i ∈ range N, f (i+1)) atTop (𝓝 (a-f 0)) := by
  have h₁ := ((cond h).comp (tendsto_add_atTop_nat 1)).sub_const (f 0)
  simpa only [Function.comp_def, sum_range_succ', add_sub_cancel_right] using h₁

lemma infer_constants (v : ℝ) (hv : v ≠ 0) (hs : Real.sin v ≠ 0) (b : ℕ → ℝ)
    (h : ∀ m : ℕ, 0 < m → HasSum (fun n => b n * kernel v m n) (1/(m:ℝ)) (SummationFilter.conditional ℕ))
    (hc : ∀ m : ℕ, 0 < m → Summable (fun n : ℕ => b (n+1) / ((n:ℝ)+1)^2 * kernel v m (n+1))) :
    ∃ C S : ℝ, ∀ m : ℕ, 0 < m →
      b 0 * kernel v m 0 + (m:ℝ)^2 * (∑' n : ℕ, b (n+1) / ((n:ℝ)+1)^2 * kernel v m (n+1)) -
        Real.sin (v*(m:ℝ)) * C + Real.cos (v*(m:ℝ)) * S = 1/(m:ℝ) := by
  let e (m : ℕ) : ℝ := 1/(m:ℝ) - b 0 * kernel v m 0 -
    (m:ℝ)^2 * (∑' n : ℕ, b (n+1) / ((n:ℝ)+1)^2 * kernel v m (n+1))
  let A (N : ℕ) := ∑ n ∈ range N, b (n+1) / ((n:ℝ)+1)^2 * Real.cos (v*((n:ℝ)+1)) / v
  let D (N : ℕ) := ∑ n ∈ range N, b (n+1) / ((n:ℝ)+1)^2 * Real.sin (v*((n:ℝ)+1)) / v
  have lim (m : ℕ) (hm : 0 < m) : Tendsto (fun N => Real.cos (v*(m:ℝ)) * D N - Real.sin (v*(m:ℝ)) * A N) atTop (𝓝 (e m)) := by
    have h₁ := row_tail (h m hm)
    have h₂ := (hc m hm).hasSum.tendsto_sum_nat.const_mul ((m:ℝ)^2)
    convert h₁.sub h₂ using 1
    ext N
    simp only [A, D, mul_sum, ← sum_sub_distrib]
    exact Finset.sum_congr rfl (fun n _ => (split_row v hv b m n).symm)
  let c₁ := Real.cos (v*(1:ℝ))
  let c₂ := Real.cos (v*(2:ℝ))
  let s₁ := Real.sin (v*(1:ℝ))
  let s₂ := Real.sin (v*(2:ℝ))
  have hdet : c₁*s₂-c₂*s₁ = Real.sin v := calc
    _ = Real.sin (v*2-v*1) := by dsimp [c₁,c₂,s₁,s₂]; rw [Real.sin_sub]; ring
    _ = _ := by congr 1; ring
  let C := (c₂*e 1 - c₁*e 2) / Real.sin v
  let S := (s₂*e 1 - s₁*e 2) / Real.sin v
  have h₁ : Tendsto (fun N => c₁*D N - s₁*A N) atTop (𝓝 (e 1)) := by simpa [c₁,s₁] using lim 1 (by decide)
  have h₂ : Tendsto (fun N => c₂*D N - s₂*A N) atTop (𝓝 (e 2)) := by simpa [c₂,s₂] using lim 2 (by decide)
  have hC : Tendsto A atTop (𝓝 C) := by
    have h := ((h₁.const_mul c₂).sub (h₂.const_mul c₁)).div_const (Real.sin v)
    convert h using 1
    ext N
    rw [show c₂*(c₁*D N - s₁*A N) - c₁*(c₂*D N - s₂*A N) = A N * (c₁*s₂-c₂*s₁) by ring,
      hdet, mul_div_cancel_right₀ _ hs]
  have hS : Tendsto D atTop (𝓝 S) := by
    have h := ((h₁.const_mul s₂).sub (h₂.const_mul s₁)).div_const (Real.sin v)
    convert h using 1
    ext N
    rw [show s₂*(c₁*D N - s₁*A N) - s₁*(c₂*D N - s₂*A N) = D N * (c₁*s₂-c₂*s₁) by ring,
      hdet, mul_div_cancel_right₀ _ hs]
  refine ⟨C,S, fun m hm => ?_⟩
  have he := tendsto_nhds_unique (lim m hm) ((hS.const_mul (Real.cos (v*(m:ℝ)))).sub (hC.const_mul (Real.sin (v*(m:ℝ)))))
  dsimp [e] at he
  linarith

lemma exp_mul_I_norm (z : ℂ) : ‖exp (z*I)‖ = Real.exp (-z.im) := by
  rw [norm_exp]; congr 1; simp [mul_re]

lemma cos_upper (z : ℂ) : ‖cos z‖ ≤ Real.exp |z.im| := by
  have h := norm_add_le (exp (z*I)) (exp (-z*I))
  rw [← two_cos, norm_mul] at h
  simp only [exp_mul_I_norm, neg_im, neg_neg, Complex.norm_two] at h
  linarith [Real.exp_le_exp.mpr (le_abs_self z.im), Real.exp_le_exp.mpr (neg_le_abs z.im)]

lemma sin_upper (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| := by
  have h := norm_sub_le (exp (-z*I)) (exp (z*I))
  have hh := congrArg (fun w : ℂ => ‖w‖) (two_sin z)
  simp only [norm_mul, Complex.norm_two, norm_I, mul_one] at hh
  rw [← hh] at h
  simp only [exp_mul_I_norm, neg_im, neg_neg] at h
  linarith [Real.exp_le_exp.mpr (le_abs_self z.im), Real.exp_le_exp.mpr (neg_le_abs z.im)]

lemma sin_high (z : ℂ) (hz : Real.pi ≤ |z.im|) : Real.exp |z.im| ≤ 4 * ‖sin z‖ := by
  have hh := congrArg (fun w : ℂ => ‖w‖) (two_sin z)
  simp only [norm_mul, Complex.norm_two, norm_I, mul_one] at hh
  have h := abs_norm_sub_norm_le (exp (-z*I)) (exp (z*I))
  rw [← hh] at h
  simp only [exp_mul_I_norm, neg_im, neg_neg] at h
  have h' : Real.exp |z.im| - Real.exp (-|z.im|) ≤ 2 * ‖sin z‖ := by
    rcases le_total 0 z.im with hz₁ | hz₁
    · rw [abs_of_nonneg hz₁]; exact (le_abs_self _).trans h
    · rw [abs_of_nonpos hz₁, neg_neg]; linarith [neg_le_abs (Real.exp z.im - Real.exp (-z.im))]
  have hv : Real.exp (-|z.im|) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have hw : 2 ≤ Real.exp |z.im| := by linarith [Real.add_one_le_exp |z.im|, Real.pi_gt_three]
  linarith

lemma sin_vert (z : ℂ) (k : ℕ) (hz : z.re = (k:ℝ)+1/2) :
    Real.exp (Real.pi * |z.im|) ≤ 2 * ‖sin ((Real.pi:ℂ)*z)‖ := by
  have hz' : (Real.pi:ℂ)*z = (k:ℂ)*Real.pi + (Real.pi/2:ℂ) + ((Real.pi*z.im:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp [mul_re, mul_im, hz] <;> ring
  rw [hz', add_assoc, Complex.sin_add]
  have h : sin ((k:ℂ)*Real.pi) = 0 := by exact sin_eq_zero_iff.mpr ⟨k, by simp⟩
  rw [h, zero_mul, zero_add, norm_mul]
  have h' : ‖cos ((k:ℂ)*Real.pi)‖ = 1 := by
    rcases (sin_eq_zero_iff_cos_eq.mp h) with h | h <;> simp [h]
  rw [h', one_mul, add_comm, sin_add_pi_div_two, cos_mul_I, ← ofReal_cosh, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.cosh_pos _).le, Real.cosh_eq]
  rw [show Real.pi * |z.im| = |Real.pi*z.im| by rw [abs_mul, abs_of_pos Real.pi_pos]]
  rcases le_total 0 (Real.pi*z.im) with ht | ht
  · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(Real.pi*z.im))]
  · rw [abs_of_nonpos ht]; linarith [Real.exp_pos (Real.pi*z.im)]

lemma rigidity (H : ℂ → ℂ) {C d : ℝ} (hd : 0 < d)
    (ha : ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ H z)
    (hb : ∀ z : ℂ, 0 ≤ z.re → ‖H z‖ ≤ C)
    (hc : ∀ y : ℝ, ‖H ((y:ℂ) * I)‖ ≤ C * Real.exp (-d * |y|))
    (z : ℂ) (hz : 0 < z.re) : H z = 0 := by
  let c := d / (2 * Real.pi)
  have hc₀ : 0 < c := by dsimp [c]; positivity
  have hc₁ : c * Real.pi = d / 2 := by dsimp [c]; field_simp
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb z hz.le)
  let E (t : ℝ) (w : ℂ) := exp ((t:ℂ) * w - (c:ℂ) * w * log (w+1))
  have el (t : ℝ) (w : ℂ) : ‖E t w‖ = Real.exp (t * w.re - c * w.re * Real.log ‖w+1‖ + c * w.im * (w+1).arg) := by
    dsimp [E]
    rw [norm_exp]
    congr 1
    simp [mul_re, mul_im, log_re, log_im] <;> ring
  have bound (t : ℝ) (w : ℂ) (hw : 0 ≤ w.re) : ‖E t w‖ ≤ Real.exp ((|t| + c * Real.pi) * ‖w‖) := by
    have hr : 1 ≤ ‖w+1‖ := by have h := re_le_norm (w+1); simp at h; linarith
    have harg : |(w+1).arg| ≤ Real.pi := abs_le.mpr ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
    have h₁ : t * w.re ≤ |t| * ‖w‖ := (mul_le_mul_of_nonneg_right (le_abs_self _) hw).trans
      (mul_le_mul_of_nonneg_left (re_le_norm _) (abs_nonneg _))
    have h₂ : c * w.im * (w+1).arg ≤ c * Real.pi * ‖w‖ := calc
      _ ≤ |c * w.im * (w+1).arg| := le_abs_self _
      _ = c * (|w.im| * |(w+1).arg|) := by rw [abs_mul, abs_mul, abs_of_pos hc₀, mul_assoc]
      _ ≤ c * (‖w‖ * Real.pi) := by gcongr; exact abs_im_le_norm _
      _ = _ := by ring
    rw [el]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (mul_nonneg hc₀.le hw) (Real.log_nonneg hr)]
  have uniform (t : ℝ) : ‖H z * E t z‖ ≤ C := by
    let f := fun w => H w * E t w
    have hdiff : ∀ w : ℂ, 0 ≤ w.re → DifferentiableAt ℂ f w := by
      intro w hw
      apply (ha w hw).mul
      dsimp [E]
      have hlog : DifferentiableAt ℂ log (w + 1) := by
        apply differentiableAt_log
        exact Or.inl (by simp; linarith)
      have hlog' := hlog.comp w (differentiableAt_id.add_const 1)
      apply DifferentiableAt.cexp
      exact ((differentiableAt_const _).mul differentiableAt_id).sub
        (((differentiableAt_const _).mul differentiableAt_id).mul hlog')
    have hf : DiffContOnCl ℂ f {w : ℂ | 0 < w.re} := by
      refine ⟨fun w hw => (hdiff w (show 0 < w.re from hw).le).differentiableWithinAt, ?_⟩
      intro w hw
      apply (hdiff w ?_).continuousAt.continuousWithinAt
      have hc' : closure {x : ℂ | 0 < x.re} ⊆ {x : ℂ | 0 ≤ x.re} :=
        closure_minimal (fun x hx => (show 0 < x.re from hx).le) (isClosed_le continuous_const continuous_re)
      exact hc' hw
    have hexp : ∃ k < (2:ℝ), ∃ B : ℝ, f =O[Bornology.cobounded ℂ ⊓ 𝓟 {w : ℂ | 0 < w.re}]
        fun w => Real.exp (B * ‖w‖ ^ k) := by
      refine ⟨1, by norm_num, |t| + c * Real.pi, IsBigO.of_bound C ?_⟩
      filter_upwards [eventually_inf_principal.mpr (show ∀ᶠ w : ℂ in Bornology.cobounded ℂ, w ∈ {w : ℂ | 0 < w.re} → 0 ≤ w.re from Eventually.of_forall (fun w hw => (show 0 < w.re from hw).le))] with w hw
      rw [Real.rpow_one, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul]
      exact mul_le_mul (hb w hw) (bound t w hw) (norm_nonneg _) hC
    have hreal : Tendsto (fun x : ℝ => f x) atTop (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun x : ℝ => C * Real.exp (-x))
      · have hlog : Tendsto (fun x : ℝ => Real.log (x+1)) atTop atTop :=
          Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
        filter_upwards [eventually_ge_atTop (0:ℝ), (tendsto_atTop.1 hlog) ((t+1)/c)] with x hx hlog
        rw [show f x = H x * E t x from rfl, norm_mul, el]
        simp only [ofReal_re, ofReal_im, mul_zero]
        rw [← ofReal_one, ← ofReal_add, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x+1)]
        apply mul_le_mul (hb _ (by simpa using hx)) _ (Real.exp_pos _).le hC
        apply Real.exp_le_exp.mpr
        have h := (div_le_iff₀ hc₀).mp hlog
        nlinarith [mul_nonneg hx (show 0 ≤ Real.log (x+1) * c - (t+1) by linarith)]
      · simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C
    apply PhragmenLindelof.right_half_plane_of_tendsto_zero_on_real hf hexp hreal _ hz.le
    intro y
    rw [show f ((y:ℂ)*I) = H ((y:ℂ)*I) * E t ((y:ℂ)*I) from rfl, norm_mul, el]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul,
      sub_zero, zero_add, add_zero]
    refine (mul_le_mul_of_nonneg_right (hc y) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have har : |(((y:ℂ)*I)+1).arg| ≤ Real.pi := abs_le.mpr ⟨(neg_pi_lt_arg _).le, arg_le_pi _⟩
    have hprod : c * y * (((y:ℂ)*I)+1).arg ≤ c * |y| * Real.pi := calc
      _ ≤ |c * y * (((y:ℂ)*I)+1).arg| := le_abs_self _
      _ = c * |y| * |(((y:ℂ)*I)+1).arg| := by rw [abs_mul, abs_mul, abs_of_pos hc₀]
      _ ≤ _ := by gcongr
    have hneg : -d * |y| + c*y*(((y:ℂ)*I)+1).arg ≤ 0 := by
      rw [show c * |y| * Real.pi = (c * Real.pi) * |y| by ring, hc₁] at hprod
      nlinarith [abs_nonneg y]
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) hC
  by_contra hn
  have hpos : 0 < ‖H z‖ := norm_pos_iff.mpr hn
  let t : ℝ := (Real.log (C / ‖H z‖ + 1) + c*z.re*Real.log ‖z+1‖ - c*z.im*(z+1).arg)/z.re
  have ht := uniform t
  rw [norm_mul, el] at ht
  dsimp [t] at ht
  rw [div_mul_cancel₀ _ hz.ne'] at ht
  have hrs : 0 < C / ‖H z‖ + 1 := by positivity
  rw [show Real.log (C / ‖H z‖ + 1) + c * z.re * Real.log ‖z + 1‖ - c * z.im * (z + 1).arg - c * z.re * Real.log ‖z + 1‖ + c * z.im * (z + 1).arg = Real.log (C / ‖H z‖ + 1) by ring, Real.exp_log hrs] at ht
  have heq : ‖H z‖ * (C / ‖H z‖ + 1) = C + ‖H z‖ := by field_simp
  rw [heq] at ht
  linarith

lemma div_sin (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) (hz : ∀ n : ℕ, 0 < n → f n = 0) :
    ∃ H : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ H z) ∧
      (∀ z : ℂ, sin ((Real.pi:ℂ)*z) ≠ 0 → H z = f z / sin ((Real.pi:ℂ)*z)) ∧
      (∀ z : ℂ, 0 < z.re → H z * sin ((Real.pi:ℂ)*z) = f z) := by
  let s := fun z : ℂ => sin ((Real.pi:ℂ)*z)
  let H := fun z : ℂ => if s z = 0 then deriv f z / deriv s z else f z / s z
  have hd : Differentiable ℂ s := by dsimp [s]; fun_prop
  have hsd (z : ℂ) (h : s z = 0) : deriv s z ≠ 0 := by
    have hh := ((hasDerivAt_id z).const_mul (Real.pi:ℂ)).csin
    have hc : cos ((Real.pi:ℂ)*z) ≠ 0 := by
      rcases sin_eq_zero_iff_cos_eq.mp h with hc | hc <;> simp [hc]
    rw [show deriv s z = cos ((Real.pi:ℂ)*z) * (Real.pi:ℂ) by simpa [s] using hh.deriv]
    exact mul_ne_zero hc (ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hzero (z : ℂ) (hr : 0 < z.re) (hs : s z = 0) : f z = 0 := by
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hs
    have h : z = (k:ℂ) := mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_pos.ne') (by simpa [mul_comm] using hk)
    rw [h] at hr ⊢
    have hk : 0 < k := by exact_mod_cast (show (0:ℝ) < k by simpa using hr)
    have hc : (k.toNat:ℂ) = (k:ℂ) := by exact_mod_cast Int.toNat_of_nonneg hk.le
    rw [← hc]; exact hz _ (by omega)
  refine ⟨H, ?_, fun z hs => if_neg hs, ?_⟩
  · intro z hr
    by_cases hs : s z = 0
    · let U : Set ℂ := {w | 0 < w.re}
      have hU : IsOpen U := isOpen_lt continuous_const continuous_re
      have hu : U ∈ 𝓝 z := hU.mem_nhds hr
      have hh : DifferentiableAt ℂ (fun w => dslope f z w / dslope s z w) z := by
        have hdf : DifferentiableOn ℂ f U := fun w hw => (hf w hw).differentiableWithinAt
        have hd₁ := ((Complex.differentiableOn_dslope hu).2 hdf).differentiableAt hu
        have hd₂ := ((Complex.differentiableOn_dslope hu).2 hd.differentiableOn).differentiableAt hu
        exact hd₁.div hd₂ (by simpa using hsd z hs)
      apply hh.congr_of_eventuallyEq
      have hm : ∀ᶠ w in 𝓝 z, dslope s z w ≠ 0 :=
        (continuousAt_dslope_same.mpr (hd z)).eventually_ne (by simpa using hsd z hs)
      filter_upwards [hm] with w hw
      by_cases he : w = z
      · subst w; simp [H, hs]
      · have hslope (g : ℂ → ℂ) : dslope g z w = (g w - g z)/(w-z) := by
          rw [dslope_of_ne g he, slope_def_field]
        rw [hslope s, hs, sub_zero] at hw
        have hsw : s w ≠ 0 := fun hh => hw (by simp [hh])
        rw [show H w = f w / s w from if_neg hsw, hslope f, hslope s, hs, hzero z hr hs, sub_zero, sub_zero]
        field_simp [sub_ne_zero.mpr he]
    · apply ((hf z hr).div (hd z) hs).congr_of_eventuallyEq
      filter_upwards [(hd z).continuousAt.eventually_ne hs] with w hw
      exact if_neg hw
  · intro z hr
    by_cases hs : s z = 0
    · rw [show sin ((Real.pi:ℂ)*z) = 0 from hs, mul_zero, hzero z hr hs]
    · change H z * s z = _
      rw [show H z = f z / s z from if_neg hs, div_mul_cancel₀ _ hs]

lemma carlson (f : ℂ → ℂ) {C v : ℝ} (hC : 0 ≤ C) (hv : v < Real.pi)
    (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z) (hz : ∀ n : ℕ, 0 < n → f n = 0)
    (hb : ∀ z : ℂ, 1/2 ≤ z.re → (1 ≤ |z.im| ∨ ∃ k : ℕ, z.re = (k:ℝ)+1/2) →
      ‖f z‖ ≤ C * Real.exp (v * |z.im|)) :
    ∀ z : ℂ, 1/2 < z.re → f z = 0 := by
  obtain ⟨H,hH,hq,hprod⟩ := div_sin f hf hz
  let d := Real.pi - v
  have hd : 0 < d := sub_pos.mpr hv
  have hbound (z : ℂ) (hr : 1/2 ≤ z.re) (hh : 1 ≤ |z.im| ∨ ∃ k : ℕ, z.re = (k:ℝ)+1/2) :
      ‖H z‖ ≤ 4*C*Real.exp (-d * |z.im|) := by
    have hlow : Real.exp (Real.pi * |z.im|) ≤ 4 * ‖sin ((Real.pi:ℂ)*z)‖ := by
      rcases hh with hh | ⟨k,hk⟩
      · have he : |((Real.pi:ℂ)*z).im| = Real.pi * |z.im| := by simp [mul_im,abs_mul,abs_of_pos Real.pi_pos]
        have h₁ : Real.pi ≤ |((Real.pi:ℂ)*z).im| := by rw [he]; nlinarith [Real.pi_pos]
        simpa only [he] using sin_high _ h₁
      · linarith [sin_vert z k hk, norm_nonneg (sin ((Real.pi:ℂ)*z))]
    have hs : 0 < ‖sin ((Real.pi:ℂ)*z)‖ := by linarith [Real.exp_pos (Real.pi * |z.im|)]
    rw [hq z (norm_pos_iff.mp hs), norm_div, div_le_iff₀ hs]
    calc
      _ ≤ C*Real.exp (v * |z.im|) := hb z hr hh
      _ = C * Real.exp (-d * |z.im|) * Real.exp (Real.pi * |z.im|) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [d]; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlow (show 0 ≤ C * Real.exp (-d * |z.im|) by positivity)]
  have bounded (z : ℂ) (hr : 1/2 ≤ z.re) : ‖H z‖ ≤ 4*C := by
    let k : ℕ := ⌊z.re-1/2⌋₊
    have hk₁ : (k:ℝ)+1/2 ≤ z.re := by
      have h := Nat.floor_le (show 0 ≤ z.re-1/2 by linarith)
      change (k:ℝ) ≤ z.re - 1/2 at h
      linarith
    have hk₂ : z.re ≤ (k:ℝ)+1+1/2 := by
      have h := Nat.lt_floor_add_one (z.re-1/2)
      change z.re-1/2 < (k:ℝ)+1 at h
      linarith
    let a : ℝ := (k:ℝ)+1/2
    let b : ℝ := (k:ℝ)+1+1/2
    have ha : 1/2 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hab : a < b := by dsimp [a,b]; linarith
    have hDiff : DiffContOnCl ℂ H (re ⁻¹' Ioo a b) := by
      refine ⟨fun w hw => (hH w (by have : a < w.re := hw.1; linarith)).differentiableWithinAt, ?_⟩
      intro w hw
      have hm : closure (re ⁻¹' Ioo a b) ⊆ re ⁻¹' Ici a :=
        closure_minimal (fun x hx => (show a < x.re from hx.1).le) (isClosed_Ici.preimage continuous_re)
      exact (hH w (by have : a ≤ w.re := hm hw; linarith)).continuousAt.continuousWithinAt
    have hex (w : ℂ) : Real.exp (-d * |w.im|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg w.im])
    have hBig : ∃ c < Real.pi/(b-a), ∃ B : ℝ, H =O[comap (abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
        fun w => Real.exp (B * Real.exp (c * |w.im|)) := by
      refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr hab), 0, IsBigO.of_bound (4*C) ?_⟩
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
      have hm : ∀ᶠ w in comap (abs ∘ im) atTop, 1 ≤ |(w:ℂ).im| :=
        tendsto_comap (eventually_ge_atTop (1:ℝ))
      have he : ∀ᶠ w in comap (abs ∘ im) atTop, w ∈ re ⁻¹' Ioo a b → 1 ≤ |w.im| ∧ a ≤ w.re :=
        hm.mono (fun w hw hw' => ⟨hw, (show a < w.re from hw'.1).le⟩)
      filter_upwards [eventually_inf_principal.mpr he] with w hw
      refine (hbound w (ha.trans hw.2) (Or.inl hw.1)).trans ?_
      simpa using mul_le_mul_of_nonneg_left (hex w) (show 0 ≤ 4*C by positivity)
    apply PhragmenLindelof.vertical_strip hDiff hBig _ _ hk₁ hk₂
    · intro w hw
      refine (hbound w (hw ▸ ha) (Or.inr ⟨k,hw⟩)).trans ?_
      simpa using mul_le_mul_of_nonneg_left (hex w) (show 0 ≤ 4*C by positivity)
    · intro w hw
      refine (hbound w (by rw [hw]; dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) k]) (Or.inr ⟨k+1, by simpa [b] using hw⟩)).trans ?_
      simpa using mul_le_mul_of_nonneg_left (hex w) (show 0 ≤ 4*C by positivity)
  intro z hr
  let Q := fun w : ℂ => H (w+1/2)
  have hQ : Q (z-1/2) = 0 := by
    apply rigidity Q hd (C := 4*C)
    · intro w hw
      have h₁ : 0 < (w+1/2 : ℂ).re := by norm_num; linarith
      exact (hH _ h₁).comp w (show DifferentiableAt ℂ (fun u : ℂ => u+1/2) w by fun_prop)
    · intro w hw
      apply bounded
      norm_num; linarith
    · intro y
      change ‖H (((y:ℂ)*I)+1/2)‖ ≤ _
      have hw : (((y:ℂ)*I)+1/2).re = 1/2 := by norm_num [mul_re]
      have hi : (((y:ℂ)*I)+1/2).im = y := by norm_num [mul_im]
      simpa only [hi] using hbound _ hw.ge (Or.inr ⟨0,by simpa using hw⟩)
    · norm_num; linarith
  have hzero : H z = 0 := by simpa [Q] using hQ
  rw [← hprod z (by linarith), hzero, zero_mul]

noncomputable def K (v : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  dslope (fun w : ℂ => sin ((v:ℂ) * (w-n))) (n:ℂ) z / ((v:ℂ) * (z+n))

lemma K_eq (v : ℝ) (n : ℕ) (z : ℂ) (hz : z ≠ (n:ℂ)) :
    K v n z = sin ((v:ℂ)*(z-n)) / ((v:ℂ)*(z^2-(n:ℂ)^2)) := by
  rw [K, dslope_of_ne _ hz, slope_def_field]
  simp only [sub_self, mul_zero, sin_zero, sub_zero]
  rw [div_div, show z^2-(n:ℂ)^2 = (z-n)*(z+n) by ring]
  congr 1
  ring

lemma K_diag (v : ℝ) (hv : v ≠ 0) (n : ℕ) : K v n n = 1/(2*(n:ℂ)) := by
  have h : HasDerivAt (fun w : ℂ => sin ((v:ℂ)*(w-n))) (v:ℂ) (n:ℂ) := by
    convert (((hasDerivAt_id (n:ℂ)).sub_const (n:ℂ)).const_mul (v:ℂ)).csin using 1 <;>
      simp only [id_eq, sub_self, mul_zero, cos_zero, one_mul, mul_one]
  rw [K, dslope_same, h.deriv, ← two_mul, div_mul_eq_div_div, div_self (ofReal_ne_zero.mpr hv)]

lemma K_nat (v : ℝ) (hv : v ≠ 0) (m n : ℕ) : K v n m = (kernel v m n : ℂ) := by
  by_cases hn : n = m
  · subst n
    rw [K_diag v hv, kernel, if_pos rfl]
    push_cast
    rfl
  · rw [K_eq _ _ _ (by exact_mod_cast Ne.symm hn), kernel, if_neg hn]
    simp

lemma K_diff (v : ℝ) (hv : v ≠ 0) (n : ℕ) (z : ℂ) (hz : z + (n:ℂ) ≠ 0) :
    DifferentiableAt ℂ (K v n) z := by
  unfold K
  have h : DifferentiableOn ℂ (fun w : ℂ => sin ((v:ℂ) * (w-n))) univ := by fun_prop
  have h₁ : DifferentiableAt ℂ (dslope (fun w : ℂ => sin ((v:ℂ) * (w-n))) (n:ℂ)) z :=
    ((Complex.differentiableOn_dslope (c := (n:ℂ)) univ_mem).mpr h).differentiableAt univ_mem
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => (v:ℂ)*(w+n)) z := by fun_prop
  exact h₁.div h₂ (mul_ne_zero (ofReal_ne_zero.mpr hv) hz)

lemma den_bd (z : ℂ) (n : ℕ) (h₁ : (1:ℝ)/4 ≤ ‖z - n‖) (h₂ : (1:ℝ)/4 ≤ ‖z + n‖) :
    (1 + (n : ℝ)^2) ≤ 64 * (1 + ‖z‖^2) * ‖z^2 - (n:ℂ)^2‖ := by
  have hh : ‖z^2 - (n:ℂ)^2‖ = ‖z - n‖ * ‖z + n‖ := by
    rw [show z^2 - (n:ℂ)^2 = (z-n)*(z+n) by ring, norm_mul]
  rw [hh]
  by_cases hn : (n:ℝ) ≤ 2 * ‖z‖
  · have h₃ : (n:ℝ)^2 ≤ (2 * ‖z‖)^2 := by gcongr
    have h₄ : (1:ℝ)/16 ≤ ‖z-n‖ * ‖z+n‖ := by nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂), h₁, h₂]
    have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 64 * (1 + ‖z‖^2) by positivity)
    linarith
  · have h₃ : (n:ℝ)/2 ≤ ‖z - n‖ := by
      have h := norm_sub_rev (n:ℂ) z ▸ norm_sub_norm_le (n:ℂ) z
      simp only [Complex.norm_natCast] at h
      linarith
    have h₄ : (n:ℝ)/2 ≤ ‖z + n‖ := by
      have h := norm_sub_norm_le (n:ℂ) (-z)
      simp only [Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm (n:ℂ)] at h
      linarith
    have h₅ : (n:ℝ)^2/4 ≤ ‖z - n‖ * ‖z + n‖ := by
      nlinarith [mul_le_mul h₃ h₄ (by positivity : 0 ≤ (n:ℝ)/2) (norm_nonneg _)]
    have h₆ : (1:ℝ) ≤ (n:ℝ)^2 := by
      have hn₀ : n ≠ 0 := by rintro rfl; norm_num at hn
      have h : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn₀
      nlinarith
    have h₇ : 64 * (‖z - n‖ * ‖z + n‖) ≤ 64 * (1 + ‖z‖^2) * (‖z - n‖ * ‖z + n‖) := by
      gcongr
      linarith [sq_nonneg ‖z‖]
    linarith

lemma K_bd (v : ℝ) (hv : 0 < v) (n : ℕ) (z : ℂ) (h₁ : (1:ℝ)/4 ≤ ‖z-n‖)
    (h₂ : (1:ℝ)/4 ≤ ‖z+n‖) :
    ‖K v n z‖ ≤ (64/v * (1 + ‖z‖^2) * Real.exp (v * |z.im|)) * (1+(n:ℝ)^2)⁻¹ := by
  have h₁' : z ≠ (n:ℂ) := by rintro rfl; simp at h₁; linarith
  have h₂' : z + (n:ℂ) ≠ 0 := by intro h; simp [h] at h₂; linarith
  have hd : 0 < ‖z^2 - (n:ℂ)^2‖ := by
    rw [show z^2 - (n:ℂ)^2 = (z-n)*(z+n) by ring]
    exact norm_pos_iff.mpr (mul_ne_zero (sub_ne_zero.mpr h₁') h₂')
  have hs := sin_upper ((v:ℂ)*(z-n))
  have he : |((v:ℂ)*(z-n)).im| = v * |z.im| := by simp [mul_im, abs_mul, abs_of_pos hv]
  rw [he] at hs
  rw [K_eq _ _ _ h₁', norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hv, ← div_eq_mul_inv]
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb := den_bd z n h₁ h₂
  have heq : 64 / v * (1 + ‖z‖ ^ 2) * Real.exp (v * |z.im|) * (v * ‖z ^ 2 - ↑n ^ 2‖) =
      (64 * (1 + ‖z‖ ^ 2) * ‖z ^ 2 - ↑n ^ 2‖) * Real.exp (v * |z.im|) := by
    field_simp
  rw [heq, mul_comm (Real.exp _)]
  gcongr

lemma weightSummable : Summable (fun n : ℕ => (1+((n:ℝ)+1)^2)⁻¹) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide))
  apply h.of_nonneg_of_le (fun _ => by positivity)
  intro n
  push_cast
  gcongr
  linarith

lemma tailDist (R : ℝ) (z : ℂ) (hz : ‖z‖ < R) (n : ℕ) (hn : R+1 ≤ (n:ℝ)) :
    (1:ℝ)/4 ≤ ‖z-n‖ ∧ (1:ℝ)/4 ≤ ‖z+n‖ := by
  constructor
  · have hh := norm_sub_norm_le (n:ℂ) z
    rw [norm_sub_rev, norm_natCast] at hh
    linarith
  · have hh := norm_sub_norm_le (n:ℂ) (-z)
    rw [norm_neg, norm_natCast, sub_neg_eq_add, add_comm] at hh
    linarith

noncomputable def B (v : ℝ) (b : ℕ → ℝ) (k n : ℕ) (z : ℂ) : ℂ :=
  if n+1=k then 0 else (b n:ℂ) * K v (n+1) z

lemma B_bd (v : ℝ) (hv : 0 < v) (b : ℕ → ℝ) (C : ℝ) (hC : ∀ n, |b n| ≤ C)
    (k n : ℕ) (z : ℂ) (h₁ : (1:ℝ)/4 ≤ ‖z-(↑(n+1):ℂ)‖) (h₂ : (1:ℝ)/4 ≤ ‖z+(↑(n+1):ℂ)‖) :
    ‖B v b k n z‖ ≤ (C * (64/v * (1 + ‖z‖^2) * Real.exp (v * |z.im|))) * (1+((n:ℝ)+1)^2)⁻¹ := by
  have hn : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  unfold B
  split
  · simp; positivity
  · rw [norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
    apply mul_le_mul (hC n) _ (norm_nonneg _) hn
    simpa [Nat.cast_add] using K_bd v hv (n+1) z h₁ h₂

lemma B_tail (v : ℝ) (hv : 0 < v) (b : ℕ → ℝ) (C : ℝ) (hC : ∀ n, |b n| ≤ C) (k : ℕ)
    (R : ℝ) (hR : 0 < R) (N : ℕ) (hN : R+1 ≤ (N:ℝ)) (z : ℂ) (hz : ‖z‖ < R) (n : ℕ) :
    ‖B v b k (n+N) z‖ ≤ (C * (64/v * (1 + R^2) * Real.exp (v*R))) * (1+((n:ℝ)+1)^2)⁻¹ := by
  have hn : R+1 ≤ ((n+N+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd := tailDist R z hz (n+N+1) hn
  refine (B_bd v hv b C hC k (n+N) z hd.1 hd.2).trans ?_
  have hC₀ := (abs_nonneg _).trans (hC 0)
  push_cast
  gcongr
  · exact (abs_im_le_norm _).trans hz.le
  · linarith [Nat.cast_nonneg (α := ℝ) N]

lemma B_summable (v : ℝ) (hv : 0 < v) (b : ℕ → ℝ) (C : ℝ) (hC : ∀ n, |b n| ≤ C) (k : ℕ) (z : ℂ) :
    Summable (fun n => B v b k n z) := by
  let R := ‖z‖+1
  obtain ⟨N, hN⟩ := exists_nat_ge (R+1)
  apply (summable_nat_add_iff N).mp
  apply Summable.of_norm_bounded (weightSummable.mul_left (C * (64/v * (1 + R^2) * Real.exp (v*R))))
  exact B_tail v hv b C hC k R (by dsimp [R]; positivity) N hN z (by dsimp [R]; linarith)

lemma B_diff (v : ℝ) (hv : 0 < v) (b : ℕ → ℝ) (C : ℝ) (hC : ∀ n, |b n| ≤ C) (k : ℕ) (z : ℂ)
    (hz : ∀ n : ℕ, n+1 ≠ k → z + (↑(n+1):ℂ) ≠ 0) :
    DifferentiableAt ℂ (fun w => ∑' n, B v b k n w) z := by
  let R := ‖z‖+1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (R+1)
  let U := Metric.ball (0:ℂ) R
  have hU : U ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds (by simp [R,Metric.mem_ball,dist_zero_right])
  have htail : DifferentiableOn ℂ (fun w => ∑' n, B v b k (n+N) w) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ => (C * (64/v * (1 + R^2) * Real.exp (v*R))) * (1+((n:ℝ)+1)^2)⁻¹)
      (weightSummable.mul_left _) ?_ Metric.isOpen_ball ?_
    · intro n w hw
      have hnorm : ‖w‖ < R := by simpa [U,Metric.mem_ball,dist_zero_right] using hw
      have hn : R+1 ≤ ((n+N+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hd := (tailDist R w hnorm _ hn).2
      have he : w + (↑(n+N+1):ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hd; linarith
      unfold B
      split
      · exact differentiableWithinAt_const _
      · exact ((differentiableAt_const _).mul (K_diff v hv.ne' _ _ he)).differentiableWithinAt
    · intro n w hw
      exact B_tail v hv b C hC k R hR N hN w (by simpa [U,Metric.mem_ball,dist_zero_right] using hw) n
  have hfin : DifferentiableAt ℂ (fun w => ∑ n ∈ Finset.range N, B v b k n w) z := by
    apply DifferentiableAt.fun_sum
    intro n hn
    unfold B
    split
    · exact differentiableAt_const _
    · exact (differentiableAt_const _).mul (K_diff v hv.ne' _ _ (hz n ‹_›))
  have heq : (fun w => ∑' n, B v b k n w) = fun w => (∑ n ∈ range N, B v b k n w) + ∑' n, B v b k (n+N) w := by
    funext w
    exact ((B_summable v hv b C hC k w).sum_add_tsum_nat_add N).symm
  rw [heq]
  exact hfin.add (htail.differentiableAt hU)

lemma good_dist (z : ℂ) (h : 1 ≤ |z.im| ∨ ∃ k : ℕ, z.re = (k:ℝ)+1/2) (n : ℕ) :
    (1:ℝ)/4 ≤ ‖z-(n:ℂ)‖ ∧ (1:ℝ)/4 ≤ ‖z+(n:ℂ)‖ := by
  rcases h with h | ⟨k,hk⟩
  · have h₁ := abs_im_le_norm (z-(n:ℂ))
    have h₂ := abs_im_le_norm (z+(n:ℂ))
    simp only [sub_im, add_im, natCast_im, sub_zero, add_zero] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  · have h₁ := abs_re_le_norm (z-(n:ℂ))
    have h₂ := abs_re_le_norm (z+(n:ℂ))
    simp only [sub_re, add_re, natCast_re, hk] at h₁ h₂
    constructor
    · by_cases hn : n ≤ k
      · have hh : (n:ℝ) ≤ k := by exact_mod_cast hn
        linarith [le_abs_self ((k:ℝ)+1/2-n)]
      · have hh : (k:ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
        linarith [neg_le_abs ((k:ℝ)+1/2-n)]
    · linarith [le_abs_self ((k:ℝ)+1/2+n), Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]

lemma grow (v : ℝ) (hv : 0 < v) (K R : ℂ → ℂ) (a c s M : ℝ) (hM : 0 ≤ M)
    (z : ℂ) (hz : 1/2 ≤ z.re)
    (hk : ‖K z‖ ≤ (64/v * (1+‖z‖^2) * Real.exp (v * |z.im|)))
    (hR : ‖R z‖ ≤ M * (1+‖z‖^2) * Real.exp (v * |z.im|)) :
    ‖((a:ℂ)*K z + z^2*R z - sin ((v:ℂ)*z)*(c:ℂ) + cos ((v:ℂ)*z)*(s:ℂ) - 1/z)/(z+1)^4‖ ≤
      (|a| * (128/v)+2*M+|c|+|s|+2) * Real.exp (v * |z.im|) := by
  let T := ‖z+1‖
  let E := Real.exp (v * |z.im|)
  have hT : 1 ≤ T := by have h := re_le_norm (z+1); simp at h; dsimp [T]; linarith
  have hT₂ : ‖z‖ ≤ T := by
    have h := Complex.norm_mul_self_eq_normSq z
    have h' := Complex.norm_mul_self_eq_normSq (z+1)
    simp only [normSq_apply, add_re, add_im, one_re, one_im, add_zero] at h h'
    dsimp [T]
    nlinarith [norm_nonneg z, norm_nonneg (z+1)]
  have he : 1 ≤ E := Real.one_le_exp (by positivity)
  have hpow : 1+‖z‖^2 ≤ 2*T^2 := by nlinarith [sq_nonneg (T-1), norm_nonneg z]
  have ht₄ : T^2 ≤ T^4 := by
    calc
      _ ≤ T^2*T^2 := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (T-1)])
      _ = _ := by ring
  have hone : 1 ≤ T^4 := by linarith [show (1:ℝ) ≤ T^2 by nlinarith [sq_nonneg (T-1)]]
  have hsin : ‖sin ((v:ℂ)*z)‖ ≤ E := by
    simpa [E, mul_im,abs_mul,abs_of_pos hv] using sin_upper ((v:ℂ)*z)
  have hcos : ‖cos ((v:ℂ)*z)‖ ≤ E := by
    simpa [E, mul_im,abs_mul,abs_of_pos hv] using cos_upper ((v:ℂ)*z)
  have hka : ‖(a:ℂ)*K z‖ ≤ (|a| * (128/v))*(T^4*E) := by
    rw [norm_mul,norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans ?_
    have hh : 1+‖z‖^2 ≤ 2*T^4 := by linarith
    calc
      _ ≤ |a| * (64/v * (2*T^4) * E) := by gcongr
      _ = _ := by ring
  have hRz : ‖z^2*R z‖ ≤ (2*M)*(T^4*E) := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ T^2*(M*(2*T^2)*E) := by
        apply mul_le_mul (by gcongr) _ (norm_nonneg _) (by positivity)
        exact hR.trans (by gcongr)
      _ = _ := by ring
  have hsa : ‖sin ((v:ℂ)*z)*(c:ℂ)‖ ≤ |c| * (T^4*E) := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,mul_comm]
    gcongr
    exact hsin.trans (le_mul_of_one_le_left (by positivity) hone)
  have hca : ‖cos ((v:ℂ)*z)*(s:ℂ)‖ ≤ |s| * (T^4*E) := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,mul_comm]
    gcongr
    exact hcos.trans (le_mul_of_one_le_left (by positivity) hone)
  have hza : ‖(1:ℂ)/z‖ ≤ 2*(T^4*E) := by
    rw [norm_div,norm_one]
    have h₀ := hz.trans (re_le_norm z)
    calc
      1 / ‖z‖ ≤ (2:ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
      _ ≤ _ := by have hh : 1 ≤ T^4*E := one_le_mul_of_one_le_of_one_le hone he; linarith
  rw [norm_div,norm_pow,div_le_iff₀ (show 0 < T^4 by positivity)]
  have hh := norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le hka hRz) hsa) hca) hza
  exact hh.trans (by change _ ≤ _ * E * T^4; ring_nf; rfl)

lemma zero_upper (f : ℂ → ℂ) (hd : ∀ z, 0 < re z ∨ 0 < im z → DifferentiableAt ℂ f z)
    (h : ∀ z, 1/2 < re z → f z = 0) : ∀ z, 0 < im z → f z = 0 := by
  let U : Set ℂ := {z | 0 < re z} ∪ {z | 0 < im z}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).union (isOpen_lt continuous_const continuous_im)
  have hn : IsPreconnected U := IsPreconnected.union (1+I : ℂ) (by norm_num) (by norm_num)
    (convex_halfSpace_re_gt 0).isPreconnected (convex_halfSpace_im_gt 0).isPreconnected
  have ha : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact fun z hz => (hd z hz).differentiableWithinAt
  have hf : f =ᶠ[𝓝 (1:ℂ)] fun _ => (0:ℂ) := by
    filter_upwards [(isOpen_lt (f := fun _ : ℂ => (1:ℝ)/2) continuous_const continuous_re).mem_nhds
      (show (1:ℝ)/2 < re (1:ℂ) by norm_num)] with z hz
    exact h z hz
  intro z hz
  exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hn (z₀ := 1) (Or.inl (by norm_num)) hf (Or.inr hz)

lemma eq_of_upper {f : ℂ → ℂ} (x : ℝ) (hf : ContinuousAt f (x:ℂ)) (h : ∀ z, 0 < im z → f z = 0) :
    f x = 0 := by
  let w (n : ℕ) : ℂ := (x:ℂ) + (((((n:ℝ)+1)⁻¹ : ℝ):ℂ) * I)
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hw : Tendsto w atTop (𝓝 (x:ℂ)) := by
    have hx := (continuous_ofReal.tendsto 0).comp ht
    simpa [w, Function.comp_def] using (hx.mul_const I).const_add (x:ℂ)
  have hv : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 (f x)) := by
    refine (hf.tendsto.comp hw).congr' (Eventually.of_forall fun n => ?_)
    apply h
    have hi : (w n).im = ((n:ℝ)+1)⁻¹ := by
      simp only [w, add_im, mul_im, ofReal_im, ofReal_re, I_im, I_re, zero_add, mul_one, zero_mul, add_zero]
    rw [hi]
    positivity
  exact tendsto_nhds_unique hv tendsto_const_nhds

lemma residual (v : ℝ) (hv : 0 < v) (b : ℕ → ℝ) (c s C : ℝ)
    (hC : ∀ n : ℕ, |b (n+1)/((n:ℝ)+1)^2| ≤ C)
    (hF : ∀ z, 0 < z.im → (b 0:ℂ)*K v 0 z + z^2*(∑' n, B v (fun n : ℕ => b (n+1)/((n:ℝ)+1)^2) 0 n z)-sin ((v:ℂ)*z)*(c:ℂ)+cos ((v:ℂ)*z)*(s:ℂ)-1/z = 0)
    (hvs : ∀ n : ℕ, 0 < n → Real.sin (2*v*n) ≠ 0) : ∀ n : ℕ, 0 < n → b n = 0 := by
  intro j hj
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  let J : ℂ := ((k+1:ℕ):ℂ)
  let d (n : ℕ) : ℝ := b (n+1)/((n:ℝ)+1)^2
  have hJ₀ : J ≠ 0 := by dsimp [J]; exact_mod_cast (show k+1 ≠ 0 by omega)
  have hJ₂ : -J-J ≠ 0 := by
    intro he
    have hh : (2:ℂ)*J = 0 := by linear_combination -he
    exact hJ₀ ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  let A (z : ℂ) := (b 0:ℂ)*K v 0 z + z^2*(∑' n, B v d (k+1) n z) - sin ((v:ℂ)*z)*(c:ℂ) + cos ((v:ℂ)*z)*(s:ℂ) - 1/z
  let f (z : ℂ) := (z+J)*A z + z^2*(d k:ℂ)* (sin ((v:ℂ)*(z-J))/((v:ℂ)*(z-J)))
  have hf : ContinuousAt f (-J) := by
    have ha₁ : ContinuousAt (K v 0) (-J) := (K_diff v hv.ne' 0 _ (by simpa using neg_ne_zero.mpr hJ₀)).continuousAt
    have ha₂ : ContinuousAt (fun w => ∑' n, B v d (k+1) n w) (-J) := by
      apply (B_diff v hv d C hC _ _ ?_).continuousAt
      intro n hn he
      apply hn
      have hh : ((n+1:ℕ):ℂ) = ((k+1:ℕ):ℂ) := by change _ = J; linear_combination he
      exact_mod_cast hh
    have ha : ContinuousAt A (-J) := by
      dsimp [A]
      fun_prop (disch := exact neg_ne_zero.mpr hJ₀)
    dsimp [f]
    fun_prop (disch := exact mul_ne_zero (ofReal_ne_zero.mpr hv.ne') hJ₂)
  have hfu (z : ℂ) (hz : 0 < z.im) : f z = 0 := by
    have hz₁ : z ≠ J := by intro he; subst z; simp [J] at hz
    have hz₂ : z+J ≠ 0 := by intro he; have hh := congrArg im he; simp [J] at hh; linarith
    have hsplit : ∑' n, B v d 0 n z = B v d 0 k z + ∑' n, B v d (k+1) n z := by
      rw [(B_summable v hv d C hC 0 z).tsum_eq_add_tsum_ite k]
      congr 1
      apply tsum_congr
      intro n
      by_cases h : n=k <;> simp [h, B]
    have hx := hF z hz
    change (b 0:ℂ)*K v 0 z + z^2*(∑' n, B v d 0 n z)-sin ((v:ℂ)*z)*(c:ℂ)+cos ((v:ℂ)*z)*(s:ℂ)-1/z = 0 at hx
    rw [hsplit, B, if_neg (show k+1 ≠ 0 by omega)] at hx
    have hk : (z+J)*K v (k+1) z = sin ((v:ℂ)*(z-J))/((v:ℂ)*(z-J)) := by
      rw [K_eq _ _ _ hz₁]
      change _ * (sin ((v:ℂ)*(z-J))/((v:ℂ)*(z^2-J^2))) = _
      rw [show z^2-J^2 = (z-J)*(z+J) by ring]
      field_simp
    dsimp [f,A]
    rw [← hk]
    linear_combination (z+J)*hx
  have hf₀ : f (-J) = 0 := by
    have hh : ((-((k+1:ℕ):ℝ):ℝ):ℂ) = -J := by rw [ofReal_neg, ofReal_natCast]
    rw [← hh] at hf ⊢
    exact eq_of_upper _ hf hfu
  dsimp [f] at hf₀
  simp only [neg_add_cancel, zero_mul, zero_add] at hf₀
  have hs : sin ((v:ℂ)*(-J-J)) ≠ 0 := by
    have hx := hvs (k+1) (by omega)
    have he : (v:ℂ)*(-J-J) = ((-(2*v*(k+1:ℕ)):ℝ):ℂ) := by
      simp only [ofReal_neg,ofReal_mul,ofReal_ofNat,ofReal_natCast,J]
      ring
    rw [he, ← ofReal_sin, ofReal_ne_zero, Real.sin_neg]
    exact neg_ne_zero.mpr hx
  have ho := (mul_eq_zero.mp hf₀).resolve_right (div_ne_zero hs (mul_ne_zero (ofReal_ne_zero.mpr hv.ne') hJ₂))
  have hp := (mul_eq_zero.mp ho).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hJ₀))
  exact (div_eq_zero_iff.mp (ofReal_eq_zero.mp hp)).resolve_right (by positivity)

lemma nu_spec : let v := Real.pi * (Real.sqrt 2 / 2)
    ((0 < v ∧ v < Real.pi) ∧ ∀ n : ℕ, 0 < n → Real.sin (2 * v * n) ≠ 0) := by
  dsimp only
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp := Real.pi_pos
  have hs₁ : 0 < Real.sqrt 2 := by positivity
  have hs₂ : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · simpa using mul_lt_mul_of_pos_left (show Real.sqrt 2 / 2 < 1 by linarith) hp
  · intro n hn hh
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hh
    have he : (k:ℝ) = Real.sqrt 2 * n := by
      apply mul_right_cancel₀ hp.ne'
      convert hk using 1
      ring
    have hnr : (n:ℝ) ≠ 0 := by positivity
    apply (irrational_iff_ne_rational _).mp irrational_sqrt_two k (n:ℤ) (by exact_mod_cast hn.ne')
    rw [Int.cast_natCast, eq_div_iff hnr]
    exact he.symm

lemma last (v : ℝ) (hpos : 0 < v) (hlt : v < Real.pi) (b : ℕ → ℝ)
    (hb : ∀ n : ℕ, 0 < n → b n = 0)
    (hh : ∀ m : ℕ, 0 < m → HasSum (fun n => b n * kernel v m n) (1/(m:ℝ)) (SummationFilter.conditional ℕ)) : False := by
  have eq (m : ℕ) (hm : 0 < m) : b 0 * Real.sin (v*m) / (v*(m:ℝ)^2) = 1/(m:ℝ) := by
    have h := cond (hh m hm)
    have he : ∀ N : ℕ, 1 ≤ N → (∑ i ∈ range N, b i * kernel v m i) = b 0 * kernel v m 0 := by
      intro N hN
      exact Finset.sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) (fun i _ hi => by simp [hb i (by omega)])
    have h₁ : Tendsto (fun N : ℕ => ∑ i ∈ range N, b i * kernel v m i) atTop (𝓝 (b 0 * kernel v m 0)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN => (he N hN).symm)
    have h₂ := tendsto_nhds_unique h₁ h
    simpa [kernel, if_neg (show 0 ≠ m by omega), mul_div_assoc] using h₂
  have h₁ := eq 1 (by decide)
  have h₂ := eq 2 (by decide)
  norm_num at h₁ h₂
  have h₃ := (div_eq_iff hpos.ne').mp h₁
  have h₄ := (div_eq_iff (show v*4 ≠ 0 by positivity)).mp h₂
  rw [show v*2 = 2*v by ring, Real.sin_two_mul] at h₄
  have he : Real.cos v = 1 := by nlinarith
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 0 by rfl) hlt.le hpos
  simp [he] at h

set_option maxHeartbeats 2000000 in
lemma no_solution (v : ℝ) (hv : 0 < v) (hvp : v < Real.pi)
    (hvs : ∀ n : ℕ, 0 < n → Real.sin (2*v*n) ≠ 0) (b : ℕ → ℝ)
    (h : ∀ m : ℕ, 0 < m → HasSum (fun n => b n * kernel v m n) (1/(m:ℝ)) (SummationFilter.conditional ℕ)) : False := by
  have hs : Real.sin v ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hv hvp).ne'
  obtain ⟨C,hC,hb⟩ := b_bound v hv.ne' hs b h
  let d (n : ℕ) : ℝ := b (n+1)/((n:ℝ)+1)^2
  have hB (m : ℕ) (hm : 0 < m) : Summable (fun n : ℕ => d n * kernel v m (n+1)) := by
    apply Complex.summable_ofReal.mp
    simpa [B, K_nat v hv.ne'] using B_summable v hv d C hb 0 m
  obtain ⟨a,s,has⟩ := infer_constants v hv.ne' hs b h hB
  let R (z : ℂ) := ∑' n, B v d 0 n z
  let F (z : ℂ) := (b 0:ℂ)*K v 0 z + z^2*R z - sin ((v:ℂ)*z)*(a:ℂ) + cos ((v:ℂ)*z)*(s:ℂ) - 1/z
  let f (z : ℂ) := F z/(z+1)^4
  have hd (z : ℂ) (hz : 0 < z.re ∨ 0 < z.im) : DifferentiableAt ℂ F z := by
    have hne (n : ℕ) : z+(n:ℂ) ≠ 0 := by
      intro hh
      rcases hz with hr | hi
      · have he := congrArg re hh
        simp at he
        linarith [Nat.cast_nonneg (α := ℝ) n]
      · have he := congrArg im hh
        simp at he
        linarith
    have hK := K_diff v hv.ne' 0 z (hne 0)
    have hR : DifferentiableAt ℂ R z := B_diff v hv d C hb 0 z (fun n _ => hne (n+1))
    dsimp [F]
    fun_prop (disch := simpa using hne 0)
  have hf (z : ℂ) (hz : 0 < z.re) : DifferentiableAt ℂ f z := by
    have hf₁ := hd z (Or.inl hz)
    have hn : z+1 ≠ 0 := by intro he; have hh := congrArg re he; simp at hh; linarith
    dsimp [f]
    fun_prop (disch := exact pow_ne_zero 4 hn)
  have hz (m : ℕ) (hm : 0 < m) : f m = 0 := by
    have hr := congrArg (fun x : ℝ => (x:ℂ)) (has m hm)
    have hz : F m = 0 := by
      apply sub_eq_zero.mpr
      simpa only [ofReal_add,ofReal_sub,ofReal_mul,ofReal_div,ofReal_one,ofReal_pow,ofReal_tsum,
        ofReal_natCast,ofReal_sin,ofReal_cos, R, B, Nat.add_one_ne_zero, if_false, K_nat v hv.ne', d] using hr
    simp [f,hz]
  let W : ℝ := ∑' n : ℕ, (1+((n:ℝ)+1)^2)⁻¹
  have hW : 0 ≤ W := tsum_nonneg (fun _ => by positivity)
  let M := C*(64/v)*W
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hg (z : ℂ) (hz : 1/2 ≤ z.re) (hh : 1 ≤ |z.im| ∨ ∃ k : ℕ, z.re = (k:ℝ)+1/2) :
      ‖f z‖ ≤ (|b 0| * (128/v)+2*M+|a|+|s|+2) * Real.exp (v * |z.im|) := by
    have hk := K_bd v hv 0 z (good_dist z hh 0).1 (good_dist z hh 0).2
    have hs : ‖R z‖ ≤ M*(1+‖z‖^2)*Real.exp (v * |z.im|) := by
      let q := C*(64/v*(1+‖z‖^2)*Real.exp (v * |z.im|))
      have ht := weightSummable.mul_left q
      have he (n : ℕ) : ‖B v d 0 n z‖ ≤ q * (1+((n:ℝ)+1)^2)⁻¹ :=
        B_bd v hv d C hb 0 n z (good_dist z hh (n+1)).1 (good_dist z hh (n+1)).2
      have hu := ht.of_nonneg_of_le (fun n => norm_nonneg (B v d 0 n z)) he
      calc
        ‖R z‖ ≤ ∑' n, ‖B v d 0 n z‖ := norm_tsum_le_tsum_norm hu
        _ ≤ ∑' n : ℕ, q * (1+((n:ℝ)+1)^2)⁻¹ := Summable.tsum_le_tsum he hu ht
        _ = _ := by rw [tsum_mul_left]; change q*W = _; dsimp [q,M]; ring
    exact grow v hv (K v 0) R (b 0) a s M hM z hz (by simpa using hk) hs
  have hzero : ∀ z : ℂ, 1/2 < z.re → f z = 0 := carlson f (by positivity) hvp hf hz hg
  have hup := zero_upper F hd (fun z hz => (div_eq_zero_iff.mp (hzero z hz)).resolve_right
    (pow_ne_zero 4 (by intro he; have hh := congrArg re he; simp at hh; linarith)))
  exact last v hv hvp b (residual v hv b a s C hb hup hvs) h

end OMA145154

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145154.main) := by
  intro h
  let v := Real.pi * (Real.sqrt 2 / 2)
  obtain ⟨⟨hp,hl⟩, hs⟩ := OMA145154.nu_spec
  obtain ⟨a,ha⟩ := h v (show v ≠ 0 from hp.ne')
  exact OMA145154.no_solution v hp hl hs (fun n => (-1:ℝ)^n * a n) ha