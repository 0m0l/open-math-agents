import OMAStatements.S_mo_345872

namespace OMA.X_mo_345872

open OMA.S_mo_345872 Complex Metric Set Filter
open scoped Topology ContDiff

noncomputable section

def g (z : ℂ) := Complex.exp (-(z^2)⁻¹)
def A (n : ℕ) (z : ℂ) := (-I)^n * iteratedDeriv n g z
def term (j n : ℕ) (t x : ℂ) := A (n+j) t * x^(2*n+j) / ((2*n+j).factorial : ℂ)
def U (t x : ℂ) := ∑' n, term 0 n t x
def V (t x : ℂ) := ∑' n, term 1 n t x
def next (n : ℕ) (t x : ℂ) := A (n+1) t * x^(2*n) / ((2*n).factorial : ℂ)

theorem g_holo {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ g z := by
  unfold g
  fun_prop (disch := positivity)

theorem its {z : ℂ} (hz : z ≠ 0) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n g) z := by
  induction n with
  | zero => simpa using g_holo hz
  | succ n ih => simpa [iteratedDeriv_succ] using ih.deriv

theorem A_holo {z : ℂ} (hz : z ≠ 0) (n : ℕ) : AnalyticAt ℂ (A n) z :=
  analyticAt_const.mul (its hz n)

theorem step_t (n : ℕ) {t : ℂ} (ht : t ≠ 0) (x : ℂ) :
    HasDerivAt (fun s => term 0 n s x) (I * next n t x) t := by
  have h := ((((its ht n).differentiableAt.hasDerivAt.const_mul ((-I)^n)).mul_const
    (x^(2*n))).div_const ((2*n).factorial : ℂ))
  apply h.congr_deriv
  simp only [next, A, iteratedDeriv_succ, pow_succ]
  calc
    _ = (I * (-I)) * (((-I)^n * deriv (iteratedDeriv n g) t) * x^(2*n) / ((2*n).factorial:ℂ)) := by simp
    _ = _ := by ring

theorem mono_step (c : ℂ) (m : ℕ) (x : ℂ) :
    HasDerivAt (fun y => c*y^(m+1)/((m+1).factorial:ℂ)) (c*x^m/(m.factorial:ℂ)) x := by
  apply (((hasDerivAt_pow (m+1) x).const_mul c).div_const ((m+1).factorial:ℂ)).congr_deriv
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have h : ((m+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [show c * (((m+1:ℕ):ℂ) * x^m) = ((m+1:ℕ):ℂ)*(c*x^m) by ring]
  exact mul_div_mul_left _ _ h

theorem step_even (n : ℕ) (t x : ℂ) :
    HasDerivAt (fun y => term 0 (n+1) t y) (term 1 n t x) x := by
  simpa only [term,Nat.add_zero,show 2*(n+1)=2*n+1+1 by omega] using mono_step (A (n+1) t) (2*n+1) x

theorem step_odd (n : ℕ) (t x : ℂ) :
    HasDerivAt (fun y => term 1 n t y) (next n t x) x :=
  mono_step (A (n+1) t) (2*n) x

theorem factorial_bound (j n : ℕ) :
    ((n+j).factorial : ℝ) * (n.factorial : ℝ) ≤ ((2*n+j).factorial : ℝ) := by
  exact_mod_cast (show (n+j).factorial * n.factorial ≤ (2*n+j).factorial by
    rw [show 2*n+j=n+j+n by omega]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

def major (j n : ℕ) (C r L : ℝ) := (C*(L/r)^j) * ((L^2/r)^n / (n.factorial:ℝ))

theorem major_summable (j : ℕ) (C r L : ℝ) : Summable (fun n => major j n C r L) :=
  (Real.summable_pow_div_factorial _).mul_left _

theorem term_bound {C r L : ℝ} (hr : 0 < r) {t x : ℂ} (hx : ‖x‖ ≤ L)
    (ht : ∀ k : ℕ, ‖iteratedDeriv k g t‖ ≤ k.factorial * C / r^k) (j n : ℕ) :
    ‖term j n t x‖ ≤ major j n C r L := by
  have hL : 0 ≤ L := (norm_nonneg _).trans hx
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (ht 0)
  simp only [term,A,norm_div,norm_mul,norm_pow,norm_neg,norm_I,one_pow,one_mul,
    Complex.norm_natCast]
  have hf := factorial_bound j n
  calc
    _ ≤ (((n+j).factorial : ℝ)*C/r^(n+j)) * L^(2*n+j) / ((2*n+j).factorial:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul (ht _) (pow_le_pow_left₀ (norm_nonneg _) hx _)
        (by positivity) (by positivity)) (by positivity)
    _ = C * L^(2*n+j) / r^(n+j) * ((n+j).factorial:ℝ) / ((2*n+j).factorial:ℝ) := by ring
    _ ≤ C * L^(2*n+j) / r^(n+j) / (n.factorial:ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = (C * L^(2*n+j) / r^(n+j)) * (((n+j).factorial:ℝ)*n.factorial) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = major j n C r L := by
      simp [major, div_pow, pow_add, pow_mul]; ring

theorem wedge : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/4 ∧ ∀ w : ℂ, ‖w-1‖ ≤ 2*ρ →
    1/2 ≤ ((w^2)⁻¹).re := by
  have hc : ContinuousAt (fun w : ℂ => ((w^2)⁻¹).re) 1 := by fun_prop (disch := norm_num)
  have he : ∀ᶠ w : ℂ in 𝓝 1, 1/2 < ((w^2)⁻¹).re :=
    hc.eventually_const_lt (by norm_num)
  obtain ⟨d,hd,he⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min (d/4) (1/8), lt_min (by positivity) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro w hw
  have hm : w ∈ ball 1 d := by
    change dist w 1 < d
    rw [dist_eq_norm]
    linarith [min_le_left (d/4) (1/8:ℝ)]
  exact (he hm).le

theorem coeff_disk {ρ : ℝ} (hρ : 0 < ρ) (hsmall : ρ < 1/4)
    (hw : ∀ w : ℂ, ‖w-1‖ ≤ 2*ρ → 1/2 ≤ ((w^2)⁻¹).re)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ ball (t:ℂ) (ρ*t)) (n : ℕ) :
    ‖iteratedDeriv n g z‖ ≤ n.factorial * Real.exp (-(1/2)/t^2) / (ρ*t)^n := by
  have hr := mul_pos hρ ht
  have hdist {w : ℂ} (hh : w ∈ closedBall z (ρ*t)) : ‖w-(t:ℂ)‖ ≤ 2*ρ*t := by
    have htri := dist_triangle w z (t : ℂ)
    rw [← dist_eq_norm]
    linarith [show dist w z ≤ ρ*t from hh, show dist z (t:ℂ) < ρ*t from hz]
  have hn {w : ℂ} (hh : w ∈ closedBall z (ρ*t)) : w ≠ 0 := by
    rintro rfl
    have hb := hdist hh
    simp [Real.norm_eq_abs, abs_of_pos ht] at hb
    nlinarith [mul_pos (show 0 < 1-2*ρ by linarith) ht]
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    ((show DifferentiableOn ℂ g {0}ᶜ from fun w h => (g_holo h).differentiableAt.differentiableWithinAt).diffContOnCl_ball
      (fun w h => hn h))
  intro w hh
  have hb := hdist (sphere_subset_closedBall hh)
  have hw' : ‖w/(t:ℂ)-1‖ ≤ 2*ρ := by
    rw [div_sub_one (by exact_mod_cast ht.ne'), norm_div]
    simp only [norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr hb
  have hs := hw _ hw'
  have he : (((w/(t:ℂ))^2)⁻¹).re = t^2 * ((w^2)⁻¹).re := by
    rw [div_pow,inv_div,div_eq_mul_inv, ← ofReal_pow, re_ofReal_mul]
  rw [g,norm_exp,neg_re,Real.exp_le_exp]
  rw [he] at hs
  have h := (div_le_iff₀ (sq_pos_of_pos ht)).mpr (by linarith : 1/2 ≤ ((w^2)⁻¹).re * t^2)
  simpa [neg_div] using neg_le_neg h

theorem local_coeff {t : ℝ} (ht : 0 < t) : ∃ r C : ℝ, 0 < r ∧
    ∀ z ∈ ball (t:ℂ) r, z ≠ 0 ∧ ∀ n : ℕ, ‖iteratedDeriv n g z‖ ≤ n.factorial*C/r^n := by
  obtain ⟨ρ,hρ,hsmall,hw⟩ := wedge
  refine ⟨ρ*t, _, mul_pos hρ ht, fun z hz => ⟨?_, coeff_disk hρ hsmall hw ht hz⟩⟩
  rintro rfl
  change dist 0 (t:ℂ) < ρ*t at hz
  simp [Real.norm_eq_abs,abs_of_pos ht] at hz
  nlinarith [mul_pos (show 0 < 1-ρ by linarith) ht]

theorem space_calc (j : ℕ) {t : ℝ} (ht : 0 < t) (x : ℂ) :
    DifferentiableAt ℂ (fun w => ∑' n, term j n t w) x ∧
    HasSum (fun n => deriv (fun w => term j n t w) x) (deriv (fun w => ∑' n, term j n t w) x) := by
  obtain ⟨r,C,hr,hc⟩ := local_coeff ht
  let L := ‖x‖+1
  have hx : x ∈ ball (0:ℂ) L := by simp [L,mem_ball]
  have hd (n : ℕ) : DifferentiableOn ℂ (fun w => term j n t w) (ball (0:ℂ) L) := by
    intro w _
    unfold term
    fun_prop
  have hm (n : ℕ) (w : ℂ) (hw : w ∈ ball (0:ℂ) L) :
      ‖term j n t w‖ ≤ major j n C r L :=
    term_bound hr (le_of_lt (by simpa [mem_ball] using hw)) (hc _ (mem_ball_self hr)).2 j n
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm (major_summable j C r L) hd isOpen_ball hm).differentiableAt
    (isOpen_ball.mem_nhds hx),
    Complex.hasSum_deriv_of_summable_norm (major_summable j C r L) hd isOpen_ball hm hx⟩

theorem deriv_x {t : ℝ} (ht : 0 < t) (x : ℂ) : HasDerivAt (U t) (V t x) x := by
  obtain ⟨hd,hh⟩ := space_calc 0 ht x
  have hzero : deriv (fun w => term 0 0 (t:ℂ) w) x = 0 := by simp [term]
  rw [← hasSum_nat_add_iff' 1] at hh
  simp only [Finset.sum_range_one,hzero,sub_zero, (step_even _ _ _).deriv] at hh
  exact hd.hasDerivAt.congr_deriv hh.tsum_eq.symm

theorem deriv_xx {t : ℝ} (ht : 0 < t) (x : ℂ) :
    HasDerivAt (V t) (∑' n, next n t x) x := by
  obtain ⟨hd,hh⟩ := space_calc 1 ht x
  simp only [(step_odd _ _ _).deriv] at hh
  exact hd.hasDerivAt.congr_deriv hh.tsum_eq.symm

theorem deriv_t {t : ℝ} (ht : 0 < t) (x : ℂ) :
    HasDerivAt (fun z => U z x) (I * ∑' n, next n t x) (t:ℂ) := by
  obtain ⟨r,C,hr,hc⟩ := local_coeff ht
  have hd (n : ℕ) : DifferentiableOn ℂ (fun z => term 0 n z x) (ball (t:ℂ) r) :=
    fun z hz => (step_t _ (hc z hz).1 _).differentiableAt.differentiableWithinAt
  have hm (n : ℕ) (z : ℂ) (hz : z ∈ ball (t:ℂ) r) :
      ‖term 0 n z x‖ ≤ major 0 n C r ‖x‖ := term_bound hr le_rfl (hc z hz).2 _ _
  have h := (Complex.differentiableOn_tsum_of_summable_norm (major_summable 0 C r ‖x‖) hd isOpen_ball hm).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hs := Complex.hasSum_deriv_of_summable_norm (major_summable 0 C r ‖x‖) hd isOpen_ball hm (mem_ball_self hr)
  simp only [(step_t _ (show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne') _).deriv] at hs
  apply h.hasDerivAt.congr_deriv
  rw [← hs.tsum_eq, tsum_mul_left]

theorem joint {t : ℝ} (ht : 0 < t) (x : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ => U p.1 p.2) ((t:ℂ),x) := by
  obtain ⟨r,C,hr,hc⟩ := local_coeff ht
  let L := ‖x‖+1
  let S := ball (t:ℂ) r ×ˢ ball (0:ℂ) L
  have hx : ((t:ℂ),x) ∈ S := ⟨mem_ball_self hr, by simp [mem_ball,L]⟩
  have hm (n : ℕ) (p : ℂ × ℂ) (hp : p ∈ S) :
      ‖term 0 n p.1 p.2‖ ≤ major 0 n C r L :=
    term_bound hr (le_of_lt (by simpa [mem_ball] using hp.2)) (hc _ hp.1).2 _ _
  apply ContinuousOn.continuousAt (s := S) _ ((isOpen_ball.prod isOpen_ball).mem_nhds hx)
  apply (tendstoUniformlyOn_tsum (major_summable 0 C r L) hm).continuousOn
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro s
  apply continuousOn_finsetSum
  intro n _
  apply ContinuousOn.div_const
  apply ContinuousOn.mul
  · intro z hz
    exact ((A_holo (hc _ hz.1).1 _).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
  · exact continuous_snd.continuousOn.pow _

theorem norm_U {ρ : ℝ} (hρ : 0 < ρ) (hsmall : ρ < 1/4)
    (hw : ∀ w : ℂ, ‖w-1‖ ≤ 2*ρ → 1/2 ≤ ((w^2)⁻¹).re)
    {t : ℝ} (ht : 0 < t) (x : ℂ) :
    ‖U t x‖ ≤ Real.exp (-(1/2)/t^2 + ‖x‖^2/(ρ*t)) := by
  let C := Real.exp (-(1/2)/t^2)
  let r := ρ*t
  have hr : 0 < r := mul_pos hρ ht
  have hb (n : ℕ) : ‖term 0 n t x‖ ≤ major 0 n C r ‖x‖ :=
    term_bound hr le_rfl (coeff_disk hρ hsmall hw ht (mem_ball_self hr)) _ _
  have hs := major_summable 0 C r ‖x‖
  have hsum : Summable (fun n => ‖term 0 n t x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs
  calc
    ‖U t x‖ ≤ ∑' n, ‖term 0 n t x‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n, major 0 n C r ‖x‖ := hsum.tsum_le_tsum hb hs
    _ = _ := by
      simp only [major,pow_zero,mul_one,tsum_mul_left,Real.exp_add, C,r]
      congr 1
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]

theorem small_bound (L : ℝ) (hL : 0 < L) : ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ,
    0 < t → t < d → ∀ x : ℂ, ‖x‖ ≤ L → ‖U t x‖ ≤ t := by
  obtain ⟨ρ,hρ,hs,hw⟩ := wedge
  have hK : 0 < L^2/ρ+1 := by positivity
  refine ⟨(1/2)/(L^2/ρ+1), by positivity, ?_⟩
  intro t ht hd x hx
  have hk := (lt_div_iff₀ hK).mp hd
  have he : -(1/2)/t^2 + ‖x‖^2/(ρ*t) ≤ -(1/t) := by
    calc
      _ ≤ -(1/2)/t^2 + L^2/(ρ*t) := by gcongr
      _ = (-(1/2)+t*(L^2/ρ))/t^2 := by field_simp <;> ring
      _ ≤ -t/t^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = _ := by field_simp
  refine (norm_U hρ hs hw ht x).trans ((Real.exp_le_exp.mpr he).trans ?_)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) ht]
  linarith [Real.add_one_le_exp (1/t), show t⁻¹ = 1/t by ring]

def val (t x : ℝ) : ℂ := if 0 < t then U t x else 0

theorem val_cont {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : ContinuousAt (Function.uncurry val) (t,x) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨d,hd,hb⟩ := small_bound (|x|+1) (by positivity)
    refine ⟨min d (min ε 1), lt_min hd (lt_min hε (by norm_num)), ?_⟩
    intro y hy
    rw [Prod.dist_eq, max_lt_iff] at hy
    have ht' : |y.1| < min d (min ε 1) := by simpa [Real.dist_eq] using hy.1
    have hx' : |y.2-x| < 1 := (show |y.2-x| < min d (min ε 1) from hy.2).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))
    simp only [Function.uncurry_apply_pair,val,lt_irrefl,if_false,dist_zero_right]
    change ‖if 0 < y.1 then U y.1 y.2 else 0‖ < ε
    split_ifs with ht
    · have hxB : ‖(y.2:ℂ)‖ ≤ |x|+1 := by
        simp only [norm_real, Real.norm_eq_abs]
        have h := abs_add_le (y.2-x) x
        rw [sub_add_cancel] at h
        linarith
      have htB : y.1 < min d (min ε 1) := (le_abs_self _).trans_lt ht'
      exact (hb y.1 ht (htB.trans_le (min_le_left _ _)) _ hxB).trans_lt
        (htB.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    · simpa using hε
  · have hs := (joint h (x:ℂ)).comp (f := fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (show ContinuousAt (fun p : ℝ × ℝ => ((p.1:ℂ),(p.2:ℂ))) (t,x) by fun_prop)
    apply hs.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_const_lt h] with p hp
    change val p.1 p.2 = U p.1 p.2
    simp [val,hp]

def sol (t : ℝ) (x : E 3) := val t (x 0)

theorem lap_sol {t : ℝ} (ht : 0 < t) (x : E 3) :
    lap (sol t) x = ∑' n, next n t (x 0) := by
  have h1 : deriv (fun s : ℝ => U t s) = fun s : ℝ => V t s := by
    funext s
    exact (deriv_x ht (s:ℂ)).comp_ofReal.deriv
  have h2 : deriv (deriv (fun s : ℝ => U t s)) (x 0) = ∑' n, next n t (x 0) := by
    rw [h1]
    exact (deriv_xx ht (x 0 : ℂ)).comp_ofReal.deriv
  unfold lap
  rw [Finset.sum_eq_single 0]
  · simpa [sol,val,ht] using h2
  · intro i _ hi
    simp [sol,val,ht,Function.update_of_ne (Ne.symm hi)]
  · simp

theorem solves : Solves sol (0 : SchwartzMap (E 3) ℂ) := by
  refine ⟨?_,fun x => by simp [sol,val],?_⟩
  · intro p hp
    have hc := (val_cont hp.1 (p.2 0)).comp (f := fun q : ℝ × E 3 => (q.1,q.2 0)) (show ContinuousAt
      (fun q : ℝ × E 3 => (q.1,q.2 0)) p by fun_prop)
    exact hc.continuousWithinAt
  intro t ht
  constructor
  · have hd : Differentiable ℂ (U (t:ℂ)) := fun z => (deriv_x ht z).differentiableAt
    have hc : ContDiff ℝ 2 (U (t:ℂ)) := (hd.contDiff (n := 2)).restrict_scalars ℝ
    change ContDiff ℝ 2 (fun x : E 3 => val t (x 0))
    simpa [val,ht,Function.comp_def] using hc.comp (Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ 2 (fun x : E 3 => x 0) by fun_prop))
  · intro x
    rw [lap_sol ht]
    apply (deriv_t ht (x 0 : ℂ)).comp_ofReal.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [sol,val,hs]

theorem nonzero : sol 1 0 ≠ 0 := by
  have h : U 1 0 = g 1 := by
    rw [U,tsum_eq_single 0]
    · simp [term,A]
    · intro n hn
      have : 2*n ≠ 0 := by omega
      simp [term,this]
  simpa [sol,val,h,g] using Complex.exp_ne_zero (-(1^2 : ℂ)⁻¹)

end
end OMA.X_mo_345872

open OMA.S_mo_345872 OMA.X_mo_345872 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345872.main) := by
  intro claim
  have hz : Solves (fun _ _ => 0) (0 : SchwartzMap (E 3) ℂ) := by
    refine ⟨continuousOn_const,fun _ => rfl,fun _ _ => ⟨contDiff_const,fun x => ?_⟩⟩
    simpa [lap] using hasDerivAt_const (x := (by assumption : ℝ)) (0:ℂ)
  have hh := congrFun (claim 3 (by decide) 0 sol _ solves hz 1 (by norm_num)) 0
  exact nonzero hh

