import OMAStatements.S_mo_452987

open OMA.S_mo_452987
open Filter Topology

namespace OMA.P_mo_452987

lemma trigBound (z : ℂ) :
    ‖Complex.cos z‖ ≤ Real.exp ‖z‖ ∧ ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h₁ : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa [norm_mul] using Complex.norm_exp_le_exp_norm (z * Complex.I)
  have h₂ : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ := by
    simpa [norm_mul] using Complex.norm_exp_le_exp_norm (-z * Complex.I)
  constructor
  · have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
    rw [← Complex.two_cos, norm_mul, Complex.norm_two] at h
    linarith
  · have h := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
    have he : ‖2 * Complex.sin z‖ = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ := by
      rw [Complex.two_sin, norm_mul, Complex.norm_I, mul_one]
    rw [norm_mul, Complex.norm_two] at he
    linarith

lemma angleBound (v : ℂ) (M : ℝ) (hv : ‖v‖ ≤ M) (n : ℕ) :
    ‖Complex.cos (angle v n)‖ ≤ Real.exp (2*M)^(n+1) ∧
    ‖Complex.sin (angle v n)‖ ≤ Real.exp (2*M)^(n+1) := by
  have h : Real.exp ‖angle v n‖ ≤ Real.exp (2*M)^(n+1) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    simp only [angle, norm_mul, Complex.norm_two, Complex.norm_natCast]
    calc
      2 * ((n+1 : ℕ) : ℝ) * ‖v‖ ≤ 2 * ((n+1 : ℕ) : ℝ) * M := by gcongr
      _ = _ := by ring
  exact ⟨(trigBound _).1.trans h, (trigBound _).2.trans h⟩

noncomputable def major (r M : ℝ) (n : ℕ) : ℝ :=
  (2 * ((n : ℝ)+1)^2) * r^(exponent n - 1) * Real.exp (2*M)^(n+1)

lemma majorSummable {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (M : ℝ) :
    Summable (major r M) := by
  let a := Real.exp (2*M)
  have ha : 0 < a := Real.exp_pos _
  have hg : Summable (fun n : ℕ => (n : ℝ)^2 * (1/2 : ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
  have hs := ((summable_nat_add_iff 1).2 hg).mul_left (4*a)
  apply hs.of_norm_bounded_eventually_nat
  have ht : Tendsto (fun n : ℕ => r^n * a) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const a
  filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < 1/2 by norm_num)] with n hn
  have hi : n*n ≤ exponent n - 1 := by
    rw [exponent, show (n+1)^2 = n*n + 2*n + 1 by ring]
    omega
  have hp : r^(exponent n-1) ≤ (r^n)^n := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hr hr'.le hi
  have hq : (r^n*a)^n ≤ (1/2 : ℝ)^n :=
    pow_le_pow_left₀ (by positivity) hn.le _
  simp only [major, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤
    2 * ((n : ℝ)+1)^2 * r^(exponent n-1) * Real.exp (2*M)^(n+1) by positivity)]
  change 2 * ((n : ℝ)+1)^2 * r^(exponent n-1) * a^(n+1) ≤
    (4*a) * (((n+1 : ℕ) : ℝ)^2 * (1/2 : ℝ)^(n+1))
  calc
    _ ≤ 2 * ((n : ℝ)+1)^2 * (r^n)^n * a^(n+1) := by gcongr
    _ = 2 * ((n : ℝ)+1)^2 * a * (r^n*a)^n := by rw [mul_pow, pow_succ a]; ring
    _ ≤ 2 * ((n : ℝ)+1)^2 * a * (1/2 : ℝ)^n := by gcongr
    _ = _ := by push_cast; rw [pow_succ (1/2 : ℝ)]; ring

lemma termBounds (v q : ℂ) (r M : ℝ) (hr : ‖q‖ ≤ r) (hr' : r ≤ 1)
    (hv : ‖v‖ ≤ M) (n : ℕ) :
    ‖thetaTerm v q n‖ ≤ major r M n ∧
    ‖vTerm v q n‖ ≤ major r M n ∧
    ‖qTerm v q n‖ ≤ major r M n := by
  have hr₀ := (norm_nonneg q).trans hr
  have hp : ‖q‖^(exponent n) ≤ r^(exponent n-1) :=
    (pow_le_pow_left₀ (norm_nonneg q) hr _).trans
      (pow_le_pow_of_le_one hr₀ hr' (Nat.sub_le _ _))
  have hp' : ‖q‖^(exponent n-1) ≤ r^(exponent n-1) :=
    pow_le_pow_left₀ (norm_nonneg q) hr _
  have h := angleBound v M hv n
  have hn : 1 ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁ : 1 ≤ 2*((n : ℝ)+1)^2 := by nlinarith
  have h₂ : 2*((n : ℝ)+1) ≤ 2*((n : ℝ)+1)^2 := by nlinarith
  have h₃ : (exponent n : ℝ) ≤ 2*((n : ℝ)+1)^2 := by
    simp [exponent]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [thetaTerm, norm_mul, norm_pow, major]
    calc
      _ ≤ r^(exponent n-1) * Real.exp (2*M)^(n+1) := by gcongr <;> exact h.1
      _ ≤ _ := by gcongr; exact le_mul_of_one_le_left (by positivity) h₁
  · simp only [vTerm, norm_mul, norm_neg, Complex.norm_two, Complex.norm_natCast, norm_pow,
      major]
    push_cast
    have hs := h.2
    gcongr
  · simp only [qTerm, norm_mul, Complex.norm_natCast, norm_pow, major]
    have hc := h.1
    gcongr

lemma vDeriv (q w : ℂ) (n : ℕ) : HasDerivAt (fun v => thetaTerm v q n) (vTerm w q n) w := by
  have h := ((hasDerivAt_const_mul (x := w) (2*((n+1 : ℕ) : ℂ))).ccos).const_mul
    (q^exponent n)
  have he : vTerm w q n = q^exponent n * (-Complex.sin (angle w n) * (2*((n+1 : ℕ) : ℂ))) := by
    unfold vTerm
    ring
  rw [he]
  exact h

lemma qDeriv (v w : ℂ) (n : ℕ) : HasDerivAt (thetaTerm v · n) (qTerm v w n) w := by
  exact (hasDerivAt_pow (exponent n) w).mul_const _

end OMA.P_mo_452987

open OMA.P_mo_452987

theorem OMA.solution : type_of% @OMA.S_mo_452987.main := by
  intro v q C hq hC
  obtain ⟨r, hr, hr'⟩ := exists_between hq
  have hr₀ : 0 ≤ r := (norm_nonneg q).trans hr.le
  let M := ‖v‖+1
  have hv : ‖v‖ < M := by dsimp [M]; linarith
  have hs := majorSummable hr₀ hr' M
  have hb n := termBounds v q r M hr.le hr'.le hv.le n
  have st : Summable (fun n => ‖thetaTerm v q n‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hb n).1)
  have sv : Summable (fun n => ‖vTerm v q n‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hb n).2.1)
  have sq : Summable (fun n => ‖qTerm v q n‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hb n).2.2)
  have hvb : v ∈ Metric.ball (0 : ℂ) M := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hqb : q ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hr
  have dv := hasDerivAt_tsum_of_isPreconnected (g := fun n w => thetaTerm w q n)
    (g' := fun n w => vTerm w q n) hs Metric.isOpen_ball (convex_ball (0 : ℂ) M).isPreconnected
    (fun n w _ => vDeriv q w n)
    (fun n w hw => (termBounds w q r M hr.le hr'.le
      (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)) n).2.1)
    hvb st.of_norm hvb
  have dq := hasDerivAt_tsum_of_isPreconnected (g := fun n w => thetaTerm v w n)
    (g' := fun n w => qTerm v w n) hs Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n w _ => qDeriv v w n)
    (fun n w hw => (termBounds v w r M
      (le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)) hr'.le hv.le n).2.2)
    hqb st.of_norm hqb
  have ev : deriv (fun w => theta w q) v = 2 * ∑' n, vTerm v q n :=
    ((dv.const_mul 2).const_add 1).deriv
  have eq : deriv (theta v) q = 2 * ∑' n, qTerm v q n :=
    ((dq.const_mul 2).const_add 1).deriv
  exact ⟨st, sv, sq, by rw [ev], by rw [eq], by rw [ev, eq]⟩
