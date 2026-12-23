import OMAStatements.S_mo_138998

namespace OMA.P_mo_138998

open OMA.S_mo_138998 PowerSeries Filter Set
open scoped Topology

private def A (n : ℕ) : ℤ := (n.centralBinom : ℤ) ^ 2

private noncomputable def u (n : ℕ) : ℝ := (A n : ℝ) * (1/16 : ℝ)^n

private lemma u_nonneg (n : ℕ) : 0 ≤ u n := by
  simp only [u, A, Int.cast_pow, Int.cast_natCast]
  positivity

private lemma rec_rat (n : ℕ) :
    ((n:ℚ)+1)^2 * (A (n+1) : ℚ) = 4*(2*(n:ℚ)+1)^2*(A n : ℚ) := by
  have h : ((n:ℚ)+1) * ((n+1).centralBinom : ℚ) =
      2 * (2*(n:ℚ)+1) * (n.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  simp only [A, Int.cast_pow, Int.cast_natCast]
  linear_combination (((n:ℚ)+1) * ((n+1).centralBinom : ℚ) +
    2*(2*(n:ℚ)+1)*(n.centralBinom : ℚ)) * h

private lemma rec_real (n : ℕ) :
    4*((n:ℝ)+1)^2*u (n+1) = (2*(n:ℝ)+1)^2*u n := by
  have h : ((n:ℝ)+1)^2 * (A (n+1) : ℝ) = 4*(2*(n:ℝ)+1)^2*(A n : ℝ) := by
    exact_mod_cast rec_rat n
  simp only [u, pow_succ]
  linear_combination ((1/16:ℝ)^n/4) * h

private lemma diag : RationalDiagonal A := by
  let v : Polynomial ℚ := (Polynomial.X + 1)^2
  let b : Polynomial (Polynomial ℚ) := Polynomial.C v * (Polynomial.X + 1)^2
  let H : PowerSeries (Polynomial (Polynomial ℚ)) := mk fun n => b^n
  refine ⟨H, 1, 1 - Polynomial.X * Polynomial.C b, ?_, ?_, ?_⟩
  · simp
  · rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_X,
      Polynomial.coe_C, sub_mul, one_mul, mul_assoc]
    ext n
    cases n with
    | zero => simp [H, coeff_one]
    | succ n => simp [H, coeff_succ_X_mul, coeff_one, pow_succ, mul_comm]
  · intro n
    simp only [H, coeff_mk, b, mul_pow, ← map_pow, Polynomial.coeff_C_mul, ← pow_mul,
      Polynomial.coeff_X_add_one_pow, v, Nat.centralBinom_eq_two_mul_choose, A]
    simp [Polynomial.coeff_X_add_one_pow, sq]

private lemma coeff_theta (F : PowerSeries ℚ) (n : ℕ) : coeff n (theta F) = n * coeff n F := by
  cases n with
  | zero => simp [theta]
  | succ n => simp [theta, coeff_succ_X_mul, coeff_derivative, mul_comm]

private lemma ode :
    ∃ p q t : Polynomial ℚ, p ≠ 0 ∧ p.eval (1/16:ℚ) = 0 ∧
      (p : PowerSeries ℚ)*theta (theta (series A)) +
      (q : PowerSeries ℚ)*theta (series A) + (t : PowerSeries ℚ)*series A = 0 := by
  let F := series A
  have he : theta (theta F) = X * (C 16 * theta (theta F) + C 16 * theta F + C 4 * F) := by
    ext n
    cases n with
    | zero => simp [coeff_theta]
    | succ n =>
      rw [coeff_succ_X_mul]
      simp only [map_add, coeff_C_mul, coeff_theta, F, series, coeff_mk, Nat.cast_succ]
      linear_combination rec_rat n
  refine ⟨1 - Polynomial.X * Polynomial.C 16, -(Polynomial.X * Polynomial.C 16),
    -(Polynomial.X * Polynomial.C 4), ?_, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num at this
  · norm_num
  · simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_X,
      Polynomial.coe_C, Polynomial.coe_neg]
    change (1-X*C 16)*theta (theta F) + -(X*C 16)*theta F + -(X*C 4)*F = 0
    linear_combination he

private lemma bounds : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (n:ℝ)*u n ≤ c ∧ c ≤ ((n:ℝ)+1)*u n := by
  let lo (n : ℕ) := (n:ℝ)*u n
  let hi (n : ℕ) := ((n:ℝ)+1)*u n
  have h₁ : Monotone lo := monotone_nat_of_le_succ fun n => by
    have h := rec_real n
    change (n:ℝ)*u n ≤ ((n+1:ℕ):ℝ)*u (n+1)
    push_cast
    apply le_of_mul_le_mul_left (a := 4*((n:ℝ)+1)) _ (by positivity)
    nlinarith [u_nonneg n]
  have h₂ : Antitone hi := antitone_nat_of_succ_le fun n => by
    have h := rec_real n
    change (((n+1:ℕ):ℝ)+1)*u (n+1) ≤ ((n:ℝ)+1)*u n
    push_cast
    apply le_of_mul_le_mul_left (a := 4*((n:ℝ)+1)^2) _ (by positivity)
    nlinarith [congrArg (fun t : ℝ => ((n:ℝ)+2)*t) h, mul_nonneg (show 0 ≤ 3*(n:ℝ)+2 by positivity) (u_nonneg n)]
  have hcross (i j : ℕ) : lo i ≤ hi j :=
    calc lo i ≤ lo (max i j) := h₁ (le_max_left ..)
         _ ≤ hi (max i j) := by dsimp [lo, hi]; nlinarith [u_nonneg (max i j)]
         _ ≤ hi j := h₂ (le_max_right ..)
  have hb : BddAbove (range lo) := ⟨hi 0, by rintro _ ⟨i,rfl⟩; exact hcross i 0⟩
  let c := sSup (range lo)
  have hlow (n : ℕ) : lo n ≤ c := le_csSup hb (mem_range_self n)
  have hupp (n : ℕ) : c ≤ hi n := csSup_le (range_nonempty _) (by simpa using fun i => hcross i n)
  refine ⟨c, lt_of_lt_of_le ?_ (hlow 1), fun n => ⟨hlow n, hupp n⟩⟩
  norm_num [lo, u, A, Nat.centralBinom]

private lemma expansion :
    ∃ c d : ℝ, 0 < c ∧ Tendsto
      (fun x : ℝ => (∑' n : ℕ, (A n : ℝ) * ((1/16:ℝ) * x)^n) + c*Real.log (1-x))
      (𝓝[<] 1) (𝓝 d) := by
  obtain ⟨c,hc,hb⟩ := bounds
  let e (n : ℕ) := u n - c/n
  have he : Summable e := by
    apply ((Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left c).of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    obtain ⟨h₁,h₂⟩ := hb n
    have h₃ : u n ≤ c/n := (le_div_iff₀ hn').mpr (by linarith)
    simp only [e, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₃)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h₂ hn'.le]
  refine ⟨c, ∑' n, e n, hc, ?_⟩
  apply (Real.tendsto_tsum_powerSeries_nhdsWithin_lt he.hasSum.tendsto_sum_nat).congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx hpos
  change x < 1 at hx
  have hsmall : |x| < 1 := by rwa [abs_of_pos hpos]
  have hew : Summable (fun n => e n * x^n) :=
    he.norm.of_norm_bounded fun n => by
      rw [norm_mul, Real.norm_eq_abs (x^n), abs_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hsmall.le)
  have hlog : HasSum (fun n : ℕ => x^n/(n:ℝ)) (-Real.log (1-x)) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa using Real.hasSum_pow_div_log_of_abs_lt_one hsmall
  have ht : HasSum (fun n : ℕ => (A n : ℝ) * ((1/16:ℝ)*x)^n)
      ((∑' n, e n*x^n) + c*(-Real.log (1-x))) := by
    apply (hew.hasSum.add (hlog.mul_left c)).congr_fun
    intro n
    simp only [e, u, mul_pow]
    ring
  rw [ht.tsum_eq]
  ring

end OMA.P_mo_138998

open OMA.S_mo_138998 OMA.P_mo_138998 in
theorem OMA.solution : type_of% @OMA.S_mo_138998.main := by
  refine ⟨A, 1/16, by norm_num, diag, ⟨1, ?_⟩, ode, ?_⟩
  · intro n
    have h : (n.centralBinom : ℝ) ≤ (4:ℝ)^n := by exact_mod_cast Nat.centralBinom_le_four_pow n
    have h' : (n.centralBinom : ℝ)^2 ≤ (4^n:ℝ)^2 := by gcongr
    simp only [A, Int.cast_pow, Int.cast_natCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      abs_of_nonneg (sq_nonneg (n.centralBinom : ℝ))]
    calc (n.centralBinom : ℝ)^2 * (1/16:ℝ)^n ≤ (4^n:ℝ)^2 * (1/16:ℝ)^n := by gcongr
         _ = 1 := by rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← mul_pow]; norm_num
  · simpa using expansion

