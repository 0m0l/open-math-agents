import OMAStatements.S_mo_495062

open Polynomial MeasureTheory ProbabilityTheory Real

private theorem hermDeriv (n : ℕ) :
    derivative (hermite (n+1)) = C ((n:ℤ)+1) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n+1), map_sub, derivative_mul, derivative_X, one_mul, ih,
      derivative_mul, derivative_C, zero_mul, zero_add]
    push_cast
    simp only [map_add, map_one, map_natCast]
    linear_combination ((n : Polynomial ℤ)+1) * (hermite_succ n).symm

private theorem hermBound (y : ℝ) (N : ℕ) :
    ∀ n ≤ N, |aeval y (hermite n)| ≤ (|y| + √((N:ℝ)+1))^n := by
  let s := √((N:ℝ)+1)
  let t := |y|+s
  have hs : s^2 = (N:ℝ)+1 := sq_sqrt (by positivity)
  have st : 0 ≤ s := sqrt_nonneg _
  have tt : 0 ≤ t := add_nonneg (abs_nonneg _) st
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    intro hn
    have hn' : (n:ℝ)+1 ≤ (N:ℝ)+1 := by exact_mod_cast (show n+1 ≤ N+1 by omega)
    rw [hermite_succ (n+1), hermDeriv]
    simp only [map_sub,map_mul,aeval_X,aeval_C,map_add,map_natCast,map_one]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
    calc
      _ ≤ |y| * t^(n+1)+((n:ℝ)+1)*t^n := by
        gcongr
        · exact h₁ (by omega)
        · exact h₀ (by omega)
      _ = (|y| * t+((n:ℝ)+1))*t^n := by ring
      _ ≤ t^2*t^n := mul_le_mul_of_nonneg_right
        (by dsimp only [t]; nlinarith [mul_nonneg (abs_nonneg y) st]) (pow_nonneg tt _)
      _ = _ := by ring

private theorem absorbExp (a q : ℝ) (hq : 0 < q) (n : ℕ) :
    exp (a*n) ≤ exp (exp (a/q)*q) * (n.factorial:ℝ)^q := by
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have h := (div_le_iff₀ hf).mp (pow_div_factorial_le_exp _ (exp_pos (a/q)).le n)
  have b := rpow_le_rpow (by positivity) h hq.le
  rw [mul_rpow (exp_pos _).le hf.le, ← exp_mul, ← rpow_natCast_mul (exp_pos _).le, ← exp_mul] at b
  convert b using 2
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_495062.main := by
  intro σ hσ
  let p := 2/σ^2
  let q := 1-p/2
  have sp : 0 < σ := by linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by
    dsimp [q,p]
    rw [sub_pos, div_lt_iff₀ (by norm_num : (0:ℝ)<2), div_lt_iff₀ (by positivity)]
    nlinarith
  have P : p*σ^2=2 := by dsimp [p]; field_simp
  refine ⟨2*exp (3*p/2)*exp (exp ((3*p/2)/q)*q), fun n => ?_⟩
  let s := √((n:ℝ)+1)
  let c := p*s*σ
  let B := (n.factorial:ℝ)^(p/2) * exp (p*(n+1)/2)
  have s0 : 0 < s := by dsimp [s]; positivity
  have S : s^2 = (n:ℝ)+1 := sq_sqrt (by positivity)
  have F : 0 < (n.factorial:ℝ) := by positivity
  have b0 : 0 ≤ B := by dsimp [B]; positivity
  have sn : (s^n)^p ≤ B := by
    have h := (div_le_iff₀ F).mp (pow_div_factorial_le_exp ((n:ℝ)+1) (by positivity) n)
    rw [← S, ← pow_mul, Nat.mul_comm, pow_mul] at h
    have h' := rpow_le_rpow (sq_nonneg (s^n)) h (by positivity : 0 ≤ p/2)
    rw [← rpow_natCast_mul (pow_nonneg s0.le _), mul_rpow (exp_pos _).le F.le, ← exp_mul] at h'
    rw [S, show ((n:ℝ)+1)*(p/2) = p*(n+1)/2 by ring] at h'
    simpa [B, mul_comm, show (2:ℝ)*(p/2)=p by ring] using h'
  let majorant (x : ℝ) := B*(exp (c*x)+exp (-c*x))
  have bound (x : ℝ) : |aeval (σ*x) (hermite n)|^p ≤ majorant x := by
    have h := hermBound (σ*x) n n le_rfl
    have e : |σ*x|+s ≤ s*exp (|σ*x|/s) := by
      have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (|σ*x|/s)) s0.le
      have E : s*(|σ*x|/s+1) = |σ*x|+s := by field_simp [s0.ne']
      rwa [E] at hh
    have h' := rpow_le_rpow (abs_nonneg _) (h.trans (pow_le_pow_left₀ (by positivity) e _)) hp.le
    rw [mul_pow, ← exp_nat_mul, mul_rpow (pow_nonneg s0.le _) (exp_pos _).le, ← exp_mul] at h'
    have hc : (n:ℝ)*(|σ*x|/s)*p ≤ c*|x| := by
      rw [abs_mul, abs_of_pos sp]
      calc
        _ = ((n:ℝ)*(p*σ*|x|))/s := by ring
        _ ≤ _ := by
          apply (div_le_iff₀ s0).2
          dsimp only [c]
          rw [show p*s*σ*|x| * s = p*σ*|x| * s^2 by ring, S]
          nlinarith [mul_nonneg (mul_nonneg hp.le sp.le) (abs_nonneg x)]
    apply h'.trans
    exact (mul_le_mul sn (exp_le_exp.mpr hc) (exp_pos _).le b0).trans
      (mul_le_mul_of_nonneg_left (by
        rcases le_or_gt 0 x with hx|hx
        · rw [abs_of_nonneg hx]; linarith [exp_pos (-c*x)]
        · rw [abs_of_neg hx, mul_neg, ← neg_mul]; linarith [exp_pos (c*x)]) b0)
  have i (t : ℝ) := integrable_exp_mul_gaussianReal (μ:=0) (v:=1) t
  have M : Integrable majorant (gaussianReal 0 1) := ((i c).add (i (-c))).const_mul B
  have C : Continuous (fun x : ℝ => |aeval (σ*x) (hermite n)|^p) :=
    (((hermite n).continuous_aeval.comp (continuous_const.mul continuous_id)).abs.rpow_const
      (fun _ => Or.inr hp.le))
  have I := M.mono' C.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)] using bound x)
  refine ⟨I, (integral_mono I M bound).trans ?_⟩
  have G (t : ℝ) : (∫ x, exp (t*x) ∂gaussianReal 0 1) = exp (t^2/2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ:=0) (v:=1)) t
  simp only [majorant, integral_const_mul]
  rw [integral_add (i c) (i (-c)), G, G, neg_sq]
  have hc : c^2/2 = p*(n+1) := by
    dsimp [c]; rw [← S]; linear_combination (p*s^2/2)*P
  rw [hc]
  have H := absorbExp (3*p/2) q hq n
  have A : (n.factorial:ℝ)^(p/2)*(n.factorial:ℝ)^q = n.factorial := by
    rw [← rpow_add F, show p/2+q=1 by dsimp [q]; ring, rpow_one]
  calc
    _ = (2*exp (3*p/2))*((n.factorial:ℝ)^(p/2)*exp (3*p/2*n)) := by
      dsimp [B]
      rw [show 3*p/2*n = p*(n+1)/2+p*(n+1)-3*p/2 by ring, exp_sub, exp_add]
      field_simp
      ring
    _ ≤ _ := by
      conv_rhs => rw [← A]
      linear_combination (2*exp (3*p/2)*(n.factorial:ℝ)^(p/2))*H
