import OMAStatements.S_mo_326000

-- Credit: @saphitv
open Polynomial MeasureTheory OMA.S_mo_326000

-- The ratio of consecutive even coefficients gives the differential equation.
private lemma amplitude_succ_relation (σ : ℝ) (k j : ℕ) :
    amplitude σ k (j+1) * (2*(j:ℝ)+2) * (2*j+1) =
      -4*((k:ℝ)-j)*(k+σ+1/2+j)*amplitude σ k j := by
  by_cases hj : j ≤ k
  · have hbin : (k.choose (j+1) : ℝ) * (j+1) =
        (k.choose j : ℝ) * ((k:ℝ)-j) := by
      exact_mod_cast (show (k.choose (j+1) : ℝ) * ((j+1:ℕ):ℝ) =
          (k.choose j : ℝ) * ((k-j:ℕ):ℝ) by exact_mod_cast Nat.choose_succ_right_eq k j)
    have hden := (ascPochhammer_pos j (1/2:ℝ) (by norm_num)).ne'
    have hlin : (1/2:ℝ)+j ≠ 0 := by positivity
    simp only [amplitude, ascPochhammer_succ_eval, pow_succ]
    rw [(eq_div_iff (by positivity : (j:ℝ)+1 ≠ 0)).2 hbin]
    field_simp [hden, hlin]
    ring
  · have h0 := Nat.choose_eq_zero_of_lt (show k < j by omega)
    have h1 := Nat.choose_eq_zero_of_lt (show k < j+1 by omega)
    simp [amplitude, h0, h1]

private lemma phi_coeff_even (σ : ℝ) (k j : ℕ) :
    (phi σ k).coeff (2*j) = amplitude σ k j := by
  simp only [phi, finsetSum_coeff, coeff_monomial, Nat.mul_right_inj (by decide : (2 : ℕ) ≠ 0)]
  by_cases hj : j ≤ k
  · simp [Finset.mem_range.mpr (show j < k+1 by omega)]
  · simp [Finset.mem_range, show ¬ j < k+1 by omega,
      amplitude, Nat.choose_eq_zero_of_lt (show k < j by omega)]

private lemma phi_coeff_odd (σ : ℝ) (k j : ℕ) :
    (phi σ k).coeff (2*j+1) = 0 := by
  simp only [phi, finsetSum_coeff, coeff_monomial]
  apply Finset.sum_eq_zero
  intro i hi
  exact if_neg (by omega)

private lemma coeff_euler_first (p : ℝ[X]) (n : ℕ) :
    (X*p.derivative).coeff n = p.coeff n * n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; push_cast; rfl

private lemma coeff_euler_second (p : ℝ[X]) (n : ℕ) :
    (X^2*p.derivative.derivative).coeff n = p.coeff n * n * ((n:ℝ)-1) := by
  rcases n with _ | _ | n
  · simp [pow_two, mul_assoc]
  · simp [pow_two, mul_assoc, coeff_X_mul]
  · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative]
    push_cast
    ring

private lemma phi_ode (σ : ℝ) (k : ℕ) (x : ℝ) :
    (1-x^2)*((phi σ k).derivative.derivative.eval x) -
      (2*σ+2)*x*((phi σ k).derivative.eval x) +
      (4*(k:ℝ)*(k+σ+1/2))*(phi σ k).eval x = 0 := by
  let p := phi σ k
  have hpoly : p.derivative.derivative - X^2*p.derivative.derivative -
      C (2*σ+2)*(X*p.derivative) + C (4*(k:ℝ)*(k+σ+1/2))*p = 0 := by
    ext n
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_euler_first, coeff_euler_second,
      coeff_derivative, coeff_zero, Nat.cast_add, Nat.cast_one]
    dsimp only [p]
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have he : n = 2*j := by omega
      have hs : n+1+1 = 2*(j+1) := by omega
      rw [hs, he, phi_coeff_even, phi_coeff_even]
      push_cast
      linear_combination (norm := ring_nf) amplitude_succ_relation σ k j
    · have he : n = 2*j+1 := by omega
      have hs : n+1+1 = 2*(j+1)+1 := by omega
      rw [hs, he, phi_coeff_odd, phi_coeff_odd]
      ring
  have h := congrArg (Polynomial.eval x) hpoly
  simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_zero, p] at h
  linarith only [h]

-- The energy decreases up to zero and increases afterwards.
private lemma ode_energy (p : Polynomial ℝ) (d eigenvalue : ℝ) (hd : 1 ≤ d) (hl : 0 < eigenvalue)
    (hp : p.eval 0 = 1)
    (hode : ∀ x : ℝ, (1-x^2)*(p.derivative.derivative.eval x) -
      d*x*(p.derivative.eval x) + eigenvalue*p.eval x = 0) (x : ℝ) :
    1 ≤ (p.eval x)^2 + (1-x^2)*(p.derivative.eval x)^2/eigenvalue := by
  let E (t : ℝ) := (p.eval t)^2 + (1-t^2)*(p.derivative.eval t)^2/eigenvalue
  have hE (t : ℝ) : HasDerivAt E (2*(d-1)*t*(p.derivative.eval t)^2/eigenvalue) t := by
    have h := ((p.hasDerivAt t).pow 2).add
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).mul
        ((p.derivative.hasDerivAt t).pow 2)).div_const eigenvalue)
    convert h using 1 <;> try rfl
    norm_num [Pi.pow_apply, Pi.sub_apply]
    field_simp [hl.ne']
    linear_combination -(p.derivative.eval t) * hode t
  have hdiff : Differentiable ℝ E := fun t => (hE t).differentiableAt
  have h0 : 1 ≤ E 0 := by
    simp only [E, hp, one_pow, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hl.le)
  apply h0.trans
  rcases le_total 0 x with hx | hx
  · have hm : MonotoneOn E (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro t ht
      rw [(hE t).deriv]
      have ht' : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hd))
        ht') (sq_nonneg _)) hl.le
    exact hm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
  · have hm : AntitoneOn E (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) hdiff.continuous.continuousOn
        hdiff.differentiableOn
      intro t ht
      rw [(hE t).deriv]
      have ht' : t ≤ 0 := Set.mem_Iic.mp (interior_subset ht)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by norm_num) (sub_nonneg.mpr hd)) ht') (sq_nonneg _)) hl.le
    exact hm (Set.mem_Iic.mpr hx) (Set.mem_Iic.mpr (le_refl (0 : ℝ))) hx

/-- Integration by parts for the weighted energy of a polynomial solution of the ODE. -/
private lemma ode_weighted_integral (p w : ℝ[X]) (a b d l : ℝ)
    (hwa : w.eval a = 0) (hwb : w.eval b = 0)
    (hw'a : w.derivative.eval a = 0) (hw'b : w.derivative.eval b = 0)
    (hode : ∀ x : ℝ, (1 - x ^ 2) * p.derivative.derivative.eval x -
      d * x * p.derivative.eval x + l * p.eval x = 0) (hl : 0 < l) :
    (∫ x in a..b, w.eval x * ((p.eval x) ^ 2 + (1 - x ^ 2) * (p.derivative.eval x) ^ 2 / l)) =
      ∫ x in a..b, (2 * w.eval x +
        (((w * (1 - X ^ 2)).derivative + C d * X * w).derivative.eval x) / (2 * l)) *
        (p.eval x) ^ 2 := by
  let A : ℝ[X] := w * (1 - X ^ 2)
  let B : ℝ[X] := A.derivative + C d * X * w
  let F := fun x : ℝ =>
    (A.eval x * p.eval x * p.derivative.eval x - B.eval x * (p.eval x) ^ 2 / 2) / l
  let L := fun x : ℝ =>
    w.eval x * ((p.eval x) ^ 2 + (1 - x ^ 2) * (p.derivative.eval x) ^ 2 / l)
  let R := fun x : ℝ =>
    (2 * w.eval x + B.derivative.eval x / (2 * l)) * (p.eval x) ^ 2
  change (∫ x in a..b, L x) = ∫ x in a..b, R x
  have hL : Continuous L := by
    dsimp [L]
    fun_prop
  have hR : Continuous R := by
    dsimp [R]
    fun_prop
  have hF (x : ℝ) : HasDerivAt F (L x - R x) x := by
    have h := ((((A.hasDerivAt x).mul (p.hasDerivAt x)).mul
      (p.derivative.hasDerivAt x)).sub
      (((B.hasDerivAt x).mul ((p.hasDerivAt x).pow 2)).div_const 2) |>.div_const l)
    apply h.congr_deriv
    simp only [L, R, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    simp only [show A.eval x = w.eval x * (1 - x ^ 2) by simp [A],
      show B.eval x = A.derivative.eval x + d * x * w.eval x by simp [B]]
    field_simp [hl.ne']
    linear_combination 2 * w.eval x * p.eval x * hode x
  have hzero (x : ℝ) (hw : w.eval x = 0) (hw' : w.derivative.eval x = 0) : F x = 0 := by
    simp [F, B, A, derivative_mul, hw, hw']
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun x => L x - R x) (a := a) (b := b)
    (fun x _ => hF x) ((hL.sub hR).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (hL.intervalIntegrable a b) (hR.intervalIntegrable a b),
    hzero b hwb hw'b, hzero a hwa hw'a, sub_self] at hi
  exact sub_eq_zero.mp hi

-- The quartic weight and its derivative vanish at both ends of the interval.
private noncomputable def window (a b : ℝ) : ℝ[X] := (X - C a)^2 * (X-C b)^2

private lemma window_eval (a b x : ℝ) : (window a b).eval x = (x-a)^2*(x-b)^2 := by
  simp [window]

private lemma window_ends (a b : ℝ) :
    (window a b).eval a = 0 ∧ (window a b).eval b = 0 ∧
    (window a b).derivative.eval a = 0 ∧ (window a b).derivative.eval b = 0 := by
  simp [window, derivative_mul, derivative_pow]

private lemma window_mass (a b : ℝ) (hab : a < b) : 0 < ∫ x in a..b, (window a b).eval x := by
  apply intervalIntegral.integral_pos hab (window a b).continuousOn
  · intro x _
    rw [window_eval]
    positivity
  · refine ⟨(a+b)/2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [window_eval]
    exact mul_pos (sq_pos_of_ne_zero (by linarith)) (sq_pos_of_ne_zero (by linarith))

private lemma uniform_from_energy (a b : ℝ) (hab : a < b) (Q : ℝ[X]) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℝ[X]) (l : ℝ), 1 ≤ l →
      (∀ x : ℝ, 1 ≤ (p.eval x)^2 + (1-x^2)*(p.derivative.eval x)^2/l) →
      (∫ x in a..b, (window a b).eval x * ((p.eval x)^2 + (1-x^2)*(p.derivative.eval x)^2/l)) =
        (∫ x in a..b, (2*(window a b).eval x + Q.eval x/(2*l))*(p.eval x)^2) →
      c ≤ ∫ x in a..b, |p.eval x|^2 := by
  let w := window a b
  let f (x : ℝ) := 2*w.eval x + |Q.eval x|
  have hf : Continuous f := (continuous_const.mul w.continuous).add Q.continuous.abs
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hf.continuousOn
  let M := max 1 (f z)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(∫ x in a..b, w.eval x) / M, div_pos (window_mass a b hab) hM, ?_⟩
  intro p l hl he hi
  apply (div_le_iff₀ hM).2
  rw [mul_comm, ← intervalIntegral.integral_const_mul]
  have hc₁ : Continuous (fun x : ℝ => w.eval x * ((p.eval x)^2 + (1-x^2)*(p.derivative.eval x)^2/l)) := by
    fun_prop
  have hc₂ : Continuous (fun x : ℝ => (2*w.eval x + Q.eval x/(2*l))*(p.eval x)^2) := by fun_prop
  have hc₃ : Continuous (fun x : ℝ => M * |p.eval x|^2) := by fun_prop
  calc
    (∫ x in a..b, w.eval x) ≤ _ :=
      intervalIntegral.integral_mono_on hab.le (w.continuous.intervalIntegrable ..)
        (hc₁.intervalIntegrable ..) fun x _ => by
          have hw : 0 ≤ w.eval x := by dsimp [w]; rw [window_eval]; positivity
          simpa using mul_le_mul_of_nonneg_left (he x) hw
    _ = _ := hi
    _ ≤ _ := intervalIntegral.integral_mono_on hab.le (hc₂.intervalIntegrable ..)
      (hc₃.intervalIntegrable ..) fun x hx => by
        rw [sq_abs]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hq : Q.eval x / (2*l) ≤ |Q.eval x| := by
          apply (div_le_iff₀ (by linarith)).2
          exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
        exact (add_le_add_right hq _).trans ((hmax hx).trans (le_max_right _ _))

private lemma phi_value_zero (σ : ℝ) (k : ℕ) : (phi σ k).eval 0 = 1 := by
  classical
  simp [phi, eval_finsetSum, eval_monomial, amplitude, zero_pow_eq]

private lemma phi_degree_zero (σ : ℝ) : phi σ 0 = 1 := by
  simp [phi, amplitude]

theorem OMA.solution : type_of% @OMA.S_mo_326000.main := by
  intro σ hσ a b _ hab _
  let d := 2*σ+2
  let w := window a b
  let Q := ((w * (1-X^2)).derivative + C d * X * w).derivative
  obtain ⟨c, hc, hbound⟩ := uniform_from_energy a b hab Q
  refine ⟨min c (b-a), lt_min hc (sub_pos.mpr hab), ?_⟩
  intro k _
  by_cases hk : k = 0
  · subst k
    simp [phi_degree_zero]
  · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    let l := 4*(k:ℝ)*(k+σ+1/2)
    have hl : 1 ≤ l := by
      dsimp [l]
      nlinarith [mul_nonneg (show 0 ≤ (k:ℝ) by positivity) hσ.le,
        mul_nonneg (sub_nonneg.mpr hk') (show (0:ℝ) ≤ k by positivity)]
    have hp := phi_ode σ k
    have he := ode_energy (phi σ k) d l (by dsimp [d]; linarith) (by linarith) (phi_value_zero σ k) hp
    obtain ⟨hwa, hwb, hda, hdb⟩ := window_ends a b
    have hi := ode_weighted_integral (phi σ k) w a b d l hwa hwb hda hdb hp (by linarith)
    exact (min_le_left _ _).trans (hbound (phi σ k) l hl he hi)
