import OMAStatements.S_mo_440232

open OMA.S_mo_440232
open Function
open scoped ContDiff

namespace OMA.P_mo_440232

noncomputable def D : Operator where
  toFun f := ⟨deriv (f : ℝ → ℂ), by
    have h := f.property.1
    intro x
    change deriv (f : ℝ → ℂ) (x + 2 * Real.pi) = deriv (f : ℝ → ℂ) x
    rw [← deriv_comp_add_const]
    congr 1
    exact funext h,
    f.property.2.deriv'⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact deriv_add (f.property.2.differentiable (by simp) x)
      (g.property.2.differentiable (by simp) x)
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact deriv_const_smul c (f.property.2.differentiable (by simp) x)

noncomputable def P : Operator where
  toFun f := ⟨fun x => f.val x + f.val 0,
    fun x => by change f.val (x + 2 * Real.pi) + f.val 0 = f.val x + f.val 0; rw [f.property.1 x], f.property.2.add contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change (f.val x + g.val x) + (f.val 0 + g.val 0) =
      (f.val x + f.val 0) + (g.val x + g.val 0)
    ring
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change c * f.val x + c * f.val 0 = c * (f.val x + f.val 0)
    ring

lemma Dcontinuous : FrechetContinuous D := by
  intro r
  refine ⟨r+1, 1, by norm_num, ?_⟩
  intro f B hB h j hj x
  change ‖iteratedDeriv j (deriv f.val) x‖ ≤ 1 * B
  rw [← iteratedDeriv_succ', one_mul]
  exact h (j+1) (by omega) x

lemma Pcontinuous : FrechetContinuous P := by
  intro r
  refine ⟨r, 2, by norm_num, ?_⟩
  intro f B hB h j hj x
  change ‖iteratedDeriv j (fun y => f.val y + f.val 0) x‖ ≤ 2 * B
  have hf : ContDiff ℝ j f.val := f.property.2.of_le (by exact_mod_cast le_top)
  rw [show (fun y => f.val y + f.val 0) = f.val + fun _ => f.val 0 from rfl,
    iteratedDeriv_add hf.contDiffAt contDiff_const.contDiffAt,
    iteratedDeriv_const]
  have h0 : ‖f.val 0‖ ≤ B := by simpa using h 0 (Nat.zero_le r) 0
  refine (norm_add_le _ _).trans ?_
  have hJ := h j hj x
  split_ifs <;> simp_all only [norm_zero] <;> linarith

lemma Psurj : Surjective P := by
  intro g
  refine ⟨⟨fun x => g.val x - g.val 0 / 2,
    fun x => by change g.val (x + 2 * Real.pi) - g.val 0 / 2 = g.val x - g.val 0 / 2; rw [g.property.1 x], g.property.2.sub contDiff_const⟩, ?_⟩
  apply Subtype.ext
  funext x
  change (g.val x - g.val 0 / 2) + (g.val 0 - g.val 0 / 2) = g.val x
  ring

lemma dwave (n : ℤ) (x : ℝ) :
    deriv (wave n) x = Complex.I * (n : ℂ) * wave n x := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h' := (h.const_mul (Complex.I * (n : ℂ))).cexp
  unfold wave
  simpa only [mul_one, mul_comm (Complex.exp _) (Complex.I * (n : ℂ))] using h'.deriv

lemma wave_add (n k : ℤ) (x : ℝ) : wave (n+k) x = wave n x * wave k x := by
  unfold wave
  rw [show Complex.I * ((n+k : ℤ) : ℂ) * (x : ℂ) =
    Complex.I * (n : ℂ) * (x : ℂ) + Complex.I * (k : ℂ) * (x : ℂ) by push_cast; ring,
    Complex.exp_add]

lemma wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]

lemma wave_inv (n : ℤ) (x : ℝ) : wave (-n) x * wave n x = 1 := by
  rw [← wave_add, neg_add_cancel, wave_zero]

lemma wave_norm (n : ℤ) (x : ℝ) : ‖wave n x‖ = 1 := by
  unfold wave
  rw [show Complex.I * (n : ℂ) * (x : ℂ) = Complex.I * (((n : ℝ) * x : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_exp_I_mul_ofReal]

lemma Dsymbol : symbol D = fun (n : ℤ) (_ : ℝ) => Complex.I * (n : ℂ) := by
  funext n x
  change wave (-n) x * deriv (wave n) x = _
  rw [dwave, mul_left_comm, wave_inv, mul_one]

lemma Ddiff1 : dFreq (symbol D) = fun _ _ => Complex.I := by
  rw [Dsymbol]
  funext n x
  simp only [dFreq, Int.cast_add, Int.cast_one]
  ring

lemma Ddiff2 : (dFreq^[2]) (symbol D) = 0 := by
  change dFreq (dFreq (symbol D)) = 0
  rw [Ddiff1]
  funext n x
  simp [dFreq]

lemma Dorder : HasOrder D 1 := by
  intro r j
  refine ⟨1, by norm_num, ?_⟩
  intro n x
  cases r with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, sub_zero, Real.rpow_one, one_mul]
    rw [Dsymbol, iteratedDeriv_const]
    split_ifs
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      unfold weight
      linarith
    · simp [weight]; positivity
  | succ r =>
    cases r with
    | zero =>
      change ‖iteratedDeriv j (dFreq (symbol D) n) x‖ ≤ 1 * weight n ^ (1 - ((1 : ℕ) : ℝ))
      rw [Ddiff1, iteratedDeriv_const]
      split_ifs <;> norm_num
    | succ r =>
      have hz : ∀ k : ℕ, (dFreq^[k+2]) (symbol D) = 0 := by
        intro k
        induction k with
        | zero => exact Ddiff2
        | succ k ih =>
          rw [show k.succ+2 = (k+2).succ by omega, Function.iterate_succ_apply', ih]
          funext n x
          simp [dFreq]
      rw [show r+1+1 = r+2 by omega, hz]
      simp only [Pi.zero_apply, iteratedDeriv_const_zero, norm_zero, one_mul]
      exact Real.rpow_nonneg (by unfold weight; positivity) _

lemma Delliptic : IsElliptic D 1 := by
  refine ⟨Dorder, 1/2, 1, by norm_num, by norm_num, ?_⟩
  intro n x hn
  rw [Dsymbol, Real.rpow_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  unfold weight
  linarith

lemma Psymbol : symbol P = fun n x => 1 + wave (-n) x := by
  funext n x
  change wave (-n) x * (wave n x + wave n 0) = _
  rw [show wave n 0 = 1 by simp [wave], mul_add, wave_inv, mul_one]

lemma Pdiff (r : ℕ) (n : ℤ) (x : ℝ) :
    ((dFreq^[r+1]) (symbol P)) n x = (wave (-1) x - 1)^(r+1) * wave (-n) x := by
  induction r generalizing n with
  | zero =>
    simp only [Nat.zero_add, Function.iterate_one, Psymbol, dFreq, pow_one]
    rw [show -(n+1) = -1 + -n by omega, wave_add]
    ring
  | succ r ih =>
    rw [show r.succ+1 = (r+1).succ by omega, Function.iterate_succ_apply']
    change ((dFreq^[r+1]) (symbol P)) (n+1) x - ((dFreq^[r+1]) (symbol P)) n x = _
    rw [ih, ih, show -(n+1) = -1 + -n by omega, wave_add, pow_succ _ (r+1)]
    ring

lemma Pnotorder : ¬ ∃ m : ℝ, HasOrder P m := by
  rintro ⟨m, hm⟩
  obtain ⟨r, hr⟩ := exists_nat_gt (m+1)
  obtain ⟨C, hC, h⟩ := hm (r+1) 0
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 : 1 ≤ weight (n : ℤ) := by unfold weight; linarith [abs_nonneg ((n : ℤ) : ℝ)]
  have h2 : C < weight (n : ℤ) := by
    unfold weight
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hh := h (n : ℤ) Real.pi
  rw [iteratedDeriv_zero, Pdiff, norm_mul, wave_norm, mul_one, norm_pow] at hh
  have hw : wave (-1) Real.pi = -1 := by
    unfold wave
    rw [show Complex.I * ((-1 : ℤ) : ℂ) * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hw] at hh
  have hs : ‖(-1 : ℂ) - 1‖ = 2 := by
    rw [show (-1 : ℂ) - 1 = -(2 : ℂ) by ring, norm_neg]
    norm_num
  rw [hs] at hh
  have h3 : (1 : ℝ) ≤ 2^(r+1) := one_le_pow₀ (by norm_num)
  have h4 : weight (n : ℤ) ^ (m - ((r+1 : ℕ) : ℝ)) ≤ (weight (n : ℤ))⁻¹ := by
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le h1
    push_cast
    linarith
  have h5 : C * (weight (n : ℤ))⁻¹ < 1 := by
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by linarith)).mpr h2
  linarith [mul_le_mul_of_nonneg_left h4 hC]

end OMA.P_mo_440232

open OMA.P_mo_440232

theorem OMA.solution : type_of% @OMA.S_mo_440232.main := by
  refine ⟨P, D, D, Pcontinuous, Psurj, Dcontinuous, Dcontinuous, Delliptic, Dorder, ?_, Pnotorder⟩
  ext f x
  change deriv (fun y => f.val y + f.val 0) x = deriv f.val x
  exact deriv_add_const _
