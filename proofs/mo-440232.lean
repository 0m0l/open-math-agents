import OMAStatements.S_mo_440232

open Function
open scoped ContDiff

namespace OMA.Mo440232Symbol

open OMA.S_mo_440232

noncomputable section

private def candidate (n : ℤ) (x : ℝ) : ℂ := 1 + wave (-n) x

private lemma wave_pi (n : ℤ) : wave n Real.pi = (-1 : ℂ) ^ n := by
  unfold wave
  rw [show Complex.I * (n : ℂ) * (Real.pi : ℂ) =
    (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring]
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma neg_succ_power (n : ℤ) :
    (-1 : ℂ) ^ (-(n + 1)) = -((-1 : ℂ) ^ (-n)) := by
  rw [show -(n + 1) = -n + (-1 : ℤ) by ring, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  simp

private lemma iter_candidate (r : ℕ) (n : ℤ) :
    (dFreq^[r+1]) candidate n Real.pi = (-2 : ℂ) ^ (r+1) * (-1 : ℂ) ^ (-n) := by
  induction r generalizing n with
  | zero =>
      simp only [zero_add, Function.iterate_one, dFreq, candidate, wave_pi, neg_succ_power,
        pow_one]
      ring
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      change (dFreq^[r+1]) candidate (n+1) Real.pi -
        (dFreq^[r+1]) candidate n Real.pi = _
      rw [ih, ih, neg_succ_power, pow_succ]
      ring

theorem non_symbol (m : ℝ) :
    ¬ (∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (x : ℝ),
      ‖(dFreq^[r]) (fun n x => 1 + wave (-n) x) n x‖ ≤
        C * weight n ^ (m - (r:ℝ))) := by
  intro h
  obtain ⟨r : ℕ, hr⟩ := exists_nat_gt (m + 1)
  obtain ⟨C, hC, hbound⟩ := h (r+1)
  obtain ⟨k : ℕ, hk⟩ := exists_nat_gt C
  let n : ℤ := k
  have hweight : 1 ≤ weight n := by unfold weight; linarith [abs_nonneg (n : ℝ)]
  have hweightC : C < weight n := by
    simpa [weight, n, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)] using
      (show C < 1 + (k : ℝ) by linarith)
  have normeq : ‖(dFreq^[r+1]) candidate n Real.pi‖ = (2 : ℝ) ^ (r+1) := by
    rw [iter_candidate]
    norm_num [norm_mul, norm_pow, norm_zpow]
  have hlow : 1 ≤ (2 : ℝ) ^ (r+1) :=
    one_le_pow₀ (by norm_num)
  have he : m - ((r+1 : ℕ) : ℝ) ≤ -1 := by
    push_cast
    linarith
  have hpow : weight n ^ (m - ((r+1 : ℕ) : ℝ)) ≤ (weight n)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hweight he
  have hb := hbound n Real.pi
  change ‖(dFreq^[r+1]) candidate n Real.pi‖ ≤ _ at hb
  rw [normeq] at hb
  have hup : C * (weight n)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
    simpa using hweightC
  exact (not_lt_of_ge hlow)
    (lt_of_le_of_lt (hb.trans (mul_le_mul_of_nonneg_left hpow hC)) hup)

end

end OMA.Mo440232Symbol

namespace OMA.Mo440232Operator

open OMA.S_mo_440232

noncomputable section

private lemma smooth (f : Smooth) : ContDiff ℝ ∞ (f : ℝ → ℂ) := f.property.2

private lemma differentiable (f : Smooth) (x : ℝ) : DifferentiableAt ℝ (f : ℝ → ℂ) x :=
  ((smooth f).differentiable (by simp)) x

private def bumpByValue : Operator where
  toFun f := ⟨fun x => (f : ℝ → ℂ) x + (f : ℝ → ℂ) 0,
    ⟨fun x => by dsimp; rw [f.property.1 x], (smooth f).add contDiff_const⟩⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change (f : ℝ → ℂ) x + (g : ℝ → ℂ) x + ((f : ℝ → ℂ) 0 + (g : ℝ → ℂ) 0) =
      ((f : ℝ → ℂ) x + (f : ℝ → ℂ) 0) + ((g : ℝ → ℂ) x + (g : ℝ → ℂ) 0)
    ring
  map_smul' a f := by
    apply Subtype.ext
    funext x
    change a * (f : ℝ → ℂ) x + a * (f : ℝ → ℂ) 0 =
      a * ((f : ℝ → ℂ) x + (f : ℝ → ℂ) 0)
    ring

private lemma value_frechet : FrechetContinuous bumpByValue := by
  intro r
  refine ⟨r, 2, by norm_num, ?_⟩
  intro f B hB hf j hj x
  change ‖iteratedDeriv j (fun z => (f : ℝ → ℂ) z + (f : ℝ → ℂ) 0) x‖ ≤ 2 * B
  cases j with
  | zero =>
    simp only [iteratedDeriv_zero] at hf ⊢
    calc
      _ ≤ ‖(f : ℝ → ℂ) x‖ + ‖(f : ℝ → ℂ) 0‖ := norm_add_le _ _
      _ ≤ 2 * B := by
        have h₁ : ‖(f : ℝ → ℂ) x‖ ≤ B := by
          simpa only [iteratedDeriv_zero] using hf 0 (Nat.zero_le _) x
        have h₂ : ‖(f : ℝ → ℂ) 0‖ ≤ B := by
          simpa only [iteratedDeriv_zero] using hf 0 (Nat.zero_le _) 0
        linarith
  | succ j =>
    rw [iteratedDeriv_succ', deriv_add_const', ← iteratedDeriv_succ']
    exact (hf _ hj x).trans (by linarith)

private lemma value_surjective : Surjective bumpByValue := by
  intro g
  let f : Smooth := ⟨fun x => (g : ℝ → ℂ) x - (g : ℝ → ℂ) 0 / 2,
    ⟨fun x => by dsimp; rw [g.property.1 x], (smooth g).sub contDiff_const⟩⟩
  refine ⟨f, Subtype.ext (funext fun x => ?_)⟩
  change (g : ℝ → ℂ) x - (g : ℝ → ℂ) 0 / 2 +
    ((g : ℝ → ℂ) 0 - (g : ℝ → ℂ) 0 / 2) = (g : ℝ → ℂ) x
  ring

private lemma derivative_periodic (f : Smooth) :
    Periodic (deriv (f : ℝ → ℂ)) (2 * Real.pi) := by
  intro x
  have hs : HasDerivAt (fun t : ℝ => t + 2 * Real.pi) 1 x :=
    (hasDerivAt_id x).add_const (2 * Real.pi)
  have h := (differentiable f (x + 2 * Real.pi)).hasDerivAt.scomp x hs
  have hfun : ((f : ℝ → ℂ) ∘ (fun t => t + 2 * Real.pi)) = f :=
    funext f.property.1
  rw [hfun] at h
  simpa using h.deriv.symm

private def differentiate : Operator where
  toFun f := ⟨deriv (f : ℝ → ℂ), ⟨derivative_periodic f,
    by simpa using (smooth f).iterate_deriv 1⟩⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact deriv_add (differentiable f x) (differentiable g x)
  map_smul' a f := by
    apply Subtype.ext
    funext x
    exact deriv_const_smul a (differentiable f x)

private lemma diff_frechet : FrechetContinuous differentiate := by
  intro r
  refine ⟨r + 1, 1, by norm_num, ?_⟩
  intro f B _ hf j hj x
  change ‖iteratedDeriv j (deriv (f : ℝ → ℂ)) x‖ ≤ 1 * B
  rw [← iteratedDeriv_succ', one_mul]
  exact hf (j + 1) (Nat.add_le_add_right hj 1) x

private lemma composition : differentiate.comp bumpByValue = differentiate := by
  ext f x
  exact deriv_add_const _

private lemma wave_opposite (n : ℤ) (x : ℝ) : wave (-n) x * wave n x = 1 := by
  unfold wave
  rw [← Complex.exp_add]
  simp only [Int.cast_neg]
  rw [show Complex.I * -(n : ℂ) * (x : ℂ) + Complex.I * (n : ℂ) * (x : ℂ) = 0 by ring,
    Complex.exp_zero]

private lemma wave_zero (n : ℤ) : wave n 0 = 1 := by simp [wave]

private lemma value_symbol : symbol bumpByValue = fun n x => 1 + wave (-n) x := by
  funext n x
  change wave (-n) x * (wave n x + wave n 0) = 1 + wave (-n) x
  rw [mul_add, wave_opposite, wave_zero, mul_one]

private lemma wave_deriv (n : ℤ) (x : ℝ) :
    deriv (wave n) x = (Complex.I * (n : ℂ)) * wave n x := by
  have hl : HasDerivAt (fun y : ℝ => (Complex.I * (n : ℂ)) * (y : ℂ))
      (Complex.I * (n : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (n : ℂ))
  unfold wave
  rw [hl.cexp.deriv]
  exact mul_comm _ _

private lemma diff_symbol : symbol differentiate = fun (n : ℤ) _ => Complex.I * (n : ℂ) := by
  funext n x
  change wave (-n) x * deriv (wave n) x = Complex.I * (n : ℂ)
  rw [wave_deriv, ← mul_left_comm, wave_opposite, mul_one]

private lemma step_linear :
    dFreq (fun n _ => Complex.I * (n : ℂ)) = fun _ _ => Complex.I := by
  funext n x
  unfold dFreq
  push_cast
  ring

private lemma step_constant (z : ℂ) : dFreq (fun _ _ => z) = 0 := by
  funext n x
  simp [dFreq]

private lemma high_differences (r : ℕ) :
    (dFreq^[r+2]) (fun n _ => Complex.I * (n : ℂ)) = 0 := by
  induction r with
  | zero => rw [Function.iterate_succ_apply', Function.iterate_one, step_linear, step_constant]
  | succ r ih =>
    rw [show r.succ + 2 = (r+2)+1 by omega, Function.iterate_succ_apply', ih]
    exact step_constant 0

private lemma weight_pos (n : ℤ) : 0 < weight n := by
  unfold weight
  positivity

private lemma norm_linear (n : ℤ) : ‖Complex.I * (n : ℂ)‖ = |(n : ℝ)| := by
  simp only [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_intCast,
    Complex.norm_real, Real.norm_eq_abs]

private lemma diff_order : HasOrder differentiate 1 := by
  intro r j
  refine ⟨1, by norm_num, ?_⟩
  intro n x
  rw [diff_symbol]
  rcases r with _ | _ | r
  · simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero, Real.rpow_one, one_mul]
    rw [iteratedDeriv_const]
    split
    · rw [norm_linear]
      unfold weight
      linarith
    · simpa using (weight_pos n).le
  · simp only [zero_add, Function.iterate_one, step_linear, Nat.cast_one, sub_self,
      Real.rpow_zero, mul_one]
    rw [iteratedDeriv_const]
    split <;> simp
  · rw [high_differences]
    simp only [Pi.zero_apply, iteratedDeriv_const_zero, norm_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (weight_pos n).le _)

private lemma diff_elliptic : IsElliptic differentiate 1 := by
  refine ⟨diff_order, (1 : ℝ) / 2, 1, by norm_num, by norm_num, ?_⟩
  intro n x hn
  rw [diff_symbol, norm_linear, Real.rpow_one]
  unfold weight
  linarith

theorem witness : Target := by
  refine ⟨bumpByValue, differentiate, differentiate, value_frechet,
    value_surjective, diff_frechet, diff_frechet, diff_elliptic, diff_order,
    composition, ?_⟩
  rintro ⟨m, hm⟩
  apply Mo440232Symbol.non_symbol m
  intro r
  simpa only [iteratedDeriv_zero, value_symbol] using hm r 0

end

end OMA.Mo440232Operator

theorem OMA.solution : type_of% @OMA.S_mo_440232.main := by
  exact OMA.Mo440232Operator.witness
