-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_203629

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology Matrix ENNReal NNReal BigOperators BoundedContinuousFunction

namespace OMA.Disproof_mo_203629

open OMA.S_mo_203629

noncomputable def hilbertMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun r j => if r = j then 0 else (1 : ℝ) / (4 * ((r : ℝ) - (j : ℝ)))

lemma hilbertMat_transpose (N : ℕ) : (hilbertMat N)ᵀ = -hilbertMat N := by
  ext r j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, hilbertMat]
  by_cases h : j = r
  · subst h; simp
  · have h' : r ≠ j := Ne.symm h
    simp only [h, h', ↓reduceIte]
    have hne : ((r : ℝ) - (j : ℝ)) ≠ 0 := by
      intro heq
      apply h'
      exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp heq))
    have hne' : ((j : ℝ) - (r : ℝ)) ≠ 0 := fun h0 => hne (by linarith)
    field_simp
    ring

private lemma integral_exp_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [intervalIntegral.integral_const]
  · simp only [hk, ↓reduceIte]
    have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ)) (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (k : ℂ))
      exact h2.congr_deriv (mul_div_cancel_right₀ _ hne)
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp, sub_self]

private lemma integral_sawtooth_exp_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((Real.pi - θ : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then 0 else (2 * Real.pi * Complex.I) / (k : ℂ) := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, ↓reduceIte]
    have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.pi - θ : ℝ) : ℂ)) =
        (((∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ)) : ℝ) : ℂ) :=
      intervalIntegral.integral_ofReal
    rw [h1]
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi - θ) = 0 := by
      let G : ℝ → ℝ := fun θ => Real.pi * θ - θ ^ 2 / 2
      have hG : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt G (Real.pi - θ) θ := by
        intro θ _
        have hd1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi θ := by
          simpa using (hasDerivAt_id θ).const_mul Real.pi
        have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) θ θ := by
          simpa using ((hasDerivAt_pow 2 θ).div_const 2)
        exact hd1.sub hd2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [G]
      ring
    rw [h2, Complex.ofReal_zero]
  · simp only [hk, ↓reduceIte]
    have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let c : ℂ := Complex.I * (k : ℂ)
    let F : ℝ → ℂ := fun θ =>
      (((Real.pi - θ : ℝ) : ℂ) * Complex.exp (c * (θ : ℂ))) / c +
      Complex.exp (c * (θ : ℂ)) / (c ^ 2)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F ((((Real.pi - θ : ℝ) : ℂ) * Complex.exp (c * (θ : ℂ)))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ => ((Real.pi - t : ℝ) : ℂ)) (-1 : ℂ) θ := by
        have h1 : HasDerivAt (fun t : ℝ => (Real.pi : ℂ) - (t : ℂ)) (0 - 1 : ℂ) θ :=
          (hasDerivAt_const θ (Real.pi : ℂ)).sub (Complex.ofRealCLM.hasDerivAt (x := θ))
        have h2 : HasDerivAt (fun t : ℝ => (Real.pi : ℂ) - (t : ℂ)) (-1 : ℂ) θ :=
          h1.congr_deriv (by ring)
        refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp)
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (θ : ℂ)) * c) θ := by
        have h' : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
        exact h'.cexp
      have hd := ((hlin.mul hexp).div_const c).add (hexp.div_const (c ^ 2))
      refine hd.congr_deriv ?_
      have hc0 : c ≠ 0 := hne
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc0
      field_simp [hc0, hc2]
      ring
    have hint : IntervalIntegrable
        (fun θ : ℝ => ((Real.pi - θ : ℝ) : ℂ) * Complex.exp (c * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        simp only [c]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp, mul_one]
    have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    simp only [c]
    field_simp [hk0, Complex.I_ne_zero]
    push_cast
    ring_nf
    simp

private lemma intervalIntegral_cauchy_schwarz {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in a..b, f x * g x ≤ √(∫ x in a..b, f x ^ 2) * √(∫ x in a..b, g x ^ 2) := by
  set If := ∫ x in a..b, f x ^ 2
  set Ig := ∫ x in a..b, g x ^ 2
  have hIf_nn : 0 ≤ If := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg (f x))
  have hIg_nn : 0 ≤ Ig := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg (g x))
  have hstep : ∀ t : ℝ, 0 < t →
      ∫ x in a..b, f x * g x ≤ (t / 2) * If + (1 / (2 * t)) * Ig := by
    intro t ht
    have hpt : ∀ x ∈ Set.Icc a b, f x * g x ≤ (t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2 := by
      intro x _
      have hsq : 0 ≤ (t * f x - g x) ^ 2 / (2 * t) := by positivity
      have heq : (t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2 - f x * g x =
          (t * f x - g x) ^ 2 / (2 * t) := by
        field_simp [ht.ne']
        ring
      linarith
    have hint1 : IntervalIntegrable (fun x => f x * g x) volume a b :=
      (hf.mul hg).intervalIntegrable a b
    have hintf : IntervalIntegrable (fun x => (t / 2) * f x ^ 2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) a b
    have hintg : IntervalIntegrable (fun x => (1 / (2 * t)) * g x ^ 2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) a b
    calc ∫ x in a..b, f x * g x
        ≤ ∫ x in a..b, ((t / 2) * f x ^ 2 + (1 / (2 * t)) * g x ^ 2) :=
          intervalIntegral.integral_mono_on hab hint1 (hintf.add hintg) hpt
      _ = (t / 2) * If + (1 / (2 * t)) * Ig := by
          rw [intervalIntegral.integral_add hintf hintg,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  by_cases hIf0 : If = 0
  · rw [hIf0, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    set I := ∫ x in a..b, f x * g x
    by_cases hIg0 : Ig = 0
    · have := hstep 1 one_pos
      rw [hIf0, hIg0] at this; linarith
    · have hIg_pos : 0 < Ig := lt_of_le_of_ne hIg_nn (Ne.symm hIg0)
      have := hstep (Ig / I) (div_pos hIg_pos hlt)
      rw [hIf0] at this
      have hcalc : (1 / (2 * (Ig / I))) * Ig = I / 2 := by
        field_simp [hIg_pos.ne', hlt.ne']
      linarith
  · by_cases hIg0 : Ig = 0
    · rw [hIg0, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      set I := ∫ x in a..b, f x * g x
      have hIf_pos : 0 < If := lt_of_le_of_ne hIf_nn (Ne.symm hIf0)
      have := hstep (I / If) (div_pos hlt hIf_pos)
      rw [hIg0] at this
      have hcalc : (I / If / 2) * If = I / 2 := by
        field_simp [hIf_pos.ne']
      linarith
    · have hIf_pos : 0 < If := lt_of_le_of_ne hIf_nn (Ne.symm hIf0)
      have hIg_pos : 0 < Ig := lt_of_le_of_ne hIg_nn (Ne.symm hIg0)
      have hsq_pos : 0 < √Ig / √If := div_pos (Real.sqrt_pos.mpr hIg_pos) (Real.sqrt_pos.mpr hIf_pos)
      have h := hstep (√Ig / √If) hsq_pos
      have h1 : (√Ig / √If / 2) * If = √If * √Ig / 2 := by
        have hs : √If * √If = If := Real.mul_self_sqrt hIf_nn
        have hne : √If ≠ 0 := (Real.sqrt_pos.mpr hIf_pos).ne'
        field_simp [hne]
        nlinarith [hs]
      have h2 : (1 / (2 * (√Ig / √If))) * Ig = √If * √Ig / 2 := by
        have hs : √Ig * √Ig = Ig := Real.mul_self_sqrt hIg_nn
        have hne : √Ig ≠ 0 := (Real.sqrt_pos.mpr hIg_pos).ne'
        have hne2 : √If ≠ 0 := (Real.sqrt_pos.mpr hIf_pos).ne'
        field_simp [hne, hne2]
        nlinarith [hs]
      linarith

lemma hilbertMat_op_bound (N : ℕ) (x y : Fin N → ℝ) :
    |∑ r : Fin N, ∑ j : Fin N, x r * hilbertMat N r j * y j| ≤
      (Real.pi / 4) * √(∑ r : Fin N, x r ^ 2) * √(∑ j : Fin N, y j ^ 2) := by
  let P : ℝ → ℂ := fun θ => ∑ r : Fin N, (x r : ℂ) * Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ))
  let Q : ℝ → ℂ := fun θ => ∑ j : Fin N, (y j : ℂ) * Complex.exp (Complex.I * (j.val : ℂ) * (θ : ℂ))
  have hPQ : ∀ θ : ℝ, P θ * star (Q θ) =
      ∑ r : Fin N, ∑ j : Fin N,
        ((x r * y j : ℝ) : ℂ) * Complex.exp (Complex.I * (((r.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro θ
    simp only [P, Q, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_natCast]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : (x r : ℂ) * Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ)) *
        ((y j : ℂ) * Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ))) =
        ((x r * y j : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ)) *
         Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ))) := by push_cast; ring
    rw [hmul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hI : ∫ θ in (0 : ℝ)..(2 * Real.pi), (((Real.pi - θ : ℝ) : ℂ) * (P θ * star (Q θ))) =
      ((8 * Real.pi : ℝ) : ℂ) * Complex.I *
        ((∑ r : Fin N, ∑ j : Fin N, x r * hilbertMat N r j * y j : ℝ) : ℂ) := by
    have hrew0 : (fun θ : ℝ => ((Real.pi - θ : ℝ) : ℂ) * (P θ * star (Q θ))) =
        (fun θ : ℝ => ∑ r : Fin N, ∑ j : Fin N,
          ((Real.pi - θ : ℝ) : ℂ) * (((x r * y j : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((r.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)))) := by
      ext θ
      rw [hPQ θ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
    rw [hrew0, intervalIntegral.integral_finsetSum]
    · have hinner : ∀ r : Fin N,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ j : Fin N, (((Real.pi - θ : ℝ) : ℂ) *
              (((x r * y j : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((r.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)))) =
          ∑ j : Fin N,
            ((x r * y j : ℝ) : ℂ) *
              (if ((r.val : ℤ) - (j.val : ℤ)) = 0 then 0
               else (2 * Real.pi * Complex.I) / (((r.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ)) := by
        intro r
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hrew : (fun θ : ℝ => ((Real.pi - θ : ℝ) : ℂ) * (((x r * y j : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((r.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)))) =
              (fun θ : ℝ => ((x r * y j : ℝ) : ℂ) * (((Real.pi - θ : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((r.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)))) := by
            ext θ; ring
          rw [hrew, intervalIntegral.integral_const_mul, integral_sawtooth_exp_int]
        · intro j _
          exact Continuous.intervalIntegrable (by fun_prop) _ _
      simp_rw [hinner]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hilbertMat]
      by_cases hrj : r = j
      · subst hrj; simp
      · have hne : ((r.val : ℤ) - (j.val : ℤ)) ≠ 0 := by
          intro h
          apply hrj
          exact Fin.ext (Int.ofNat.inj (sub_eq_zero.mp h))
        simp only [hrj, hne, ↓reduceIte]
        have hne' : ((r.val : ℂ) - (j.val : ℂ)) ≠ 0 := by
          exact_mod_cast hne
        push_cast
        field_simp [hne']
        ring
    · intro r _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hparseval : ∀ (z : Fin N → ℝ),
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖∑ r : Fin N, (z r : ℂ) * Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ))‖ ^ 2 =
        2 * Real.pi * ∑ r : Fin N, z r ^ 2 := by
    intro z
    let Z : ℝ → ℂ := fun θ => ∑ r : Fin N, (z r : ℂ) * Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ))
    have hZ : ∀ θ : ℝ, ((‖Z θ‖ ^ 2 : ℝ) : ℂ) =
        ∑ r : Fin N, ∑ j : Fin N,
          ((z r * z j : ℝ) : ℂ) * Complex.exp (Complex.I * (((r.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      have h1 : ((‖Z θ‖ ^ 2 : ℝ) : ℂ) = Z θ * star (Z θ) := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul']
        push_cast; rfl
      rw [h1]
      simp only [Z, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_natCast]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul : (z r : ℂ) * Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ)) *
          ((z j : ℂ) * Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ))) =
          ((z r * z j : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (r.val : ℂ) * (θ : ℂ)) *
           Complex.exp (-Complex.I * (j.val : ℂ) * (θ : ℂ))) := by push_cast; ring
      rw [hmul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hc : (((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Z θ‖ ^ 2) : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ r : Fin N, z r ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hZ]
      rw [intervalIntegral.integral_finsetSum]
      · have hinner : ∀ r : Fin N,
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∑ j : Fin N, ((z r * z j : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((r.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
            ((2 * Real.pi * z r ^ 2 : ℝ) : ℂ) := by
          intro r
          rw [intervalIntegral.integral_finsetSum]
          · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int]
            rw [Finset.sum_eq_single r]
            · simp only [sub_self, ↓reduceIte]; push_cast; ring
            · intro j _ hjr
              have hne : ((r.val : ℤ) - (j.val : ℤ)) ≠ 0 := by
                intro h
                exact hjr (Fin.ext (Int.ofNat.inj (sub_eq_zero.mp h))).symm
              simp [hne]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          · intro j _; exact Continuous.intervalIntegrable (by fun_prop) _ _
        simp_rw [hinner]
        push_cast
        rw [Finset.mul_sum]
      · intro r _; exact Continuous.intervalIntegrable (by fun_prop) _ _
    exact Complex.ofReal_injective hc
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hnorm_lhs : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (((Real.pi - θ : ℝ) : ℂ) * (P θ * star (Q θ)))‖ =
      8 * Real.pi * |∑ r : Fin N, ∑ j : Fin N, x r * hilbertMat N r j * y j| := by
    rw [hI, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * Real.pi)]
  have hnorm_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (((Real.pi - θ : ℝ) : ℂ) * (P θ * star (Q θ)))‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi * (‖P θ‖ * ‖Q θ‖)) := by
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (((Real.pi - θ : ℝ) : ℂ) * (P θ * star (Q θ)))‖
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖((Real.pi - θ : ℝ) : ℂ) * (P θ * star (Q θ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm h2pi
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.pi * (‖P θ‖ * ‖Q θ‖)) := by
          refine intervalIntegral.integral_mono_on h2pi
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
          intro θ hθ
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          have habs : |Real.pi - θ| ≤ Real.pi := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
          exact mul_le_mul_of_nonneg_right habs (by positivity)
  have hcs : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ * ‖Q θ‖ ≤
      √(∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ ^ 2) *
      √(∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q θ‖ ^ 2) :=
    intervalIntegral_cauchy_schwarz h2pi (by fun_prop) (by fun_prop)
  rw [hparseval x, hparseval y] at hcs
  have hcs' : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ * ‖Q θ‖ ≤
      2 * Real.pi * √(∑ r : Fin N, x r ^ 2) * √(∑ j : Fin N, y j ^ 2) := by
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ * ‖Q θ‖
        ≤ √(2 * Real.pi * ∑ r : Fin N, x r ^ 2) * √(2 * Real.pi * ∑ j : Fin N, y j ^ 2) := hcs
      _ = (√(2 * Real.pi) * √(∑ r : Fin N, x r ^ 2)) *
          (√(2 * Real.pi) * √(∑ j : Fin N, y j ^ 2)) := by
          rw [Real.sqrt_mul h2pi, Real.sqrt_mul h2pi]
      _ = (√(2 * Real.pi) * √(2 * Real.pi)) * √(∑ r : Fin N, x r ^ 2) *
          √(∑ j : Fin N, y j ^ 2) := by ring
      _ = 2 * Real.pi * √(∑ r : Fin N, x r ^ 2) * √(∑ j : Fin N, y j ^ 2) := by
          rw [Real.mul_self_sqrt h2pi]
  rw [intervalIntegral.integral_const_mul] at hnorm_le
  have hcomb : 8 * Real.pi * |∑ r : Fin N, ∑ j : Fin N, x r * hilbertMat N r j * y j| ≤
      Real.pi * (2 * Real.pi * √(∑ r : Fin N, x r ^ 2) * √(∑ j : Fin N, y j ^ 2)) := by
    calc 8 * Real.pi * |∑ r : Fin N, ∑ j : Fin N, x r * hilbertMat N r j * y j|
        = ‖∫ θ in (0 : ℝ)..(2 * Real.pi), (((Real.pi - θ : ℝ) : ℂ) * (P θ * star (Q θ)))‖ :=
          hnorm_lhs.symm
      _ ≤ Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖P θ‖ * ‖Q θ‖ := hnorm_le
      _ ≤ Real.pi * (2 * Real.pi * √(∑ r : Fin N, x r ^ 2) * √(∑ j : Fin N, y j ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs' Real.pi_pos.le
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

lemma hilbertMat_mulVec_norm_sq_le (N : ℕ) (y : Fin N → ℝ) :
    ∑ r : Fin N, (hilbertMat N *ᵥ y) r ^ 2 ≤ (Real.pi / 4) ^ 2 * ∑ j : Fin N, y j ^ 2 := by
  let x := hilbertMat N *ᵥ y
  have hsum : ∑ r : Fin N, ∑ j : Fin N, x r * hilbertMat N r j * y j = ∑ r : Fin N, x r ^ 2 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have : ∑ j : Fin N, x r * hilbertMat N r j * y j =
        x r * ∑ j : Fin N, hilbertMat N r j * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, sq]
    rfl
  have hbd := hilbertMat_op_bound N x y
  rw [hsum, abs_of_nonneg (Finset.sum_nonneg fun r _ => sq_nonneg (x r))] at hbd
  set Sx := ∑ r : Fin N, x r ^ 2
  set Sy := ∑ j : Fin N, y j ^ 2
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hSy : 0 ≤ Sy := Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hSx0 : Sx = 0
  · rw [hSx0]; positivity
  · have hSx_pos : 0 < Sx := lt_of_le_of_ne hSx (Ne.symm hSx0)
    have hsqrt_pos : 0 < √Sx := Real.sqrt_pos.mpr hSx_pos
    have h1 : √Sx ≤ (Real.pi / 4) * √Sy := by
      have : √Sx * √Sx ≤ (Real.pi / 4) * √Sx * √Sy := by rwa [Real.mul_self_sqrt hSx]
      nlinarith
    calc Sx = √Sx ^ 2 := (Real.sq_sqrt hSx).symm
      _ ≤ ((Real.pi / 4) * √Sy) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      _ = (Real.pi / 4) ^ 2 * Sy := by rw [mul_pow, Real.sq_sqrt hSy]

lemma menshovM_isHermitian (N : ℕ) :
    (1 + hilbertMat N * hilbertMat N : Matrix (Fin N) (Fin N) ℝ).IsHermitian := by
  show (1 + hilbertMat N * hilbertMat N)ᵀ = 1 + hilbertMat N * hilbertMat N
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
    hilbertMat_transpose, neg_mul_neg]

noncomputable def menshovAux (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  let hM := menshovM_isHermitian N
  (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
    Matrix.diagonal (fun i => √(hM.eigenvalues i)) *
    star (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)

lemma menshovM_eigenvalues_nonneg (N : ℕ) (i : Fin N) :
    0 ≤ (menshovM_isHermitian N).eigenvalues i := by
  let hM := menshovM_isHermitian N
  let v : Fin N → ℝ := ⇑(hM.eigenvectorBasis i)
  have hv_norm : ∑ j : Fin N, v j ^ 2 = 1 := by
    have h := hM.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq] at h
    have hsq := congr_arg (fun t : ℝ => t ^ 2) h
    simp only [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] at hsq
    simpa [v, Real.norm_eq_abs, sq_abs] using hsq
  have heig : (1 + hilbertMat N * hilbertMat N) *ᵥ v = hM.eigenvalues i • v :=
    hM.mulVec_eigenvectorBasis i
  have hdot : dotProduct v ((1 + hilbertMat N * hilbertMat N) *ᵥ v) = hM.eigenvalues i := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    have : dotProduct v v = 1 := by simpa [dotProduct, sq] using hv_norm
    rw [this, mul_one]
  have hquad : dotProduct v ((1 + hilbertMat N * hilbertMat N) *ᵥ v) =
      (∑ j : Fin N, v j ^ 2) - ∑ r : Fin N, (hilbertMat N *ᵥ v) r ^ 2 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hilbertMat_transpose, Matrix.neg_mulVec, neg_dotProduct]
    simp only [dotProduct, sq]
    ring
  rw [← hdot, hquad]
  have hbd := hilbertMat_mulVec_norm_sq_le N v
  have hpi4 : (Real.pi / 4) ^ 2 ≤ 1 := by
    have h1 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    have h0 : 0 ≤ Real.pi / 4 := by positivity
    nlinarith
  have hv0 : 0 ≤ ∑ j : Fin N, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith

lemma menshovAux_transpose (N : ℕ) : (menshovAux N)ᵀ = menshovAux N := by
  dsimp only [menshovAux]
  set hM := menshovM_isHermitian N
  set U : Matrix (Fin N) (Fin N) ℝ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  have hstar : star U = Uᵀ := by rfl
  rw [hstar, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma menshovAux_sq (N : ℕ) :
    menshovAux N * menshovAux N = 1 + hilbertMat N * hilbertMat N := by
  dsimp only [menshovAux]
  set hM := menshovM_isHermitian N
  set U : Matrix (Fin N) (Fin N) ℝ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  set S := Matrix.diagonal (fun i => √(hM.eigenvalues i))
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hS2 : S * S = Matrix.diagonal hM.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    exact Real.mul_self_sqrt (menshovM_eigenvalues_nonneg N i)
  have hspec : U * Matrix.diagonal hM.eigenvalues * star U = 1 + hilbertMat N * hilbertMat N := by
    have h := hM.spectral_theorem
    have h' : (1 + hilbertMat N * hilbertMat N : Matrix (Fin N) (Fin N) ℝ) =
        U * Matrix.diagonal hM.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def] using h
    exact h'.symm
  calc (U * S * star U) * (U * S * star U)
      = U * S * (star U * U) * S * star U := by simp only [Matrix.mul_assoc]
    _ = U * (S * S) * star U := by rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal hM.eigenvalues * star U := by rw [hS2]
    _ = 1 + hilbertMat N * hilbertMat N := hspec

lemma menshovAux_comm (N : ℕ) :
    hilbertMat N * menshovAux N = menshovAux N * hilbertMat N := by
  let hM := menshovM_isHermitian N
  let M : Matrix (Fin N) (Fin N) ℝ := 1 + hilbertMat N * hilbertMat N
  let A := hilbertMat N
  let D := menshovAux N
  have hAM : A * M = M * A := by
    dsimp only [A, M]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hD_eig : ∀ i : Fin N, D *ᵥ ⇑(hM.eigenvectorBasis i) =
      √(hM.eigenvalues i) • ⇑(hM.eigenvectorBasis i) := by
    intro i
    dsimp only [D, menshovAux]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hM.star_eigenvectorUnitary_mulVec i]
    have hpi : Matrix.diagonal (fun j => √(hM.eigenvalues j)) *ᵥ Pi.single i (1 : ℝ) =
        √(hM.eigenvalues i) • Pi.single i (1 : ℝ) := by
      ext j
      rw [Matrix.mulVec_diagonal]
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [hpi, Matrix.mulVec_smul, hM.eigenvectorUnitary_mulVec i]
  have hD_on_eigenspace : ∀ (μ : ℝ) (w : Fin N → ℝ),
      M *ᵥ w = μ • w → D *ᵥ w = √μ • w := by
    intro μ w hw
    let wE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 w
    have hexp : wE = ∑ j : Fin N, ⟪hM.eigenvectorBasis j, wE⟫_ℝ • hM.eigenvectorBasis j := by
      simpa using (hM.eigenvectorBasis.sum_repr' wE).symm
    have hcoeff : ∀ j : Fin N, hM.eigenvalues j ≠ μ → ⟪hM.eigenvectorBasis j, wE⟫_ℝ = 0 := by
      intro j hne
      have h1 : dotProduct (⇑(hM.eigenvectorBasis j)) (M *ᵥ w) =
          μ * dotProduct (⇑(hM.eigenvectorBasis j)) w := by
        rw [hw, dotProduct_smul, smul_eq_mul]
      have h2 : dotProduct (⇑(hM.eigenvectorBasis j)) (M *ᵥ w) =
          hM.eigenvalues j * dotProduct (⇑(hM.eigenvectorBasis j)) w := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          show Mᵀ = M from hM, hM.mulVec_eigenvectorBasis j, smul_dotProduct, smul_eq_mul]
      have hdot0 : dotProduct (⇑(hM.eigenvectorBasis j)) w = 0 := by
        have : (hM.eigenvalues j - μ) * dotProduct (⇑(hM.eigenvectorBasis j)) w = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simpa [wE, dotProduct_comm] using hdot0
    have hw_eq : w = ∑ j : Fin N, ⟪hM.eigenvectorBasis j, wE⟫_ℝ • ⇑(hM.eigenvectorBasis j) := by
      have := congr_arg WithLp.ofLp hexp
      simpa [wE] using this
    calc D *ᵥ w
        = ∑ j : Fin N, ⟪hM.eigenvectorBasis j, wE⟫_ℝ • (D *ᵥ ⇑(hM.eigenvectorBasis j)) := by
          rw [hw_eq, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul]
      _ = ∑ j : Fin N, (⟪hM.eigenvectorBasis j, wE⟫_ℝ * √(hM.eigenvalues j)) •
            ⇑(hM.eigenvectorBasis j) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hD_eig j, smul_smul]
      _ = ∑ j : Fin N, (⟪hM.eigenvectorBasis j, wE⟫_ℝ * √μ) • ⇑(hM.eigenvectorBasis j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hne : hM.eigenvalues j = μ
          · rw [hne]
          · rw [hcoeff j hne]; simp
      _ = √μ • ∑ j : Fin N, ⟪hM.eigenvectorBasis j, wE⟫_ℝ • ⇑(hM.eigenvectorBasis j) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
      _ = √μ • w := by rw [← hw_eq]
  apply Matrix.ext_of_mulVec_single
  intro k
  suffices hvec : ∀ v : Fin N → ℝ, (A * D) *ᵥ v = (D * A) *ᵥ v by
    exact hvec (Pi.single k 1)
  intro v
  let vE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
  have hv_eq : v = ∑ i : Fin N, ⟪hM.eigenvectorBasis i, vE⟫_ℝ • ⇑(hM.eigenvectorBasis i) := by
    have := congr_arg WithLp.ofLp (hM.eigenvectorBasis.sum_repr' vE).symm
    simpa [vE] using this
  rw [hv_eq, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD_eig i, Matrix.mulVec_smul]
  have hMeig : M *ᵥ (A *ᵥ ⇑(hM.eigenvectorBasis i)) =
      hM.eigenvalues i • (A *ᵥ ⇑(hM.eigenvectorBasis i)) := by
    rw [Matrix.mulVec_mulVec, ← hAM, ← Matrix.mulVec_mulVec, hM.mulVec_eigenvectorBasis i,
      Matrix.mulVec_smul]
  exact (hD_on_eigenspace (hM.eigenvalues i) (A *ᵥ ⇑(hM.eigenvectorBasis i)) hMeig).symm

noncomputable def menshovMat (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (hilbertMat N) (menshovAux N) (menshovAux N) (hilbertMat N)

lemma menshovMat_mul_transpose (N : ℕ) : menshovMat N * (menshovMat N)ᵀ = 1 := by
  simp only [menshovMat, Matrix.fromBlocks_transpose, hilbertMat_transpose, menshovAux_transpose,
    Matrix.fromBlocks_multiply, Matrix.mul_neg]
  rw [← menshovAux_comm N, menshovAux_sq N]
  have h1 : -(hilbertMat N * hilbertMat N) + (1 + hilbertMat N * hilbertMat N) = 1 := by abel
  have h2 : (1 + hilbertMat N * hilbertMat N) + -(hilbertMat N * hilbertMat N) = 1 := by abel
  have h3 : hilbertMat N * menshovAux N + -(hilbertMat N * menshovAux N) = 0 := by abel
  have h4 : -(hilbertMat N * menshovAux N) + hilbertMat N * menshovAux N = 0 := by abel
  rw [h1, h2, h3, h4]
  exact Matrix.fromBlocks_one

lemma menshovMat_transpose_mul (N : ℕ) : (menshovMat N)ᵀ * menshovMat N = 1 := by
  simp only [menshovMat, Matrix.fromBlocks_transpose, hilbertMat_transpose, menshovAux_transpose,
    Matrix.fromBlocks_multiply, Matrix.neg_mul]
  rw [menshovAux_comm N, menshovAux_sq N]
  have h1 : -(hilbertMat N * hilbertMat N) + (1 + hilbertMat N * hilbertMat N) = 1 := by abel
  have h2 : (1 + hilbertMat N * hilbertMat N) + -(hilbertMat N * hilbertMat N) = 1 := by abel
  have h3 : -(menshovAux N * hilbertMat N) + menshovAux N * hilbertMat N = 0 := by abel
  have h4 : menshovAux N * hilbertMat N + -(menshovAux N * hilbertMat N) = 0 := by abel
  rw [h1, h2, h3, h4]
  exact Matrix.fromBlocks_one

lemma menshovAux_col_norm_sq_le (N : ℕ) (j : Fin N) :
    ∑ r : Fin N, menshovAux N r j ^ 2 ≤ 1 := by
  have hdiag : (menshovAux N * menshovAux N) j j =
      (1 + hilbertMat N * hilbertMat N) j j := by rw [menshovAux_sq N]
  have hlhs : (menshovAux N * menshovAux N) j j = ∑ r : Fin N, menshovAux N r j ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : menshovAux N j r = menshovAux N r j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (menshovAux_transpose N) r) j
    rw [this, sq]
  have hrhs : (1 + hilbertMat N * hilbertMat N) j j =
      1 - ∑ r : Fin N, hilbertMat N r j ^ 2 := by
    rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply]
    have : ∑ r : Fin N, hilbertMat N j r * hilbertMat N r j =
        -∑ r : Fin N, hilbertMat N r j ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have htr : hilbertMat N j r = -hilbertMat N r j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hilbertMat_transpose N) r) j
      rw [htr, neg_mul, sq]
    linarith
  rw [hlhs, hrhs] at hdiag
  have hnn : 0 ≤ ∑ r : Fin N, hilbertMat N r j ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
  linarith

lemma harmonic_lower_bound (m : ℕ) :
    Real.log (m + 1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m))]
    have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hlog : Real.log ((m + 2 : ℝ) / (m + 1 : ℝ)) ≤ (1 : ℝ) / (m + 1 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < m + 2) hm)
      have heq : (m + 2 : ℝ) / (m + 1 : ℝ) - 1 = 1 / (m + 1 : ℝ) := by field_simp [hm.ne']; ring
      linarith
    rw [Real.log_div (by positivity) hm.ne'] at hlog
    push_cast
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    linarith

lemma harmonic_upper_bound (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ Real.log (m : ℝ) + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have ih' := ih (Nat.succ_le_succ (Nat.zero_le m))
      rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le _))]
      have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
      have hlog : Real.log ((m + 1 : ℝ) / (m + 2 : ℝ)) ≤ -(1 : ℝ) / (m + 2 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
        have heq : (m + 1 : ℝ) / (m + 2 : ℝ) - 1 = -(1 : ℝ) / (m + 2 : ℝ) := by
          field_simp [hm2.ne']; ring
        linarith
      rw [Real.log_div hm1.ne' hm2.ne'] at hlog
      push_cast at ih' ⊢
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      have hneg : -(1 : ℝ) / ((m : ℝ) + 2) = -(1 / ((m : ℝ) + 2)) := by ring
      linarith

lemma hilbertMat_diag_sum_bound (N : ℕ) (j₀ : Fin N) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val), hilbertMat N r j₀ ≤
      -(1 / 4 : ℝ) * Real.log (j₀.val + 1 : ℝ) := by
  have hsum : ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val), hilbertMat N r j₀ =
      -(1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 j₀.val, (1 : ℝ) / (k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => j₀.val - r.val) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_Icc]
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨⟨j₀.val - k, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · dsimp only; omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hne : r ≠ j₀ := fun h => by subst h; omega
      simp only [hilbertMat, hne, ↓reduceIte]
      rw [Nat.cast_sub hr.le]
      have hne1 : (j₀.val : ℝ) - (r.val : ℝ) ≠ 0 := by
        have : (r.val : ℝ) < (j₀.val : ℝ) := Nat.cast_lt.mpr hr
        linarith
      have hne2 : (r.val : ℝ) - (j₀.val : ℝ) ≠ 0 := fun h => hne1 (by linarith)
      field_simp [hne1, hne2]
      ring
  rw [hsum]
  have hlb := harmonic_lower_bound j₀.val
  linarith

lemma hilbertMat_off_sum_bound (N : ℕ) (hN : 1 ≤ N) (j j₀ : Fin N) :
    |∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val), hilbertMat N r j| ≤
      (1 / 2 : ℝ) * (Real.log (N : ℝ) + 1) := by
  have hjN : j.val < N := j.isLt
  calc |∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val), hilbertMat N r j|
      ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val), |hilbertMat N r j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin N, |hilbertMat N r j| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ = ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j.val), |hilbertMat N r j| +
        ∑ r ∈ Finset.univ.filter (fun r : Fin N => j.val < r.val), |hilbertMat N r j| := by
        have hsplit : ∑ r : Fin N, |hilbertMat N r j| =
            ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j.val), |hilbertMat N r j| +
            ∑ r ∈ Finset.univ.filter (fun r : Fin N => ¬ r.val < j.val), |hilbertMat N r j| :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
        rw [hsplit]
        congr 1
        refine (Finset.sum_subset ?_ ?_).symm
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          omega
        · intro r hr hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hnot
          have heq : r = j := Fin.ext (by omega)
          subst heq; simp [hilbertMat]
    _ ≤ (1 / 4 : ℝ) * (Real.log (N : ℝ) + 1) + (1 / 4 : ℝ) * (Real.log (N : ℝ) + 1) := by
        apply add_le_add
        · let S₁ := Finset.univ.filter (fun r : Fin N => r.val < j.val)
          have hrew : ∑ r ∈ S₁, |hilbertMat N r j| =
              ∑ k ∈ S₁.image (fun r : Fin N => j.val - r.val), (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun r hr => ?_
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              have hne : r ≠ j := fun h => by subst h; omega
              simp only [hilbertMat, hne, ↓reduceIte]
              rw [Nat.cast_sub hr.le, abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              have hpos : (0 : ℝ) < (j.val : ℝ) - (r.val : ℝ) := by
                have : (r.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hr; linarith
              rw [show |(r.val : ℝ) - (j.val : ℝ)| = (j.val : ℝ) - (r.val : ℝ) by
                rw [abs_sub_comm, abs_of_pos hpos]]
              field_simp [hpos.ne']
            · intro r₁ hr₁ r₂ hr₂ heq
              simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
              dsimp only at heq
              exact Fin.ext (by omega)
          have hsub : S₁.image (fun r : Fin N => j.val - r.val) ⊆ Finset.Icc 1 N := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
            simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp only [Finset.mem_Icc]
            omega
          have h1 : ∑ r ∈ S₁, |hilbertMat N r j| ≤
              ∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
            rw [hrew]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          rw [← Finset.mul_sum] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (harmonic_upper_bound N hN) (by norm_num))
        · let S₂ := Finset.univ.filter (fun r : Fin N => j.val < r.val)
          have hrew : ∑ r ∈ S₂, |hilbertMat N r j| =
              ∑ k ∈ S₂.image (fun r : Fin N => r.val - j.val), (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun r hr => ?_
              simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              have hne : r ≠ j := fun h => by subst h; omega
              simp only [hilbertMat, hne, ↓reduceIte]
              rw [Nat.cast_sub hr.le, abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
              have hpos : (0 : ℝ) < (r.val : ℝ) - (j.val : ℝ) := by
                have : (j.val : ℝ) < (r.val : ℝ) := Nat.cast_lt.mpr hr; linarith
              rw [abs_of_pos hpos]
              field_simp [hpos.ne']
            · intro r₁ hr₁ r₂ hr₂ heq
              simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
              dsimp only at heq
              exact Fin.ext (by omega)
          have hsub : S₂.image (fun r : Fin N => r.val - j.val) ⊆ Finset.Icc 1 N := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
            simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hrN : r.val < N := r.isLt
            simp only [Finset.mem_Icc]
            omega
          have h2 : ∑ r ∈ S₂, |hilbertMat N r j| ≤
              ∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ)) := by
            rw [hrew]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          rw [← Finset.mul_sum] at h2
          exact h2.trans (mul_le_mul_of_nonneg_left (harmonic_upper_bound N hN) (by norm_num))
    _ = (1 / 2 : ℝ) * (Real.log (N : ℝ) + 1) := by ring

lemma menshovAux_partial_sum_bound (N : ℕ) (j j₀ : Fin N) :
    |∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val), menshovAux N r j| ≤ √(N : ℝ) := by
  let S := Finset.univ.filter (fun r : Fin N => r.val < j₀.val)
  have hsq : (∑ r ∈ S, menshovAux N r j) ^ 2 ≤ (S.card : ℝ) * ∑ r ∈ S, menshovAux N r j ^ 2 := by
    have hnn : 0 ≤ ∑ r ∈ S, ∑ s ∈ S, (menshovAux N r j - menshovAux N s j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ r ∈ S, ∑ s ∈ S, (menshovAux N r j - menshovAux N s j) ^ 2 =
        2 * ((S.card : ℝ) * ∑ r ∈ S, menshovAux N r j ^ 2 - (∑ r ∈ S, menshovAux N r j) ^ 2) := by
      have h1 : ∀ r ∈ S, ∑ s ∈ S, (menshovAux N r j - menshovAux N s j) ^ 2 =
          (S.card : ℝ) * menshovAux N r j ^ 2 -
          2 * menshovAux N r j * ∑ s ∈ S, menshovAux N s j +
          ∑ s ∈ S, menshovAux N s j ^ 2 := by
        intro r _
        have hsub : ∀ s : Fin N, (menshovAux N r j - menshovAux N s j) ^ 2 =
            menshovAux N r j ^ 2 - 2 * menshovAux N r j * menshovAux N s j + menshovAux N s j ^ 2 :=
          fun s => by ring
        simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ r ∈ S, 2 * menshovAux N r j = 2 * ∑ r ∈ S, menshovAux N r j :=
        (Finset.mul_sum _ _ _).symm
      rw [h2]
      ring
    linarith
  have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  have hsum_le : ∑ r ∈ S, menshovAux N r j ^ 2 ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)).trans (menshovAux_col_norm_sq_le N j)
  have hle : (∑ r ∈ S, menshovAux N r j) ^ 2 ≤ (N : ℝ) := by
    calc (∑ r ∈ S, menshovAux N r j) ^ 2
        ≤ (S.card : ℝ) * ∑ r ∈ S, menshovAux N r j ^ 2 := hsq
      _ ≤ (N : ℝ) * 1 := mul_le_mul hcard hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
      _ = (N : ℝ) := mul_one _
  calc |∑ r ∈ S, menshovAux N r j|
      = √((∑ r ∈ S, menshovAux N r j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(N : ℝ) := Real.sqrt_le_sqrt hle

noncomputable def binomAmp (ℓ k : ℕ) (t : ℝ) : ℝ :=
  √((ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ) * t ^ k * (1 - t) ^ (ℓ - k))

private lemma stirlingSeq_le_exp_div_sqrt_two {n : ℕ} (hn : 1 ≤ n) :
    Stirling.stirlingSeq n ≤ Real.exp 1 / √2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simpa [Function.comp_def, Stirling.stirlingSeq_one] using h

private lemma stirling_const_lo :
    (1 / 2 : ℝ) ≤ 2 * (√Real.pi * √2) / Real.exp 1 ^ 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he272 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hprod_sq : (√Real.pi * √2) ^ 2 = 2 * Real.pi := by
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hge2 : (2 : ℝ) ≤ √Real.pi * √2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg Real.pi) (Real.sqrt_nonneg 2)]
  have he2 : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_pos 1]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.exp 1 ^ 2)]
  nlinarith

private lemma stirling_const_hi :
    Real.exp 1 * √5 / (√2 * Real.pi) ≤ 2 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he272 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hs5 : √5 < 2.3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hs2 : 1.4 < √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < √2 * Real.pi)]
  nlinarith [Real.exp_pos 1]

private lemma central_binom_bounds {ℓ k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ ℓ)
    (hp1 : (1 / 8 : ℝ) ≤ (k : ℝ) / (ℓ : ℝ)) (hp2 : (k : ℝ) / (ℓ : ℝ) ≤ (7 / 8 : ℝ)) :
    (1 : ℝ) / (2 * √(ℓ : ℝ)) ≤
      (Nat.choose ℓ k : ℝ) * ((k : ℝ) / (ℓ : ℝ)) ^ k * (1 - (k : ℝ) / (ℓ : ℝ)) ^ (ℓ - k) ∧
    (Nat.choose ℓ k : ℝ) * ((k : ℝ) / (ℓ : ℝ)) ^ k * (1 - (k : ℝ) / (ℓ : ℝ)) ^ (ℓ - k) ≤
      (2 : ℝ) / √(ℓ : ℝ) := by
  have hℓ0 : 0 < ℓ := by omega
  have hℓr : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ0
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmk : 1 ≤ ℓ - k := by omega
  have hmkr : (0 : ℝ) < ((ℓ - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : 1 - (k : ℝ) / (ℓ : ℝ) = ((ℓ - k : ℕ) : ℝ) / (ℓ : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ ℓ)]
    field_simp [hℓr.ne']
  have hfac : (Nat.choose ℓ k : ℝ) = (ℓ.factorial : ℝ) / ((k.factorial : ℝ) * ((ℓ - k).factorial : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ ℓ)
    have h' : (Nat.choose ℓ k : ℝ) * ((k.factorial : ℝ) * ((ℓ - k).factorial : ℝ)) = (ℓ.factorial : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using h : Nat.choose ℓ k * (k.factorial * (ℓ - k).factorial) = ℓ.factorial)
    have hpos : (k.factorial : ℝ) * ((ℓ - k).factorial : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hpos h'
  have hstir_eq : ∀ n : ℕ, 1 ≤ n →
      (n.factorial : ℝ) = Stirling.stirlingSeq n * √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    intro n hn
    have hpos : √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    rw [Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀ _ hpos]
  have hpow_exp : ((ℓ : ℝ) / Real.exp 1) ^ ℓ /
      (((k : ℝ) / Real.exp 1) ^ k * (((ℓ - k : ℕ) : ℝ) / Real.exp 1) ^ (ℓ - k)) *
      (((k : ℝ) / (ℓ : ℝ)) ^ k * (((ℓ - k : ℕ) : ℝ) / (ℓ : ℝ)) ^ (ℓ - k)) = 1 := by
    rw [div_pow, div_pow, div_pow, div_pow, div_pow]
    have h1 : (Real.exp 1) ^ k * (Real.exp 1) ^ (ℓ - k) = (Real.exp 1) ^ ℓ := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ ℓ)]
    have h2 : (ℓ : ℝ) ^ k * (ℓ : ℝ) ^ (ℓ - k) = (ℓ : ℝ) ^ ℓ := by
      rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ ℓ)]
    have hexp0 : (Real.exp 1) ^ ℓ ≠ 0 := by positivity
    have hek0 : (Real.exp 1) ^ k ≠ 0 := by positivity
    have hemk0 : (Real.exp 1) ^ (ℓ - k) ≠ 0 := by positivity
    have hℓp0 : (ℓ : ℝ) ^ ℓ ≠ 0 := by positivity
    have hℓk0 : (ℓ : ℝ) ^ k ≠ 0 := by positivity
    have hℓmk0 : (ℓ : ℝ) ^ (ℓ - k) ≠ 0 := by positivity
    have hkp0 : (k : ℝ) ^ k ≠ 0 := by positivity
    have hmkp0 : ((ℓ - k : ℕ) : ℝ) ^ (ℓ - k) ≠ 0 := by positivity
    field_simp [hexp0, hek0, hemk0, hℓp0, hℓk0, hℓmk0, hkp0, hmkp0]
    rw [show (ℓ : ℝ) ^ ℓ * (Real.exp 1) ^ k * (Real.exp 1) ^ (ℓ - k) =
        (ℓ : ℝ) ^ ℓ * ((Real.exp 1) ^ k * (Real.exp 1) ^ (ℓ - k)) by ring, h1]
    rw [show (Real.exp 1) ^ ℓ * (ℓ : ℝ) ^ k * (ℓ : ℝ) ^ (ℓ - k) =
        (Real.exp 1) ^ ℓ * ((ℓ : ℝ) ^ k * (ℓ : ℝ) ^ (ℓ - k)) by ring, h2]
    ring
  have hmain : (Nat.choose ℓ k : ℝ) * ((k : ℝ) / (ℓ : ℝ)) ^ k * (1 - (k : ℝ) / (ℓ : ℝ)) ^ (ℓ - k) =
      (Stirling.stirlingSeq ℓ / (Stirling.stirlingSeq k * Stirling.stirlingSeq (ℓ - k))) *
      (√(2 * (ℓ : ℝ)) / (√(2 * (k : ℝ)) * √(2 * ((ℓ - k : ℕ) : ℝ)))) := by
    rw [hsub, hfac, hstir_eq ℓ (by omega), hstir_eq k hk1, hstir_eq (ℓ - k) hmk]
    set A := Stirling.stirlingSeq ℓ
    set B := Stirling.stirlingSeq k
    set C := Stirling.stirlingSeq (ℓ - k)
    set sℓ := √(2 * (ℓ : ℝ))
    set sk := √(2 * (k : ℝ))
    set smk := √(2 * ((ℓ - k : ℕ) : ℝ))
    set Pℓ := ((ℓ : ℝ) / Real.exp 1) ^ ℓ
    set Pk := ((k : ℝ) / Real.exp 1) ^ k
    set Pmk := (((ℓ - k : ℕ) : ℝ) / Real.exp 1) ^ (ℓ - k)
    set Qk := ((k : ℝ) / (ℓ : ℝ)) ^ k
    set Qmk := (((ℓ - k : ℕ) : ℝ) / (ℓ : ℝ)) ^ (ℓ - k)
    have hcalc : A * sℓ * Pℓ / (B * sk * Pk * (C * smk * Pmk)) * Qk * Qmk =
        (A / (B * C)) * (sℓ / (sk * smk)) * (Pℓ / (Pk * Pmk) * (Qk * Qmk)) := by ring
    rw [hcalc, hpow_exp, mul_one]
  set p := (k : ℝ) / (ℓ : ℝ)
  have hsqrt_simp : √(2 * (ℓ : ℝ)) / (√(2 * (k : ℝ)) * √(2 * ((ℓ - k : ℕ) : ℝ))) =
      1 / √(2 * (ℓ : ℝ) * p * (1 - p)) := by
    have hprod : 2 * (ℓ : ℝ) * p * (1 - p) = 2 * (k : ℝ) * ((ℓ - k : ℕ) : ℝ) / (ℓ : ℝ) := by
      simp only [p, hsub]
      field_simp [hℓr.ne']
    have hlhs_pos : 0 < √(2 * (k : ℝ)) * √(2 * ((ℓ - k : ℕ) : ℝ)) := by positivity
    have hden_pos : 0 < √(2 * (ℓ : ℝ) * p * (1 - p)) := by
      rw [hprod]; positivity
    have hsq_eq : (√(2 * (ℓ : ℝ)) / (√(2 * (k : ℝ)) * √(2 * ((ℓ - k : ℕ) : ℝ)))) ^ 2 =
        (1 / √(2 * (ℓ : ℝ) * p * (1 - p))) ^ 2 := by
      rw [div_pow, mul_pow, div_pow, one_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by rw [hprod]; positivity), hprod]
      field_simp [hℓr.ne', hkr.ne', hmkr.ne']
    have hnn1 : 0 ≤ √(2 * (ℓ : ℝ)) / (√(2 * (k : ℝ)) * √(2 * ((ℓ - k : ℕ) : ℝ))) := by positivity
    have hnn2 : 0 ≤ 1 / √(2 * (ℓ : ℝ) * p * (1 - p)) := by positivity
    nlinarith [sq_nonneg ((√(2 * (ℓ : ℝ)) / (√(2 * (k : ℝ)) * √(2 * ((ℓ - k : ℕ) : ℝ)))) -
      1 / √(2 * (ℓ : ℝ) * p * (1 - p)))]
  rw [hmain, hsqrt_simp]
  have hsℓ_lo : √Real.pi ≤ Stirling.stirlingSeq ℓ := Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hsk_lo : √Real.pi ≤ Stirling.stirlingSeq k := Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hsmk_lo : √Real.pi ≤ Stirling.stirlingSeq (ℓ - k) := Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hsℓ_hi : Stirling.stirlingSeq ℓ ≤ Real.exp 1 / √2 := stirlingSeq_le_exp_div_sqrt_two (by omega)
  have hsk_hi : Stirling.stirlingSeq k ≤ Real.exp 1 / √2 := stirlingSeq_le_exp_div_sqrt_two hk1
  have hsmk_hi : Stirling.stirlingSeq (ℓ - k) ≤ Real.exp 1 / √2 := stirlingSeq_le_exp_div_sqrt_two hmk
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he272 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hp_prod_lo : (1 / 10 : ℝ) ≤ p * (1 - p) := by nlinarith
  have hp_prod_hi : p * (1 - p) ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hsqrt_p_lo : √(2 * (ℓ : ℝ) * p * (1 - p)) ≤ √((ℓ : ℝ) / 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsqrt_p_hi : √((ℓ : ℝ) / 5) ≤ √(2 * (ℓ : ℝ) * p * (1 - p)) := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hs2_sq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hspi_sq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hsℓ_pos : 0 < Stirling.stirlingSeq ℓ := lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) hsℓ_lo
  have hsk_pos : 0 < Stirling.stirlingSeq k := lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) hsk_lo
  have hsmk_pos : 0 < Stirling.stirlingSeq (ℓ - k) := lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) hsmk_lo
  constructor
  · have hratio_lo : √Real.pi / ((Real.exp 1 / √2) * (Real.exp 1 / √2)) ≤
        Stirling.stirlingSeq ℓ / (Stirling.stirlingSeq k * Stirling.stirlingSeq (ℓ - k)) := by
      have hden_le : Stirling.stirlingSeq k * Stirling.stirlingSeq (ℓ - k) ≤
          (Real.exp 1 / √2) * (Real.exp 1 / √2) :=
        mul_le_mul hsk_hi hsmk_hi hsmk_pos.le (by positivity)
      exact div_le_div₀ (by positivity) hsℓ_lo (mul_pos hsk_pos hsmk_pos) hden_le
    have hinv_lo : 1 / √((ℓ : ℝ) / 2) ≤ 1 / √(2 * (ℓ : ℝ) * p * (1 - p)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by nlinarith)) hsqrt_p_lo
    have hmul_lo := mul_le_mul hratio_lo hinv_lo (by positivity)
      (div_nonneg hsℓ_pos.le (mul_nonneg hsk_pos.le hsmk_pos.le))
    refine le_trans ?_ hmul_lo
    have hconst : (1 / 2 : ℝ) * (1 / √(ℓ : ℝ)) ≤
        (√Real.pi / ((Real.exp 1 / √2) * (Real.exp 1 / √2))) * (1 / √((ℓ : ℝ) / 2)) := by
      have h1 : (Real.exp 1 / √2) * (Real.exp 1 / √2) = Real.exp 1 ^ 2 / 2 := by
        rw [div_mul_div_comm, hs2_sq, sq]
      have h2 : 1 / √((ℓ : ℝ) / 2) = √2 / √(ℓ : ℝ) := by
        rw [Real.sqrt_div hℓr.le, one_div_div]
      rw [h1, h2]
      have h3 : √Real.pi / (Real.exp 1 ^ 2 / 2) * (√2 / √(ℓ : ℝ)) =
          (2 * (√Real.pi * √2) / Real.exp 1 ^ 2) * (1 / √(ℓ : ℝ)) := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right stirling_const_lo (by positivity)
    rw [show (1 : ℝ) / (2 * √(ℓ : ℝ)) = (1 / 2 : ℝ) * (1 / √(ℓ : ℝ)) by ring]
    exact hconst
  · have hratio_hi : Stirling.stirlingSeq ℓ / (Stirling.stirlingSeq k * Stirling.stirlingSeq (ℓ - k)) ≤
        (Real.exp 1 / √2) / (√Real.pi * √Real.pi) := by
      have hden_ge : √Real.pi * √Real.pi ≤ Stirling.stirlingSeq k * Stirling.stirlingSeq (ℓ - k) :=
        mul_le_mul hsk_lo hsmk_lo (Real.sqrt_nonneg _) hsk_pos.le
      exact div_le_div₀ (by positivity) hsℓ_hi (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr Real.pi_pos)) hden_ge
    have hinv_hi : 1 / √(2 * (ℓ : ℝ) * p * (1 - p)) ≤ 1 / √((ℓ : ℝ) / 5) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsqrt_p_hi
    have hmul_hi := mul_le_mul hratio_hi hinv_hi (by positivity) (by positivity)
    refine le_trans hmul_hi ?_
    have h2 : 1 / √((ℓ : ℝ) / 5) = √5 / √(ℓ : ℝ) := by
      rw [Real.sqrt_div hℓr.le, one_div_div]
    rw [hspi_sq, h2]
    have h3 : Real.exp 1 / √2 / Real.pi * (√5 / √(ℓ : ℝ)) =
        (Real.exp 1 * √5 / (√2 * Real.pi)) * (1 / √(ℓ : ℝ)) := by ring
    rw [h3, show (2 : ℝ) / √(ℓ : ℝ) = 2 * (1 / √(ℓ : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right stirling_const_hi (by positivity)

private lemma kl_ge_two_sq {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    2 * (t - p) ^ 2 ≤ p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)) := by
  let g : ℝ → ℝ := fun x =>
    p * Real.log (p / x) + (1 - p) * Real.log ((1 - p) / (1 - x)) - 2 * (x - p) ^ 2
  have hgp : g p = 0 := by
    simp only [g, div_self hp0.ne', div_self (by linarith : 1 - p ≠ 0), Real.log_one, mul_zero,
      sub_self, zero_pow two_ne_zero, add_zero]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((x - p) * (1 - 2 * x) ^ 2 / (x * (1 - x))) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (p / y)) (-1 / x) x := by
      have h' : HasDerivAt (fun y : ℝ => p / y) (-p / x ^ 2) x :=
        ((hasDerivAt_const x p).div (hasDerivAt_id' x) hx0).congr_deriv (by ring)
      exact (h'.log (div_ne_zero hp0.ne' hx0)).congr_deriv (by field_simp [hp0.ne', hx0])
    have hd2 : HasDerivAt (fun y : ℝ => Real.log ((1 - p) / (1 - y))) (1 / (1 - x)) x := by
      have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
      have h' : HasDerivAt (fun y : ℝ => (1 - p) / (1 - y)) ((1 - p) / (1 - x) ^ 2) x :=
        ((hasDerivAt_const x (1 - p)).div hden hx1).congr_deriv (by ring)
      exact (h'.log (div_ne_zero (by linarith : 1 - p ≠ 0) hx1)).congr_deriv
        (by field_simp [hx1, (by linarith : 1 - p ≠ 0)])
    have hd3 : HasDerivAt (fun y : ℝ => 2 * (y - p) ^ 2) (4 * (x - p)) x := by
      have hsub : HasDerivAt (fun y : ℝ => y - p) 1 x :=
        ((hasDerivAt_id' x).sub (hasDerivAt_const x p)).congr_deriv (by ring)
      exact ((hsub.pow 2).const_mul 2).congr_deriv (by ring)
    have hsum := ((hd1.const_mul p).add (hd2.const_mul (1 - p))).sub hd3
    exact hsum.congr_deriv (by field_simp [hx0, hx1]; ring)
  have hge0 : 0 ≤ g t := by
    rcases le_total p t with hpt | htp
    · rw [← hgp]
      refine monotoneOn_of_deriv_nonneg (convex_Icc p t) ?_ ?_ ?_ ⟨le_rfl, hpt⟩ ⟨hpt, le_rfl⟩ hpt
      · intro x hx
        exact (hderiv x ⟨lt_of_lt_of_le hp0 hx.1, lt_of_le_of_lt hx.2 ht1⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨lt_trans hp0 hx.1, lt_trans hx.2 ht1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨lt_trans hp0 hx.1, lt_trans hx.2 ht1⟩).deriv]
        have hx0 : 0 < x := lt_trans hp0 hx.1
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        have hxp : 0 ≤ x - p := by linarith [hx.1]
        positivity
    · rw [← hgp]
      refine antitoneOn_of_deriv_nonpos (convex_Icc t p) ?_ ?_ ?_ ⟨le_rfl, htp⟩ ⟨htp, le_rfl⟩ htp
      · intro x hx
        exact (hderiv x ⟨lt_of_lt_of_le ht0 hx.1, lt_of_le_of_lt hx.2 hp1⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨lt_trans ht0 hx.1, lt_trans hx.2 hp1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hderiv x ⟨lt_trans ht0 hx.1, lt_trans hx.2 hp1⟩).deriv]
        have hx0 : 0 < x := lt_trans ht0 hx.1
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        have hxp : x - p ≤ 0 := by linarith [hx.2]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hxp (sq_nonneg _)) (by positivity)
  simp only [g] at hge0
  linarith

private lemma kl_le_ten_sq {p t : ℝ} (hp1 : (1 / 8 : ℝ) ≤ p) (hp2 : p ≤ (3 / 8 : ℝ))
    (ht1 : (1 / 16 : ℝ) ≤ t) (ht2 : t ≤ (7 / 16 : ℝ)) :
    p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)) ≤ 10 * (t - p) ^ 2 := by
  let g : ℝ → ℝ := fun x =>
    10 * (x - p) ^ 2 - (p * Real.log (p / x) + (1 - p) * Real.log ((1 - p) / (1 - x)))
  have hgp : g p = 0 := by
    simp only [g, div_self (by linarith : p ≠ 0), div_self (by linarith : 1 - p ≠ 0),
      Real.log_one, mul_zero, sub_self, zero_pow two_ne_zero, add_zero]
  have hderiv : ∀ x ∈ Set.Icc (1 / 16 : ℝ) (7 / 16 : ℝ),
      HasDerivAt g ((x - p) * (20 - 1 / (x * (1 - x)))) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (p / y)) (-1 / x) x := by
      have h' : HasDerivAt (fun y : ℝ => p / y) (-p / x ^ 2) x :=
        ((hasDerivAt_const x p).div (hasDerivAt_id' x) hx0).congr_deriv (by ring)
      exact (h'.log (div_ne_zero (by linarith : p ≠ 0) hx0)).congr_deriv
        (by field_simp [(by linarith : p ≠ 0), hx0])
    have hd2 : HasDerivAt (fun y : ℝ => Real.log ((1 - p) / (1 - y))) (1 / (1 - x)) x := by
      have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)
      have h' : HasDerivAt (fun y : ℝ => (1 - p) / (1 - y)) ((1 - p) / (1 - x) ^ 2) x :=
        ((hasDerivAt_const x (1 - p)).div hden hx1).congr_deriv (by ring)
      exact (h'.log (div_ne_zero (by linarith : 1 - p ≠ 0) hx1)).congr_deriv
        (by field_simp [hx1, (by linarith : 1 - p ≠ 0)])
    have hd3 : HasDerivAt (fun y : ℝ => 10 * (y - p) ^ 2) (20 * (x - p)) x := by
      have hsub : HasDerivAt (fun y : ℝ => y - p) 1 x :=
        ((hasDerivAt_id' x).sub (hasDerivAt_const x p)).congr_deriv (by ring)
      exact ((hsub.pow 2).const_mul 10).congr_deriv (by ring)
    have hdiff := hd3.sub ((hd1.const_mul p).add (hd2.const_mul (1 - p)))
    exact hdiff.congr_deriv (by field_simp [hx0, hx1]; ring)
  have hpos_fac : ∀ x ∈ Set.Icc (1 / 16 : ℝ) (7 / 16 : ℝ), 0 ≤ 20 - 1 / (x * (1 - x)) := by
    intro x hx
    have hprod : (1 / 20 : ℝ) ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
    have hdiv : 1 / (x * (1 - x)) ≤ 20 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hge0 : 0 ≤ g t := by
    rcases le_total p t with hpt | htp
    · rw [← hgp]
      refine monotoneOn_of_deriv_nonneg (convex_Icc p t) ?_ ?_ ?_ ⟨le_rfl, hpt⟩ ⟨hpt, le_rfl⟩ hpt
      · intro x hx
        exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Icc (1 / 16 : ℝ) (7 / 16 : ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [(hderiv x hx').deriv]
        exact mul_nonneg (by linarith [hx.1]) (hpos_fac x hx')
    · rw [← hgp]
      refine antitoneOn_of_deriv_nonpos (convex_Icc t p) ?_ ?_ ?_ ⟨le_rfl, htp⟩ ⟨htp, le_rfl⟩ htp
      · intro x hx
        exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Icc (1 / 16 : ℝ) (7 / 16 : ℝ) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [(hderiv x hx').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (hpos_fac x hx')
  simp only [g] at hge0
  linarith

lemma binomAmp_le {ℓ k : ℕ} {t : ℝ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ ℓ)
    (hp1 : (1 / 8 : ℝ) ≤ (k : ℝ) / (ℓ : ℝ)) (hp2 : (k : ℝ) / (ℓ : ℝ) ≤ (7 / 8 : ℝ))
    (ht0 : 0 < t) (ht1 : t < 1) :
    binomAmp ℓ k t ≤ 2 * √(√(ℓ : ℝ)) * Real.exp (-(ℓ : ℝ) * (t - (k : ℝ) / (ℓ : ℝ)) ^ 2) := by
  set p := (k : ℝ) / (ℓ : ℝ)
  have hℓr : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < p := by linarith
  have hp1' : p < 1 := by linarith
  have hkl := kl_ge_two_sq hp0 hp1' ht0 ht1
  have hpow : t ^ k * (1 - t) ^ (ℓ - k) =
      p ^ k * (1 - p) ^ (ℓ - k) * Real.exp (-(ℓ : ℝ) * (p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)))) := by
    have h1 : (ℓ : ℝ) * p = (k : ℝ) := mul_div_cancel₀ _ hℓr.ne'
    have h2 : (ℓ : ℝ) * (1 - p) = ((ℓ - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ ℓ)]
      simp only [p]
      field_simp [hℓr.ne']
    have hlog_eq : -(ℓ : ℝ) * (p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t))) =
        (k : ℝ) * Real.log (t / p) + ((ℓ - k : ℕ) : ℝ) * Real.log ((1 - t) / (1 - p)) := by
      rw [Real.log_div hp0.ne' ht0.ne', Real.log_div ht0.ne' hp0.ne',
        Real.log_div (by linarith : 1 - p ≠ 0) (by linarith : 1 - t ≠ 0),
        Real.log_div (by linarith : 1 - t ≠ 0) (by linarith : 1 - p ≠ 0)]
      rw [← h1, ← h2]
      ring
    have h1t_pos : 0 < 1 - t := by linarith
    have h1p_pos : 0 < 1 - p := by linarith
    rw [hlog_eq, Real.exp_add,
      show (k : ℝ) * Real.log (t / p) = Real.log ((t / p) ^ k) by rw [Real.log_pow],
      show ((ℓ - k : ℕ) : ℝ) * Real.log ((1 - t) / (1 - p)) = Real.log (((1 - t) / (1 - p)) ^ (ℓ - k)) by rw [Real.log_pow],
      Real.exp_log (pow_pos (div_pos ht0 hp0) k),
      Real.exp_log (pow_pos (div_pos h1t_pos h1p_pos) (ℓ - k)), div_pow t p, div_pow (1 - t) (1 - p)]
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
    have h1pk0 : (1 - p) ^ (ℓ - k) ≠ 0 := pow_ne_zero (ℓ - k) h1p_pos.ne'
    calc t ^ k * (1 - t) ^ (ℓ - k)
        = (p ^ k * (t ^ k / p ^ k)) * ((1 - p) ^ (ℓ - k) * ((1 - t) ^ (ℓ - k) / (1 - p) ^ (ℓ - k))) := by
          rw [mul_div_cancel₀ _ hpk0, mul_div_cancel₀ _ h1pk0]
      _ = p ^ k * (1 - p) ^ (ℓ - k) * (t ^ k / p ^ k * ((1 - t) ^ (ℓ - k) / (1 - p) ^ (ℓ - k))) := by ring
  have hexp_le : Real.exp (-(ℓ : ℝ) * (p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)))) ≤
      Real.exp (-2 * (ℓ : ℝ) * (t - p) ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hcb := (central_binom_bounds hk1 hk2 hp1 hp2).2
  have hℓ1 : (ℓ + 1 : ℝ) ≤ 2 * (ℓ : ℝ) := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    linarith
  have hrad : (ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ) * t ^ k * (1 - t) ^ (ℓ - k) ≤
      (2 * √(√(ℓ : ℝ)) * Real.exp (-(ℓ : ℝ) * (t - p) ^ 2)) ^ 2 := by
    have h1 : (ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ) * t ^ k * (1 - t) ^ (ℓ - k) =
        (ℓ + 1 : ℝ) * ((Nat.choose ℓ k : ℝ) * p ^ k * (1 - p) ^ (ℓ - k)) *
        Real.exp (-(ℓ : ℝ) * (p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)))) := by
      rw [mul_assoc ((ℓ + 1 : ℝ) * _), hpow]; ring
    rw [h1]
    calc (ℓ + 1 : ℝ) * ((Nat.choose ℓ k : ℝ) * p ^ k * (1 - p) ^ (ℓ - k)) *
          Real.exp (-(ℓ : ℝ) * (p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t))))
        ≤ (2 * (ℓ : ℝ)) * ((2 : ℝ) / √(ℓ : ℝ)) * Real.exp (-2 * (ℓ : ℝ) * (t - p) ^ 2) := by
          gcongr
      _ = 4 * √(ℓ : ℝ) * Real.exp (-(ℓ : ℝ) * (t - p) ^ 2) ^ 2 := by
          rw [← Real.exp_nat_mul]
          have hsq : √(ℓ : ℝ) * √(ℓ : ℝ) = (ℓ : ℝ) := Real.mul_self_sqrt hℓr.le
          have hne : √(ℓ : ℝ) ≠ 0 := by positivity
          have hex : (2 : ℕ) * (-(ℓ : ℝ) * (t - p) ^ 2) = -2 * (ℓ : ℝ) * (t - p) ^ 2 := by push_cast; ring
          rw [hex]
          field_simp [hne]
          nlinarith [hsq]
      _ = (2 * √(√(ℓ : ℝ)) * Real.exp (-(ℓ : ℝ) * (t - p) ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
          ring
  rw [binomAmp]
  calc √((ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ) * t ^ k * (1 - t) ^ (ℓ - k))
      ≤ √((2 * √(√(ℓ : ℝ)) * Real.exp (-(ℓ : ℝ) * (t - p) ^ 2)) ^ 2) := Real.sqrt_le_sqrt hrad
    _ = 2 * √(√(ℓ : ℝ)) * Real.exp (-(ℓ : ℝ) * (t - p) ^ 2) := Real.sqrt_sq (by positivity)

lemma binomAmp_ge {ℓ k : ℕ} {t : ℝ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ ℓ)
    (hp1 : (1 / 8 : ℝ) ≤ (k : ℝ) / (ℓ : ℝ)) (hp2 : (k : ℝ) / (ℓ : ℝ) ≤ (3 / 8 : ℝ))
    (ht1 : (1 / 16 : ℝ) ≤ t) (ht2 : t ≤ (7 / 16 : ℝ))
    (hdist : |t - (k : ℝ) / (ℓ : ℝ)| ≤ 1 / (4 * √(ℓ : ℝ))) :
    (1 / 3 : ℝ) * √(√(ℓ : ℝ)) ≤ binomAmp ℓ k t := by
  set p := (k : ℝ) / (ℓ : ℝ)
  have hℓr : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith
  have hkl := kl_le_ten_sq hp1 hp2 ht1 ht2
  have hpow : t ^ k * (1 - t) ^ (ℓ - k) =
      p ^ k * (1 - p) ^ (ℓ - k) * Real.exp (-(ℓ : ℝ) * (p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)))) := by
    have h1 : (ℓ : ℝ) * p = (k : ℝ) := mul_div_cancel₀ _ hℓr.ne'
    have h2 : (ℓ : ℝ) * (1 - p) = ((ℓ - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ ℓ)]
      simp only [p]
      field_simp [hℓr.ne']
    have hlog_eq : -(ℓ : ℝ) * (p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t))) =
        (k : ℝ) * Real.log (t / p) + ((ℓ - k : ℕ) : ℝ) * Real.log ((1 - t) / (1 - p)) := by
      rw [Real.log_div hp0.ne' ht0.ne', Real.log_div ht0.ne' hp0.ne',
        Real.log_div (by linarith : 1 - p ≠ 0) (by linarith : 1 - t ≠ 0),
        Real.log_div (by linarith : 1 - t ≠ 0) (by linarith : 1 - p ≠ 0)]
      rw [← h1, ← h2]
      ring
    have h1t_pos : 0 < 1 - t := by linarith
    have h1p_pos : 0 < 1 - p := by linarith
    rw [hlog_eq, Real.exp_add,
      show (k : ℝ) * Real.log (t / p) = Real.log ((t / p) ^ k) by rw [Real.log_pow],
      show ((ℓ - k : ℕ) : ℝ) * Real.log ((1 - t) / (1 - p)) = Real.log (((1 - t) / (1 - p)) ^ (ℓ - k)) by rw [Real.log_pow],
      Real.exp_log (pow_pos (div_pos ht0 hp0) k),
      Real.exp_log (pow_pos (div_pos h1t_pos h1p_pos) (ℓ - k)), div_pow t p, div_pow (1 - t) (1 - p)]
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
    have h1pk0 : (1 - p) ^ (ℓ - k) ≠ 0 := pow_ne_zero (ℓ - k) h1p_pos.ne'
    calc t ^ k * (1 - t) ^ (ℓ - k)
        = (p ^ k * (t ^ k / p ^ k)) * ((1 - p) ^ (ℓ - k) * ((1 - t) ^ (ℓ - k) / (1 - p) ^ (ℓ - k))) := by
          rw [mul_div_cancel₀ _ hpk0, mul_div_cancel₀ _ h1pk0]
      _ = p ^ k * (1 - p) ^ (ℓ - k) * (t ^ k / p ^ k * ((1 - t) ^ (ℓ - k) / (1 - p) ^ (ℓ - k))) := by ring
  have hsq_dist : (t - p) ^ 2 ≤ 1 / (16 * (ℓ : ℝ)) := by
    have h1 : |t - p| ^ 2 ≤ (1 / (4 * √(ℓ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hdist 2
    rw [sq_abs, div_pow, one_pow, mul_pow, Real.sq_sqrt hℓr.le] at h1
    linarith
  have hexp_ge : Real.exp (-1) ≤
      Real.exp (-(ℓ : ℝ) * (p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)))) := by
    apply Real.exp_le_exp.mpr
    have h10 : (ℓ : ℝ) * (10 * (t - p) ^ 2) ≤ 10 / 16 := by
      have : (ℓ : ℝ) * (1 / (16 * (ℓ : ℝ))) = 1 / 16 := by field_simp [hℓr.ne']
      nlinarith
    nlinarith
  have hcb := (central_binom_bounds hk1 hk2 hp1 (by linarith)).1
  have hrad : ((1 / 3 : ℝ) * √(√(ℓ : ℝ))) ^ 2 ≤
      (ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ) * t ^ k * (1 - t) ^ (ℓ - k) := by
    have h1 : (ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ) * t ^ k * (1 - t) ^ (ℓ - k) =
        (ℓ + 1 : ℝ) * ((Nat.choose ℓ k : ℝ) * p ^ k * (1 - p) ^ (ℓ - k)) *
        Real.exp (-(ℓ : ℝ) * (p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)))) := by
      rw [mul_assoc ((ℓ + 1 : ℝ) * _), hpow]; ring
    rw [h1]
    have hcb_nn : 0 ≤ (Nat.choose ℓ k : ℝ) * p ^ k * (1 - p) ^ (ℓ - k) :=
      le_trans (by positivity) hcb
    have hle1 : (ℓ : ℝ) * (1 / (2 * √(ℓ : ℝ))) * Real.exp (-1) ≤
        (ℓ + 1 : ℝ) * ((Nat.choose ℓ k : ℝ) * p ^ k * (1 - p) ^ (ℓ - k)) *
        Real.exp (-(ℓ : ℝ) * (p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)))) := by
      have hmul1 : (ℓ : ℝ) * (1 / (2 * √(ℓ : ℝ))) ≤
          (ℓ + 1 : ℝ) * ((Nat.choose ℓ k : ℝ) * p ^ k * (1 - p) ^ (ℓ - k)) :=
        mul_le_mul (by linarith) hcb (by positivity) (by linarith)
      exact mul_le_mul hmul1 hexp_ge (Real.exp_pos _).le (mul_nonneg (by linarith) hcb_nn)
    refine le_trans ?_ hle1
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), Real.exp_neg]
    have hsq : √(ℓ : ℝ) * √(ℓ : ℝ) = (ℓ : ℝ) := Real.mul_self_sqrt hℓr.le
    have hne : √(ℓ : ℝ) ≠ 0 := by positivity
    have hsimp : (ℓ : ℝ) * (1 / (2 * √(ℓ : ℝ))) * (Real.exp 1)⁻¹ =
        (1 / (2 * Real.exp 1)) * √(ℓ : ℝ) := by
      field_simp [hne]
      nlinarith [hsq]
    rw [hsimp]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp 1)]
    have he272 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  rw [binomAmp]
  calc (1 / 3 : ℝ) * √(√(ℓ : ℝ))
      = √(((1 / 3 : ℝ) * √(√(ℓ : ℝ))) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ √((ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ) * t ^ k * (1 - t) ^ (ℓ - k)) := Real.sqrt_le_sqrt hrad

def degOf (N : ℕ) : ℕ := 4096 * N ^ 2
def mainIdx (N : ℕ) (j : Fin N) : ℕ := 512 * N ^ 2 + 640 * N * j.val
def auxIdx (N : ℕ) (j : Fin N) : ℕ := 2560 * N ^ 2 + 640 * N * j.val

noncomputable def yTrigVal (ℓ k : ℕ) (t φ₁ φ₂ : ℝ) : ℝ :=
  binomAmp ℓ k t / Real.pi * Real.cos ((k : ℝ) * φ₁ + ((ℓ - k : ℕ) : ℝ) * φ₂)

private lemma geom_sum_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, r ^ k ≤ 2 * r := by
  have hrew : ∑ k ∈ Finset.Icc 1 m, r ^ k = ∑ k ∈ Finset.range m, r ^ (k + 1) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro a ha b hb heq; simp only [Finset.mem_Icc] at ha hb; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      refine ⟨j + 1, ?_, by omega⟩; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; congr 1; omega
  rw [hrew]
  clear hrew
  induction m with
  | zero => simp; linarith
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hfac : ∑ k ∈ Finset.range m, r ^ (k + 1 + 1) = r * ∑ k ∈ Finset.range m, r ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfac, pow_one]
    nlinarith

private lemma fourth_root_degOf (N : ℕ) :
    √(√(degOf N : ℝ)) = 8 * √(N : ℝ) := by
  have h1 : (degOf N : ℝ) = (64 * (N : ℝ)) ^ 2 := by
    simp only [degOf]; push_cast; ring
  rw [h1, Real.sqrt_sq (by positivity),
    show 64 * (N : ℝ) = 8 ^ 2 * (N : ℝ) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]

private lemma mainIdx_bounds {N : ℕ} (hN : 16 ≤ N) (j : Fin N) :
    1 ≤ mainIdx N j ∧ mainIdx N j + 1 ≤ degOf N ∧
    (1 / 8 : ℝ) ≤ (mainIdx N j : ℝ) / (degOf N : ℝ) ∧
    (mainIdx N j : ℝ) / (degOf N : ℝ) ≤ (3 / 8 : ℝ) := by
  have hjlt : j.val < N := j.isLt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjlt' : (j.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hjlt
  refine ⟨by simp [mainIdx]; nlinarith, by simp [mainIdx, degOf]; nlinarith, ?_, ?_⟩
  · have h1 : (mainIdx N j : ℝ) = 512 * (N : ℝ) ^ 2 + 640 * (N : ℝ) * (j.val : ℝ) := by
      simp only [mainIdx]; push_cast; ring
    have h2 : (degOf N : ℝ) = 4096 * (N : ℝ) ^ 2 := by simp only [degOf]; push_cast; ring
    rw [h1, h2, le_div_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
  · have h1 : (mainIdx N j : ℝ) = 512 * (N : ℝ) ^ 2 + 640 * (N : ℝ) * (j.val : ℝ) := by
      simp only [mainIdx]; push_cast; ring
    have h2 : (degOf N : ℝ) = 4096 * (N : ℝ) ^ 2 := by simp only [degOf]; push_cast; ring
    rw [h1, h2, div_le_iff₀ (by positivity)]
    nlinarith

private lemma auxIdx_bounds {N : ℕ} (hN : 16 ≤ N) (j : Fin N) :
    1 ≤ auxIdx N j ∧ auxIdx N j + 1 ≤ degOf N ∧
    (5 / 8 : ℝ) ≤ (auxIdx N j : ℝ) / (degOf N : ℝ) ∧
    (auxIdx N j : ℝ) / (degOf N : ℝ) ≤ (7 / 8 : ℝ) := by
  have hjlt : j.val < N := j.isLt
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hjlt' : (j.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hjlt
  refine ⟨by simp [auxIdx]; nlinarith, by simp [auxIdx, degOf]; nlinarith, ?_, ?_⟩
  · have h1 : (auxIdx N j : ℝ) = 2560 * (N : ℝ) ^ 2 + 640 * (N : ℝ) * (j.val : ℝ) := by
      simp only [auxIdx]; push_cast; ring
    have h2 : (degOf N : ℝ) = 4096 * (N : ℝ) ^ 2 := by simp only [degOf]; push_cast; ring
    rw [h1, h2, le_div_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
  · have h1 : (auxIdx N j : ℝ) = 2560 * (N : ℝ) ^ 2 + 640 * (N : ℝ) * (j.val : ℝ) := by
      simp only [auxIdx]; push_cast; ring
    have h2 : (degOf N : ℝ) = 4096 * (N : ℝ) ^ 2 := by simp only [degOf]; push_cast; ring
    rw [h1, h2, div_le_iff₀ (by positivity)]
    nlinarith

private lemma angular_main_lower {N : ℕ} (hN : 16 ≤ N) (j₀ : Fin N) (hj₀ : N / 2 ≤ j₀.val)
    {t φ₁ φ₂ : ℝ}
    (ht : |t - (mainIdx N j₀ : ℝ) / (degOf N : ℝ)| ≤ 1 / (256 * (N : ℝ)))
    (ht_rng : (1 / 16 : ℝ) ≤ t ∧ t ≤ (7 / 16 : ℝ))
    (hcos : (1 / 2 : ℝ) ≤ |Real.cos ((mainIdx N j₀ : ℝ) * φ₁ + ((degOf N - mainIdx N j₀ : ℕ) : ℝ) * φ₂)|) :
    (1 / (4 * Real.pi)) * Real.log (N : ℝ) ≤
      |((∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val), hilbertMat N r j₀) / √(N : ℝ)) *
        yTrigVal (degOf N) (mainIdx N j₀) t φ₁ φ₂| := by
  set S := Finset.univ.filter (fun r : Fin N => r.val < j₀.val)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrtℓ : √(degOf N : ℝ) = 64 * (N : ℝ) := by
    have h1 : (degOf N : ℝ) = (64 * (N : ℝ)) ^ 2 := by simp only [degOf]; push_cast; ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have hlog_half : (3 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((j₀.val : ℝ) + 1) := by
    have hj_ge : (N : ℝ) / 2 ≤ (j₀.val : ℝ) + 1 := by
      have : N ≤ 2 * (j₀.val + 1) := by omega
      have : (N : ℝ) ≤ 2 * ((j₀.val : ℝ) + 1) := by exact_mod_cast this
      linarith
    have hpow : (N : ℝ) ^ 3 ≤ ((N : ℝ) / 2) ^ 4 := by
      have hdiff : ((N : ℝ) / 2) ^ 4 - (N : ℝ) ^ 3 = (N : ℝ) ^ 3 * ((N : ℝ) - 16) / 16 := by ring
      have hnn : 0 ≤ (N : ℝ) ^ 3 * ((N : ℝ) - 16) / 16 :=
        div_nonneg (mul_nonneg (pow_nonneg hNpos.le 3) (by linarith)) (by norm_num)
      linarith
    have hlog_pow := Real.log_le_log (pow_pos hNpos 3) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) / 2) hj_ge
    push_cast at hlog_pow
    linarith
  have hmb := mainIdx_bounds hN j₀
  have hA_lb : (1 / 4 : ℝ) * Real.log ((j₀.val : ℝ) + 1) ≤ |∑ r ∈ S, hilbertMat N r j₀| := by
    have h := hilbertMat_diag_sum_bound N j₀
    have hlog_nn : 0 ≤ Real.log ((j₀.val : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j₀.val])
    have hneg : ∑ r ∈ S, hilbertMat N r j₀ ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith
  have hb_lb : (8 / 3 : ℝ) * √(N : ℝ) ≤ binomAmp (degOf N) (mainIdx N j₀) t := by
    have hdist : |t - (mainIdx N j₀ : ℝ) / (degOf N : ℝ)| ≤ 1 / (4 * √(degOf N : ℝ)) := by
      rw [hsqrtℓ]
      have : 4 * (64 * (N : ℝ)) = 256 * (N : ℝ) := by ring
      rw [this]; exact ht
    have h := binomAmp_ge hmb.1 hmb.2.1 hmb.2.2.1 hmb.2.2.2 ht_rng.1 ht_rng.2 hdist
    rw [fourth_root_degOf N] at h
    linarith
  have hlog_nn : 0 ≤ Real.log ((j₀.val : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j₀.val])
  have hb_nn : 0 ≤ binomAmp (degOf N) (mainIdx N j₀) t := Real.sqrt_nonneg _
  simp only [yTrigVal, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr hNpos),
    abs_of_pos Real.pi_pos, abs_of_nonneg hb_nn]
  have h1 : (1 / 4 : ℝ) * Real.log ((j₀.val : ℝ) + 1) / √(N : ℝ) ≤
      |∑ r ∈ S, hilbertMat N r j₀| / √(N : ℝ) :=
    div_le_div_of_nonneg_right hA_lb (Real.sqrt_nonneg _)
  have h2 : (8 / 3 : ℝ) * √(N : ℝ) / Real.pi * (1 / 2 : ℝ) ≤
      binomAmp (degOf N) (mainIdx N j₀) t / Real.pi *
        |Real.cos ((mainIdx N j₀ : ℝ) * φ₁ + ((degOf N - mainIdx N j₀ : ℕ) : ℝ) * φ₂)| :=
    mul_le_mul (div_le_div_of_nonneg_right hb_lb Real.pi_pos.le) hcos (by norm_num)
      (div_nonneg hb_nn Real.pi_pos.le)
  have h3 := mul_le_mul h1 h2 (by positivity) (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have hsimp : (1 / 4 : ℝ) * Real.log ((j₀.val : ℝ) + 1) / √(N : ℝ) *
      ((8 / 3 : ℝ) * √(N : ℝ) / Real.pi * (1 / 2 : ℝ)) =
      (1 / (3 * Real.pi)) * Real.log ((j₀.val : ℝ) + 1) := by
    have hne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    field_simp [hne, Real.pi_pos.ne']
    ring
  rw [hsimp] at h3
  have h4 : (1 / (4 * Real.pi)) * Real.log (N : ℝ) ≤ (1 / (3 * Real.pi)) * Real.log ((j₀.val : ℝ) + 1) := by
    have : (1 / (4 * Real.pi)) * Real.log (N : ℝ) = (1 / (3 * Real.pi)) * ((3 / 4 : ℝ) * Real.log (N : ℝ)) := by
      field_simp [Real.pi_pos.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left hlog_half (by positivity)
  exact le_trans h4 h3

private lemma angular_off_upper {N : ℕ} (hN : 16 ≤ N) (j₀ : Fin N)
    {t φ₁ φ₂ : ℝ}
    (ht : |t - (mainIdx N j₀ : ℝ) / (degOf N : ℝ)| ≤ 1 / (256 * (N : ℝ)))
    (ht0 : 0 < t) (ht1 : t < 1) :
    |∑ j ∈ Finset.univ.erase j₀,
        ((∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val), hilbertMat N r j) / √(N : ℝ)) *
          yTrigVal (degOf N) (mainIdx N j) t φ₁ φ₂| ≤
      (1 / (100 * Real.pi)) * (Real.log (N : ℝ) + 1) := by
  set S := Finset.univ.filter (fun r : Fin N => r.val < j₀.val)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have he81 : Real.exp (-81) ≤ 1 / 10000 := by
    rw [Real.exp_neg]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 81 ≤ Real.exp 81 := by
      calc (2 : ℝ) ^ 81 ≤ (Real.exp 1) ^ 81 := pow_le_pow_left₀ (by norm_num) h2e 81
        _ = Real.exp 81 := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (10000 : ℝ) ≤ (2 : ℝ) ^ 81 := by norm_num
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (le_trans hnum hpow)
  have hterm : ∀ j ∈ Finset.univ.erase j₀,
      |((∑ r ∈ S, hilbertMat N r j) / √(N : ℝ)) * yTrigVal (degOf N) (mainIdx N j) t φ₁ φ₂| ≤
      ((8 / Real.pi) * (Real.log (N : ℝ) + 1)) * (Real.exp (-81)) ^ (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))) := by
    intro j hj
    have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    set d : ℕ := Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))
    have hd1 : 1 ≤ d := by
      have : (j.val : ℤ) ≠ (j₀.val : ℤ) := fun h => hjne (Fin.ext (Int.ofNat.inj h))
      omega
    have hd_eq : |(j.val : ℝ) - (j₀.val : ℝ)| = (d : ℝ) := by
      rcases le_total j.val j₀.val with hle | hle
      · have hd' : d = j₀.val - j.val := by simp only [d]; omega
        rw [hd', Nat.cast_sub hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
      · have hd' : d = j.val - j₀.val := by simp only [d]; omega
        rw [hd', Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
    have hcenter : |(mainIdx N j : ℝ) / (degOf N : ℝ) - (mainIdx N j₀ : ℝ) / (degOf N : ℝ)| =
        10 * (d : ℝ) / (64 * (N : ℝ)) := by
      have h1 : (mainIdx N j : ℝ) - (mainIdx N j₀ : ℝ) = 640 * (N : ℝ) * ((j.val : ℝ) - (j₀.val : ℝ)) := by
        simp only [mainIdx]; push_cast; ring
      have h2 : (degOf N : ℝ) = 4096 * (N : ℝ) ^ 2 := by simp only [degOf]; push_cast; ring
      rw [← sub_div, h1, h2, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 640 * (N : ℝ)),
        abs_of_pos (by positivity : (0 : ℝ) < 4096 * (N : ℝ) ^ 2), hd_eq]
      field_simp [hNpos.ne']
      ring
    have hdist_ge : 9 * (d : ℝ) / (64 * (N : ℝ)) ≤ |t - (mainIdx N j : ℝ) / (degOf N : ℝ)| := by
      have htri := abs_sub_le ((mainIdx N j : ℝ) / (degOf N : ℝ)) t ((mainIdx N j₀ : ℝ) / (degOf N : ℝ))
      rw [abs_sub_comm ((mainIdx N j : ℝ) / (degOf N : ℝ)) t] at htri
      have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have h1 : 1 / (256 * (N : ℝ)) ≤ (d : ℝ) / (64 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h2 : 10 * (d : ℝ) / (64 * (N : ℝ)) - (d : ℝ) / (64 * (N : ℝ)) = 9 * (d : ℝ) / (64 * (N : ℝ)) := by ring
      linarith [hcenter, ht, htri]
    have hexp_le : Real.exp (-(degOf N : ℝ) * (t - (mainIdx N j : ℝ) / (degOf N : ℝ)) ^ 2) ≤
        (Real.exp (-81)) ^ d := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hsq : (9 * (d : ℝ) / (64 * (N : ℝ))) ^ 2 ≤ (t - (mainIdx N j : ℝ) / (degOf N : ℝ)) ^ 2 := by
        rw [← sq_abs (t - _)]
        exact pow_le_pow_left₀ (by positivity) hdist_ge 2
      have hℓsq : (degOf N : ℝ) * (9 * (d : ℝ) / (64 * (N : ℝ))) ^ 2 = 81 * (d : ℝ) ^ 2 := by
        have h2 : (degOf N : ℝ) = 4096 * (N : ℝ) ^ 2 := by simp only [degOf]; push_cast; ring
        rw [h2]; field_simp [hNpos.ne']; ring
      have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hℓnn : (0 : ℝ) ≤ (degOf N : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hsq hℓnn
      rw [hℓsq] at hmul
      linarith
    have hmb := mainIdx_bounds hN j
    have hb_ub : binomAmp (degOf N) (mainIdx N j) t ≤ 16 * √(N : ℝ) * (Real.exp (-81)) ^ d := by
      have h := binomAmp_le hmb.1 hmb.2.1 hmb.2.2.1 (by linarith [hmb.2.2.2]) ht0 ht1
      rw [fourth_root_degOf N] at h
      calc binomAmp (degOf N) (mainIdx N j) t
          ≤ 2 * (8 * √(N : ℝ)) * Real.exp (-(degOf N : ℝ) * (t - (mainIdx N j : ℝ) / (degOf N : ℝ)) ^ 2) := h
        _ ≤ 16 * √(N : ℝ) * (Real.exp (-81)) ^ d := by
            rw [show 2 * (8 * √(N : ℝ)) = 16 * √(N : ℝ) by ring]
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hA_ub := hilbertMat_off_sum_bound N (by omega) j j₀
    have hcos_ub : |Real.cos ((mainIdx N j : ℝ) * φ₁ + ((degOf N - mainIdx N j : ℕ) : ℝ) * φ₂)| ≤ 1 :=
      Real.abs_cos_le_one _
    have hb_nn : 0 ≤ binomAmp (degOf N) (mainIdx N j) t := Real.sqrt_nonneg _
    simp only [yTrigVal, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr hNpos),
      abs_of_pos Real.pi_pos, abs_of_nonneg hb_nn]
    have h1 : |∑ r ∈ S, hilbertMat N r j| / √(N : ℝ) ≤ ((1 / 2 : ℝ) * (Real.log (N : ℝ) + 1)) / √(N : ℝ) :=
      div_le_div_of_nonneg_right hA_ub (Real.sqrt_nonneg _)
    have h2 : binomAmp (degOf N) (mainIdx N j) t / Real.pi *
        |Real.cos ((mainIdx N j : ℝ) * φ₁ + ((degOf N - mainIdx N j : ℕ) : ℝ) * φ₂)| ≤
        (16 * √(N : ℝ) * (Real.exp (-81)) ^ d) / Real.pi * 1 :=
      mul_le_mul (div_le_div_of_nonneg_right hb_ub Real.pi_pos.le) hcos_ub (abs_nonneg _) (by positivity)
    calc |∑ r ∈ S, hilbertMat N r j| / √(N : ℝ) *
          (binomAmp (degOf N) (mainIdx N j) t / Real.pi *
            |Real.cos ((mainIdx N j : ℝ) * φ₁ + ((degOf N - mainIdx N j : ℕ) : ℝ) * φ₂)|)
        ≤ ((1 / 2 : ℝ) * (Real.log (N : ℝ) + 1)) / √(N : ℝ) *
          ((16 * √(N : ℝ) * (Real.exp (-81)) ^ d) / Real.pi * 1) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((8 / Real.pi) * (Real.log (N : ℝ) + 1)) * (Real.exp (-81)) ^ d := by
            have hne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
            field_simp [hne, Real.pi_pos.ne']
            ring
  have hgeom : ∑ j ∈ Finset.univ.erase j₀,
      (Real.exp (-81)) ^ (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))) ≤ 4 * Real.exp (-81) := by
    have hsplit_er : Finset.univ.erase j₀ =
        (Finset.univ.filter (fun j : Fin N => j.val < j₀.val)) ∪
        (Finset.univ.filter (fun j : Fin N => j₀.val < j.val)) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and, ne_eq, Fin.ext_iff]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin N => j.val < j₀.val))
        (Finset.univ.filter (fun j : Fin N => j₀.val < j.val)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [hsplit_er, Finset.sum_union hdisj]
    have hr0 : 0 ≤ Real.exp (-81) := (Real.exp_pos _).le
    have hr1 : Real.exp (-81) ≤ 1 / 2 := le_trans he81 (by norm_num)
    have hsum1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < j₀.val),
        (Real.exp (-81)) ^ (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))) ≤ 2 * Real.exp (-81) := by
      let T₁ := Finset.univ.filter (fun j : Fin N => j.val < j₀.val)
      have hrew : ∑ j ∈ T₁, (Real.exp (-81)) ^ (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))) =
          ∑ m ∈ T₁.image (fun j : Fin N => j₀.val - j.val), (Real.exp (-81)) ^ m := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          congr 1; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [T₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          dsimp only at heq
          exact Fin.ext (by omega)
      rw [hrew]
      have hsub : T₁.image (fun j : Fin N => j₀.val - j.val) ⊆ Finset.Icc 1 N := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have := j₀.isLt
        simp only [Finset.mem_Icc]; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (geom_sum_tail_le hr0 hr1 N)
    have hsum2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j₀.val < j.val),
        (Real.exp (-81)) ^ (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))) ≤ 2 * Real.exp (-81) := by
      let T₂ := Finset.univ.filter (fun j : Fin N => j₀.val < j.val)
      have hrew : ∑ j ∈ T₂, (Real.exp (-81)) ^ (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))) =
          ∑ m ∈ T₂.image (fun j : Fin N => j.val - j₀.val), (Real.exp (-81)) ^ m := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          congr 1; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [T₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          dsimp only at heq
          exact Fin.ext (by omega)
      rw [hrew]
      have hsub : T₂.image (fun j : Fin N => j.val - j₀.val) ⊆ Finset.Icc 1 N := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
        simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have := j.isLt
        simp only [Finset.mem_Icc]; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (geom_sum_tail_le hr0 hr1 N)
    linarith
  calc |∑ j ∈ Finset.univ.erase j₀,
          ((∑ r ∈ S, hilbertMat N r j) / √(N : ℝ)) * yTrigVal (degOf N) (mainIdx N j) t φ₁ φ₂|
      ≤ ∑ j ∈ Finset.univ.erase j₀,
          |((∑ r ∈ S, hilbertMat N r j) / √(N : ℝ)) * yTrigVal (degOf N) (mainIdx N j) t φ₁ φ₂| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ.erase j₀,
          ((8 / Real.pi) * (Real.log (N : ℝ) + 1)) * (Real.exp (-81)) ^ (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))) :=
        Finset.sum_le_sum hterm
    _ = ((8 / Real.pi) * (Real.log (N : ℝ) + 1)) *
          ∑ j ∈ Finset.univ.erase j₀, (Real.exp (-81)) ^ (Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((8 / Real.pi) * (Real.log (N : ℝ) + 1)) * (4 * (1 / 10000 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hgeom.trans (by linarith)) (by positivity)
    _ ≤ (1 / (100 * Real.pi)) * (Real.log (N : ℝ) + 1) := by
        have h1 : (8 / Real.pi) * (Real.log (N : ℝ) + 1) * (4 * (1 / 10000 : ℝ)) =
            (32 / (10000 * Real.pi)) * (Real.log (N : ℝ) + 1) := by ring
        rw [h1]
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [Real.pi_pos]

private lemma angular_aux_upper {N : ℕ} (hN : 16 ≤ N) (j₀ : Fin N)
    {t φ₁ φ₂ : ℝ} (ht0 : 0 < t) (ht2 : t ≤ (7 / 16 : ℝ)) :
    |∑ j : Fin N,
        ((∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val), menshovAux N r j) / √(N : ℝ)) *
          yTrigVal (degOf N) (auxIdx N j) t φ₁ φ₂| ≤
      1 / (100 * Real.pi) := by
  set S := Finset.univ.filter (fun r : Fin N => r.val < j₀.val)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ht1 : t < 1 := by linarith
  have hexp_aux : (N : ℝ) ^ 2 * Real.exp (-100 * (N : ℝ)) ≤ 1 / 1600 := by
    have h1 : (100 * (N : ℝ) / 3) ≤ Real.exp (100 * (N : ℝ) / 3) := by
      linarith [Real.add_one_le_exp (100 * (N : ℝ) / 3)]
    have h3 : (100 * (N : ℝ) / 3) ^ 3 ≤ Real.exp (100 * (N : ℝ)) := by
      calc (100 * (N : ℝ) / 3) ^ 3
          ≤ (Real.exp (100 * (N : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = Real.exp (100 * (N : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [show (-100 : ℝ) * (N : ℝ) = -(100 * (N : ℝ)) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have hnum : (N : ℝ) ^ 2 * 1600 ≤ (100 * (N : ℝ) / 3) ^ 3 := by
      have hdiff : (100 * (N : ℝ) / 3) ^ 3 - (N : ℝ) ^ 2 * 1600 =
          (N : ℝ) ^ 2 * (1000000 * (N : ℝ) - 43200) / 27 := by ring
      have hnn : 0 ≤ (N : ℝ) ^ 2 * (1000000 * (N : ℝ) - 43200) / 27 :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
      linarith
    linarith
  have hterm : ∀ j : Fin N,
      |((∑ r ∈ S, menshovAux N r j) / √(N : ℝ)) * yTrigVal (degOf N) (auxIdx N j) t φ₁ φ₂| ≤
      (16 * √(N : ℝ) / Real.pi) * Real.exp (-100 * (N : ℝ)) := by
    intro j
    have hab := auxIdx_bounds hN j
    have hD : |∑ r ∈ S, menshovAux N r j| / √(N : ℝ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hNpos)]
      exact menshovAux_partial_sum_bound N j j₀
    have hgap : (3 / 16 : ℝ) ≤ (auxIdx N j : ℝ) / (degOf N : ℝ) - t := by linarith [hab.2.2.1]
    have hexp_le : Real.exp (-(degOf N : ℝ) * (t - (auxIdx N j : ℝ) / (degOf N : ℝ)) ^ 2) ≤
        Real.exp (-100 * (N : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hsq : (9 / 256 : ℝ) ≤ (t - (auxIdx N j : ℝ) / (degOf N : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hgap 2
        linarith [show ((auxIdx N j : ℝ) / (degOf N : ℝ) - t) ^ 2 = (t - (auxIdx N j : ℝ) / (degOf N : ℝ)) ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (degOf N))
      have hℓeq : (degOf N : ℝ) = 4096 * (N : ℝ) ^ 2 := by simp only [degOf]; push_cast; ring
      have h144 : (100 : ℝ) * (N : ℝ) ≤ (degOf N : ℝ) * (9 / 256 : ℝ) := by
        rw [hℓeq]; nlinarith
      linarith
    have hb_ub : binomAmp (degOf N) (auxIdx N j) t ≤ 16 * √(N : ℝ) * Real.exp (-100 * (N : ℝ)) := by
      have h := binomAmp_le hab.1 hab.2.1 (by linarith [hab.2.2.1]) hab.2.2.2 ht0 ht1
      rw [fourth_root_degOf N] at h
      calc binomAmp (degOf N) (auxIdx N j) t
          ≤ 2 * (8 * √(N : ℝ)) * Real.exp (-(degOf N : ℝ) * (t - (auxIdx N j : ℝ) / (degOf N : ℝ)) ^ 2) := h
        _ ≤ 16 * √(N : ℝ) * Real.exp (-100 * (N : ℝ)) := by
            rw [show 2 * (8 * √(N : ℝ)) = 16 * √(N : ℝ) by ring]
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hcos_ub : |Real.cos ((auxIdx N j : ℝ) * φ₁ + ((degOf N - auxIdx N j : ℕ) : ℝ) * φ₂)| ≤ 1 :=
      Real.abs_cos_le_one _
    have hb_nn : 0 ≤ binomAmp (degOf N) (auxIdx N j) t := Real.sqrt_nonneg _
    simp only [yTrigVal, abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr hNpos),
      abs_of_pos Real.pi_pos, abs_of_nonneg hb_nn]
    have h2 : binomAmp (degOf N) (auxIdx N j) t / Real.pi *
        |Real.cos ((auxIdx N j : ℝ) * φ₁ + ((degOf N - auxIdx N j : ℕ) : ℝ) * φ₂)| ≤
        (16 * √(N : ℝ) * Real.exp (-100 * (N : ℝ))) / Real.pi * 1 :=
      mul_le_mul (div_le_div_of_nonneg_right hb_ub Real.pi_pos.le) hcos_ub (abs_nonneg _) (by positivity)
    calc |∑ r ∈ S, menshovAux N r j| / √(N : ℝ) *
          (binomAmp (degOf N) (auxIdx N j) t / Real.pi *
            |Real.cos ((auxIdx N j : ℝ) * φ₁ + ((degOf N - auxIdx N j : ℕ) : ℝ) * φ₂)|)
        ≤ 1 * ((16 * √(N : ℝ) * Real.exp (-100 * (N : ℝ))) / Real.pi * 1) :=
          mul_le_mul hD h2 (by positivity) zero_le_one
      _ = (16 * √(N : ℝ) / Real.pi) * Real.exp (-100 * (N : ℝ)) := by ring
  have hsqrt_le : √(N : ℝ) ≤ (N : ℝ) := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    calc √(N : ℝ) ≤ √((N : ℝ) ^ 2) := Real.sqrt_le_sqrt this
      _ = (N : ℝ) := Real.sqrt_sq hNpos.le
  calc |∑ j : Fin N, ((∑ r ∈ S, menshovAux N r j) / √(N : ℝ)) * yTrigVal (degOf N) (auxIdx N j) t φ₁ φ₂|
      ≤ ∑ j : Fin N, |((∑ r ∈ S, menshovAux N r j) / √(N : ℝ)) * yTrigVal (degOf N) (auxIdx N j) t φ₁ φ₂| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, (16 * √(N : ℝ) / Real.pi) * Real.exp (-100 * (N : ℝ)) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = (N : ℝ) * ((16 * √(N : ℝ) / Real.pi) * Real.exp (-100 * (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (16 / Real.pi) * ((N : ℝ) ^ 2 * Real.exp (-100 * (N : ℝ))) := by
        have h1 : (N : ℝ) * ((16 * √(N : ℝ) / Real.pi) * Real.exp (-100 * (N : ℝ))) =
            (16 / Real.pi) * ((N : ℝ) * √(N : ℝ) * Real.exp (-100 * (N : ℝ))) := by ring
        rw [h1]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h2 : (N : ℝ) * √(N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ ≤ (16 / Real.pi) * (1 / 1600 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_aux (by positivity)
    _ = 1 / (100 * Real.pi) := by ring

lemma angular_menshov_pointwise_lower {N : ℕ} (hN : 16 ≤ N) (j₀ : Fin N) (hj₀ : N / 2 ≤ j₀.val)
    {t φ₁ φ₂ : ℝ}
    (ht : |t - (mainIdx N j₀ : ℝ) / (degOf N : ℝ)| ≤ 1 / (256 * (N : ℝ)))
    (hcos : (1 / 2 : ℝ) ≤ |Real.cos ((mainIdx N j₀ : ℝ) * φ₁ + ((degOf N - mainIdx N j₀ : ℕ) : ℝ) * φ₂)|) :
    (1 / 20 : ℝ) * Real.log (N : ℝ) ≤
      |(1 / √(N : ℝ)) * ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val),
        (∑ j : Fin N, hilbertMat N r j * yTrigVal (degOf N) (mainIdx N j) t φ₁ φ₂ +
         ∑ j : Fin N, menshovAux N r j * yTrigVal (degOf N) (auxIdx N j) t φ₁ φ₂)| := by
  set S := Finset.univ.filter (fun r : Fin N => r.val < j₀.val)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmb := mainIdx_bounds hN j₀
  have ht_rng : (1 / 16 : ℝ) ≤ t ∧ t ≤ (7 / 16 : ℝ) := by
    have habs := abs_le.mp ht
    have hsmall : (1 : ℝ) / (256 * (N : ℝ)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    constructor <;> linarith [hmb.2.2.1, hmb.2.2.2]
  have hswap1 : (1 / √(N : ℝ)) * ∑ r ∈ S, ∑ j : Fin N, hilbertMat N r j * yTrigVal (degOf N) (mainIdx N j) t φ₁ φ₂ =
      ∑ j : Fin N, ((∑ r ∈ S, hilbertMat N r j) / √(N : ℝ)) * yTrigVal (degOf N) (mainIdx N j) t φ₁ φ₂ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]; ring
  have hswap2 : (1 / √(N : ℝ)) * ∑ r ∈ S, ∑ j : Fin N, menshovAux N r j * yTrigVal (degOf N) (auxIdx N j) t φ₁ φ₂ =
      ∑ j : Fin N, ((∑ r ∈ S, menshovAux N r j) / √(N : ℝ)) * yTrigVal (degOf N) (auxIdx N j) t φ₁ φ₂ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]; ring
  rw [Finset.sum_add_distrib, mul_add, hswap1, hswap2]
  set mainTerm := ((∑ r ∈ S, hilbertMat N r j₀) / √(N : ℝ)) * yTrigVal (degOf N) (mainIdx N j₀) t φ₁ φ₂
  set offSum := ∑ j ∈ Finset.univ.erase j₀,
      ((∑ r ∈ S, hilbertMat N r j) / √(N : ℝ)) * yTrigVal (degOf N) (mainIdx N j) t φ₁ φ₂
  set auxSum := ∑ j : Fin N,
      ((∑ r ∈ S, menshovAux N r j) / √(N : ℝ)) * yTrigVal (degOf N) (auxIdx N j) t φ₁ φ₂
  have hsplit : (∑ j : Fin N, ((∑ r ∈ S, hilbertMat N r j) / √(N : ℝ)) *
        yTrigVal (degOf N) (mainIdx N j) t φ₁ φ₂) + auxSum = mainTerm + (offSum + auxSum) := by
    have := (Finset.add_sum_erase Finset.univ
      (fun j : Fin N => ((∑ r ∈ S, hilbertMat N r j) / √(N : ℝ)) *
        yTrigVal (degOf N) (mainIdx N j) t φ₁ φ₂)
      (Finset.mem_univ j₀)).symm
    linarith
  rw [hsplit]
  have hmain_lb := angular_main_lower hN j₀ hj₀ ht ht_rng hcos
  have hoff_ub := angular_off_upper (φ₁ := φ₁) (φ₂ := φ₂) hN j₀ ht (by linarith [ht_rng.1]) (by linarith [ht_rng.2])
  have haux_ub := angular_aux_upper (φ₁ := φ₁) (φ₂ := φ₂) hN j₀ (by linarith [ht_rng.1]) ht_rng.2
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have htri : |mainTerm| - (|offSum| + |auxSum|) ≤ |mainTerm + (offSum + auxSum)| := by
    have h1 := abs_add_le (mainTerm + (offSum + auxSum)) (-(offSum + auxSum))
    have h2 := abs_add_le offSum auxSum
    rw [add_neg_cancel_right, abs_neg] at h1
    linarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hcoeff : (1 / 20 : ℝ) ≤ 22 / (100 * Real.pi) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hrew : (1 / (4 * Real.pi)) * Real.log (N : ℝ) -
      ((1 / (100 * Real.pi)) * (Real.log (N : ℝ) + 1) + 1 / (100 * Real.pi)) =
      (24 / (100 * Real.pi)) * Real.log (N : ℝ) - 2 / (100 * Real.pi) := by ring
  have h1 : (22 / (100 * Real.pi)) * Real.log (N : ℝ) ≤
      (24 / (100 * Real.pi)) * Real.log (N : ℝ) - 2 / (100 * Real.pi) := by
    have hdiff : ((24 / (100 * Real.pi)) * Real.log (N : ℝ) - 2 / (100 * Real.pi)) -
        (22 / (100 * Real.pi)) * Real.log (N : ℝ) =
        (2 / (100 * Real.pi)) * (Real.log (N : ℝ) - 1) := by ring
    have hnn : 0 ≤ (2 / (100 * Real.pi)) * (Real.log (N : ℝ) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have h2 : (1 / 20 : ℝ) * Real.log (N : ℝ) ≤ (22 / (100 * Real.pi)) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hcoeff (by linarith)
  linarith

def shell4 : Set (Space 4) := {x : Space 4 | 1 < ‖x‖ ∧ ‖x‖ < 2}

lemma isOpen_shell4 : IsOpen shell4 :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma isBounded_shell4 : Bornology.IsBounded shell4 := by
  refine (Metric.isBounded_ball (x := (0 : Space 4)) (r := 2)).subset ?_
  intro x hx
  simp only [Metric.mem_ball, dist_zero_right]
  exact hx.2

lemma isConnected_shell4 : IsConnected shell4 := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (Space 4) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hS : IsConnected (Metric.sphere (0 : Space 4) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have hI : IsConnected (Set.Ioo (1 : ℝ) 2) := isConnected_Ioo (by norm_num)
  have hprod : IsConnected (Metric.sphere (0 : Space 4) 1 ×ˢ Set.Ioo (1 : ℝ) 2) :=
    hS.prod hI
  have himg : (fun p : Space 4 × ℝ => p.2 • p.1) ''
      (Metric.sphere (0 : Space 4) 1 ×ˢ Set.Ioo (1 : ℝ) 2) = shell4 := by
    ext x
    constructor
    · rintro ⟨⟨w, r⟩, ⟨hw, hr⟩, rfl⟩
      simp only [Metric.mem_sphere, dist_zero_right] at hw
      simp only [shell4, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, hw, mul_one,
        abs_of_pos (lt_trans zero_lt_one hr.1)]
      exact hr
    · intro hx
      have hpos : 0 < ‖x‖ := lt_trans zero_lt_one hx.1
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx⟩, ?_⟩
      · simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      · simp [smul_smul, mul_inv_cancel₀ hpos.ne']
  rw [← himg]
  exact hprod.image _ (continuous_snd.smul continuous_fst).continuousOn

noncomputable abbrev μS : Measure (Metric.sphere (0 : Space 4) 1) :=
  (volume : Measure (Space 4)).toSphere

noncomputable abbrev μRad : Measure ℝ :=
  ((volume : Measure ℝ).withDensity (fun r => ENNReal.ofReal (r ^ 3))).restrict (Set.Ioo (1 : ℝ) 2)

noncomputable def doublePolarVec (p : ℝ × ℝ × ℝ) : Space 4 :=
  WithLp.toLp 2 ![Real.cos p.1 * Real.cos p.2.1, Real.cos p.1 * Real.sin p.2.1,
    Real.sin p.1 * Real.cos p.2.2, Real.sin p.1 * Real.sin p.2.2]

lemma norm_doublePolarVec (p : ℝ × ℝ × ℝ) : ‖doublePolarVec p‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 4, ‖(doublePolarVec p).ofLp i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_four]
    simp only [doublePolarVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    have h1 := Real.cos_sq_add_sin_sq p.2.1
    have h2 := Real.cos_sq_add_sin_sq p.2.2
    have h3 := Real.cos_sq_add_sin_sq p.1
    nlinarith
  rw [hsum, Real.sqrt_one]

noncomputable def doublePolarSphere (p : ℝ × ℝ × ℝ) : Metric.sphere (0 : Space 4) 1 :=
  ⟨doublePolarVec p, by simp [norm_doublePolarVec]⟩

lemma continuous_doublePolarSphere : Continuous doublePolarSphere := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun p : ℝ × ℝ × ℝ =>
      (![Real.cos p.1 * Real.cos p.2.1, Real.cos p.1 * Real.sin p.2.1,
        Real.sin p.1 * Real.cos p.2.2, Real.sin p.1 * Real.sin p.2.2] : Fin 4 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp h1

private lemma volume_preserving_space4_pairs :
    MeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        (WithLp.toLp 2 ![p.1.1, p.1.2, p.2.1, p.2.2] : Space 4))
      (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) (volume : Measure (Space 4)) := by
  let e1 : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e3 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let e4 : ℝ × (ℝ × (ℝ × ℝ)) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) := MeasurableEquiv.prodAssoc.symm
  let eAll : (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
    e1.trans (((MeasurableEquiv.refl ℝ).prodCongr
      (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr e3))).trans e4)
  have mp1 : MeasurePreserving e1 volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have mp2 : MeasurePreserving e2 volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have mp3 : MeasurePreserving e3 volume volume := volume_preserving_finTwoArrow ℝ
  have mp4 : MeasurePreserving e4 volume volume :=
    (measurePreserving_prodAssoc (volume : Measure ℝ) volume (volume : Measure (ℝ × ℝ))).symm
  have mpt : MeasurePreserving eAll volume volume :=
    mp4.comp (((MeasurePreserving.id volume).prod (((MeasurePreserving.id volume).prod mp3).comp mp2)).comp mp1)
  have mpinv : MeasurePreserving (fun p : (ℝ × ℝ) × (ℝ × ℝ) => WithLp.toLp 2 (eAll.symm p)) volume volume :=
    (PiLp.volume_preserving_toLp (Fin 4)).comp mpt.symm
  convert mpinv using 1
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ i
  fin_cases i <;> rfl

lemma lintegral_shell4_eq_sphere_rad (f : Space 4 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in shell4, f x =
      ∫⁻ w, (∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ 3) * f (r • (w : Space 4))) ∂μS := by
  have hsub : shell4 = Subtype.val '' (homeomorphUnitSphereProd (Space 4) ⁻¹'
      (Set.univ ×ˢ {r : Set.Ioi (0 : ℝ) | 1 < r.1 ∧ r.1 < 2})) := by
    ext x
    constructor
    · intro hx
      have hx0 : x ≠ 0 := by
        intro h; subst h; simp only [shell4, mem_ofPred_eq, norm_zero] at hx; norm_num at hx
      refine ⟨⟨x, hx0⟩, ?_, rfl⟩
      simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_ofPred_eq,
        homeomorphUnitSphereProd_apply_snd_coe]
      exact hx
    · rintro ⟨⟨x, hx0⟩, hx, rfl⟩
      simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_ofPred_eq,
        homeomorphUnitSphereProd_apply_snd_coe] at hx
      exact hx
  have hmp := (volume : Measure (Space 4)).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (Space 4) - 1 = 3 := by
    rw [finrank_euclideanSpace_fin]
  rw [hdim] at hmp
  let sR : Set (Set.Ioi (0 : ℝ)) := {r | 1 < r.1 ∧ r.1 < 2}
  have hsR_meas : MeasurableSet sR :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const) |>.measurableSet
  have h1 : ∫⁻ x in shell4, f x =
      ∫⁻ p in (Set.univ ×ˢ sR : Set (Metric.sphere (0 : Space 4) 1 × Set.Ioi (0 : ℝ))),
        f (p.2.1 • (p.1 : Space 4)) ∂(μS.prod (Measure.volumeIoiPow 3)) := by
    rw [hsub, ← setLIntegral_subtype (measurableSet_singleton (0 : Space 4)).compl
      (homeomorphUnitSphereProd (Space 4) ⁻¹' (Set.univ ×ˢ sR)) f]
    have h2 := hmp.setLIntegral_comp_preimage_emb (Homeomorph.measurableEmbedding _)
      (f := fun p : Metric.sphere (0 : Space 4) 1 × Set.Ioi (0 : ℝ) => f (p.2.1 • (p.1 : Space 4)))
      (s := Set.univ ×ˢ sR)
    rw [← h2]
    refine setLIntegral_congr_fun ((Homeomorph.measurable _) (MeasurableSet.univ.prod hsR_meas)) ?_
    intro x _
    have hsmul : (homeomorphUnitSphereProd (Space 4) x).2.1 •
        ((homeomorphUnitSphereProd (Space 4) x).1 : Space 4) = x.1 := by
      have h := (homeomorphUnitSphereProd (Space 4)).symm_apply_apply x
      exact congr_arg Subtype.val h
    dsimp only
    rw [hsmul]
  rw [h1, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [lintegral_prod]
  · refine lintegral_congr fun w => ?_
    rw [Measure.volumeIoiPow, restrict_withDensity hsR_meas,
      lintegral_withDensity_eq_lintegral_mul]
    · have himg : Subtype.val '' sR = Set.Ioo (1 : ℝ) 2 := by
        ext r; simp only [mem_image, sR, mem_ofPred_eq, Subtype.exists, mem_Ioi, mem_Ioo]
        constructor
        · rintro ⟨a, _, ha, rfl⟩; exact ha
        · intro hr; exact ⟨r, lt_trans zero_lt_one hr.1, hr, rfl⟩
      simp only [Pi.mul_apply]
      rw [← himg, setLIntegral_subtype measurableSet_Ioi sR
        (fun r : ℝ => ENNReal.ofReal (r ^ 3) * f (r • (w : Space 4)))]
    · exact Measurable.ennreal_ofReal (continuous_subtype_val.pow 3).measurable
    · exact hf.comp (Continuous.measurable (continuous_subtype_val.smul (continuous_const (y := (w : Space 4)))))
  · exact (hf.comp ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).measurable).aemeasurable

lemma lintegral_sphere_eq_doublePolar (h : Metric.sphere (0 : Space 4) 1 → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ w, h w ∂μS =
      ∫⁻ θ in Set.Ioo 0 (Real.pi / 2),
        ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
          ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (Real.cos θ * Real.sin θ) * h (doublePolarSphere (θ, φ₁, φ₂)) := by
  let normUnitVec : Space 4 → Space 4 := fun x =>
    if x ∈ ({0} : Set (Space 4)) then doublePolarVec (0, 0, 0) else ‖x‖⁻¹ • x
  have hnormUnitVec_norm : ∀ x : Space 4, normUnitVec x ∈ Metric.sphere (0 : Space 4) 1 := by
    intro x
    by_cases hx : x = 0
    · simp [normUnitVec, hx, norm_doublePolarVec]
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      simp [normUnitVec, hx, norm_smul]
  let normUnit : Space 4 → Metric.sphere (0 : Space 4) 1 := fun x => ⟨normUnitVec x, hnormUnitVec_norm x⟩
  have hnormUnit_meas : Measurable normUnit :=
    Measurable.subtype_mk (Measurable.ite (measurableSet_singleton (0 : Space 4)) measurable_const
      (continuous_norm.measurable.inv.smul measurable_id))
  let G : Space 4 → ℝ≥0∞ := fun x => shell4.indicator (fun y => h (normUnit y)) x
  have hG_meas : Measurable G := (hh.comp hnormUnit_meas).indicator isOpen_shell4.measurableSet
  have hrad_int : ∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ 3) = ENNReal.ofReal (15 / 4 : ℝ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · have hcalc : ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 = (15 / 4 : ℝ) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
        have := integral_pow (a := (1 : ℝ)) (b := 2) 3
        norm_num at this ⊢
      rw [hcalc]
    · exact ((continuous_pow 3).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact pow_nonneg (by linarith [hr.1]) 3
  have hway1 : ∫⁻ x, G x = ENNReal.ofReal (15 / 4 : ℝ) * ∫⁻ w, h w ∂μS := by
    rw [lintegral_indicator isOpen_shell4.measurableSet,
      lintegral_shell4_eq_sphere_rad (fun x => h (normUnit x)) (hh.comp hnormUnit_meas)]
    have hpt : ∀ w : Metric.sphere (0 : Space 4) 1,
        ∫⁻ r in Set.Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ 3) * h (normUnit (r • (w : Space 4))) =
        ENNReal.ofReal (15 / 4 : ℝ) * h w := by
      intro w
      have heq : ∀ r ∈ Set.Ioo (1 : ℝ) 2, normUnit (r • (w : Space 4)) = w := by
        intro r hr
        have hr0 : 0 < r := lt_trans zero_lt_one hr.1
        have hw : ‖(w : Space 4)‖ = 1 := by simp
        have hw_ne : (w : Space 4) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hw; norm_num at hw
        ext
        simp [normUnit, normUnitVec, hr0.ne', hw_ne, norm_smul, abs_of_pos hr0, hw, smul_smul]
      rw [setLIntegral_congr_fun measurableSet_Ioo (fun r hr => by rw [heq r hr]),
        lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop)), hrad_int]
    simp_rw [hpt]
    rw [lintegral_const_mul _ hh]
  have hway2 : ∫⁻ x, G x = ENNReal.ofReal (15 / 4 : ℝ) *
      ∫⁻ θ in Set.Ioo 0 (Real.pi / 2),
        ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
          ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (Real.cos θ * Real.sin θ) * h (doublePolarSphere (θ, φ₁, φ₂)) := by
    let map4 : (ℝ × ℝ) × (ℝ × ℝ) → Space 4 := fun p => WithLp.toLp 2 ![p.1.1, p.1.2, p.2.1, p.2.2]
    have hmp4 := volume_preserving_space4_pairs
    rw [← hmp4.lintegral_comp hG_meas, Measure.volume_eq_prod]
    rw [lintegral_prod (fun p => G (map4 p)) (hG_meas.comp hmp4.measurable).aemeasurable]
    have hinner : ∀ q₁ : ℝ × ℝ,
        ∫⁻ q₂ : ℝ × ℝ, G (map4 (q₁, q₂)) =
        ∫⁻ p₂ in polarCoord.target, ENNReal.ofReal p₂.1 * G (map4 (q₁, polarCoord.symm p₂)) := by
      intro q₁
      simpa only [smul_eq_mul] using (lintegral_comp_polarCoord_symm (fun q₂ => G (map4 (q₁, q₂)))).symm
    simp_rw [hinner]
    rw [← lintegral_comp_polarCoord_symm]
    simp only [polarCoord_target, Measure.volume_eq_prod, smul_eq_mul]
    have hpull : ∫⁻ p₁ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p₁.1 * ∫⁻ p₂ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p₂.1 * G (map4 (polarCoord.symm p₁, polarCoord.symm p₂))
          ∂((volume : Measure ℝ).prod volume) ∂((volume : Measure ℝ).prod volume) =
        ∫⁻ ρ₁ in Set.Ioi (0 : ℝ), ∫⁻ ρ₂ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ρ₁ * ENNReal.ofReal ρ₂ *
            (∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
              G (map4 (polarCoord.symm (ρ₁, φ₁), polarCoord.symm (ρ₂, φ₂)))) := by
      rw [← Measure.prod_restrict, lintegral_prod]
      · refine lintegral_congr fun ρ₁ => ?_
        have hstep1 : ∀ φ₁ : ℝ,
            ENNReal.ofReal ρ₁ * ∫⁻ p₂ : ℝ × ℝ,
              ENNReal.ofReal p₂.1 * G (map4 (polarCoord.symm (ρ₁, φ₁), polarCoord.symm p₂))
              ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
            ∫⁻ ρ₂ in Set.Ioi (0 : ℝ), ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal ρ₁ * ENNReal.ofReal ρ₂ *
                G (map4 (polarCoord.symm (ρ₁, φ₁), polarCoord.symm (ρ₂, φ₂))) := by
          intro φ₁
          rw [lintegral_prod]
          · rw [← lintegral_const_mul]
            · refine lintegral_congr fun ρ₂ => ?_
              dsimp only
              rw [← lintegral_const_mul]
              · refine lintegral_congr fun φ₂ => by rw [mul_assoc]
              · exact (Measurable.ennreal_ofReal measurable_const).mul
                  (hG_meas.comp (hmp4.measurable.comp (measurable_const.prodMk
                    (continuous_polarCoord_symm.measurable.comp (measurable_const.prodMk measurable_id)))))
            · exact Measurable.lintegral_prod_right'
                ((Measurable.ennreal_ofReal measurable_fst).mul
                  (hG_meas.comp (hmp4.measurable.comp (measurable_const.prodMk
                    continuous_polarCoord_symm.measurable))))
          · exact ((Measurable.ennreal_ofReal measurable_fst).mul
              (hG_meas.comp (hmp4.measurable.comp (measurable_const.prodMk
                continuous_polarCoord_symm.measurable)))).aemeasurable
        rw [lintegral_congr fun φ₁ => hstep1 φ₁]
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr fun ρ₂ => ?_
          rw [← lintegral_const_mul]
          · refine lintegral_congr fun φ₁ => ?_
            rw [lintegral_const_mul]
            exact hG_meas.comp (hmp4.measurable.comp (measurable_const.prodMk
              (continuous_polarCoord_symm.measurable.comp (measurable_const.prodMk measurable_id))))
          · exact Measurable.lintegral_prod_right'
              (hG_meas.comp (hmp4.measurable.comp
                ((continuous_polarCoord_symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
                  (continuous_polarCoord_symm.measurable.comp (measurable_const.prodMk measurable_snd)))))
        · exact (Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
            (((Measurable.ennreal_ofReal (measurable_const (a := ρ₁))).mul
              (Measurable.ennreal_ofReal measurable_fst.snd)).mul
              (hG_meas.comp (hmp4.measurable.comp
                ((continuous_polarCoord_symm.measurable.comp
                    ((measurable_const (a := ρ₁)).prodMk measurable_fst.fst)).prodMk
                  (continuous_polarCoord_symm.measurable.comp
                    (measurable_fst.snd.prodMk measurable_snd))))))).aemeasurable
      · exact ((Measurable.ennreal_ofReal measurable_fst).mul
          (Measurable.lintegral_prod_right'
            ((Measurable.ennreal_ofReal measurable_snd.fst).mul
              (hG_meas.comp (hmp4.measurable.comp
                ((continuous_polarCoord_symm.measurable.comp measurable_fst).prodMk
                  (continuous_polarCoord_symm.measurable.comp measurable_snd))))))).aemeasurable
    rw [hpull]
    let K : ℝ × ℝ → ℝ≥0∞ := fun ρ =>
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator (fun ρ =>
        ENNReal.ofReal ρ.1 * ENNReal.ofReal ρ.2 *
          ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
            G (map4 (polarCoord.symm (ρ.1, φ₁), polarCoord.symm (ρ.2, φ₂)))) ρ
    have hK_inner_meas : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
          G (map4 (polarCoord.symm (p.1.1, p.2), polarCoord.symm (p.1.2, φ₂)))) :=
      Measurable.lintegral_prod_right' (hG_meas.comp (hmp4.measurable.comp
        ((continuous_polarCoord_symm.measurable.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)).prodMk
          (continuous_polarCoord_symm.measurable.comp (measurable_fst.fst.snd.prodMk measurable_snd)))))
    have hK_meas : Measurable K := by
      refine Measurable.indicator ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      exact ((Measurable.ennreal_ofReal measurable_fst).mul (Measurable.ennreal_ofReal measurable_snd)).mul
        (Measurable.lintegral_prod_right' hK_inner_meas)
    have hK_int : ∫⁻ ρ₁ in Set.Ioi (0 : ℝ), ∫⁻ ρ₂ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ρ₁ * ENNReal.ofReal ρ₂ *
          (∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
            G (map4 (polarCoord.symm (ρ₁, φ₁), polarCoord.symm (ρ₂, φ₂)))) =
        ∫⁻ ρ : ℝ × ℝ, K ρ := by
      rw [lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
        Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      exact (((Measurable.ennreal_ofReal measurable_fst).mul (Measurable.ennreal_ofReal measurable_snd)).mul
        (Measurable.lintegral_prod_right' hK_inner_meas)).aemeasurable
    rw [hK_int, ← lintegral_comp_polarCoord_symm K]
    simp only [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, smul_eq_mul]
    rw [lintegral_prod]
    swap
    · exact ((Measurable.ennreal_ofReal measurable_fst).mul
        (hK_meas.comp continuous_polarCoord_symm.measurable)).aemeasurable
    have hquad : ∀ r ∈ Set.Ioi (0 : ℝ), ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        polarCoord.symm (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ↔ θ ∈ Set.Ioo 0 (Real.pi / 2) := by
      intro r hr θ hθ
      simp only [polarCoord_symm_apply, mem_prod, mem_Ioi, mem_Ioo] at hr hθ ⊢
      constructor
      · rintro ⟨hc, hs⟩
        have hcos : 0 < Real.cos θ := pos_of_mul_pos_right hc hr.le
        have hsin : 0 < Real.sin θ := pos_of_mul_pos_right hs hr.le
        refine ⟨?_, ?_⟩
        · by_contra hle; push Not at hle
          have : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hθ.1.le
          linarith
        · by_contra hle; push Not at hle
          have : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hθ.2])
          linarith
      · intro hθ'
        exact ⟨mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ'.1, Real.pi_pos], hθ'.2⟩),
          mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ'.1 (by linarith [hθ'.2, Real.pi_pos]))⟩
    have hinner_r : ∀ r ∈ Set.Ioi (0 : ℝ),
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * K (polarCoord.symm (r, θ)) =
        (Set.Ioo (1 : ℝ) 2).indicator (fun r => ENNReal.ofReal (r ^ 3)) r *
          ∫⁻ θ in Set.Ioo 0 (Real.pi / 2),
            ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
              ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal (Real.cos θ * Real.sin θ) * h (doublePolarSphere (θ, φ₁, φ₂)) := by
      intro r hr
      have hsubI : Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioo (-Real.pi) Real.pi := by
        intro θ hθ; exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      have hrestrict : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * K (polarCoord.symm (r, θ)) =
          ∫⁻ θ in Set.Ioo 0 (Real.pi / 2), ENNReal.ofReal r * K (polarCoord.symm (r, θ)) := by
        rw [← lintegral_indicator measurableSet_Ioo,
          ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun θ => ?_
        by_cases hθ1 : θ ∈ Set.Ioo (-Real.pi) Real.pi
        · by_cases hθ2 : θ ∈ Set.Ioo 0 (Real.pi / 2)
          · simp [Set.indicator_of_mem hθ1, Set.indicator_of_mem hθ2]
          · rw [Set.indicator_of_mem hθ1, Set.indicator_of_notMem hθ2]
            have hnot : polarCoord.symm (r, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
              rwa [hquad r hr θ hθ1]
            dsimp only [K]
            rw [Set.indicator_of_notMem hnot, mul_zero]
        · have hθ2 : θ ∉ Set.Ioo 0 (Real.pi / 2) := fun h2 => hθ1 (hsubI h2)
          simp [Set.indicator_of_notMem hθ1, Set.indicator_of_notMem hθ2]
      rw [hrestrict]
      have hpt_θ : ∀ θ ∈ Set.Ioo 0 (Real.pi / 2),
          ENNReal.ofReal r * K (polarCoord.symm (r, θ)) =
          (Set.Ioo (1 : ℝ) 2).indicator (fun r => ENNReal.ofReal (r ^ 3)) r *
            (∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
              ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal (Real.cos θ * Real.sin θ) * h (doublePolarSphere (θ, φ₁, φ₂))) := by
        intro θ hθ
        have hmem : polarCoord.symm (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
          (hquad r hr θ (hsubI hθ)).mpr hθ
        dsimp only [K]
        rw [Set.indicator_of_mem hmem]
        have hpol_fst : (polarCoord.symm (r, θ)).1 = r * Real.cos θ := rfl
        have hpol_snd : (polarCoord.symm (r, θ)).2 = r * Real.sin θ := rfl
        rw [hpol_fst, hpol_snd]
        have hrpos : 0 < r := hr
        have hcospos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
        have hsinpos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
        have hcoef : ENNReal.ofReal r * (ENNReal.ofReal (r * Real.cos θ) * ENNReal.ofReal (r * Real.sin θ)) =
            ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (Real.cos θ * Real.sin θ) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hrpos.le hcospos.le),
            ← ENNReal.ofReal_mul hrpos.le,
            ← ENNReal.ofReal_mul (pow_nonneg hrpos.le 3)]
          congr 1; ring
        have hvec_eq : ∀ φ₁ φ₂ : ℝ,
            map4 (polarCoord.symm (r * Real.cos θ, φ₁), polarCoord.symm (r * Real.sin θ, φ₂)) =
            r • doublePolarVec (θ, φ₁, φ₂) := by
          intro φ₁ φ₂
          ext i
          fin_cases i <;>
            simp [map4, doublePolarVec, polarCoord_symm_apply, mul_assoc]
        have hG_eq : ∀ φ₁ φ₂ : ℝ,
            G (r • doublePolarVec (θ, φ₁, φ₂)) =
            (Set.Ioo (1 : ℝ) 2).indicator (fun _ => h (doublePolarSphere (θ, φ₁, φ₂))) r := by
          intro φ₁ φ₂
          have hnorm : ‖r • doublePolarVec (θ, φ₁, φ₂)‖ = r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, norm_doublePolarVec, mul_one]
          by_cases hrI : r ∈ Set.Ioo (1 : ℝ) 2
          · have hmemΩ : r • doublePolarVec (θ, φ₁, φ₂) ∈ shell4 := by
              simp only [shell4, mem_ofPred_eq, hnorm]; exact hrI
            simp only [G, Set.indicator_of_mem hmemΩ, Set.indicator_of_mem hrI]
            congr 1
            have hdp_ne : doublePolarVec (θ, φ₁, φ₂) ≠ 0 := by
              intro h0
              have := norm_doublePolarVec (θ, φ₁, φ₂)
              rw [h0, norm_zero] at this; norm_num at this
            ext
            simp [normUnit, normUnitVec, hrpos.ne', hdp_ne, doublePolarSphere, hnorm, smul_smul]
          · have hnotΩ : r • doublePolarVec (θ, φ₁, φ₂) ∉ shell4 := by
              simp only [shell4, mem_ofPred_eq, hnorm]; exact hrI
            simp only [G, Set.indicator_of_notMem hnotΩ, Set.indicator_of_notMem hrI]
        simp_rw [hvec_eq, hG_eq]
        by_cases hrI : r ∈ Set.Ioo (1 : ℝ) 2
        · rw [Set.indicator_of_mem hrI]
          simp_rw [Set.indicator_of_mem hrI]
          rw [← mul_assoc, hcoef, mul_assoc]
          congr 1
          rw [← lintegral_const_mul]
          · refine lintegral_congr fun φ₁ => ?_
            rw [lintegral_const_mul]
            exact hh.comp (continuous_doublePolarSphere.measurable.comp
              (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          · exact Measurable.lintegral_prod_right' (hh.comp (continuous_doublePolarSphere.measurable.comp
              (measurable_const.prodMk measurable_id)))
        · rw [Set.indicator_of_notMem hrI, zero_mul]
          simp_rw [Set.indicator_of_notMem hrI]
          simp
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt_θ, lintegral_const_mul]
      exact Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right'
        ((Measurable.ennreal_ofReal
            ((Real.continuous_cos.comp (continuous_fst.comp continuous_fst)).mul
             (Real.continuous_sin.comp (continuous_fst.comp continuous_fst))).measurable).mul
          (hh.comp (continuous_doublePolarSphere.measurable.comp
            (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))))))
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_r,
      lintegral_mul_const _ (Measurable.indicator (Measurable.ennreal_ofReal (by fun_prop)) measurableSet_Ioo)]
    have hI_eq : ∫⁻ r in Set.Ioi (0 : ℝ), (Set.Ioo (1 : ℝ) 2).indicator (fun r => ENNReal.ofReal (r ^ 3)) r =
        ENNReal.ofReal (15 / 4 : ℝ) := by
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (show Set.Ioo (1 : ℝ) 2 ⊆ Set.Ioi 0 from fun r hr => lt_trans zero_lt_one hr.1)]
      exact hrad_int
    rw [hI_eq]
  have heq := hway1.symm.trans hway2
  have hne0 : ENNReal.ofReal (15 / 4 : ℝ) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have hnetop : ENNReal.ofReal (15 / 4 : ℝ) ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_right_inj hne0 hnetop).mp heq

noncomputable def μDP : Measure (ℝ × ℝ × ℝ) :=
  (((volume : Measure ℝ).withDensity (fun θ => ENNReal.ofReal (Real.cos θ * Real.sin θ))).restrict
    (Set.Ioo 0 (Real.pi / 2))).prod
    ((volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)))

lemma measurePreserving_doublePolarSphere :
    MeasurePreserving doublePolarSphere μDP μS := by
  have hmeas : Measurable doublePolarSphere := continuous_doublePolarSphere.measurable
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hmeas hs, ← lintegral_indicator_one hs,
    lintegral_sphere_eq_doublePolar (s.indicator 1) (measurable_const.indicator hs),
    ← lintegral_indicator_one (hmeas hs)]
  simp only [μDP]
  rw [lintegral_prod ((doublePolarSphere ⁻¹' s).indicator 1) ((measurable_const.indicator (hmeas hs)).aemeasurable)]
  rw [restrict_withDensity measurableSet_Ioo,
    lintegral_withDensity_eq_lintegral_mul _ (Measurable.ennreal_ofReal (by fun_prop))]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    dsimp only [Pi.mul_apply]
    rw [lintegral_prod (fun p => (doublePolarSphere ⁻¹' s).indicator 1 (θ, p))
      (((measurable_const.indicator (hmeas hs)).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
    rw [← lintegral_const_mul]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun φ₁ _ => ?_
      rw [← lintegral_const_mul]
      · refine setLIntegral_congr_fun measurableSet_Ioo fun φ₂ _ => ?_
        by_cases h : doublePolarSphere (θ, φ₁, φ₂) ∈ s
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (θ, φ₁, φ₂) ∈ doublePolarSphere ⁻¹' s from h)]; rfl
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (θ, φ₁, φ₂) ∉ doublePolarSphere ⁻¹' s from h)]
      · exact (measurable_const.indicator (hmeas hs)).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    · exact Measurable.lintegral_prod_right' ((measurable_const.indicator (hmeas hs)).comp
        (measurable_const.prodMk measurable_id))
  · exact Measurable.lintegral_prod_right' (measurable_const.indicator (hmeas hs))

lemma integral_sphere_eq_doublePolar {h : Metric.sphere (0 : Space 4) 1 → ℝ} (hh : Continuous h) :
    ∫ w, h w ∂μS =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.cos θ * Real.sin θ) *
        (∫ φ₁ in (-Real.pi)..Real.pi, ∫ φ₂ in (-Real.pi)..Real.pi, h (doublePolarSphere (θ, φ₁, φ₂))) := by
  have hmp := measurePreserving_doublePolarSphere
  have hint_S : Integrable h μS := hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_DP : Integrable (h ∘ doublePolarSphere) μDP :=
    hmp.integrable_comp_of_integrable hint_S
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hh.aestronglyMeasurable]
  simp only [μDP] at hint_DP ⊢
  rw [integral_prod (fun p => h (doublePolarSphere p)) hint_DP]
  have hinner : ∀ θ : ℝ,
      ∫ p : ℝ × ℝ, h (doublePolarSphere (θ, p))
        ∂((volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
      ∫ φ₁ in (-Real.pi)..Real.pi, ∫ φ₂ in (-Real.pi)..Real.pi, h (doublePolarSphere (θ, φ₁, φ₂)) := by
    intro θ
    have hcont2 : Continuous (fun p : ℝ × ℝ => h (doublePolarSphere (θ, p))) :=
      hh.comp (continuous_doublePolarSphere.comp (continuous_const.prodMk continuous_id))
    have hint2 : Integrable (fun p : ℝ × ℝ => h (doublePolarSphere (θ, p)))
        ((volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (hcont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [integral_prod _ hint2]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    refine intervalIntegral.integral_congr fun φ₁ _ => ?_
    exact (intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)).symm
  simp_rw [hinner]
  rw [restrict_withDensity measurableSet_Ioo,
    integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal (by fun_prop))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  have hnn : 0 ≤ Real.cos θ * Real.sin θ :=
    mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]

noncomputable def pHarmFn (ℓ k : ℕ) (x : Space 4) : ℝ :=
  (((x.ofLp 0 : ℂ) + Complex.I * (x.ofLp 1 : ℂ)) ^ k *
   ((x.ofLp 2 : ℂ) + Complex.I * (x.ofLp 3 : ℂ)) ^ (ℓ - k)).re

noncomputable def ySphere (ℓ k : ℕ) (w : Metric.sphere (0 : Space 4) 1) : ℝ :=
  √((ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ)) / Real.pi * pHarmFn ℓ k w.1

lemma pHarmFn_doublePolar (ℓ k : ℕ) (θ φ₁ φ₂ : ℝ) :
    pHarmFn ℓ k (doublePolarVec (θ, φ₁, φ₂)) =
      Real.cos θ ^ k * Real.sin θ ^ (ℓ - k) * Real.cos ((k : ℝ) * φ₁ + ((ℓ - k : ℕ) : ℝ) * φ₂) := by
  have hz1 : ((Real.cos θ * Real.cos φ₁ : ℝ) : ℂ) + Complex.I * ((Real.cos θ * Real.sin φ₁ : ℝ) : ℂ) =
      (Real.cos θ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]; push_cast; ring
  have hz2 : ((Real.sin θ * Real.cos φ₂ : ℝ) : ℂ) + Complex.I * ((Real.sin θ * Real.sin φ₂ : ℝ) : ℂ) =
      (Real.sin θ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]; push_cast; ring
  simp only [pHarmFn, doublePolarVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [hz1, hz2, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hmul : (Real.cos θ : ℂ) ^ k * Complex.exp ((k : ℕ) * ((φ₁ : ℂ) * Complex.I)) *
      ((Real.sin θ : ℂ) ^ (ℓ - k) * Complex.exp (((ℓ - k : ℕ) : ℕ) * ((φ₂ : ℂ) * Complex.I))) =
      ((Real.cos θ ^ k * Real.sin θ ^ (ℓ - k) : ℝ) : ℂ) *
        Complex.exp ((((k : ℝ) * φ₁ + ((ℓ - k : ℕ) : ℝ) * φ₂ : ℝ) : ℂ) * Complex.I) := by
    rw [show (Real.cos θ : ℂ) ^ k * Complex.exp ((k : ℕ) * ((φ₁ : ℂ) * Complex.I)) *
        ((Real.sin θ : ℂ) ^ (ℓ - k) * Complex.exp (((ℓ - k : ℕ) : ℕ) * ((φ₂ : ℂ) * Complex.I))) =
        ((Real.cos θ : ℂ) ^ k * (Real.sin θ : ℂ) ^ (ℓ - k)) *
        (Complex.exp ((k : ℕ) * ((φ₁ : ℂ) * Complex.I)) *
         Complex.exp (((ℓ - k : ℕ) : ℕ) * ((φ₂ : ℂ) * Complex.I))) by ring]
    rw [← Complex.exp_add]
    congr 1
    · push_cast; rfl
    · congr 1; push_cast; ring
  rw [hmul, Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
    Complex.sin_ofReal_im, Complex.I_im, sub_self, add_zero, zero_mul, sub_zero]

lemma ySphere_doublePolar {ℓ k : ℕ} {θ φ₁ φ₂ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ySphere ℓ k (doublePolarSphere (θ, φ₁, φ₂)) = yTrigVal ℓ k (Real.cos θ ^ 2) φ₁ φ₂ := by
  have hcos : 0 ≤ Real.cos θ := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
  have hsin : 0 ≤ Real.sin θ := (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])).le
  have h1m : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  simp only [ySphere, doublePolarSphere, pHarmFn_doublePolar, yTrigVal, binomAmp]
  have hsqrt : √((ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ) * (Real.cos θ ^ 2) ^ k * (1 - Real.cos θ ^ 2) ^ (ℓ - k)) =
      √((ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ)) * (Real.cos θ ^ k * Real.sin θ ^ (ℓ - k)) := by
    rw [h1m, show (Real.cos θ ^ 2) ^ k = (Real.cos θ ^ k) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm],
      show (Real.sin θ ^ 2) ^ (ℓ - k) = (Real.sin θ ^ (ℓ - k)) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm],
      mul_assoc ((ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ)), ← mul_pow,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  ring

private lemma integral_cos_shift (m : ℤ) (c : ℝ) :
    ∫ φ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * φ + c) =
      if m = 0 then 2 * Real.pi * Real.cos c else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, zero_add, intervalIntegral.integral_const, smul_eq_mul, ↓reduceIte]
    ring
  · simp only [hm, ↓reduceIte]
    have hne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    let F : ℝ → ℝ := fun φ => Real.sin ((m : ℝ) * φ + c) / (m : ℝ)
    have hderiv : ∀ φ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt F (Real.cos ((m : ℝ) * φ + c)) φ := by
      intro φ _
      have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * t + c) (m : ℝ) φ :=
        (((hasDerivAt_id' φ).const_mul (m : ℝ)).add (hasDerivAt_const φ c)).congr_deriv (by ring)
      exact (h1.sin.div_const (m : ℝ)).congr_deriv (by field_simp [hne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [F]
    have hper : Real.sin ((m : ℝ) * Real.pi + c) = Real.sin ((m : ℝ) * (-Real.pi) + c) := by
      have heq : (m : ℝ) * Real.pi + c = ((m : ℝ) * (-Real.pi) + c) + (m : ℤ) * (2 * Real.pi) := by ring
      rw [heq, Real.sin_add_int_mul_two_pi]
    rw [hper, sub_self]

private lemma integral_cos_mul_cos_shift {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (c₁ c₂ : ℝ) :
    ∫ φ in (-Real.pi)..Real.pi, Real.cos ((k₁ : ℝ) * φ + c₁) * Real.cos ((k₂ : ℝ) * φ + c₂) =
      if k₁ = k₂ then Real.pi * Real.cos (c₁ - c₂) else 0 := by
  have htrig : ∀ φ : ℝ,
      Real.cos ((k₁ : ℝ) * φ + c₁) * Real.cos ((k₂ : ℝ) * φ + c₂) =
      (1 / 2 : ℝ) * Real.cos ((((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * φ + (c₁ - c₂)) +
      (1 / 2 : ℝ) * Real.cos ((((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * φ + (c₁ + c₂)) := by
    intro φ
    have hsub := Real.cos_sub ((k₁ : ℝ) * φ + c₁) ((k₂ : ℝ) * φ + c₂)
    have hadd := Real.cos_add ((k₁ : ℝ) * φ + c₁) ((k₂ : ℝ) * φ + c₂)
    have h1 : ((k₁ : ℝ) * φ + c₁) - ((k₂ : ℝ) * φ + c₂) =
        (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * φ + (c₁ - c₂) := by push_cast; ring
    have h2 : ((k₁ : ℝ) * φ + c₁) + ((k₂ : ℝ) * φ + c₂) =
        (((k₁ : ℤ) + (k₂ : ℤ) : ℤ) : ℝ) * φ + (c₁ + c₂) := by push_cast; ring
    rw [h1] at hsub; rw [h2] at hadd
    linarith
  simp_rw [htrig]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_shift, integral_cos_shift]
  have hsum_ne : (k₁ : ℤ) + (k₂ : ℤ) ≠ 0 := by omega
  simp only [hsum_ne, ↓reduceIte, mul_zero, add_zero]
  by_cases h : k₁ = k₂
  · subst h; simp; ring
  · have hsub_ne : (k₁ : ℤ) - (k₂ : ℤ) ≠ 0 := by omega
    simp [h, hsub_ne]

private lemma beta_cos_sin_integral (k m : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ (2 * m + 1) =
      ((k.factorial : ℝ) * (m.factorial : ℝ)) / (2 * ((k + m + 1).factorial : ℝ)) := by
  induction m generalizing k with
  | zero =>
    let F : ℝ → ℝ := fun θ => -(Real.cos θ ^ (2 * k + 2)) / (2 * (k : ℝ) + 2)
    have hden : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt F (Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ 1) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t => Real.cos t ^ (2 * k + 2))
          ((2 * k + 2 : ℕ) * Real.cos θ ^ (2 * k + 1) * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).pow (2 * k + 2)
      refine (h1.neg.div_const (2 * (k : ℝ) + 2)).congr_deriv ?_
      push_cast; field_simp [hden]
    simp only [mul_zero, zero_add]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [F, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero _), Real.cos_zero, one_pow,
      neg_zero, zero_div, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [Nat.factorial_succ]
    push_cast
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hden, hkfac]
    ring
  | succ m ih =>
    let u : ℝ → ℝ := fun θ => Real.sin θ ^ (2 * m + 2)
    let u' : ℝ → ℝ := fun θ => (2 * (m : ℝ) + 2) * Real.sin θ ^ (2 * m + 1) * Real.cos θ
    let v : ℝ → ℝ := fun θ => -(Real.cos θ ^ (2 * k + 2)) / (2 * (k : ℝ) + 2)
    let v' : ℝ → ℝ := fun θ => Real.cos θ ^ (2 * k + 1) * Real.sin θ
    have hden : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt u (u' θ) θ := by
      intro θ _
      refine ((Real.hasDerivAt_sin θ).pow (2 * m + 2)).congr_deriv ?_
      simp only [u']; push_cast; ring
    have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt v (v' θ) θ := by
      intro θ _
      refine (((Real.hasDerivAt_cos θ).pow (2 * k + 2)).neg.div_const (2 * (k : ℝ) + 2)).congr_deriv ?_
      simp only [v']; push_cast; field_simp [hden]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hlhs : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ (2 * (m + 1) + 1) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), u θ * v' θ := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [u, v']
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, pow_succ]
      ring
    have hrhs_bd : u (Real.pi / 2) * v (Real.pi / 2) - u 0 * v 0 = 0 := by
      simp [u, v, Real.cos_pi_div_two, Real.sin_zero]
    have hrhs_int : ∫ θ in (0 : ℝ)..(Real.pi / 2), u' θ * v θ =
        -((2 * (m : ℝ) + 2) / (2 * (k : ℝ) + 2)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * (k + 1) + 1) * Real.sin θ ^ (2 * m + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [u', v]
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]
      field_simp [hden]
      ring
    rw [hlhs, hibp, hrhs_bd, zero_sub, hrhs_int, neg_mul, neg_neg, ih (k + 1)]
    have heq_idx : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
    rw [heq_idx, Nat.factorial_succ k, Nat.factorial_succ m]
    push_cast
    have hfac_ne : (((k + (m + 1) + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hden, hfac_ne]

lemma integral_ySphere_mul {ℓ k₁ k₂ : ℕ} (_hk₁ : 1 ≤ k₁) (hk₁' : k₁ + 1 ≤ ℓ)
    (_hk₂ : 1 ≤ k₂) (hk₂' : k₂ + 1 ≤ ℓ) :
    ∫ w, ySphere ℓ k₁ w * ySphere ℓ k₂ w ∂μS = if k₁ = k₂ then 1 else 0 := by
  have hcont : Continuous (fun w : Metric.sphere (0 : Space 4) 1 => ySphere ℓ k₁ w * ySphere ℓ k₂ w) := by
    have hc : ∀ k, Continuous (fun w : Metric.sphere (0 : Space 4) 1 => ySphere ℓ k w) := by
      intro k
      unfold ySphere pHarmFn
      have hcoord : ∀ i : Fin 4, Continuous (fun w : Metric.sphere (0 : Space 4) 1 => w.1.ofLp i) :=
        fun i => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val
      have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
      fun_prop
    exact (hc k₁).mul (hc k₂)
  rw [integral_sphere_eq_doublePolar hcont]

  have hinner : ∀ θ : ℝ,
      ∫ φ₁ in (-Real.pi)..Real.pi, ∫ φ₂ in (-Real.pi)..Real.pi,
        ySphere ℓ k₁ (doublePolarSphere (θ, φ₁, φ₂)) * ySphere ℓ k₂ (doublePolarSphere (θ, φ₁, φ₂)) =
      if k₁ = k₂ then
        ((ℓ + 1 : ℝ) * (Nat.choose ℓ k₁ : ℝ) / Real.pi ^ 2) *
          (Real.cos θ ^ (2 * k₁) * Real.sin θ ^ (2 * (ℓ - k₁))) * (2 * Real.pi ^ 2)
      else 0 := by
    intro θ

    have hm1 : 1 ≤ ℓ - k₁ := by omega
    have hm2 : 1 ≤ ℓ - k₂ := by omega
    have hphi2 : ∀ φ₁ : ℝ,
        ∫ φ₂ in (-Real.pi)..Real.pi,
          ySphere ℓ k₁ (doublePolarSphere (θ, φ₁, φ₂)) * ySphere ℓ k₂ (doublePolarSphere (θ, φ₁, φ₂)) =
        if ℓ - k₁ = ℓ - k₂ then
          (√((ℓ + 1 : ℝ) * (Nat.choose ℓ k₁ : ℝ)) / Real.pi) *
          (√((ℓ + 1 : ℝ) * (Nat.choose ℓ k₂ : ℝ)) / Real.pi) *
          (Real.cos θ ^ (k₁ + k₂) * Real.sin θ ^ ((ℓ - k₁) + (ℓ - k₂))) *
          (Real.pi * Real.cos (((k₁ : ℝ) - (k₂ : ℝ)) * φ₁))
        else 0 := by
      intro φ₁
      have hrew : ∀ φ₂ : ℝ,
          ySphere ℓ k₁ (doublePolarSphere (θ, φ₁, φ₂)) * ySphere ℓ k₂ (doublePolarSphere (θ, φ₁, φ₂)) =
          ((√((ℓ + 1 : ℝ) * (Nat.choose ℓ k₁ : ℝ)) / Real.pi) *
           (√((ℓ + 1 : ℝ) * (Nat.choose ℓ k₂ : ℝ)) / Real.pi) *
           (Real.cos θ ^ (k₁ + k₂) * Real.sin θ ^ ((ℓ - k₁) + (ℓ - k₂)))) *
          (Real.cos (((ℓ - k₁ : ℕ) : ℝ) * φ₂ + (k₁ : ℝ) * φ₁) *
           Real.cos (((ℓ - k₂ : ℕ) : ℝ) * φ₂ + (k₂ : ℝ) * φ₁)) := by
        intro φ₂
        simp only [ySphere, doublePolarSphere, pHarmFn_doublePolar]
        rw [pow_add, pow_add, add_comm ((k₁ : ℝ) * φ₁), add_comm ((k₂ : ℝ) * φ₁)]
        ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_shift hm1 hm2]
      split_ifs
      · congr 3; ring
      · simp
    simp_rw [hphi2]
    by_cases heq : k₁ = k₂
    · subst heq
      simp only [↓reduceIte, sub_self, zero_mul, Real.cos_zero, mul_one,
        intervalIntegral.integral_const]
      have hsq : (√((ℓ + 1 : ℝ) * (Nat.choose ℓ k₁ : ℝ)) / Real.pi) *
          (√((ℓ + 1 : ℝ) * (Nat.choose ℓ k₁ : ℝ)) / Real.pi) =
          (ℓ + 1 : ℝ) * (Nat.choose ℓ k₁ : ℝ) / Real.pi ^ 2 := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity), sq]
      rw [hsq, show k₁ + k₁ = 2 * k₁ by omega, show (ℓ - k₁) + (ℓ - k₁) = 2 * (ℓ - k₁) by omega,
        smul_eq_mul]
      ring
    · have hne : ℓ - k₁ ≠ ℓ - k₂ := by omega
      simp [heq, hne]
  simp_rw [hinner]
  by_cases heq : k₁ = k₂
  · subst heq
    simp only [↓reduceIte]
    have hrew : ∀ θ : ℝ,
        Real.cos θ * Real.sin θ *
          ((ℓ + 1 : ℝ) * (Nat.choose ℓ k₁ : ℝ) / Real.pi ^ 2 *
            (Real.cos θ ^ (2 * k₁) * Real.sin θ ^ (2 * (ℓ - k₁))) * (2 * Real.pi ^ 2)) =
        (2 * (ℓ + 1 : ℝ) * (Nat.choose ℓ k₁ : ℝ)) *
          (Real.cos θ ^ (2 * k₁ + 1) * Real.sin θ ^ (2 * (ℓ - k₁) + 1)) := by
      intro θ
      rw [pow_succ, pow_succ]
      field_simp [Real.pi_pos.ne']
      ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, beta_cos_sin_integral k₁ (ℓ - k₁)]
    have hadd : k₁ + (ℓ - k₁) + 1 = ℓ + 1 := by omega
    rw [hadd, Nat.factorial_succ ℓ]
    have hch : (Nat.choose ℓ k₁ : ℝ) * ((k₁.factorial : ℝ) * ((ℓ - k₁).factorial : ℝ)) =
        (ℓ.factorial : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial (by omega : k₁ ≤ ℓ) :
        Nat.choose ℓ k₁ * (k₁.factorial * (ℓ - k₁).factorial) = ℓ.factorial)
    have hne1 : (ℓ + 1 : ℝ) ≠ 0 := by positivity
    have hne2 : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
    push_cast
    calc 2 * ((ℓ : ℝ) + 1) * (Nat.choose ℓ k₁ : ℝ) *
          ((k₁.factorial : ℝ) * ((ℓ - k₁).factorial : ℝ) / (2 * (((ℓ : ℝ) + 1) * (ℓ.factorial : ℝ))))
        = (2 * ((ℓ : ℝ) + 1)) * ((Nat.choose ℓ k₁ : ℝ) * ((k₁.factorial : ℝ) * ((ℓ - k₁).factorial : ℝ))) /
          (2 * (((ℓ : ℝ) + 1) * (ℓ.factorial : ℝ))) := by ring
      _ = (2 * ((ℓ : ℝ) + 1)) * (ℓ.factorial : ℝ) / (2 * (((ℓ : ℝ) + 1) * (ℓ.factorial : ℝ))) := by rw [hch]
      _ = 1 := by field_simp [hne1, hne2]
  · simp [heq]

def badAngularSet (N : ℕ) : Set (Metric.sphere (0 : Space 4) 1) :=
  {w | ∃ j₀ : Fin N, N / 2 ≤ j₀.val ∧
    (1 / 20 : ℝ) * Real.log (N : ℝ) ≤
      |(1 / √(N : ℝ)) * ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val),
        (∑ j : Fin N, hilbertMat N r j * ySphere (degOf N) (mainIdx N j) w +
         ∑ j : Fin N, menshovAux N r j * ySphere (degOf N) (auxIdx N j) w)|}

lemma measurableSet_badAngularSet (N : ℕ) : MeasurableSet (badAngularSet N) := by
  have hcont_y : ∀ ℓ k, Continuous (fun w : Metric.sphere (0 : Space 4) 1 => ySphere ℓ k w) := by
    intro ℓ k
    unfold ySphere pHarmFn
    have hcoord : ∀ i : Fin 4, Continuous (fun w : Metric.sphere (0 : Space 4) 1 => w.1.ofLp i) :=
      fun i => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_subtype_val
    have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
    fun_prop
  have hrew : badAngularSet N =
      ⋃ j₀ : Fin N, ⋃ (_ : N / 2 ≤ j₀.val),
        {w | (1 / 20 : ℝ) * Real.log (N : ℝ) ≤
          |(1 / √(N : ℝ)) * ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val),
            (∑ j : Fin N, hilbertMat N r j * ySphere (degOf N) (mainIdx N j) w +
             ∑ j : Fin N, menshovAux N r j * ySphere (degOf N) (auxIdx N j) w)|} := by
    ext w; simp [badAngularSet]
  rw [hrew]
  refine MeasurableSet.iUnion fun j₀ => MeasurableSet.iUnion fun _ => ?_
  refine (isClosed_le continuous_const ?_).measurableSet
  have hsum : Continuous (fun w : Metric.sphere (0 : Space 4) 1 =>
      (1 / √(N : ℝ)) * ∑ r ∈ Finset.univ.filter (fun r : Fin N => r.val < j₀.val),
        (∑ j : Fin N, hilbertMat N r j * ySphere (degOf N) (mainIdx N j) w +
         ∑ j : Fin N, menshovAux N r j * ySphere (degOf N) (auxIdx N j) w)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun r _ => Continuous.add ?_ ?_)
    · exact continuous_finsetSum _ fun j _ => continuous_const.mul (hcont_y _ _)
    · exact continuous_finsetSum _ fun j _ => continuous_const.mul (hcont_y _ _)
  exact hsum.abs

private lemma reverse_markov_cos_sq {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    ENNReal.ofReal (Real.pi / 2) ≤
      volume (Set.Ioo (-Real.pi) Real.pi ∩ {φ | (1 / 2 : ℝ) ≤ |Real.cos ((k : ℝ) * φ + c)|}) := by
  set A := Set.Ioo (-Real.pi) Real.pi ∩ {φ | (1 / 2 : ℝ) ≤ |Real.cos ((k : ℝ) * φ + c)|}
  have hA_meas : MeasurableSet A :=
    measurableSet_Ioo.inter (isClosed_le continuous_const (by fun_prop)).measurableSet
  have hcos_int : ∫ φ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * φ + c) ^ 2 = Real.pi := by
    have h := integral_cos_mul_cos_shift hk hk c c
    simp only [↓reduceIte, sub_self, Real.cos_zero, mul_one] at h
    simpa [sq] using h
  have hbound_pt : ∀ φ ∈ Set.Ioo (-Real.pi) Real.pi,
      Real.cos ((k : ℝ) * φ + c) ^ 2 ≤ A.indicator (fun _ => (1 : ℝ)) φ + (1 / 4 : ℝ) := by
    intro φ hφ
    by_cases hφA : φ ∈ A
    · rw [Set.indicator_of_mem hφA]
      have : Real.cos ((k : ℝ) * φ + c) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq ((k : ℝ) * φ + c), sq_nonneg (Real.sin ((k : ℝ) * φ + c))]
      linarith
    · rw [Set.indicator_of_notMem hφA, zero_add]
      have hlt : |Real.cos ((k : ℝ) * φ + c)| < 1 / 2 := by
        by_contra hge; push Not at hge; exact hφA ⟨hφ, hge⟩
      have hsq : |Real.cos ((k : ℝ) * φ + c)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      rw [sq_abs] at hsq; linarith
  have hint1 : IntegrableOn (fun φ => Real.cos ((k : ℝ) * φ + c) ^ 2) (Set.Ioo (-Real.pi) Real.pi) :=
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hint2a : IntegrableOn (fun φ => A.indicator (fun _ => (1 : ℝ)) φ) (Set.Ioo (-Real.pi) Real.pi) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).indicator hA_meas
  have hint2b : IntegrableOn (fun _ => (1 / 4 : ℝ)) (Set.Ioo (-Real.pi) Real.pi) :=
    integrableOn_const (C := (1 / 4 : ℝ)) (hs := measure_Ioo_lt_top.ne)
  have hint2 : IntegrableOn (fun φ => A.indicator (fun _ => (1 : ℝ)) φ + (1 / 4 : ℝ))
      (Set.Ioo (-Real.pi) Real.pi) := hint2a.add hint2b
  have hmono : ∫ φ in Set.Ioo (-Real.pi) Real.pi, Real.cos ((k : ℝ) * φ + c) ^ 2 ≤
      ∫ φ in Set.Ioo (-Real.pi) Real.pi, (A.indicator (fun _ => (1 : ℝ)) φ + (1 / 4 : ℝ)) :=
    setIntegral_mono_on hint1 hint2 measurableSet_Ioo hbound_pt
  have hlhs : ∫ φ in Set.Ioo (-Real.pi) Real.pi, Real.cos ((k : ℝ) * φ + c) ^ 2 = Real.pi := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    exact hcos_int
  have hA_fin : volume A ≠ (⊤ : ℝ≥0∞) :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Ioo_lt_top)
  have hrhs : ∫ φ in Set.Ioo (-Real.pi) Real.pi, (A.indicator (fun _ => (1 : ℝ)) φ + (1 / 4 : ℝ)) =
      (volume A).toReal + Real.pi / 2 := by
    rw [integral_add hint2a hint2b,
      setIntegral_indicator hA_meas, Set.inter_eq_right.mpr Set.inter_subset_left,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
    simp only [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ Real.pi - -Real.pi)]
    ring
  rw [hlhs, hrhs] at hmono
  have hreal : Real.pi / 2 ≤ (volume A).toReal := by linarith
  calc ENNReal.ofReal (Real.pi / 2)
      ≤ ENNReal.ofReal (volume A).toReal := ENNReal.ofReal_le_ofReal hreal
    _ = volume A := ENNReal.ofReal_toReal hA_fin

lemma measure_badAngularSet_ge {N : ℕ} (hN : 16 ≤ N) :
    ENNReal.ofReal (Real.pi ^ 2 / 512) ≤ μS (badAngularSet N) := by
  rw [← lintegral_indicator_one (measurableSet_badAngularSet N),
    lintegral_sphere_eq_doublePolar ((badAngularSet N).indicator 1)
      (measurable_const.indicator (measurableSet_badAngularSet N))]
  let Jset : Finset (Fin N) := Finset.univ.filter (fun j₀ : Fin N => N / 2 ≤ j₀.val)
  let Iθ (j₀ : Fin N) : Set ℝ :=
    Set.Ioo 0 (Real.pi / 2) ∩
      {θ | |Real.cos θ ^ 2 - (mainIdx N j₀ : ℝ) / (degOf N : ℝ)| ≤ 1 / (256 * (N : ℝ))}
  have hIθ_meas : ∀ j₀ : Fin N, MeasurableSet (Iθ j₀) := fun j₀ =>
    measurableSet_Ioo.inter (isClosed_le (by fun_prop) continuous_const).measurableSet

  have hIθ_disj : Set.PairwiseDisjoint (Jset : Set (Fin N)) Iθ := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro θ h1 h2
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff_idx : |(mainIdx N j₁ : ℝ) / (degOf N : ℝ) - (mainIdx N j₂ : ℝ) / (degOf N : ℝ)| ≥
        10 / (64 * (N : ℝ)) := by
      have h1' : (mainIdx N j₁ : ℝ) - (mainIdx N j₂ : ℝ) = 640 * (N : ℝ) * ((j₁.val : ℝ) - (j₂.val : ℝ)) := by
        simp only [mainIdx]; push_cast; ring
      have h2' : (degOf N : ℝ) = 4096 * (N : ℝ) ^ 2 := by simp only [degOf]; push_cast; ring
      have hne_val : |(j₁.val : ℝ) - (j₂.val : ℝ)| ≥ 1 := by
        have : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne this with hlt | hgt
        · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
          have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
          linarith
        · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
          have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast hgt
          linarith
      rw [← sub_div, h1', h2', abs_div, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 640 * (N : ℝ)),
        abs_of_pos (by positivity : (0 : ℝ) < 4096 * (N : ℝ) ^ 2)]
      have hsimp : 640 * (N : ℝ) / (4096 * (N : ℝ) ^ 2) = 10 / (64 * (N : ℝ)) := by
        field_simp [hNpos.ne']; ring
      calc 640 * (N : ℝ) * |(j₁.val : ℝ) - (j₂.val : ℝ)| / (4096 * (N : ℝ) ^ 2)
          = (640 * (N : ℝ) / (4096 * (N : ℝ) ^ 2)) * |(j₁.val : ℝ) - (j₂.val : ℝ)| := by ring
        _ ≥ (10 / (64 * (N : ℝ))) * 1 := by rw [hsimp]; exact mul_le_mul_of_nonneg_left hne_val (by positivity)
        _ = 10 / (64 * (N : ℝ)) := mul_one _
    have htri := abs_sub_le ((mainIdx N j₁ : ℝ) / (degOf N : ℝ)) (Real.cos θ ^ 2) ((mainIdx N j₂ : ℝ) / (degOf N : ℝ))
    rw [abs_sub_comm ((mainIdx N j₁ : ℝ) / (degOf N : ℝ)) (Real.cos θ ^ 2)] at htri
    have h1' : |Real.cos θ ^ 2 - (mainIdx N j₁ : ℝ) / (degOf N : ℝ)| ≤ 1 / (256 * (N : ℝ)) := h1.2
    have h2' : |Real.cos θ ^ 2 - (mainIdx N j₂ : ℝ) / (degOf N : ℝ)| ≤ 1 / (256 * (N : ℝ)) := h2.2
    have hbad : 10 / (64 * (N : ℝ)) ≤ 1 / (256 * (N : ℝ)) + 1 / (256 * (N : ℝ)) := by
      linarith [h1', h2', hdiff_idx, htri]
    have hpos : (0 : ℝ) < 256 * (N : ℝ) := by positivity
    have : (40 : ℝ) / (256 * (N : ℝ)) ≤ 2 / (256 * (N : ℝ)) := by
      have h40 : 10 / (64 * (N : ℝ)) = 40 / (256 * (N : ℝ)) := by field_simp [hNpos.ne']; ring
      have h2' : 1 / (256 * (N : ℝ)) + 1 / (256 * (N : ℝ)) = 2 / (256 * (N : ℝ)) := by ring
      linarith
    rw [div_le_div_iff_of_pos_right hpos] at this
    linarith

  have hinner_ge : ∀ j₀ ∈ Jset, ∀ θ ∈ Iθ j₀,
      ENNReal.ofReal (Real.cos θ * Real.sin θ) * ENNReal.ofReal (Real.pi ^ 2) ≤
      ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
        ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.cos θ * Real.sin θ) *
            (badAngularSet N).indicator 1 (doublePolarSphere (θ, φ₁, φ₂)) := by
    intro j₀ hj₀ θ hθ
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
    have hθ_ioo : θ ∈ Set.Ioo 0 (Real.pi / 2) := hθ.1
    rw [lintegral_lintegral_swap]
    swap
    · exact ((Measurable.ennreal_ofReal measurable_const).mul
        ((measurable_const.indicator (measurableSet_badAngularSet N)).comp
          (continuous_doublePolarSphere.measurable.comp
            (measurable_const.prodMk measurable_id)))).aemeasurable
    have hphi1_ge : ∀ φ₂ ∈ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (Real.cos θ * Real.sin θ) * ENNReal.ofReal (Real.pi / 2) ≤
        ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.cos θ * Real.sin θ) *
            (badAngularSet N).indicator 1 (doublePolarSphere (θ, φ₁, φ₂)) := by
      intro φ₂ _
      set c := ((degOf N - mainIdx N j₀ : ℕ) : ℝ) * φ₂
      set A := Set.Ioo (-Real.pi) Real.pi ∩ {φ₁ | (1 / 2 : ℝ) ≤ |Real.cos ((mainIdx N j₀ : ℝ) * φ₁ + c)|}
      have hA_meas : MeasurableSet A :=
        measurableSet_Ioo.inter (isClosed_le continuous_const (by fun_prop)).measurableSet
      have hsub : ∀ φ₁ ∈ A, doublePolarSphere (θ, φ₁, φ₂) ∈ badAngularSet N := by
        intro φ₁ hφ₁
        refine ⟨j₀, hj₀, ?_⟩
        have hrew : ∀ j : Fin N, ySphere (degOf N) (mainIdx N j) (doublePolarSphere (θ, φ₁, φ₂)) =
            yTrigVal (degOf N) (mainIdx N j) (Real.cos θ ^ 2) φ₁ φ₂ :=
          fun j => ySphere_doublePolar hθ_ioo
        have hrew2 : ∀ j : Fin N, ySphere (degOf N) (auxIdx N j) (doublePolarSphere (θ, φ₁, φ₂)) =
            yTrigVal (degOf N) (auxIdx N j) (Real.cos θ ^ 2) φ₁ φ₂ :=
          fun j => ySphere_doublePolar hθ_ioo
        simp_rw [hrew, hrew2]
        exact angular_menshov_pointwise_lower hN j₀ hj₀ hθ.2 hφ₁.2
      have hpt : ∀ φ₁ ∈ Set.Ioo (-Real.pi) Real.pi,
          A.indicator (fun _ => ENNReal.ofReal (Real.cos θ * Real.sin θ)) φ₁ ≤
          ENNReal.ofReal (Real.cos θ * Real.sin θ) *
            (badAngularSet N).indicator 1 (doublePolarSphere (θ, φ₁, φ₂)) := by
        intro φ₁ _
        by_cases hφ₁ : φ₁ ∈ A
        · rw [Set.indicator_of_mem hφ₁, Set.indicator_of_mem (hsub φ₁ hφ₁), Pi.one_apply, mul_one]
        · rw [Set.indicator_of_notMem hφ₁]; exact zero_le
      calc ENNReal.ofReal (Real.cos θ * Real.sin θ) * ENNReal.ofReal (Real.pi / 2)
          ≤ ENNReal.ofReal (Real.cos θ * Real.sin θ) * volume A :=
            mul_le_mul_right (reverse_markov_cos_sq (mainIdx_bounds hN j₀).1 c) _
        _ = ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
              A.indicator (fun _ => ENNReal.ofReal (Real.cos θ * Real.sin θ)) φ₁ := by
            rw [lintegral_indicator hA_meas, Measure.restrict_restrict hA_meas,
              Set.inter_eq_left.mpr Set.inter_subset_left, setLIntegral_const]
        _ ≤ ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (Real.cos θ * Real.sin θ) *
                (badAngularSet N).indicator 1 (doublePolarSphere (θ, φ₁, φ₂)) :=
            setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hpt)
    calc ENNReal.ofReal (Real.cos θ * Real.sin θ) * ENNReal.ofReal (Real.pi ^ 2)
        = (ENNReal.ofReal (Real.cos θ * Real.sin θ) * ENNReal.ofReal (Real.pi / 2)) *
            volume (Set.Ioo (-Real.pi) Real.pi) := by
          rw [Real.volume_Ioo, mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
          congr 2; ring
      _ = ∫⁻ _φ₂ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (Real.cos θ * Real.sin θ) * ENNReal.ofReal (Real.pi / 2) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
            ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (Real.cos θ * Real.sin θ) *
                (badAngularSet N).indicator 1 (doublePolarSphere (θ, φ₁, φ₂)) :=
          setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall hphi1_ge)

  have hIθ_int : ∀ j₀ ∈ Jset,
      ENNReal.ofReal (1 / (256 * (N : ℝ))) ≤ ∫⁻ θ in Iθ j₀, ENNReal.ofReal (Real.cos θ * Real.sin θ) := by
    intro j₀ _
    have hmb := mainIdx_bounds hN j₀
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    set a := (mainIdx N j₀ : ℝ) / (degOf N : ℝ) - 1 / (256 * (N : ℝ))
    set b := (mainIdx N j₀ : ℝ) / (degOf N : ℝ) + 1 / (256 * (N : ℝ))
    have ha0 : (1 / 16 : ℝ) ≤ a := by
      have hsmall : (1 : ℝ) / (256 * (N : ℝ)) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith [hmb.2.2.1]
    have hb1 : b ≤ (7 / 16 : ℝ) := by
      have hsmall : (1 : ℝ) / (256 * (N : ℝ)) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith [hmb.2.2.2]
    have hab : a < b := by linarith [show (0 : ℝ) < 1 / (256 * (N : ℝ)) by positivity]
    set θ₁ := Real.arccos (√b)
    set θ₂ := Real.arccos (√a)
    have hθ₁_pos : 0 < θ₁ := by
      rw [Real.arccos_pos]
      have : √b < √1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      simpa using this
    have hθ₂_lt : θ₂ < Real.pi / 2 := by
      rw [Real.arccos_lt_pi_div_two]
      exact Real.sqrt_pos.mpr (by linarith)
    have hθ_lt : θ₁ < θ₂ := by
      apply Real.arccos_lt_arccos (by linarith [Real.sqrt_nonneg a]) (Real.sqrt_lt_sqrt (by linarith) hab)
      have : √b ≤ √1 := Real.sqrt_le_sqrt (by linarith)
      simpa using this
    have hsub : Set.Ioo θ₁ θ₂ ⊆ Iθ j₀ := by
      intro θ hθ
      refine ⟨⟨lt_trans hθ₁_pos hθ.1, lt_trans hθ.2 hθ₂_lt⟩, ?_⟩
      have hcos_lt : Real.cos θ₂ < Real.cos θ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (lt_trans hθ₁_pos hθ.1).le (by linarith [hθ₂_lt, Real.pi_pos]) hθ.2
      have hcos_gt : Real.cos θ < Real.cos θ₁ :=
        Real.cos_lt_cos_of_nonneg_of_le_pi hθ₁_pos.le (by linarith [hθ.2, hθ₂_lt, Real.pi_pos]) hθ.1
      have hcos1 : Real.cos θ₁ = √b := Real.cos_arccos (by linarith [Real.sqrt_nonneg b])
        (by have := Real.sqrt_le_sqrt (by linarith : b ≤ 1); simpa using this)
      have hcos2 : Real.cos θ₂ = √a := Real.cos_arccos (by linarith [Real.sqrt_nonneg a])
        (by have := Real.sqrt_le_sqrt (by linarith : a ≤ 1); simpa using this)
      rw [hcos1] at hcos_gt; rw [hcos2] at hcos_lt
      have hsq_lo : a ≤ Real.cos θ ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg a) hcos_lt.le 2
        rwa [Real.sq_sqrt (by linarith)] at this
      have hsq_hi : Real.cos θ ^ 2 ≤ b := by
        have := pow_le_pow_left₀ (by linarith [Real.sqrt_nonneg a]) hcos_gt.le 2
        rwa [Real.sq_sqrt (by linarith)] at this
      simp only [a, b] at hsq_lo hsq_hi
      rw [Set.mem_ofPred_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hcalc : ∫ θ in θ₁..θ₂, Real.cos θ * Real.sin θ = 1 / (256 * (N : ℝ)) := by
      let F : ℝ → ℝ := fun θ => -(Real.cos θ ^ 2) / 2
      have hderiv : ∀ θ ∈ Set.uIcc θ₁ θ₂, HasDerivAt F (Real.cos θ * Real.sin θ) θ := by
        intro θ _
        refine (((Real.hasDerivAt_cos θ).pow 2).neg.div_const 2).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hcos1 : Real.cos θ₁ = √b := Real.cos_arccos (by linarith [Real.sqrt_nonneg b])
        (by have := Real.sqrt_le_sqrt (by linarith : b ≤ 1); simpa using this)
      have hcos2 : Real.cos θ₂ = √a := Real.cos_arccos (by linarith [Real.sqrt_nonneg a])
        (by have := Real.sqrt_le_sqrt (by linarith : a ≤ 1); simpa using this)
      simp only [F, hcos1, hcos2, Real.sq_sqrt (by linarith : 0 ≤ a), Real.sq_sqrt (by linarith : 0 ≤ b)]
      simp only [a, b]; ring
    calc ENNReal.ofReal (1 / (256 * (N : ℝ)))
        = ENNReal.ofReal (∫ θ in Set.Ioo θ₁ θ₂, Real.cos θ * Real.sin θ) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le hθ_lt.le, hcalc]
      _ = ∫⁻ θ in Set.Ioo θ₁ θ₂, ENNReal.ofReal (Real.cos θ * Real.sin θ) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc).mono_set
              Ioo_subset_Icc_self
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
            have hθ' : θ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨lt_trans hθ₁_pos hθ.1, lt_trans hθ.2 hθ₂_lt⟩
            exact mul_nonneg (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ'.1], hθ'.2⟩).le
              (Real.sin_pos_of_pos_of_lt_pi hθ'.1 (by linarith [hθ'.2])).le
      _ ≤ ∫⁻ θ in Iθ j₀, ENNReal.ofReal (Real.cos θ * Real.sin θ) :=
          lintegral_mono_set hsub

  have hunion_sub : (⋃ j₀ ∈ Jset, Iθ j₀) ⊆ Set.Ioo 0 (Real.pi / 2) := by
    intro θ hθ
    rcases Set.mem_iUnion₂.mp hθ with ⟨j₀, _, hj⟩
    exact hj.1
  have hcard_real : (N : ℝ) / 2 ≤ (Jset.card : ℝ) := by
    have h2 : N ≤ 2 * Jset.card := by
      have hcompl : (Finset.univ.filter (fun j₀ : Fin N => j₀.val < N / 2)).card ≤ N / 2 := by
        have hinj : (Finset.univ.filter (fun j₀ : Fin N => j₀.val < N / 2)).image Fin.val ⊆ Finset.range (N / 2) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        have hcard_eq : ((Finset.univ.filter (fun j₀ : Fin N => j₀.val < N / 2)).image Fin.val).card =
            (Finset.univ.filter (fun j₀ : Fin N => j₀.val < N / 2)).card :=
          Finset.card_image_of_injective _ Fin.val_injective
        rw [← hcard_eq]
        exact (Finset.card_le_card hinj).trans (by simp)
      have hsum_card : Jset.card + (Finset.univ.filter (fun j₀ : Fin N => j₀.val < N / 2)).card = N := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (p := fun j₀ : Fin N => N / 2 ≤ j₀.val)
        have hrew : Finset.univ.filter (fun j₀ : Fin N => ¬ N / 2 ≤ j₀.val) =
            Finset.univ.filter (fun j₀ : Fin N => j₀.val < N / 2) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        rw [hrew, Finset.card_univ, Fintype.card_fin] at h
        exact h
      omega
    have : (N : ℝ) ≤ 2 * (Jset.card : ℝ) := by exact_mod_cast h2
    linarith
  calc ENNReal.ofReal (Real.pi ^ 2 / 512)
      ≤ ∑ j₀ ∈ Jset, ENNReal.ofReal (1 / (256 * (N : ℝ))) * ENNReal.ofReal (Real.pi ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : (N : ℝ) / 2 * (1 / (256 * (N : ℝ)) * Real.pi ^ 2) = Real.pi ^ 2 / 512 := by
          field_simp [hNpos.ne']; ring
        rw [← h1]
        exact mul_le_mul_of_nonneg_right hcard_real (by positivity)
    _ ≤ ∑ j₀ ∈ Jset, (∫⁻ θ in Iθ j₀, ENNReal.ofReal (Real.cos θ * Real.sin θ) * ENNReal.ofReal (Real.pi ^ 2)) := by
        refine Finset.sum_le_sum fun j₀ hj₀ => ?_
        rw [lintegral_mul_const _ (Measurable.ennreal_ofReal (by fun_prop))]
        exact mul_le_mul_left (hIθ_int j₀ hj₀) _
    _ ≤ ∑ j₀ ∈ Jset, ∫⁻ θ in Iθ j₀,
          ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
            ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (Real.cos θ * Real.sin θ) *
                (badAngularSet N).indicator 1 (doublePolarSphere (θ, φ₁, φ₂)) :=
        Finset.sum_le_sum fun j₀ hj₀ =>
          setLIntegral_mono_ae' (hIθ_meas j₀) (Filter.Eventually.of_forall (hinner_ge j₀ hj₀))
    _ = ∫⁻ θ in (⋃ j₀ ∈ Jset, Iθ j₀),
          ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
            ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (Real.cos θ * Real.sin θ) *
                (badAngularSet N).indicator 1 (doublePolarSphere (θ, φ₁, φ₂)) :=
        (lintegral_biUnion_finset hIθ_disj (fun j₀ _ => hIθ_meas j₀) _).symm
    _ ≤ ∫⁻ θ in Set.Ioo 0 (Real.pi / 2),
          ∫⁻ φ₁ in Set.Ioo (-Real.pi) Real.pi,
            ∫⁻ φ₂ in Set.Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (Real.cos θ * Real.sin θ) *
                (badAngularSet N).indicator 1 (doublePolarSphere (θ, φ₁, φ₂)) :=
        lintegral_mono_set hunion_sub

lemma μRad_univ_eq : μRad Set.univ = ENNReal.ofReal (15 / 4 : ℝ) := by
  simp only [μRad, Measure.restrict_apply_univ]
  rw [withDensity_apply _ measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal]
  · have hcalc : ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 = (15 / 4 : ℝ) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      have h := integral_pow (a := (1 : ℝ)) (b := 2) 3
      norm_num at h ⊢
    rw [hcalc]
  · exact ((continuous_pow 3).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact pow_nonneg (by linarith [hr.1]) 3

instance instIsFiniteMeasure_μRad : IsFiniteMeasure μRad :=
  ⟨by rw [μRad_univ_eq]; exact ENNReal.ofReal_lt_top⟩

lemma μRad_integral_eq {f : ℝ → ℝ} :
    ∫ r, f r ∂μRad = ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * f r := by
  simp only [μRad]
  rw [restrict_withDensity measurableSet_Ioo,
    integral_withDensity_eq_integral_toReal_smul (Measurable.ennreal_ofReal (by fun_prop))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [ENNReal.toReal_ofReal (pow_nonneg (by linarith [hr.1]) 3), smul_eq_mul]

noncomputable def sphereRad (p : Metric.sphere (0 : Space 4) 1 × ℝ) : Space 4 :=
  p.2 • (p.1 : Space 4)

lemma continuous_sphereRad : Continuous sphereRad :=
  continuous_snd.smul (continuous_subtype_val.comp continuous_fst)

lemma lintegral_comp_sphereRad (f : Space 4 → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in shell4, f x = ∫⁻ p, f (sphereRad p) ∂(μS.prod μRad) := by
  rw [lintegral_shell4_eq_sphere_rad f hf, lintegral_prod]
  · refine lintegral_congr fun w => ?_
    simp only [μRad, restrict_withDensity measurableSet_Ioo, sphereRad]
    have hw3 : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 3)) :=
      Measurable.ennreal_ofReal (continuous_pow 3).measurable
    have hfw : Measurable (fun y : ℝ => f (y • (w : Space 4))) :=
      hf.comp (continuous_id.smul continuous_const).measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hw3 hfw]
    rfl
  · exact (hf.comp continuous_sphereRad.measurable).aemeasurable

lemma measurePreserving_sphereRad :
    MeasurePreserving sphereRad (μS.prod μRad) (volume.restrict shell4) := by
  refine ⟨continuous_sphereRad.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply continuous_sphereRad.measurable hs]
  have h1 := lintegral_comp_sphereRad (s.indicator 1) (measurable_const.indicator hs)
  rw [lintegral_indicator_one hs] at h1
  rw [h1]
  have hind : (fun p => s.indicator (1 : Space 4 → ℝ≥0∞) (sphereRad p)) =
      (sphereRad ⁻¹' s).indicator 1 := by
    ext p; by_cases hp : sphereRad p ∈ s <;> simp [hp]
  rw [hind, lintegral_indicator_one (continuous_sphereRad.measurable hs)]

lemma integrableOn_shell4_of_continuous {F : Space 4 → ℝ} (hF : Continuous F) :
    IntegrableOn F shell4 :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space 4) 2)).mono_set fun x hx => by
    simp [Metric.mem_closedBall, dist_zero_right, hx.2.le]

lemma integral_shell4_eq_sphere_rad {F : Space 4 → ℝ} (hF : IntegrableOn F shell4) :
    ∫ x in shell4, F x = ∫ w, (∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * F (r • (w : Space 4))) ∂μS := by
  have hmp := measurePreserving_sphereRad
  have hF_sm : AEStronglyMeasurable F (Measure.map sphereRad (μS.prod μRad)) := by
    rw [hmp.map_eq]; exact hF.aestronglyMeasurable
  have hF_prod : Integrable (fun p => F (sphereRad p)) (μS.prod μRad) :=
    (integrable_map_measure hF_sm continuous_sphereRad.measurable.aemeasurable).mp
      (by rwa [hmp.map_eq])
  rw [← hmp.map_eq, integral_map continuous_sphereRad.measurable.aemeasurable hF_sm,
    integral_prod _ hF_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simpa [sphereRad] using (μRad_integral_eq (f := fun r => F (r • (w : Space 4))))

lemma integral_shell4_eq_sphere_interval {F : Space 4 → ℝ} (hF : Continuous F) :
    ∫ x in shell4, F x = ∫ w, (∫ r in (1 : ℝ)..2, r ^ 3 * F (r • (w : Space 4))) ∂μS := by
  rw [integral_shell4_eq_sphere_rad (integrableOn_shell4_of_continuous hF)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]

noncomputable def normUnit (x : Space 4) : Metric.sphere (0 : Space 4) 1 :=
  ⟨if x ∈ ({0} : Set (Space 4)) then doublePolarVec (0, 0, 0) else ‖x‖⁻¹ • x, by
    by_cases hx : x = 0
    · simp [hx, norm_doublePolarVec]
    · simp [hx, norm_smul]⟩

lemma measurable_normUnit : Measurable normUnit :=
  Measurable.subtype_mk (Measurable.ite (measurableSet_singleton (0 : Space 4)) measurable_const
    (continuous_norm.measurable.inv.smul measurable_id))

lemma normUnit_coe_of_ne_zero {x : Space 4} (hx : x ≠ 0) :
    (normUnit x : Space 4) = ‖x‖⁻¹ • x := by
  simp [normUnit, hx]

lemma volume_shell4_prod_ge {A : Set ℝ} {B : Set (Metric.sphere (0 : Space 4) 1)}
    (hA_sub : A ⊆ Set.Ioo (1 : ℝ) 2) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μS B * μRad A ≤ volume.restrict shell4 {x ∈ shell4 | ‖x‖ ∈ A ∧ normUnit x ∈ B} := by
  set E : Set (Space 4) := {x ∈ shell4 | ‖x‖ ∈ A ∧ normUnit x ∈ B}
  have hE_meas : MeasurableSet E :=
    isOpen_shell4.measurableSet.inter ((continuous_norm.measurable hA).inter (measurable_normUnit hB))
  have hsub : B ×ˢ A ⊆ sphereRad ⁻¹' E := by
    rintro ⟨w, r⟩ ⟨hw, hr⟩
    have hrI : r ∈ Set.Ioo (1 : ℝ) 2 := hA_sub hr
    have hrpos : 0 < r := by linarith [hrI.1]
    have hnorm : ‖r • (w : Space 4)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]; simp
    have hne : r • (w : Space 4) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hnorm; linarith
    have hnu : normUnit (r • (w : Space 4)) = w := by
      apply Subtype.ext
      rw [normUnit_coe_of_ne_zero hne, hnorm, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
    exact ⟨by simpa [shell4, sphereRad, hnorm] using hrI, by simpa [sphereRad, hnorm] using hr,
      by simpa [sphereRad, hnu] using hw⟩
  calc μS B * μRad A
      = (μS.prod μRad) (B ×ˢ A) := (Measure.prod_prod B A).symm
    _ ≤ (μS.prod μRad) (sphereRad ⁻¹' E) := measure_mono hsub
    _ = (Measure.map sphereRad (μS.prod μRad)) E :=
        (Measure.map_apply continuous_sphereRad.measurable hE_meas).symm
    _ = volume.restrict shell4 E := by rw [measurePreserving_sphereRad.map_eq]

abbrev P4 := MvPolynomial (Fin 4) ℝ

noncomputable def rSqPoly : P4 := ∑ i : Fin 4, MvPolynomial.X i ^ 2

noncomputable def algLap : P4 →ₗ[ℝ] P4 :=
  ∑ i : Fin 4, (MvPolynomial.pderiv i).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap

abbrev HomP (ℓ : ℕ) : Submodule ℝ P4 :=
  MvPolynomial.homogeneousSubmodule (Fin 4) ℝ ℓ

noncomputable def HarmP (ℓ : ℕ) : Submodule ℝ P4 :=
  HomP ℓ ⊓ LinearMap.ker algLap

lemma finiteDimensional_homP (ℓ : ℕ) : FiniteDimensional ℝ (HomP ℓ) := by
  let S : Finset P4 :=
    Finset.univ.image (fun f : Fin 4 → Fin (ℓ + 1) =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (f i).val)) (1 : ℝ))
  have hle : HomP ℓ ≤ Submodule.span ℝ (S : Set P4) := by
    intro p hp
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hdeg : ∑ i : Fin 4, d i = ℓ := by
      have h1 := hp (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
    have hlt : ∀ i : Fin 4, d i < ℓ + 1 := fun i => by
      have hle' : d i ≤ ∑ j : Fin 4, d j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
        (MvPolynomial.coeff d p) • MvPolynomial.monomial d (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [S, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun i => ⟨d i, hlt i⟩, ?_⟩
    congr 1
    ext i
    simp
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (S : Set P4)) :=
    FiniteDimensional.span_of_finite ℝ (Finset.finite_toSet S)
  exact Submodule.finiteDimensional_of_le hle

instance instFiniteDimensional_homP (ℓ : ℕ) : FiniteDimensional ℝ (HomP ℓ) :=
  finiteDimensional_homP ℓ

instance instFiniteDimensional_harmP (ℓ : ℕ) : FiniteDimensional ℝ (HarmP ℓ) :=
  Submodule.finiteDimensional_inf_left (HomP ℓ) (LinearMap.ker algLap)

noncomputable def multiFact (d : Fin 4 →₀ ℕ) : ℝ :=
  ∏ i : Fin 4, ((d i).factorial : ℝ)

lemma multiFact_pos (d : Fin 4 →₀ ℕ) : 0 < multiFact d := by
  unfold multiFact
  exact Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos (d i))

noncomputable def fischerInner (p q : P4) : ℝ :=
  ∑ d ∈ p.support, MvPolynomial.coeff d p * MvPolynomial.coeff d q * multiFact d

lemma fischerInner_eq_sum {p q : P4} {s : Finset (Fin 4 →₀ ℕ)} (hs : p.support ⊆ s) :
    fischerInner p q = ∑ d ∈ s, MvPolynomial.coeff d p * MvPolynomial.coeff d q * multiFact d := by
  unfold fischerInner
  refine Finset.sum_subset hs fun d _ hd => ?_
  have h0 : MvPolynomial.coeff d p = 0 := by rwa [MvPolynomial.notMem_support_iff] at hd
  rw [h0, zero_mul, zero_mul]

lemma fischerInner_symm (p q : P4) : fischerInner p q = fischerInner q p := by
  rw [fischerInner_eq_sum (s := p.support ∪ q.support) Finset.subset_union_left,
    fischerInner_eq_sum (s := p.support ∪ q.support) Finset.subset_union_right]
  refine Finset.sum_congr rfl fun d _ => by ring

lemma fischerInner_add_left (p₁ p₂ q : P4) :
    fischerInner (p₁ + p₂) q = fischerInner p₁ q + fischerInner p₂ q := by
  let s := (p₁ + p₂).support ∪ p₁.support ∪ p₂.support
  rw [fischerInner_eq_sum (s := s) (Finset.subset_union_left.trans Finset.subset_union_left),
    fischerInner_eq_sum (s := s) (Finset.subset_union_right.trans Finset.subset_union_left),
    fischerInner_eq_sum (s := s) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_add]; ring

lemma fischerInner_smul_left (c : ℝ) (p q : P4) :
    fischerInner (c • p) q = c * fischerInner p q := by
  let s := (c • p).support ∪ p.support
  rw [fischerInner_eq_sum (s := s) Finset.subset_union_left,
    fischerInner_eq_sum (s := s) Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring

lemma fischerInner_add_right (p q₁ q₂ : P4) :
    fischerInner p (q₁ + q₂) = fischerInner p q₁ + fischerInner p q₂ := by
  rw [fischerInner_symm, fischerInner_add_left, fischerInner_symm q₁ p, fischerInner_symm q₂ p]

lemma fischerInner_self_nonneg (p : P4) : 0 ≤ fischerInner p p := by
  rw [fischerInner_eq_sum Finset.Subset.rfl]
  exact Finset.sum_nonneg fun d _ =>
    mul_nonneg (mul_self_nonneg _) (multiFact_pos d).le

lemma fischerInner_self_eq_zero {p : P4} (h : fischerInner p p = 0) : p = 0 := by
  rw [fischerInner_eq_sum Finset.Subset.rfl] at h
  ext d
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ p.support
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun e _ =>
      mul_nonneg (mul_self_nonneg _) (multiFact_pos e).le).mp h d hd
    have hpos := (multiFact_pos d).ne'
    have hsq : MvPolynomial.coeff d p * MvPolynomial.coeff d p = 0 :=
      (mul_eq_zero.mp hterm).resolve_right hpos
    exact mul_self_eq_zero.mp hsq
  · exact MvPolynomial.notMem_support_iff.mp hd

private lemma fischerInner_monomial (α β : Fin 4 →₀ ℕ) (a b : ℝ) :
    fischerInner (MvPolynomial.monomial α a) (MvPolynomial.monomial β b) =
      if α = β then a * b * multiFact α else 0 := by
  rw [fischerInner_eq_sum (s := {α}) (by
    intro d hd; rw [Finset.mem_singleton]
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hd (by simp [MvPolynomial.coeff_monomial, Ne.symm hne]))]
  simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte]
  by_cases h : α = β
  · subst h; simp
  · have h' : β ≠ α := Ne.symm h
    simp [h, h']

private lemma pderiv_sq_monomial (i : Fin 4) (α : Fin 4 →₀ ℕ) (a : ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.monomial α a)) =
      if 2 ≤ α i then
        MvPolynomial.monomial (α - Finsupp.single i 2) (a * (α i : ℝ) * ((α i - 1 : ℕ) : ℝ))
      else 0 := by
  rw [MvPolynomial.pderiv_monomial]
  by_cases h1 : α i = 0
  · simp [h1]
  · rw [MvPolynomial.pderiv_monomial]
    have hsub1 : (α - Finsupp.single i (1 : ℕ)) i = α i - 1 := by simp
    rw [hsub1]
    by_cases h2 : 2 ≤ α i
    · simp only [h2, ↓reduceIte]
      have hsub2 : α - Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ) = α - Finsupp.single i 2 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      rw [hsub2]
    · have hα1 : α i - 1 = 0 := by omega
      simp [h2, hα1]

lemma fischerInner_rSq_adjoint (q p : P4) :
    fischerInner (rSqPoly * q) p = fischerInner q (algLap p) := by
  have hcoord : ∀ (i : Fin 4) (β α : Fin 4 →₀ ℕ) (b a : ℝ),
      fischerInner (MvPolynomial.X i ^ 2 * MvPolynomial.monomial β b) (MvPolynomial.monomial α a) =
      fischerInner (MvPolynomial.monomial β b)
        (MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.monomial α a))) := by
    intro i β α b a
    have hX2 : MvPolynomial.X i ^ 2 * MvPolynomial.monomial β b =
        MvPolynomial.monomial (β + Finsupp.single i 2) b := by
      have h1 : (MvPolynomial.X i : P4) ^ 2 = MvPolynomial.monomial (Finsupp.single i 2) (1 : ℝ) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, MvPolynomial.monomial_mul, one_mul, add_comm]
    rw [hX2, fischerInner_monomial, pderiv_sq_monomial]
    by_cases h2 : 2 ≤ α i
    · simp only [h2, ↓reduceIte, fischerInner_monomial]
      have heq_iff : β + Finsupp.single i 2 = α ↔ β = α - Finsupp.single i 2 := by
        constructor <;> (intro h; ext j; have hj := Finsupp.ext_iff.mp h j; by_cases hji : j = i)
        · subst hji; simp at hj ⊢; omega
        · simp [hji] at hj ⊢; exact hj
        · subst hji; simp at hj ⊢; omega
        · simp [hji] at hj ⊢; exact hj
      by_cases hmatch : β = α - Finsupp.single i 2
      · have hmatch' : β + Finsupp.single i 2 = α := heq_iff.mpr hmatch
        rw [hmatch', hmatch]
        simp only [↓reduceIte]
        have hmf : multiFact α = ((α i : ℝ) * ((α i - 1 : ℕ) : ℝ)) * multiFact (α - Finsupp.single i 2) := by
          unfold multiFact
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have hrest : ∏ j ∈ Finset.univ.erase i, (((α - Finsupp.single i 2 : Fin 4 →₀ ℕ) j).factorial : ℝ) =
              ∏ j ∈ Finset.univ.erase i, ((α j).factorial : ℝ) := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [hji]
          rw [hrest]
          have hi : (α - Finsupp.single i 2 : Fin 4 →₀ ℕ) i = α i - 2 := by simp
          rw [hi]
          have hfac2 : ((α i).factorial : ℝ) =
              (α i : ℝ) * ((α i - 1 : ℕ) : ℝ) * (((α i - 2).factorial : ℝ)) := by
            obtain ⟨m, hm⟩ : ∃ m, α i = m + 2 := ⟨α i - 2, by omega⟩
            rw [hm]
            simp only [add_tsub_cancel_right, show m + 2 - 1 = m + 1 by omega,
              Nat.factorial_succ]
            push_cast; ring
          rw [hfac2]; ring
        rw [hmf]; ring
      · have hmatch' : β + Finsupp.single i 2 ≠ α := fun h => hmatch (heq_iff.mp h)
        simp [hmatch, hmatch']
    · simp only [h2, ↓reduceIte]
      have hne : β + Finsupp.single i 2 ≠ α := by
        intro h
        have hi := Finsupp.ext_iff.mp h i
        simp at hi; omega
      simp [hne, fischerInner]
  have hlin : ∀ (i : Fin 4) (q p : P4),
      fischerInner (MvPolynomial.X i ^ 2 * q) p =
      fischerInner q (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
    intro i q
    refine MvPolynomial.induction_on' q (fun β b p => ?_) (fun q₁ q₂ ih1 ih2 p => ?_)
    · refine MvPolynomial.induction_on' p (fun α a => hcoord i β α b a) (fun p₁ p₂ ih1 ih2 => ?_)
      rw [fischerInner_add_right, map_add, map_add, fischerInner_add_right, ih1, ih2]
    · rw [mul_add, fischerInner_add_left, fischerInner_add_left, ih1, ih2]
  simp only [rSqPoly, algLap, Finset.sum_mul, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.coe_comp, Function.comp_apply, Derivation.coeFn_coe]
  have hsum_l : ∀ (s : Finset (Fin 4)) (f : Fin 4 → P4) (r : P4),
      fischerInner (∑ i ∈ s, f i) r = ∑ i ∈ s, fischerInner (f i) r := by
    intro s f r
    classical
    induction s using Finset.induction_on with
    | empty => simp [fischerInner]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fischerInner_add_left, ih]
  have hsum_r : ∀ (s : Finset (Fin 4)) (r : P4) (f : Fin 4 → P4),
      fischerInner r (∑ i ∈ s, f i) = ∑ i ∈ s, fischerInner r (f i) := by
    intro s r f
    rw [fischerInner_symm, hsum_l]
    exact Finset.sum_congr rfl fun i _ => fischerInner_symm _ _
  rw [hsum_l, hsum_r]
  exact Finset.sum_congr rfl fun i _ => hlin i q p

lemma algLap_hom {ℓ : ℕ} {p : P4} (hp : p ∈ HomP (ℓ + 2)) : algLap p ∈ HomP ℓ := by
  have hpderiv : ∀ (i : Fin 4) (n : ℕ) (f : P4), f ∈ HomP (n + 1) → MvPolynomial.pderiv i f ∈ HomP n := by
    intro i n f hf
    rw [MvPolynomial.mem_homogeneousSubmodule] at hf ⊢
    intro d hd
    have hcoeff : MvPolynomial.coeff d (MvPolynomial.pderiv i f) ≠ 0 := hd
    rw [MvPolynomial.coeff_pderiv] at hcoeff
    have hne : MvPolynomial.coeff (d + Finsupp.single i 1) f ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hcoeff; exact hcoeff rfl
    have hdeg := hf hne
    have h1 : Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) (d + Finsupp.single i 1) =
        Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) d + 1 := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, Finset.sum_add_distrib]
    change Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) d = n
    change Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) (d + Finsupp.single i 1) = n + 1 at hdeg
    omega
  simp only [algLap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
    Derivation.coeFn_coe]
  exact Submodule.sum_mem _ fun i _ => hpderiv i ℓ _ (hpderiv i (ℓ + 1) p hp)

lemma rSq_mul_hom {ℓ : ℕ} {q : P4} (hq : q ∈ HomP ℓ) : rSqPoly * q ∈ HomP (ℓ + 2) := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hq ⊢
  have hr : rSqPoly.IsHomogeneous 2 := by
    unfold rSqPoly
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (MvPolynomial.isHomogeneous_X ℝ i).pow 2
  simpa [add_comm] using hr.mul hq

lemma hom_eq_harm_add_rSq_mul (ℓ : ℕ) (p : P4) (hp : p ∈ HomP (ℓ + 2)) :
    ∃ h ∈ HarmP (ℓ + 2), ∃ q ∈ HomP ℓ, p = h + rSqPoly * q := by
  let core : InnerProductSpace.Core ℝ (HomP (ℓ + 2)) :=
    { inner := fun u v => fischerInner u.1 v.1
      conj_inner_symm := fun u v => by simpa using fischerInner_symm v.1 u.1
      re_inner_nonneg := fun u => by simpa using fischerInner_self_nonneg u.1
      definite := fun u hu => Subtype.ext (fischerInner_self_eq_zero hu)
      add_left := fun u v w => fischerInner_add_left u.1 v.1 w.1
      smul_left := fun u v c => by simpa using fischerInner_smul_left c u.1 v.1 }
  let : NormedAddCommGroup (HomP (ℓ + 2)) := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ (HomP (ℓ + 2)) := InnerProductSpace.ofCore core.toCore
  let mulR : HomP ℓ →ₗ[ℝ] HomP (ℓ + 2) :=
    { toFun := fun q => ⟨rSqPoly * q.1, rSq_mul_hom q.2⟩
      map_add' := fun a b => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c a => Subtype.ext (by simp) }
  let W : Submodule ℝ (HomP (ℓ + 2)) := LinearMap.range mulR
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  obtain ⟨w, hw, hh⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := W) ⟨p, hp⟩
  let h : HomP (ℓ + 2) := ⟨p, hp⟩ - w
  rcases hw with ⟨q, hq_eq⟩
  have hharm : algLap h.1 = 0 := by
    have hq_mem : algLap h.1 ∈ HomP ℓ := algLap_hom h.2
    have h0 : fischerInner (algLap h.1) (algLap h.1) = 0 := by
      rw [← fischerInner_rSq_adjoint]
      exact hh ⟨rSqPoly * algLap h.1, rSq_mul_hom hq_mem⟩ ⟨⟨algLap h.1, hq_mem⟩, rfl⟩
    exact fischerInner_self_eq_zero h0
  refine ⟨h.1, ⟨h.2, hharm⟩, q.1, q.2, ?_⟩
  have hw_val : w.1 = rSqPoly * q.1 := by
    have := congr_arg Subtype.val hq_eq.symm
    exact this
  have hh_val : h.1 = p - w.1 := rfl
  rw [hh_val, hw_val]; ring

lemma poly_on_sphere_in_harm_span (p : P4) :
    ∃ (N : ℕ) (hs : Fin (N + 1) → P4),
      (∀ k : Fin (N + 1), hs k ∈ HarmP k.val) ∧
      ∀ x : Space 4, ‖x‖ = 1 → MvPolynomial.aeval x.ofLp p = ∑ k : Fin (N + 1), MvPolynomial.aeval x.ofLp (hs k) := by
  have hhom : ∀ d : ℕ, ∀ q : P4, q ∈ HomP d →
      ∃ hs : Fin (d + 1) → P4, (∀ k : Fin (d + 1), hs k ∈ HarmP k.val) ∧
        ∀ x : Space 4, ‖x‖ = 1 → MvPolynomial.aeval x.ofLp q = ∑ k : Fin (d + 1), MvPolynomial.aeval x.ofLp (hs k) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro q hq
      match d with
      | 0 =>
        have hlap : algLap q = 0 := by
          rw [MvPolynomial.mem_homogeneousSubmodule] at hq
          have h0 : ∀ i : Fin 4, MvPolynomial.pderiv i q = 0 := by
            intro i; ext e; rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv]
            by_cases hc : MvPolynomial.coeff (e + Finsupp.single i 1) q = 0
            · simp [hc]
            · exfalso
              have hdeg := hq hc
              have h1 : Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) (e + Finsupp.single i 1) =
                  Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) e + 1 := by
                simp [Finsupp.weight_apply, Finsupp.sum_fintype, Finset.sum_add_distrib]
              change Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) (e + Finsupp.single i 1) = 0 at hdeg
              omega
          simp [algLap, h0]
        exact ⟨fun _ => q, fun k => by fin_cases k; exact ⟨hq, hlap⟩, fun x _ => by simp⟩
      | 1 =>
        have hlap : algLap q = 0 := by
          rw [MvPolynomial.mem_homogeneousSubmodule] at hq
          have h0 : ∀ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i q) = 0 := by
            intro i; ext e; rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
            by_cases hc : MvPolynomial.coeff (e + Finsupp.single i 1 + Finsupp.single i 1) q = 0
            · simp [hc]
            · exfalso
              have hdeg := hq hc
              have h1 : Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) (e + Finsupp.single i 1 + Finsupp.single i 1) =
                  Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) e + 2 := by
                simp [Finsupp.weight_apply, Finsupp.sum_fintype, Finset.sum_add_distrib]
              change Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) (e + Finsupp.single i 1 + Finsupp.single i 1) = 1 at hdeg
              omega
          simp [algLap, h0]
        refine ⟨fun k => if k.val = 1 then q else 0, fun k => ?_, fun x _ => ?_⟩
        · dsimp only
          by_cases hk : k.val = 1
          · rw [if_pos hk, hk]; exact ⟨hq, hlap⟩
          · rw [if_neg hk]; exact Submodule.zero_mem _
        · rw [Fin.sum_univ_two]; simp
      | d + 2 =>
        obtain ⟨h, hh, q', hq', rfl⟩ := hom_eq_harm_add_rSq_mul d q hq
        obtain ⟨hs', hhs', heval'⟩ := ih d (by omega) q' hq'
        refine ⟨fun k => if hk : k.val < d + 1 then hs' ⟨k.val, hk⟩
            else if k.val = d + 2 then h else 0, fun k => ?_, fun x hx => ?_⟩
        · dsimp only
          by_cases hk : k.val < d + 1
          · rw [dif_pos hk]; exact hhs' ⟨k.val, hk⟩
          · rw [dif_neg hk]
            by_cases hk2 : k.val = d + 2
            · rw [if_pos hk2, hk2]; exact hh
            · rw [if_neg hk2]; exact Submodule.zero_mem _
        · have hrSq : MvPolynomial.aeval x.ofLp rSqPoly = 1 := by
            simp only [rSqPoly, map_sum, map_pow, MvPolynomial.aeval_X]
            have hnorm := congr_arg (fun t : ℝ => t ^ 2) hx
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hnorm
            simpa [Real.norm_eq_abs, sq_abs] using hnorm
          rw [map_add, map_mul, hrSq, one_mul, heval' x hx]
          conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_last, show ¬ (d + 2 < d + 1) by omega, ↓reduceDIte, ↓reduceIte,
            Fin.val_castSucc, show ¬ (d + 1 < d + 1) by omega, show d + 1 ≠ d + 2 by omega,
            map_zero, add_zero]
          have hsum_eq : ∑ i : Fin (d + 1), MvPolynomial.aeval x.ofLp
              (if hk : i.val < d + 1 then hs' ⟨i.val, hk⟩ else if i.val = d + 2 then h else 0) =
              ∑ i : Fin (d + 1), MvPolynomial.aeval x.ofLp (hs' i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [i.isLt]
          rw [hsum_eq, add_comm]
  let N := p.totalDegree
  have hcomp : ∀ k : Fin (N + 1), p.homogeneousComponent k.val ∈ HomP k.val :=
    fun k => MvPolynomial.homogeneousComponent_isHomogeneous k.val p
  choose hs hhs heval using fun k : Fin (N + 1) => hhom k.val (p.homogeneousComponent k.val) (hcomp k)
  refine ⟨N, fun j => ∑ k : Fin (N + 1), if hj : j.val < k.val + 1 then hs k ⟨j.val, hj⟩ else 0,
    fun j => ?_, fun x hx => ?_⟩
  · refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hj : j.val < k.val + 1
    · rw [dif_pos hj]; exact hhs k ⟨j.val, hj⟩
    · rw [dif_neg hj]; exact Submodule.zero_mem _
  · have hp_sum : p = ∑ k : Fin (N + 1), p.homogeneousComponent k.val := by
      rw [Fin.sum_univ_eq_sum_range (fun k => p.homogeneousComponent k) (N + 1)]
      exact (MvPolynomial.sum_homogeneousComponent p).symm
    conv_lhs => rw [hp_sum]
    rw [map_sum]
    simp_rw [heval _ x hx, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) => j.val < k.val + 1)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) => ¬ j.val < k.val + 1),
        MvPolynomial.aeval x.ofLp (if hj : j.val < k.val + 1 then hs k ⟨j.val, hj⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [dif_neg hj, map_zero]
    rw [h0, add_zero]
    symm
    exact Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ heq => Fin.ext (by simpa using congr_arg Fin.val heq))
      (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩)
      (fun j hj => by
        have hj' : j.val < k.val + 1 := (Finset.mem_filter.mp hj).2
        rw [dif_pos hj'])

noncomputable def evalP (p : P4) (x : Space 4) : ℝ := MvPolynomial.aeval x.ofLp p

lemma evalP_monomial (d : Fin 4 →₀ ℕ) (a : ℝ) (x : Space 4) :
    evalP (MvPolynomial.monomial d a) x = a * ∏ i : Fin 4, x.ofLp i ^ d i := by
  simp only [evalP, MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

lemma contDiff_evalP (p : P4) : ContDiff ℝ (⊤ : ℕ∞) (evalP p) := by
  refine MvPolynomial.induction_on' p (fun d a => ?_) (fun p₁ p₂ ih1 ih2 => ?_)
  · have heq : evalP (MvPolynomial.monomial d a) = fun x : Space 4 => a * ∏ i : Fin 4, x.ofLp i ^ d i :=
      funext (evalP_monomial d a)
    rw [heq]
    have hprod : ∀ s : Finset (Fin 4), ContDiff ℝ (⊤ : ℕ∞) (fun x : Space 4 => ∏ i ∈ s, x.ofLp i ^ d i) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Space 4 => (1 : ℝ)))
      | insert i s hi ih =>
        simp_rw [Finset.prod_insert hi]
        exact (((EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ).contDiff).pow (d i)).mul ih
    exact contDiff_const.mul (hprod Finset.univ)
  · have heq : evalP (p₁ + p₂) = fun x => evalP p₁ x + evalP p₂ x := by
      ext x; simp [evalP]
    rw [heq]; exact ih1.add ih2

lemma hasFDerivAt_evalP (p : P4) (x : Space 4) :
    HasFDerivAt (evalP p)
      (∑ i : Fin 4, evalP (MvPolynomial.pderiv i p) x • (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ)) x := by
  refine MvPolynomial.induction_on' p (fun d a => ?_) (fun p₁ p₂ ih1 ih2 => ?_)
  · have heq : evalP (MvPolynomial.monomial d a) = fun y : Space 4 => a * ∏ i : Fin 4, y.ofLp i ^ d i :=
      funext (evalP_monomial d a)
    rw [heq]
    have hfac : ∀ i : Fin 4, HasFDerivAt (fun y : Space 4 => y.ofLp i ^ d i)
        (((d i : ℝ) * x.ofLp i ^ (d i - 1)) • (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ)) x := by
      intro i
      have hproj : HasFDerivAt (fun y : Space 4 => y.ofLp i) (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ).hasFDerivAt
      refine (hproj.pow (d i)).congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hprod := HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => hfac i)
    have hmul := hprod.const_mul a
    refine hmul.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hproj_v : (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ) v = v.ofLp i := rfl
    rw [hproj_v, MvPolynomial.pderiv_monomial, evalP_monomial]
    by_cases h0 : d i = 0
    · simp [h0]
    · have hprod_eq : ∏ j : Fin 4, x.ofLp j ^ ((d - Finsupp.single i 1 : Fin 4 →₀ ℕ) j) =
          x.ofLp i ^ (d i - 1) * ∏ j ∈ Finset.univ.erase i, x.ofLp j ^ d j := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hji]
      rw [hprod_eq]; ring
  · have heq : evalP (p₁ + p₂) = fun y => evalP p₁ y + evalP p₂ y := by
      ext y; simp [evalP]
    rw [heq]
    refine (ih1.add ih2).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_add, FunLike.coe_sum,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      map_add, evalP, smul_eq_mul, add_mul, Finset.sum_add_distrib]

lemma fderiv_evalP_single (p : P4) (x : Space 4) (i : Fin 4) :
    fderiv ℝ (evalP p) x (EuclideanSpace.single i 1) = evalP (MvPolynomial.pderiv i p) x := by
  rw [(hasFDerivAt_evalP p x).fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have hproj : ∀ j : Fin 4, (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ) (EuclideanSpace.single i 1) =
      if j = i then 1 else 0 := fun j => PiLp.single_apply 2 ℝ i 1 j
  simp_rw [hproj]
  simp

lemma evalP_smul_hom {ℓ : ℕ} {p : P4} (hp : p ∈ HomP ℓ) (r : ℝ) (x : Space 4) :
    evalP p (r • x) = r ^ ℓ * evalP p x := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp
  rw [p.as_sum]
  simp only [evalP, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 4, d i = ℓ := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  change evalP (MvPolynomial.monomial d (MvPolynomial.coeff d p)) (r • x) =
    r ^ ℓ * evalP (MvPolynomial.monomial d (MvPolynomial.coeff d p)) x
  rw [evalP_monomial, evalP_monomial]
  have hprod : ∏ i : Fin 4, (r • x).ofLp i ^ d i = r ^ ℓ * ∏ i : Fin 4, x.ofLp i ^ d i := by
    have h1 : ∏ i : Fin 4, (r • x).ofLp i ^ d i = ∏ i : Fin 4, (r ^ d i * x.ofLp i ^ d i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [mul_pow]
    rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

lemma euler_evalP {ℓ : ℕ} {p : P4} (hp : p ∈ HomP ℓ) (x : Space 4) :
    ∑ i : Fin 4, x.ofLp i * evalP (MvPolynomial.pderiv i p) x = (ℓ : ℝ) * evalP p x := by
  have h1 : HasDerivAt (fun t : ℝ => evalP p (t • x))
      (∑ i : Fin 4, x.ofLp i * evalP (MvPolynomial.pderiv i p) x) 1 := by
    have hsmul : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have hcomp := (hasFDerivAt_evalP p ((1 : ℝ) • x)).comp_hasDerivAt 1 hsmul
    simp only [one_smul] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : HasDerivAt (fun t : ℝ => evalP p (t • x)) ((ℓ : ℝ) * evalP p x) 1 := by
    have heq : (fun t : ℝ => evalP p (t • x)) = (fun t : ℝ => t ^ ℓ * evalP p x) :=
      funext fun t => evalP_smul_hom hp t x
    rw [heq]
    simpa using (hasDerivAt_pow ℓ (1 : ℝ)).mul_const (evalP p x)
  exact h1.unique h2

lemma integral_fderiv_single_eq_zero {f : Space 4 → ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) (i : Fin 4) :
    ∫ x : Space 4, fderiv ℝ f x (EuclideanSpace.single i 1) = 0 := by

  let splitMap : ℝ × (Fin 3 → ℝ) → Space 4 :=
    fun p => WithLp.toLp 2 (i.insertNth p.1 p.2)
  have hmp1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) i).symm
  have hmp2 : MeasurePreserving (WithLp.toLp 2 : (Fin 4 → ℝ) → Space 4) volume volume :=
    PiLp.volume_preserving_toLp (Fin 4)
  have hmp : MeasurePreserving splitMap (volume.prod volume) volume := hmp2.comp hmp1
  let hme : MeasurableEquiv (ℝ × (Fin 3 → ℝ)) (Space 4) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i).symm.trans (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))
  have hme_coe : (hme : ℝ × (Fin 3 → ℝ) → Space 4) = splitMap := by
    ext p j
    rfl
  have hmp_me : MeasurePreserving hme (volume.prod volume) volume := by rwa [hme_coe]
  rw [← hmp_me.integral_comp' (g := fun x => fderiv ℝ f x (EuclideanSpace.single i 1))]
  simp only [hme_coe]

  obtain ⟨R, hRpos, hRsub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ Metric.ball 0 R := by
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : Space 4)
    refine ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left R 1))⟩
  have hf_zero : ∀ x : Space 4, R ≤ ‖x‖ → f x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.ball (0 : Space 4) R := hRsub (subset_tsupport f hne)
    rw [Metric.mem_ball, dist_zero_right] at hmem
    linarith
  have hderiv_zero : ∀ x : Space 4, R < ‖x‖ → fderiv ℝ f x = 0 := by
    intro x hx
    have hopen : IsOpen {y : Space 4 | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hEq : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hf_zero y hy.le
    rw [hEq.fderiv_eq, fderiv_const_apply]
  have hcont_df : Continuous (fun x : Space 4 => fderiv ℝ f x (EuclideanSpace.single i 1)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp_df : HasCompactSupport (fun x : Space 4 => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 4) R) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    rw [hderiv_zero x hgt, zero_apply] at hx
    exact hx rfl
  have hint_df : Integrable (fun x : Space 4 => fderiv ℝ f x (EuclideanSpace.single i 1)) volume :=
    hcont_df.integrable_of_hasCompactSupport hsupp_df
  have hint_prod : Integrable (fun p : ℝ × (Fin 3 → ℝ) =>
      fderiv ℝ f (splitMap p) (EuclideanSpace.single i 1)) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hint_df
  rw [integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)

  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => splitMap (s, y)) (EuclideanSpace.single i 1) t := by
    intro t
    have hlin : (fun s : ℝ => splitMap (s, y)) =
        (fun s : ℝ => splitMap (0, y) + s • EuclideanSpace.single i 1) := by
      ext s j
      simp only [splitMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hji : j = i
      · subst hji; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.succAbove_ne]
    rw [hlin]
    refine ((hasDerivAt_const t (splitMap (0, y))).add
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single i 1))).congr_deriv (by simp)
  have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (splitMap (s, y)))
      (fderiv ℝ f (splitMap (t, y)) (EuclideanSpace.single i 1)) t := by
    intro t
    exact ((hf.differentiable (by simp) (splitMap (t, y))).hasFDerivAt).comp_hasDerivAt t (hline t)
  have hnorm_ge : ∀ t : ℝ, |t| ≤ ‖splitMap (t, y)‖ := by
    intro t
    have hcoord := PiLp.norm_apply_le (splitMap (t, y)) i
    simpa [splitMap, Real.norm_eq_abs] using hcoord
  have hvanish : ∀ t : ℝ, R + 1 ≤ |t| →
      fderiv ℝ f (splitMap (t, y)) (EuclideanSpace.single i 1) = 0 := by
    intro t ht
    rw [hderiv_zero (splitMap (t, y)) (by linarith [hnorm_ge t]), zero_apply]
  have heq_int : ∫ t : ℝ, fderiv ℝ f (splitMap (t, y)) (EuclideanSpace.single i 1) =
      ∫ t in (-(R + 1))..(R + 1), fderiv ℝ f (splitMap (t, y)) (EuclideanSpace.single i 1) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioc (-(R + 1)) (R + 1)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have habs : R + 1 ≤ |t| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact (hvanish t habs).symm
  dsimp only
  rw [heq_int, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hcomp_deriv t)
    (Continuous.intervalIntegrable (hcont_df.comp (by
      have hlin : (fun s : ℝ => splitMap (s, y)) =
          (fun s : ℝ => splitMap (0, y) + s • EuclideanSpace.single i 1) := by
        ext s j
        simp only [splitMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
        by_cases hji : j = i
        · subst hji; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp [Fin.succAbove_ne]
      rw [hlin]; fun_prop)) _ _)]
  have hf1 : f (splitMap (R + 1, y)) = 0 :=
    hf_zero _ (by linarith [hnorm_ge (R + 1), abs_of_pos (by linarith : 0 < R + 1)])
  have hf2 : f (splitMap (-(R + 1), y)) = 0 :=
    hf_zero _ (by linarith [hnorm_ge (-(R + 1)), abs_neg (R + 1), abs_of_pos (by linarith : 0 < R + 1)])
  rw [hf1, hf2, sub_self]; rfl

noncomputable def zPowPoly (X Y : P4) : ℕ → P4 × P4
  | 0 => (1, 0)
  | n + 1 =>
    let uv := zPowPoly X Y n
    (X * uv.1 - Y * uv.2, X * uv.2 + Y * uv.1)

lemma evalP_zPowPoly (i j : Fin 4) (n : ℕ) (x : Space 4) :
    (evalP (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).1 x : ℂ) +
      Complex.I * (evalP (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).2 x : ℂ) =
    ((x.ofLp i : ℂ) + Complex.I * (x.ofLp j : ℂ)) ^ n := by
  induction n with
  | zero => simp [zPowPoly, evalP]
  | succ n ih =>
    simp only [zPowPoly, evalP, map_sub, map_add, map_mul, MvPolynomial.aeval_X] at ih ⊢
    rw [pow_succ, ← ih]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

lemma zPowPoly_hom (i j : Fin 4) (n : ℕ) :
    (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).1 ∈ HomP n ∧
    (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).2 ∈ HomP n := by
  induction n with
  | zero =>
    simp only [zPowPoly, MvPolynomial.mem_homogeneousSubmodule]
    exact ⟨MvPolynomial.isHomogeneous_one (Fin 4) ℝ, MvPolynomial.isHomogeneous_zero (Fin 4) ℝ 0⟩
  | succ n ih =>
    rcases ih with ⟨h1, h2⟩
    rw [MvPolynomial.mem_homogeneousSubmodule] at h1 h2 ⊢
    have hXi : (MvPolynomial.X i : P4).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℝ i
    have hXj : (MvPolynomial.X j : P4).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℝ j
    have ha : (MvPolynomial.X i * (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).1).IsHomogeneous (n + 1) := by
      simpa [add_comm] using hXi.mul h1
    have hb : (MvPolynomial.X j * (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).2).IsHomogeneous (n + 1) := by
      simpa [add_comm] using hXj.mul h2
    have hc : (MvPolynomial.X i * (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).2).IsHomogeneous (n + 1) := by
      simpa [add_comm] using hXi.mul h2
    have hd : (MvPolynomial.X j * (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).1).IsHomogeneous (n + 1) := by
      simpa [add_comm] using hXj.mul h1
    exact ⟨ha.sub hb, hc.add hd⟩

lemma zPowPoly_cr {i j : Fin 4} (hij : i ≠ j) (n : ℕ) :
    MvPolynomial.pderiv i (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).1 =
      MvPolynomial.pderiv j (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).2 ∧
    MvPolynomial.pderiv j (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).1 =
      -MvPolynomial.pderiv i (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).2 ∧
    ∀ m : Fin 4, m ≠ i → m ≠ j →
      MvPolynomial.pderiv m (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).1 = 0 ∧
      MvPolynomial.pderiv m (zPowPoly (MvPolynomial.X i) (MvPolynomial.X j) n).2 = 0 := by
  induction n with
  | zero =>
    simp [zPowPoly]
  | succ n ih =>
    rcases ih with ⟨hcr1, hcr2, hother⟩
    have hXi_i : MvPolynomial.pderiv i (MvPolynomial.X i : P4) = 1 := MvPolynomial.pderiv_X_self i
    have hXi_j : MvPolynomial.pderiv j (MvPolynomial.X i : P4) = 0 := MvPolynomial.pderiv_X_of_ne hij
    have hXj_i : MvPolynomial.pderiv i (MvPolynomial.X j : P4) = 0 := MvPolynomial.pderiv_X_of_ne hij.symm
    have hXj_j : MvPolynomial.pderiv j (MvPolynomial.X j : P4) = 1 := MvPolynomial.pderiv_X_self j
    refine ⟨?_, ?_, ?_⟩
    · simp only [zPowPoly, map_sub, map_add, Derivation.leibniz, hXi_i, hXi_j, hXj_i, hXj_j,
        smul_eq_mul, mul_one, mul_zero, add_zero, hcr1, hcr2]
      ring
    · simp only [zPowPoly, map_sub, map_add, Derivation.leibniz, hXi_i, hXi_j, hXj_i, hXj_j,
        smul_eq_mul, mul_one, mul_zero, add_zero, hcr1, hcr2]
      ring
    · intro m hmi hmj
      have hXm1 : MvPolynomial.pderiv m (MvPolynomial.X i : P4) = 0 := MvPolynomial.pderiv_X_of_ne hmi.symm
      have hXm2 : MvPolynomial.pderiv m (MvPolynomial.X j : P4) = 0 := MvPolynomial.pderiv_X_of_ne hmj.symm
      rcases hother m hmi hmj with ⟨hm1, hm2⟩
      simp [zPowPoly, hXm1, hXm2, hm1, hm2]

private lemma pderiv_comm_P4 (i j : Fin 4) (p : P4) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  ext d
  simp only [MvPolynomial.coeff_pderiv]
  by_cases hij : i = j
  · subst hij; rfl
  · have h1 : (d + Finsupp.single j 1 : Fin 4 →₀ ℕ) i = d i := by simp [hij]
    have h2 : (d + Finsupp.single i 1 : Fin 4 →₀ ℕ) j = d j := by simp [Ne.symm hij]
    rw [h1, h2, add_right_comm]
    ring

noncomputable def pHarmPoly (ℓ k : ℕ) : P4 :=
  (zPowPoly (MvPolynomial.X 0) (MvPolynomial.X 1) k).1 *
    (zPowPoly (MvPolynomial.X 2) (MvPolynomial.X 3) (ℓ - k)).1 -
  (zPowPoly (MvPolynomial.X 0) (MvPolynomial.X 1) k).2 *
    (zPowPoly (MvPolynomial.X 2) (MvPolynomial.X 3) (ℓ - k)).2

lemma pHarmPoly_mem_harmP {ℓ k : ℕ} (hk : k ≤ ℓ) : pHarmPoly ℓ k ∈ HarmP ℓ := by
  set z1 := zPowPoly (MvPolynomial.X 0) (MvPolynomial.X 1) k
  set z2 := zPowPoly (MvPolynomial.X 2) (MvPolynomial.X 3) (ℓ - k)
  have hhom1 := zPowPoly_hom 0 1 k
  have hhom2 := zPowPoly_hom 2 3 (ℓ - k)
  have hhom : pHarmPoly ℓ k ∈ HomP ℓ := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hhom1 hhom2 ⊢
    have hadd : k + (ℓ - k) = ℓ := by omega
    have ha : (z1.1 * z2.1).IsHomogeneous ℓ := by rw [← hadd]; exact hhom1.1.mul hhom2.1
    have hb : (z1.2 * z2.2).IsHomogeneous ℓ := by rw [← hadd]; exact hhom1.2.mul hhom2.2
    exact ha.sub hb
  have hcr1 := zPowPoly_cr (show (0 : Fin 4) ≠ 1 by decide) k
  have hcr2 := zPowPoly_cr (show (2 : Fin 4) ≠ 3 by decide) (ℓ - k)
  have hlap1 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 z1.1) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 z1.1) = 0 := by
    rw [hcr1.1, hcr1.2.1, map_neg, pderiv_comm_P4, add_neg_cancel]
  have hlap1' : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 z1.2) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 z1.2) = 0 := by
    have h1 : MvPolynomial.pderiv 0 z1.2 = -MvPolynomial.pderiv 1 z1.1 := by rw [hcr1.2.1, neg_neg]
    have h2 : MvPolynomial.pderiv 1 z1.2 = MvPolynomial.pderiv 0 z1.1 := hcr1.1.symm
    rw [h1, h2, map_neg, pderiv_comm_P4, neg_add_cancel]
  have hlap2 : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 z2.1) +
      MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 z2.1) = 0 := by
    rw [hcr2.1, hcr2.2.1, map_neg, pderiv_comm_P4, add_neg_cancel]
  have hlap2' : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 z2.2) +
      MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 z2.2) = 0 := by
    have h1 : MvPolynomial.pderiv 2 z2.2 = -MvPolynomial.pderiv 3 z2.1 := by rw [hcr2.2.1, neg_neg]
    have h2 : MvPolynomial.pderiv 3 z2.2 = MvPolynomial.pderiv 2 z2.1 := hcr2.1.symm
    rw [h1, h2, map_neg, pderiv_comm_P4, neg_add_cancel]
  have hz2_0 := hcr2.2.2 0 (by decide) (by decide)
  have hz2_1 := hcr2.2.2 1 (by decide) (by decide)
  have hz1_2 := hcr1.2.2 2 (by decide) (by decide)
  have hz1_3 := hcr1.2.2 3 (by decide) (by decide)
  have hpd_mul_right : ∀ (i : Fin 4) (a b : P4), MvPolynomial.pderiv i b = 0 →
      MvPolynomial.pderiv i (a * b) = MvPolynomial.pderiv i a * b := fun i a b hb => by
    rw [Derivation.leibniz, hb, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_comm]
  have hpd_mul_left : ∀ (i : Fin 4) (a b : P4), MvPolynomial.pderiv i a = 0 →
      MvPolynomial.pderiv i (a * b) = a * MvPolynomial.pderiv i b := fun i a b ha => by
    rw [Derivation.leibniz, ha, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  have h0 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (pHarmPoly ℓ k)) =
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 z1.1) * z2.1 -
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 z1.2) * z2.2 := by
    simp only [pHarmPoly, map_sub, hpd_mul_right 0 _ _ hz2_0.1, hpd_mul_right 0 _ _ hz2_0.2]; rfl
  have h1 : MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (pHarmPoly ℓ k)) =
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 z1.1) * z2.1 -
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 z1.2) * z2.2 := by
    simp only [pHarmPoly, map_sub, hpd_mul_right 1 _ _ hz2_1.1, hpd_mul_right 1 _ _ hz2_1.2]; rfl
  have h2 : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 (pHarmPoly ℓ k)) =
      z1.1 * MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 z2.1) -
      z1.2 * MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 z2.2) := by
    simp only [pHarmPoly, map_sub, hpd_mul_left 2 _ _ hz1_2.1, hpd_mul_left 2 _ _ hz1_2.2]; rfl
  have h3 : MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 (pHarmPoly ℓ k)) =
      z1.1 * MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 z2.1) -
      z1.2 * MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 z2.2) := by
    simp only [pHarmPoly, map_sub, hpd_mul_left 3 _ _ hz1_3.1, hpd_mul_left 3 _ _ hz1_3.2]; rfl
  have hlap : algLap (pHarmPoly ℓ k) = 0 := by
    change ∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i (pHarmPoly ℓ k)) = 0
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    calc (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 z1.1) * z2.1 -
            MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 z1.2) * z2.2) +
          (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 z1.1) * z2.1 -
            MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 z1.2) * z2.2) +
          (z1.1 * MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 z2.1) -
            z1.2 * MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 z2.2)) +
          (z1.1 * MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 z2.1) -
            z1.2 * MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 z2.2))
        = (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 z1.1) +
            MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 z1.1)) * z2.1 -
          (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 z1.2) +
            MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 z1.2)) * z2.2 +
          z1.1 * (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 z2.1) +
            MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 z2.1)) -
          z1.2 * (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 z2.2) +
            MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 z2.2)) := by ring
      _ = 0 := by rw [hlap1, hlap1', hlap2, hlap2']; ring
  exact ⟨hhom, hlap⟩

lemma evalP_pHarmPoly (ℓ k : ℕ) (x : Space 4) :
    evalP (pHarmPoly ℓ k) x =
      (((x.ofLp 0 : ℂ) + Complex.I * (x.ofLp 1 : ℂ)) ^ k *
       ((x.ofLp 2 : ℂ) + Complex.I * (x.ofLp 3 : ℂ)) ^ (ℓ - k)).re := by
  rw [← evalP_zPowPoly 0 1 k x, ← evalP_zPowPoly 2 3 (ℓ - k) x]
  simp only [pHarmPoly, evalP, map_sub, map_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero]

lemma exists_orthonormalBasis_extending_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : ℕ} {v : Fin M → E} (hv : Orthonormal ℝ v) :
    ∃ (hM : M ≤ Module.finrank ℝ E) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      ∀ i : Fin M, b ⟨i.val, lt_of_lt_of_le i.isLt hM⟩ = v i := by
  have hM : M ≤ Module.finrank ℝ E := by
    simpa [Fintype.card_fin] using hv.linearIndependent.fintype_card_le_finrank
  let s : Set (Fin (Module.finrank ℝ E)) := {j | j.val < M}
  let vExt : Fin (Module.finrank ℝ E) → E := fun j => if h : j.val < M then v ⟨j.val, h⟩ else 0
  have hvExt : Orthonormal ℝ (s.domRestrict vExt) := by
    refine ⟨fun j => ?_, fun j₁ j₂ hne => ?_⟩
    · have hj : j.1.val < M := j.2
      simp only [Set.domRestrict_apply, vExt, dif_pos hj]
      exact hv.1 ⟨j.1.val, hj⟩
    · have hj1 : j₁.1.val < M := j₁.2
      have hj2 : j₂.1.val < M := j₂.2
      simp only [Set.domRestrict_apply, vExt, dif_pos hj1, dif_pos hj2]
      refine hv.2 ?_
      intro heq
      apply hne
      apply Subtype.ext
      apply Fin.ext
      exact congr_arg (Fin.val : Fin M → ℕ) heq
  obtain ⟨b, hb⟩ := hvExt.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨hM, b, fun i => ?_⟩
  have hmem : (⟨i.val, lt_of_lt_of_le i.isLt hM⟩ : Fin (Module.finrank ℝ E)) ∈ s := i.isLt
  simpa [vExt, i.isLt] using hb ⟨i.val, lt_of_lt_of_le i.isLt hM⟩ hmem

noncomputable def evalSC (p : P4) : C(Metric.sphere (0 : Space 4) 1, ℝ) :=
  ⟨fun w => evalP p w.1, (contDiff_evalP p).continuous.comp continuous_subtype_val⟩

noncomputable def evalSLp (p : P4) : Lp ℝ 2 μS :=
  ContinuousMap.toLp 2 μS ℝ (evalSC p)

lemma harmP_dense_Lp_orthog_eq_zero {g : Lp ℝ 2 μS}
    (hg : ∀ ℓ : ℕ, ∀ p ∈ HarmP ℓ, inner ℝ g (evalSLp p) = 0) : g = 0 := by

  let algHom : P4 →ₐ[ℝ] C(Metric.sphere (0 : Space 4) 1, ℝ) :=
    { toFun := evalSC
      map_one' := by ext w; simp [evalSC, evalP]
      map_mul' := fun p q => by ext w; simp [evalSC, evalP]
      map_zero' := by ext w; simp [evalSC, evalP]
      map_add' := fun p q => by ext w; simp [evalSC, evalP]
      commutes' := fun r => by ext w; simp [evalSC, evalP] }
  let A : Subalgebra ℝ C(Metric.sphere (0 : Space 4) 1, ℝ) := algHom.range
  have hsep : A.SeparatesPoints := by
    intro w₁ w₂ hne
    have hne_val : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
    have hex : ∃ i : Fin 4, w₁.1.ofLp i ≠ w₂.1.ofLp i := by
      by_contra hall; push Not at hall
      apply hne_val; ext i; exact hall i
    rcases hex with ⟨i, hi⟩
    refine ⟨fun w => evalP (MvPolynomial.X i) w.1, ⟨evalSC (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
    simpa [evalP] using hi

  have hA_zero : ∀ f ∈ A, inner ℝ g (ContinuousMap.toLp 2 μS ℝ f) = 0 := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨N, hs, hhs, heval⟩ := poly_on_sphere_in_harm_span p
    have hf_eq : algHom p = ∑ k : Fin (N + 1), evalSC (hs k) := by
      ext w
      simp only [algHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        evalSC, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply, evalP]
      exact heval w.1 (by simp)
    change inner ℝ g (ContinuousMap.toLp 2 μS ℝ (algHom p)) = 0
    rw [hf_eq, map_sum, inner_sum]
    exact Finset.sum_eq_zero fun k _ => hg k.val (hs k) (hhs k)

  have hC_zero : ∀ f : C(Metric.sphere (0 : Space 4) 1, ℝ),
      inner ℝ g (ContinuousMap.toLp 2 μS ℝ f) = 0 := by
    intro f
    have hmem : f ∈ A.topologicalClosure :=
      ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hsep f
    have hclosed : IsClosed {f : C(Metric.sphere (0 : Space 4) 1, ℝ) |
        inner ℝ g (ContinuousMap.toLp 2 μS ℝ f) = 0} :=
      isClosed_eq ((continuous_const.inner (ContinuousMap.toLp 2 μS ℝ).continuous)) continuous_const
    exact closure_minimal hA_zero hclosed hmem

  have hdense : DenseRange (ContinuousMap.toLp 2 μS ℝ : C(Metric.sphere (0 : Space 4) 1, ℝ) →L[ℝ] Lp ℝ 2 μS) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (μ := μS) ℝ (by norm_num)
  have hclosed_Lp : IsClosed {h : Lp ℝ 2 μS | inner ℝ g h = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hall_Lp : ∀ h : Lp ℝ 2 μS, inner ℝ g h = 0 := by
    intro h
    have hsub : Set.range (ContinuousMap.toLp 2 μS ℝ : C(Metric.sphere (0 : Space 4) 1, ℝ) →L[ℝ] Lp ℝ 2 μS) ⊆
        {h : Lp ℝ 2 μS | inner ℝ g h = 0} := by
      rintro _ ⟨f, rfl⟩; exact hC_zero f
    exact closure_minimal hsub hclosed_Lp (hdense h)
  exact inner_self_eq_zero.mp (hall_Lp g)

lemma harmP_orthog_of_ne {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) {p q : P4}
    (hp : p ∈ HarmP ℓ₁) (hq : q ∈ HarmP ℓ₂)
    (hshell_int : ∀ F : Space 4 → ℝ, Continuous F →
      ∫ x in {x : Space 4 | 1 < ‖x‖ ∧ ‖x‖ < 2}, F x =
      ∫ w, (∫ r in (1 : ℝ)..2, r ^ 3 * F (r • (w : Space 4))) ∂μS) :
    ∫ w, evalP p w.1 * evalP q w.1 ∂μS = 0 := by
  let η : ℝ → ℝ := fun r => Real.smoothTransition (4 * (r - 5 / 4)) * Real.smoothTransition (4 * (7 / 4 - r))
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => 4 * (r - 5 / 4)) := by fun_prop
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => 4 * (7 / 4 - r)) := by fun_prop
    exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)
  have hη_nonneg : ∀ r : ℝ, 0 ≤ η r := fun r =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hη_zero_le : ∀ r : ℝ, r ≤ 5 / 4 → η r = 0 := fun r hr => by
    dsimp only [η]
    rw [Real.smoothTransition.zero_of_nonpos (x := 4 * (r - 5 / 4)) (by linarith), zero_mul]
  have hη_zero_ge : ∀ r : ℝ, 7 / 4 ≤ r → η r = 0 := fun r hr => by
    dsimp only [η]
    rw [Real.smoothTransition.zero_of_nonpos (x := 4 * (7 / 4 - r)) (by linarith), mul_zero]
  have hη_one_mid : ∀ r : ℝ, 3 / 2 ≤ r → r ≤ 3 / 2 → η r = 1 := fun r h1 h2 => by
    have : r = 3 / 2 := le_antisymm h2 h1
    subst this
    simp [η, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4 * (3 / 2 - 5 / 4)),
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 4 * (7 / 4 - 3 / 2))]
  have hη_pos_mid : ∀ r ∈ Set.Icc (11 / 8 : ℝ) (13 / 8), 0 < η r := by
    intro r hr
    refine mul_pos (Real.smoothTransition.pos_of_pos (by linarith [hr.1]))
      (Real.smoothTransition.pos_of_pos (by linarith [hr.2]))

  let χ : Space 4 → ℝ := fun x => η ‖x‖
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < 9 / 8
    · have hEq : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        exact hη_zero_le ‖y‖ (by linarith)
      exact contDiffAt_const.congr_of_eventuallyEq hEq
    · have hxne : x ≠ 0 := by intro h0; subst h0; simp at hx
      exact (hη_smooth.contDiffAt).comp x (contDiffAt_norm ℝ hxne)
  have hχ_fderiv : ∀ x : Space 4, 1 < ‖x‖ →
      ∀ i : Fin 4, fderiv ℝ χ x (EuclideanSpace.single i 1) =
        deriv η ‖x‖ * (x.ofLp i / ‖x‖) := by
    intro x hx i
    have hnorm_pos : 0 < ‖x‖ := by linarith
    have hsq_eq : (fun y : Space 4 => ‖y‖ ^ 2) = (fun y : Space 4 => ∑ j : Fin 4, y.ofLp j ^ 2) := by
      ext y
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    have hnorm_eq : (fun y : Space 4 => ‖y‖) = (fun y : Space 4 => √(∑ j : Fin 4, y.ofLp j ^ 2)) := by
      ext y; rw [← congr_fun hsq_eq y, Real.sqrt_sq (norm_nonneg y)]
    have hsum_d : HasFDerivAt (fun y : Space 4 => ∑ j : Fin 4, y.ofLp j ^ 2)
        (∑ j : Fin 4, (2 * x.ofLp j) • (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ)) x := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hproj : HasFDerivAt (fun y : Space 4 => y.ofLp j) (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ).hasFDerivAt
      refine (hproj.pow 2).congr_fderiv ?_
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    have hsum_pos : ∑ j : Fin 4, x.ofLp j ^ 2 ≠ 0 := by
      have h1 : ∑ j : Fin 4, x.ofLp j ^ 2 = ‖x‖ ^ 2 := (congr_fun hsq_eq x).symm
      rw [h1]; exact pow_ne_zero 2 hnorm_pos.ne'
    have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * √(∑ j : Fin 4, x.ofLp j ^ 2))) (∑ j : Fin 4, x.ofLp j ^ 2) :=
      Real.hasDerivAt_sqrt hsum_pos
    have hnorm_d : HasFDerivAt (fun y : Space 4 => ‖y‖)
        ((1 / (2 * ‖x‖)) • ∑ j : Fin 4, (2 * x.ofLp j) • (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ)) x := by
      rw [hnorm_eq]
      have h1 : √(∑ j : Fin 4, x.ofLp j ^ 2) = ‖x‖ := (congr_fun hnorm_eq x).symm
      rw [h1] at hsqrt_d
      exact hsqrt_d.comp_hasFDerivAt x hsum_d
    have hcomp : HasFDerivAt χ
        (deriv η ‖x‖ • ((1 / (2 * ‖x‖)) • ∑ j : Fin 4, (2 * x.ofLp j) • (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ))) x :=
      (hη_smooth.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x hnorm_d
    rw [hcomp.fderiv]
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    have hproj : ∀ j : Fin 4, (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ) (EuclideanSpace.single i 1) =
        if j = i then 1 else 0 := fun j => PiLp.single_apply 2 ℝ i 1 j
    simp_rw [hproj]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hnorm_pos.ne']
  let V (i : Fin 4) (x : Space 4) : ℝ :=
    χ x * (evalP p x * evalP (MvPolynomial.pderiv i q) x - evalP q x * evalP (MvPolynomial.pderiv i p) x)
  have hV_smooth : ∀ i : Fin 4, ContDiff ℝ 1 (V i) := fun i =>
    ((hχ_smooth.of_le (by simp)).mul
      (((contDiff_evalP p).of_le (by simp)).mul ((contDiff_evalP _).of_le (by simp)) |>.sub
       (((contDiff_evalP q).of_le (by simp)).mul ((contDiff_evalP _).of_le (by simp)))))
  have hV_supp : ∀ i : Fin 4, HasCompactSupport (V i) := fun i => by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 4) 2) ?_
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have h0 : χ x = 0 := hη_zero_ge ‖x‖ (by linarith)
    simp [V, h0] at hx

  have hsum_zero : ∫ x : Space 4, ∑ i : Fin 4, fderiv ℝ (V i) x (EuclideanSpace.single i 1) = 0 := by
    have hint : ∀ i : Fin 4, Integrable (fun x : Space 4 => fderiv ℝ (V i) x (EuclideanSpace.single i 1)) volume := by
      intro i
      refine ((hV_smooth i).continuous_fderiv (by simp) |>.clm_apply continuous_const).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space 4) 2) ?_
      intro x hx
      rw [Function.mem_support] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hEq : V i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
        simp [V, χ, hη_zero_ge ‖y‖ (by linarith)]
      rw [hEq.fderiv_eq, fderiv_const_apply] at hx
      exact hx rfl
    rw [integral_finsetSum _ (fun i _ => hint i)]
    exact Finset.sum_eq_zero fun i _ => integral_fderiv_single_eq_zero (hV_smooth i) (hV_supp i) i

  have hdiv_eq : ∀ x : Space 4,
      ∑ i : Fin 4, fderiv ℝ (V i) x (EuclideanSpace.single i 1) =
      if 1 < ‖x‖ ∧ ‖x‖ < 2 then
        ((ℓ₂ : ℝ) - (ℓ₁ : ℝ)) * (deriv η ‖x‖ / ‖x‖) * evalP p x * evalP q x
      else 0 := by
    intro x
    by_cases hx : 1 < ‖x‖ ∧ ‖x‖ < 2
    · rw [if_pos hx]
      have hterm : ∀ i : Fin 4, fderiv ℝ (V i) x (EuclideanSpace.single i 1) =
          deriv η ‖x‖ * (x.ofLp i / ‖x‖) *
            (evalP p x * evalP (MvPolynomial.pderiv i q) x - evalP q x * evalP (MvPolynomial.pderiv i p) x) +
          χ x * (evalP p x * evalP (MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) x -
            evalP q x * evalP (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) x) := by
        intro i
        have hdχ := (hχ_smooth.differentiable (by simp) x).hasFDerivAt
        have hdp := ((contDiff_evalP p).differentiable (by simp) x).hasFDerivAt
        have hdq := ((contDiff_evalP q).differentiable (by simp) x).hasFDerivAt
        have hdp' := ((contDiff_evalP (MvPolynomial.pderiv i p)).differentiable (by simp) x).hasFDerivAt
        have hdq' := ((contDiff_evalP (MvPolynomial.pderiv i q)).differentiable (by simp) x).hasFDerivAt
        have hdV : HasFDerivAt (V i) _ x := hdχ.mul ((hdp.mul hdq').sub (hdq.mul hdp'))
        rw [hdV.fderiv]
        simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hχ_fderiv x hx.1 i,
          fderiv_evalP_single]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hlap_zero : ∑ i : Fin 4, χ x *
          (evalP p x * evalP (MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) x -
           evalP q x * evalP (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) x) = 0 := by
        rw [← Finset.mul_sum]
        have hinner : ∑ i : Fin 4,
            (evalP p x * evalP (MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) x -
             evalP q x * evalP (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) x) =
            evalP p x * evalP (algLap q) x - evalP q x * evalP (algLap p) x := by
          simp only [algLap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
            Function.comp_apply, Derivation.coeFn_coe, evalP, map_sum, Finset.mul_sum,
            Finset.sum_sub_distrib]
        rw [hinner, show algLap p = 0 from hp.2, show algLap q = 0 from hq.2]
        simp [evalP]
      rw [hlap_zero, add_zero]
      have heul_p := euler_evalP hp.1 x
      have heul_q := euler_evalP hq.1 x
      calc ∑ i : Fin 4, deriv η ‖x‖ * (x.ofLp i / ‖x‖) *
            (evalP p x * evalP (MvPolynomial.pderiv i q) x - evalP q x * evalP (MvPolynomial.pderiv i p) x)
          = (deriv η ‖x‖ / ‖x‖) *
            (evalP p x * (∑ i : Fin 4, x.ofLp i * evalP (MvPolynomial.pderiv i q) x) -
             evalP q x * (∑ i : Fin 4, x.ofLp i * evalP (MvPolynomial.pderiv i p) x)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = (deriv η ‖x‖ / ‖x‖) * (evalP p x * ((ℓ₂ : ℝ) * evalP q x) - evalP q x * ((ℓ₁ : ℝ) * evalP p x)) := by
            rw [heul_q, heul_p]
        _ = ((ℓ₂ : ℝ) - (ℓ₁ : ℝ)) * (deriv η ‖x‖ / ‖x‖) * evalP p x * evalP q x := by ring
    · rw [if_neg hx]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hopen : ∃ U ∈ 𝓝 x, ∀ y ∈ U, V i y = 0 := by
        by_cases hle : ‖x‖ ≤ 1
        · refine ⟨{y : Space 4 | ‖y‖ < 5 / 4},
            (isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖x‖ < 5 / 4 by linarith),
            fun y hy => by simp [V, χ, hη_zero_le ‖y‖ (le_of_lt hy)]⟩
        · have hge : 2 ≤ ‖x‖ := by
            by_contra hlt; push Not at hlt; exact hx ⟨by linarith, hlt⟩
          refine ⟨{y : Space 4 | 7 / 4 < ‖y‖},
            (isOpen_lt continuous_const continuous_norm).mem_nhds (show 7 / 4 < ‖x‖ by linarith),
            fun y hy => by simp [V, χ, hη_zero_ge ‖y‖ (le_of_lt hy)]⟩
      rcases hopen with ⟨U, hU, hV0⟩
      have hEq : V i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := Filter.eventually_of_mem hU hV0
      rw [hEq.fderiv_eq, fderiv_const_apply]; rfl

  let F : Space 4 → ℝ := fun x =>
    ((ℓ₂ : ℝ) - (ℓ₁ : ℝ)) * (if ‖x‖ = 0 then 0 else deriv η ‖x‖ / ‖x‖) * evalP p x * evalP q x
  have hF_cont : Continuous F := by
    have hdη : Continuous (fun r => deriv η r) := hη_smooth.continuous_deriv (by simp)
    have hquot : Continuous (fun x : Space 4 => if ‖x‖ = 0 then 0 else deriv η ‖x‖ / ‖x‖) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : ‖x‖ < 9 / 8
      · have hEq : (fun y : Space 4 => if ‖y‖ = 0 then 0 else deriv η ‖y‖ / ‖y‖) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
          by_cases hy0 : ‖y‖ = 0
          · simp [hy0]
          · rw [if_neg hy0]
            have hη0 : η =ᶠ[𝓝 ‖y‖] (fun _ => (0 : ℝ)) := by
              filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds (by linarith : ‖y‖ < 5 / 4)] with r hr
              exact hη_zero_le r hr.le
            rw [hη0.deriv_eq, deriv_const, zero_div]
        exact continuousAt_const.congr hEq.symm
      · have hxpos : 0 < ‖x‖ := by linarith
        have hEq : (fun y : Space 4 => if ‖y‖ = 0 then 0 else deriv η ‖y‖ / ‖y‖) =ᶠ[𝓝 x]
            (fun y => deriv η ‖y‖ / ‖y‖) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxpos] with y hy
          rw [if_neg hy.ne']
        exact ((hdη.comp continuous_norm).continuousAt.div continuous_norm.continuousAt hxpos.ne').congr hEq.symm
    exact ((continuous_const.mul hquot).mul (contDiff_evalP p).continuous).mul (contDiff_evalP q).continuous
  have hshell_eq : ∫ x : Space 4, ∑ i : Fin 4, fderiv ℝ (V i) x (EuclideanSpace.single i 1) =
      ∫ x in {x : Space 4 | 1 < ‖x‖ ∧ ‖x‖ < 2}, F x := by
    have hmeas_shell : MeasurableSet {x : Space 4 | 1 < ‖x‖ ∧ ‖x‖ < 2} :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet
    rw [← integral_indicator hmeas_shell]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hdiv_eq x]
    by_cases hx : 1 < ‖x‖ ∧ ‖x‖ < 2
    · rw [if_pos hx, Set.indicator_of_mem (show x ∈ {y : Space 4 | 1 < ‖y‖ ∧ ‖y‖ < 2} from hx)]
      have hne0 : ‖x‖ ≠ 0 := by linarith [hx.1]
      simp [F, norm_ne_zero_iff.mp hne0]
    · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ {y : Space 4 | 1 < ‖y‖ ∧ ‖y‖ < 2} from hx)]
  rw [hshell_eq, hshell_int F hF_cont] at hsum_zero

  have hrad_val : ∀ w : Metric.sphere (0 : Space 4) 1,
      ∫ r in (1 : ℝ)..2, r ^ 3 * F (r • (w : Space 4)) =
      (((ℓ₂ : ℝ) - (ℓ₁ : ℝ)) * (∫ r in (1 : ℝ)..2, r ^ (ℓ₁ + ℓ₂ + 2) * deriv η r)) *
        (evalP p w.1 * evalP q w.1) := by
    intro w
    have hpt : ∀ r ∈ Set.uIcc (1 : ℝ) 2,
        r ^ 3 * F (r • (w : Space 4)) =
        (((ℓ₂ : ℝ) - (ℓ₁ : ℝ)) * (evalP p w.1 * evalP q w.1)) * (r ^ (ℓ₁ + ℓ₂ + 2) * deriv η r) := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hr
      have hrpos : 0 < r := by linarith [hr.1]
      have hnorm : ‖r • (w : Space 4)‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]; simp
      simp only [F, hnorm, hrpos.ne', ↓reduceIte, evalP_smul_hom hp.1, evalP_smul_hom hq.1]
      have hpow : r ^ (ℓ₁ + ℓ₂ + 2) * r = r ^ 3 * r ^ ℓ₁ * r ^ ℓ₂ := by
        rw [pow_add, pow_add]; ring
      field_simp [hrpos.ne']
      rw [pow_add, pow_add]; ring
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
    ring
  simp_rw [hrad_val] at hsum_zero
  rw [integral_const_mul] at hsum_zero

  have hrad_neg : ∫ r in (1 : ℝ)..2, r ^ (ℓ₁ + ℓ₂ + 2) * deriv η r < 0 := by
    have hu : ∀ r ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivAt (fun t : ℝ => t ^ (ℓ₁ + ℓ₂ + 2)) (((ℓ₁ + ℓ₂ + 2 : ℕ) : ℝ) * r ^ (ℓ₁ + ℓ₂ + 1)) r :=
      fun r _ => hasDerivAt_pow (ℓ₁ + ℓ₂ + 2) r
    have hv : ∀ r ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt η (deriv η r) r :=
      fun r _ => (hη_smooth.differentiable (by simp) r).hasDerivAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (hη_smooth.continuous_deriv (by simp)) _ _)
    rw [hibp, hη_zero_ge 2 (by norm_num), hη_zero_le 1 (by norm_num), mul_zero, mul_zero, sub_self,
      zero_sub]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    have hpos_int : 0 < ∫ r in (1 : ℝ)..2, r ^ (ℓ₁ + ℓ₂ + 1) * η r := by
      refine intervalIntegral.integral_pos (by norm_num : (1 : ℝ) < 2)
        ((continuous_pow _).mul hη_smooth.continuous).continuousOn
        (fun r hr => mul_nonneg (pow_nonneg (by linarith [hr.1]) _) (hη_nonneg r))
        ⟨3 / 2, ⟨by norm_num, by norm_num⟩, mul_pos (by positivity) (hη_pos_mid (3 / 2) ⟨by norm_num, by norm_num⟩)⟩
    have hcpos : (0 : ℝ) < ((ℓ₁ + ℓ₂ + 2 : ℕ) : ℝ) := by positivity
    nlinarith
  have hdiff_ne : ((ℓ₂ : ℝ) - (ℓ₁ : ℝ)) ≠ 0 := by
    intro h0
    have : (ℓ₁ : ℝ) = (ℓ₂ : ℝ) := by linarith
    exact hne (Nat.cast_injective this)
  have hcoef_ne : ((ℓ₂ : ℝ) - (ℓ₁ : ℝ)) * (∫ r in (1 : ℝ)..2, r ^ (ℓ₁ + ℓ₂ + 2) * deriv η r) ≠ 0 :=
    mul_ne_zero hdiff_ne hrad_neg.ne
  exact (mul_eq_zero.mp hsum_zero).resolve_left hcoef_ne

def blockSize (q : ℕ) : ℕ := 2 ^ (2 * 4 ^ q + 4)

lemma blockSize_ge_16 (q : ℕ) : 16 ≤ blockSize q := by
  calc (16 : ℕ) = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (2 * 4 ^ q + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma blockSize_strictMono : StrictMono blockSize := by
  intro a b hab
  unfold blockSize
  apply Nat.pow_lt_pow_right (by norm_num)
  have hpow : 4 ^ a < 4 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  omega

lemma four_pow_le_log_blockSize (q : ℕ) : (4 : ℝ) ^ q ≤ Real.log (blockSize q : ℝ) := by
  have hcast : (blockSize q : ℝ) = (2 : ℝ) ^ (2 * 4 ^ q + 4) := by
    simp only [blockSize]; push_cast; rfl
  rw [hcast, Real.log_pow]
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : (0 : ℝ) ≤ (4 : ℝ) ^ q := by positivity
  push_cast
  nlinarith

def blockDeg (q : ℕ) : ℕ := degOf (blockSize q)

lemma blockDeg_strictMono : StrictMono blockDeg := by
  intro a b hab
  unfold blockDeg degOf
  have hlt : blockSize a < blockSize b := blockSize_strictMono hab
  nlinarith

lemma blockDeg_injective : Function.Injective blockDeg := blockDeg_strictMono.injective

lemma blockDeg_ge_25 (q : ℕ) : 25 ≤ blockDeg q := by
  have h16 := blockSize_ge_16 q
  unfold blockDeg degOf
  nlinarith

noncomputable def evalSLpLin : P4 →ₗ[ℝ] Lp ℝ 2 μS :=
  { toFun := evalSLp
    map_add' := fun p q => by
      have h : evalSC (p + q) = evalSC p + evalSC q := by
        ext w; simp [evalSC, evalP]
      unfold evalSLp; rw [h, map_add]
    map_smul' := fun c p => by
      have h : evalSC (c • p) = c • evalSC p := by
        ext w; simp [evalSC, evalP, smul_eq_mul]
      unfold evalSLp; rw [h, map_smul]; rfl }

lemma inner_evalSLp (p q : P4) :
    inner ℝ (evalSLp p) (evalSLp q) = ∫ w, evalP p w.1 * evalP q w.1 ∂μS := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μS (evalSC p),
    ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μS (evalSC q)] with w hp hq
  unfold evalSLp
  rw [hp, hq]; simp [evalSC, mul_comm]

noncomputable def HarmLp (ℓ : ℕ) : Submodule ℝ (Lp ℝ 2 μS) :=
  LinearMap.range (evalSLpLin.domRestrict (HarmP ℓ))

instance instFiniteDimensional_harmLp (ℓ : ℕ) : FiniteDimensional ℝ (HarmLp ℓ) :=
  LinearMap.finiteDimensional_range _

noncomputable def dimH (ℓ : ℕ) : ℕ := Module.finrank ℝ (HarmLp ℓ)

noncomputable def yPoly (ℓ k : ℕ) : P4 :=
  (√((ℓ + 1 : ℝ) * (Nat.choose ℓ k : ℝ)) / Real.pi) • pHarmPoly ℓ k

lemma yPoly_mem_harmP {ℓ k : ℕ} (hk : k ≤ ℓ) : yPoly ℓ k ∈ HarmP ℓ :=
  Submodule.smul_mem _ _ (pHarmPoly_mem_harmP hk)

lemma evalP_yPoly (ℓ k : ℕ) (w : Metric.sphere (0 : Space 4) 1) :
    evalP (yPoly ℓ k) w.1 = ySphere ℓ k w := by
  simp only [yPoly, ySphere, evalP, pHarmFn, map_smul, smul_eq_mul]
  congr 1
  exact evalP_pHarmPoly ℓ k w.1

def e2N (N : ℕ) : Fin (2 * N) ≃ Fin N ⊕ Fin N where
  toFun r := if h : r.val < N then Sum.inl ⟨r.val, h⟩ else Sum.inr ⟨r.val - N, by omega⟩
  invFun s := Sum.elim (fun r => ⟨r.val, by omega⟩) (fun r => ⟨N + r.val, by omega⟩) s
  left_inv r := by
    by_cases h : r.val < N
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      apply Fin.ext; dsimp only; omega
  right_inv s := by
    cases s with
    | inl r => simp [r.isLt]
    | inr r =>
      have hnot : ¬ (N + r.val < N) := by omega
      simp only [Sum.elim_inr, hnot, ↓reduceDIte, Sum.inr.injEq]
      apply Fin.ext; dsimp only; omega

def baseIdx (N : ℕ) : Fin N ⊕ Fin N → ℕ := Sum.elim (mainIdx N) (auxIdx N)

lemma baseIdx_bounds {N : ℕ} (hN : 16 ≤ N) (c : Fin N ⊕ Fin N) :
    1 ≤ baseIdx N c ∧ baseIdx N c + 1 ≤ degOf N := by
  cases c with
  | inl j => exact ⟨(mainIdx_bounds hN j).1, (mainIdx_bounds hN j).2.1⟩
  | inr j => exact ⟨(auxIdx_bounds hN j).1, (auxIdx_bounds hN j).2.1⟩

lemma baseIdx_injective {N : ℕ} (hN : 16 ≤ N) : Function.Injective (baseIdx N) := by
  intro c₁ c₂ h
  cases c₁ with
  | inl j₁ =>
    cases c₂ with
    | inl j₂ =>
      simp only [baseIdx, Sum.elim_inl, mainIdx] at h
      have h1 : 640 * N * j₁.val = 640 * N * j₂.val := by omega
      exact congr_arg Sum.inl (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 640 * N) h1))
    | inr j₂ =>
      simp only [baseIdx, Sum.elim_inl, Sum.elim_inr, mainIdx, auxIdx] at h
      have hj1 := j₁.isLt
      nlinarith
  | inr j₁ =>
    cases c₂ with
    | inl j₂ =>
      simp only [baseIdx, Sum.elim_inl, Sum.elim_inr, mainIdx, auxIdx] at h
      have hj2 := j₂.isLt
      nlinarith
    | inr j₂ =>
      simp only [baseIdx, Sum.elim_inr, auxIdx] at h
      have h1 : 640 * N * j₁.val = 640 * N * j₂.val := by omega
      exact congr_arg Sum.inr (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 640 * N) h1))

noncomputable def rotHarmPoly (q : ℕ) (r : Fin (2 * blockSize q)) : P4 :=
  ∑ c : Fin (blockSize q) ⊕ Fin (blockSize q),
    menshovMat (blockSize q) (e2N (blockSize q) r) c • yPoly (blockDeg q) (baseIdx (blockSize q) c)

lemma rotHarmPoly_mem (q : ℕ) (r : Fin (2 * blockSize q)) :
    rotHarmPoly q r ∈ HarmP (blockDeg q) := by
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
  have hb := baseIdx_bounds (blockSize_ge_16 q) c
  unfold blockDeg
  exact yPoly_mem_harmP (by omega)

lemma evalP_rotHarmPoly_inl (q : ℕ) (r : Fin (blockSize q)) (w : Metric.sphere (0 : Space 4) 1) :
    evalP (rotHarmPoly q ⟨r.val, by omega⟩) w.1 =
      (∑ j : Fin (blockSize q), hilbertMat (blockSize q) r j * ySphere (blockDeg q) (mainIdx (blockSize q) j) w) +
      (∑ j : Fin (blockSize q), menshovAux (blockSize q) r j * ySphere (blockDeg q) (auxIdx (blockSize q) j) w) := by
  have he : e2N (blockSize q) ⟨r.val, by omega⟩ = Sum.inl r := by
    simp [e2N, r.isLt]
  unfold rotHarmPoly evalP
  rw [he, map_sum, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [menshovMat, Matrix.fromBlocks_apply₁₁, baseIdx, Sum.elim_inl, map_smul, smul_eq_mul]
    rw [show MvPolynomial.aeval w.1.ofLp (yPoly (blockDeg q) (mainIdx (blockSize q) j)) =
        evalP (yPoly (blockDeg q) (mainIdx (blockSize q) j)) w.1 from rfl, evalP_yPoly]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [menshovMat, Matrix.fromBlocks_apply₁₂, baseIdx, Sum.elim_inr, map_smul, smul_eq_mul]
    rw [show MvPolynomial.aeval w.1.ofLp (yPoly (blockDeg q) (auxIdx (blockSize q) j)) =
        evalP (yPoly (blockDeg q) (auxIdx (blockSize q) j)) w.1 from rfl, evalP_yPoly]

lemma inner_evalSLp_rotHarmPoly (q : ℕ) (r₁ r₂ : Fin (2 * blockSize q)) :
    inner ℝ (evalSLp (rotHarmPoly q r₁)) (evalSLp (rotHarmPoly q r₂)) =
      if r₁ = r₂ then 1 else 0 := by
  have hN16 : 16 ≤ blockSize q := blockSize_ge_16 q
  have hbase_inner : ∀ c₁ c₂ : Fin (blockSize q) ⊕ Fin (blockSize q),
      inner ℝ (evalSLp (yPoly (blockDeg q) (baseIdx (blockSize q) c₁)))
        (evalSLp (yPoly (blockDeg q) (baseIdx (blockSize q) c₂))) = if c₁ = c₂ then 1 else 0 := by
    intro c₁ c₂
    rw [inner_evalSLp]
    simp_rw [evalP_yPoly]
    have hb1 := baseIdx_bounds hN16 c₁
    have hb2 := baseIdx_bounds hN16 c₂
    change ∫ w, ySphere (degOf (blockSize q)) (baseIdx (blockSize q) c₁) w *
      ySphere (degOf (blockSize q)) (baseIdx (blockSize q) c₂) w ∂μS = _
    rw [integral_ySphere_mul hb1.1 hb1.2 hb2.1 hb2.2]
    by_cases hc : c₁ = c₂
    · subst hc; simp
    · have hne : baseIdx (blockSize q) c₁ ≠ baseIdx (blockSize q) c₂ :=
        fun h => hc (baseIdx_injective hN16 h)
      simp [hc, hne]
  have hlin : ∀ r : Fin (2 * blockSize q),
      evalSLp (rotHarmPoly q r) =
        ∑ c : Fin (blockSize q) ⊕ Fin (blockSize q),
          menshovMat (blockSize q) (e2N (blockSize q) r) c •
            evalSLp (yPoly (blockDeg q) (baseIdx (blockSize q) c)) := by
    intro r
    change evalSLpLin (rotHarmPoly q r) = _
    simp only [rotHarmPoly, map_sum, map_smul]; rfl
  rw [hlin r₁, hlin r₂, sum_inner]
  have hstep : ∑ c₁ : Fin (blockSize q) ⊕ Fin (blockSize q),
      inner ℝ (menshovMat (blockSize q) (e2N (blockSize q) r₁) c₁ •
          evalSLp (yPoly (blockDeg q) (baseIdx (blockSize q) c₁)))
        (∑ c₂ : Fin (blockSize q) ⊕ Fin (blockSize q),
          menshovMat (blockSize q) (e2N (blockSize q) r₂) c₂ •
            evalSLp (yPoly (blockDeg q) (baseIdx (blockSize q) c₂))) =
      ∑ c₁ : Fin (blockSize q) ⊕ Fin (blockSize q),
        menshovMat (blockSize q) (e2N (blockSize q) r₁) c₁ *
        menshovMat (blockSize q) (e2N (blockSize q) r₂) c₁ := by
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [inner_sum]
    have hinner : ∀ c₂ : Fin (blockSize q) ⊕ Fin (blockSize q),
        inner ℝ (menshovMat (blockSize q) (e2N (blockSize q) r₁) c₁ •
            evalSLp (yPoly (blockDeg q) (baseIdx (blockSize q) c₁)))
          (menshovMat (blockSize q) (e2N (blockSize q) r₂) c₂ •
            evalSLp (yPoly (blockDeg q) (baseIdx (blockSize q) c₂))) =
        if c₁ = c₂ then menshovMat (blockSize q) (e2N (blockSize q) r₁) c₁ *
          menshovMat (blockSize q) (e2N (blockSize q) r₂) c₂ else 0 := by
      intro c₂
      rw [inner_smul_left, inner_smul_right, hbase_inner c₁ c₂]
      simp only [conj_trivial, mul_ite, mul_one, mul_zero]
    simp_rw [hinner]
    simp
  rw [hstep]
  have hmat : ∑ c₁ : Fin (blockSize q) ⊕ Fin (blockSize q),
      menshovMat (blockSize q) (e2N (blockSize q) r₁) c₁ *
      menshovMat (blockSize q) (e2N (blockSize q) r₂) c₁ =
      (menshovMat (blockSize q) * (menshovMat (blockSize q))ᵀ)
        (e2N (blockSize q) r₁) (e2N (blockSize q) r₂) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c₁ _ => by simp [Matrix.transpose_apply]
  rw [hmat, menshovMat_mul_transpose (blockSize q), Matrix.one_apply]
  by_cases hr : r₁ = r₂
  · subst hr; simp
  · have hne : e2N (blockSize q) r₁ ≠ e2N (blockSize q) r₂ :=
      fun h => hr ((e2N (blockSize q)).injective h)
    simp [hr, hne]

lemma exists_harmBasis (ℓ : ℕ) :
    ∃ b : OrthonormalBasis (Fin (dimH ℓ)) ℝ (HarmLp ℓ),
      ∀ q : ℕ, ℓ = blockDeg q →
        ∃ hle : 2 * blockSize q ≤ dimH ℓ,
          ∀ r : Fin (2 * blockSize q),
            (b ⟨r.val, lt_of_lt_of_le r.isLt hle⟩ : Lp ℝ 2 μS) = evalSLp (rotHarmPoly q r) := by
  by_cases h : ∃ q : ℕ, ℓ = blockDeg q
  · rcases h with ⟨q₀, rfl⟩
    let v : Fin (2 * blockSize q₀) → HarmLp (blockDeg q₀) := fun r =>
      ⟨evalSLp (rotHarmPoly q₀ r), ⟨⟨rotHarmPoly q₀ r, rotHarmPoly_mem q₀ r⟩, rfl⟩⟩
    have hv : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro r₁ r₂
      change inner ℝ (evalSLp (rotHarmPoly q₀ r₁)) (evalSLp (rotHarmPoly q₀ r₂)) = _
      exact inner_evalSLp_rotHarmPoly q₀ r₁ r₂
    obtain ⟨hle, b, hb⟩ := exists_orthonormalBasis_extending_fin hv
    refine ⟨b, fun q hq => ?_⟩
    have hqq : q = q₀ := blockDeg_injective hq.symm
    subst hqq
    exact ⟨hle, fun r => congr_arg Subtype.val (hb r)⟩
  · refine ⟨stdOrthonormalBasis ℝ (HarmLp ℓ), fun q hq => absurd ⟨q, hq⟩ h⟩

noncomputable def harmBasis (ℓ : ℕ) : OrthonormalBasis (Fin (dimH ℓ)) ℝ (HarmLp ℓ) :=
  Classical.choose (exists_harmBasis ℓ)

lemma harmBasis_spec (ℓ : ℕ) (q : ℕ) (hq : ℓ = blockDeg q) :
    ∃ hle : 2 * blockSize q ≤ dimH ℓ,
      ∀ r : Fin (2 * blockSize q),
        (harmBasis ℓ ⟨r.val, lt_of_lt_of_le r.isLt hle⟩ : Lp ℝ 2 μS) = evalSLp (rotHarmPoly q r) :=
  Classical.choose_spec (exists_harmBasis ℓ) q hq

lemma dimH_blockDeg_ge (q : ℕ) : 2 * blockSize q ≤ dimH (blockDeg q) :=
  (harmBasis_spec (blockDeg q) q rfl).1

noncomputable def harmBasisLift (ℓ : ℕ) (k : Fin (dimH ℓ)) : HarmP ℓ :=
  Classical.choose (LinearMap.mem_range.mp (harmBasis ℓ k).2)

lemma evalSLp_harmBasisLift (ℓ : ℕ) (k : Fin (dimH ℓ)) :
    evalSLp (harmBasisLift ℓ k).1 = (harmBasis ℓ k : Lp ℝ 2 μS) :=
  Classical.choose_spec (LinearMap.mem_range.mp (harmBasis ℓ k).2)

private lemma rotHarmPoly_congr {q₁ q₂ : ℕ} {r₁ : Fin (2 * blockSize q₁)} {r₂ : Fin (2 * blockSize q₂)}
    (hq : q₁ = q₂) (hr : r₁.val = r₂.val) : rotHarmPoly q₁ r₁ = rotHarmPoly q₂ r₂ := by
  subst hq
  congr 1
  exact Fin.ext hr

open Classical in
noncomputable def harmPoly (ℓ : ℕ) (k : Fin (dimH ℓ)) : P4 :=
  if h : ∃ q : ℕ, ℓ = blockDeg q then
    if hr : k.val < 2 * blockSize (Classical.choose h) then
      rotHarmPoly (Classical.choose h) ⟨k.val, hr⟩
    else (harmBasisLift ℓ k).1
  else (harmBasisLift ℓ k).1

lemma harmPoly_mem (ℓ : ℕ) (k : Fin (dimH ℓ)) : harmPoly ℓ k ∈ HarmP ℓ := by
  classical
  unfold harmPoly
  by_cases h : ∃ q : ℕ, ℓ = blockDeg q
  · rw [dif_pos h]
    by_cases hr : k.val < 2 * blockSize (Classical.choose h)
    · rw [dif_pos hr]
      have hmem := rotHarmPoly_mem (Classical.choose h) ⟨k.val, hr⟩
      have hq : blockDeg (Classical.choose h) = ℓ := (Classical.choose_spec h).symm
      rwa [hq] at hmem
    · rw [dif_neg hr]
      exact (harmBasisLift ℓ k).2
  · rw [dif_neg h]
    exact (harmBasisLift ℓ k).2

lemma evalSLp_harmPoly (ℓ : ℕ) (k : Fin (dimH ℓ)) :
    evalSLp (harmPoly ℓ k) = (harmBasis ℓ k : Lp ℝ 2 μS) := by
  classical
  unfold harmPoly
  by_cases h : ∃ q : ℕ, ℓ = blockDeg q
  · rw [dif_pos h]
    by_cases hr : k.val < 2 * blockSize (Classical.choose h)
    · rw [dif_pos hr]
      obtain ⟨hle, hspec⟩ := harmBasis_spec ℓ (Classical.choose h) (Classical.choose_spec h)
      have hk_eq : (⟨k.val, lt_of_lt_of_le hr hle⟩ : Fin (dimH ℓ)) = k := Fin.ext rfl
      have h1 := hspec ⟨k.val, hr⟩
      rw [hk_eq] at h1
      exact h1.symm
    · rw [dif_neg hr]
      exact evalSLp_harmBasisLift ℓ k
  · rw [dif_neg h]
    exact evalSLp_harmBasisLift ℓ k

lemma harmPoly_block_eq (q : ℕ) (r : Fin (2 * blockSize q)) :
    harmPoly (blockDeg q) ⟨r.val, lt_of_lt_of_le r.isLt (dimH_blockDeg_ge q)⟩ = rotHarmPoly q r := by
  classical
  have hex : ∃ q' : ℕ, blockDeg q = blockDeg q' := ⟨q, rfl⟩
  have hchoose : Classical.choose hex = q := (blockDeg_injective (Classical.choose_spec hex)).symm
  unfold harmPoly
  rw [dif_pos hex]
  have hr : r.val < 2 * blockSize (Classical.choose hex) := by rw [hchoose]; exact r.isLt
  rw [dif_pos hr]
  exact rotHarmPoly_congr hchoose rfl

open Classical in
lemma inner_evalSLp_harmPoly (ℓ₁ ℓ₂ : ℕ) (k₁ : Fin (dimH ℓ₁)) (k₂ : Fin (dimH ℓ₂)) :
    inner ℝ (evalSLp (harmPoly ℓ₁ k₁)) (evalSLp (harmPoly ℓ₂ k₂)) =
      if ℓ₁ = ℓ₂ ∧ HEq k₁ k₂ then 1 else 0 := by
  classical
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    rw [evalSLp_harmPoly, evalSLp_harmPoly]
    have horth := (orthonormal_iff_ite.mp (harmBasis ℓ₁).orthonormal) k₁ k₂
    change inner ℝ (harmBasis ℓ₁ k₁) (harmBasis ℓ₁ k₂) = _ at horth
    simpa [heq_eq_eq] using horth
  · rw [if_neg (fun h => hℓ h.1), inner_evalSLp]
    exact harmP_orthog_of_ne hℓ (harmPoly_mem ℓ₁ k₁) (harmPoly_mem ℓ₂ k₂)
      (fun F hF => integral_shell4_eq_sphere_interval hF)

lemma harmPoly_total {g : Lp ℝ 2 μS}
    (hg : ∀ ℓ : ℕ, ∀ k : Fin (dimH ℓ), inner ℝ g (evalSLp (harmPoly ℓ k)) = 0) : g = 0 := by
  refine harmP_dense_Lp_orthog_eq_zero fun ℓ p hp => ?_
  let v : HarmLp ℓ := ⟨evalSLp p, ⟨⟨p, hp⟩, rfl⟩⟩
  have hrepr := congr_arg Subtype.val ((harmBasis ℓ).sum_repr v)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hrepr
  change inner ℝ g (v : Lp ℝ 2 μS) = 0
  rw [← hrepr, inner_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [inner_smul_right, ← evalSLp_harmPoly ℓ k, hg ℓ k, mul_zero]

noncomputable abbrev μI : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Ioo (1 : ℝ) 2)

noncomputable abbrev μV : Measure ℝ :=
  Measure.dirac (0 : ℝ) + μI

instance instIsFiniteMeasure_μV : IsFiniteMeasure μV :=
  ⟨by simp [μV, μI, ENNReal.add_lt_top]⟩

noncomputable abbrev Hrad := Lp ℝ 2 μRad
noncomputable abbrev Vrad := Lp ℝ 2 μV

lemma μV_singleton_zero_ne_zero : μV ({0} : Set ℝ) ≠ 0 := by
  have h1 : (1 : ℝ≥0∞) ≤ μV ({0} : Set ℝ) := by
    calc (1 : ℝ≥0∞) = Measure.dirac (0 : ℝ) ({0} : Set ℝ) := by simp
      _ ≤ (Measure.dirac (0 : ℝ) + μI) ({0} : Set ℝ) := by
        rw [Measure.add_apply]; exact le_self_add
  exact (lt_of_lt_of_le zero_lt_one h1).ne'

private lemma ae_μI_of_ae_μV {P : ℝ → Prop} (h : ∀ᵐ r ∂μV, P r) : ∀ᵐ r ∂μI, P r :=
  Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl) h

lemma ae_μV_at_zero {f g : ℝ → ℝ} (h : f =ᵐ[μV] g) : f 0 = g 0 := by
  by_contra hne
  have hsub : ({0} : Set ℝ) ⊆ {r | f r ≠ g r} := by
    intro r hr; rw [Set.mem_singleton_iff] at hr; subst hr; exact hne
  have h0 : μV ({0} : Set ℝ) = 0 :=
    measure_mono_null hsub (ae_iff.mp h)
  exact μV_singleton_zero_ne_zero h0

lemma memLp_μI_of_v (u : Vrad) : MemLp (u : ℝ → ℝ) 2 μI :=
  (Lp.memLp u).mono_measure (Measure.le_add_left le_rfl)

lemma integrableOn_Ioo_of_v (u : Vrad) : IntegrableOn (u : ℝ → ℝ) (Set.Ioo (1 : ℝ) 2) :=
  (memLp_μI_of_v u).integrable one_le_two

lemma intervalIntegrable_of_v (u : Vrad) {a b : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2)
    (hb : b ∈ Set.Icc (1 : ℝ) 2) : IntervalIntegrable (u : ℝ → ℝ) volume a b := by
  have hint : IntegrableOn (u : ℝ → ℝ) (Set.Icc (1 : ℝ) 2) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact integrableOn_Ioo_of_v u
  have hsub : Set.uIcc a b ⊆ Set.Icc (1 : ℝ) 2 := Set.uIcc_subset_Icc ha hb
  exact (hint.mono_set hsub).intervalIntegrable

private lemma integrableOn_sq_of_memLp {g : ℝ → ℝ} (hg : MemLp g 2 μI) :
    IntegrableOn (fun r => g r ^ 2) (Set.Ioo (1 : ℝ) 2) := by
  have h := hg.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa [IntegrableOn, μI, Real.norm_eq_abs, sq_abs] using h

lemma v_norm_sq_eq (u : Vrad) :
    ‖u‖ ^ 2 = ((u : ℝ → ℝ) 0) ^ 2 + ∫ r in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) r) ^ 2 := by
  have h1 : ‖u‖ ^ 2 = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
  rw [h1, L2.inner_def]
  have hint : Integrable (fun r => inner ℝ ((u : ℝ → ℝ) r) ((u : ℝ → ℝ) r)) μV :=
    L2.integrable_inner u u
  have hdirac : Integrable (fun r => inner ℝ ((u : ℝ → ℝ) r) ((u : ℝ → ℝ) r)) (Measure.dirac (0 : ℝ)) :=
    hint.mono_measure (Measure.le_add_right le_rfl)
  have hI : Integrable (fun r => inner ℝ ((u : ℝ → ℝ) r) ((u : ℝ → ℝ) r)) μI :=
    hint.mono_measure (Measure.le_add_left le_rfl)
  rw [integral_add_measure hdirac hI, integral_dirac]
  simp only [RCLike.inner_apply, conj_trivial, ← sq]

lemma v_inner_eq (u v : Vrad) :
    inner ℝ u v = (u : ℝ → ℝ) 0 * (v : ℝ → ℝ) 0 +
      ∫ r in Set.Ioo (1 : ℝ) 2, (u : ℝ → ℝ) r * (v : ℝ → ℝ) r := by
  rw [L2.inner_def]
  have hint : Integrable (fun r => inner ℝ ((u : ℝ → ℝ) r) ((v : ℝ → ℝ) r)) μV :=
    L2.integrable_inner u v
  rw [integral_add_measure (hint.mono_measure (Measure.le_add_right le_rfl))
    (hint.mono_measure (Measure.le_add_left le_rfl)), integral_dirac]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma memLp_mkV_fun (a : ℝ) (g : ℝ → ℝ) (hg : MemLp g 2 μI) :
    MemLp (fun r : ℝ => if r = 0 then a else g r) 2 μV := by
  set f : ℝ → ℝ := fun r => if r = 0 then a else g r
  have hf_dirac : MemLp f 2 (Measure.dirac (0 : ℝ)) := by
    refine MemLp.ae_eq ?_ (memLp_const a)
    change ∀ᵐ r ∂Measure.dirac (0 : ℝ), a = f r
    rw [ae_iff]
    have hsub : {r : ℝ | ¬a = f r} ⊆ ({0} : Set ℝ)ᶜ := fun r hr h0 =>
      hr (by simp [Set.mem_singleton_iff.mp h0, f])
    exact measure_mono_null hsub (by simp)
  have hf_I : MemLp f 2 μI := by
    refine MemLp.ae_eq ?_ hg
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : r ≠ 0 := by linarith [hr.1]
    simp [f, hr0]
  have hsm : AEStronglyMeasurable f μV :=
    hf_dirac.aestronglyMeasurable.add_measure hf_I.aestronglyMeasurable
  refine ⟨hsm, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  have hfin1 : ∫⁻ r, ‖f r‖ₑ ^ 2 ∂Measure.dirac (0 : ℝ) < (⊤ : ℝ≥0∞) := by
    have h := hf_dirac.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact lt_irrefl _ h
  have hfin2 : ∫⁻ r, ‖f r‖ₑ ^ 2 ∂μI < (⊤ : ℝ≥0∞) := by
    have h := hf_I.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact lt_irrefl _ h
  rw [lintegral_add_measure]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_lt_top.mpr ⟨hfin1, hfin2⟩).ne

noncomputable def mkV (a : ℝ) (g : ℝ → ℝ) (hg : MemLp g 2 μI) : Vrad :=
  (memLp_mkV_fun a g hg).toLp (fun r => if r = 0 then a else g r)

lemma mkV_zero (a : ℝ) (g : ℝ → ℝ) (hg : MemLp g 2 μI) :
    (mkV a g hg : ℝ → ℝ) 0 = a := by
  have h := ae_μV_at_zero ((memLp_mkV_fun a g hg).coeFn_toLp)
  simpa [mkV] using h

lemma mkV_ae_Ioo (a : ℝ) (g : ℝ → ℝ) (hg : MemLp g 2 μI) :
    (mkV a g hg : ℝ → ℝ) =ᵐ[μI] g := by
  have h1 : (mkV a g hg : ℝ → ℝ) =ᵐ[μV] (fun r => if r = 0 then a else g r) :=
    (memLp_mkV_fun a g hg).coeFn_toLp
  have h2 : (mkV a g hg : ℝ → ℝ) =ᵐ[μI] (fun r => if r = 0 then a else g r) :=
    ae_μI_of_ae_μV h1
  filter_upwards [h2, ae_restrict_mem measurableSet_Ioo] with r hr hrI
  have hr0 : r ≠ 0 := by linarith [hrI.1]
  simpa [hr0] using hr

noncomputable def evalV (u : Vrad) (r : ℝ) : ℝ :=
  (u : ℝ → ℝ) 0 + ∫ s in (1 : ℝ)..r, (u : ℝ → ℝ) s

lemma evalV_add (u v : Vrad) {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 2) :
    evalV (u + v) r = evalV u r + evalV v r := by
  have h0 : ((u + v : Vrad) : ℝ → ℝ) 0 = (u : ℝ → ℝ) 0 + (v : ℝ → ℝ) 0 :=
    ae_μV_at_zero (Lp.coeFn_add u v)
  have hI : ((u + v : Vrad) : ℝ → ℝ) =ᵐ[μI] (fun s => (u : ℝ → ℝ) s + (v : ℝ → ℝ) s) :=
    ae_μI_of_ae_μV (Lp.coeFn_add u v)
  have hsub : Set.uIoc (1 : ℝ) r ⊆ Set.Ioo (1 : ℝ) 2 ∪ {2} := by
    rw [Set.uIoc_of_le hr.1]
    intro s hs
    by_cases hs2 : s = 2
    · exact Or.inr hs2
    · exact Or.inl ⟨hs.1, lt_of_le_of_ne (le_trans hs.2 hr.2) hs2⟩
  have hae_uIoc : ∀ᵐ s ∂volume, s ∈ Set.uIoc (1 : ℝ) r →
      ((u + v : Vrad) : ℝ → ℝ) s = (u : ℝ → ℝ) s + (v : ℝ → ℝ) s := by
    have h1 : ∀ᵐ s ∂volume, s ∈ Set.Ioo (1 : ℝ) 2 →
        ((u + v : Vrad) : ℝ → ℝ) s = (u : ℝ → ℝ) s + (v : ℝ → ℝ) s :=
      (ae_restrict_iff' measurableSet_Ioo).mp hI
    have h2 : ∀ᵐ s ∂volume, s ≠ (2 : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [h1, h2] with s hs1 hs2 hsr
    rcases hsub hsr with hioo | h2eq
    · exact hs1 hioo
    · exact absurd h2eq hs2
  have hint_eq : ∫ s in (1 : ℝ)..r, ((u + v : Vrad) : ℝ → ℝ) s =
      ∫ s in (1 : ℝ)..r, ((u : ℝ → ℝ) s + (v : ℝ → ℝ) s) :=
    intervalIntegral.integral_congr_ae hae_uIoc
  simp only [evalV, h0, hint_eq]
  rw [intervalIntegral.integral_add
    (intervalIntegrable_of_v u ⟨le_rfl, by norm_num⟩ hr)
    (intervalIntegrable_of_v v ⟨le_rfl, by norm_num⟩ hr)]
  ring

lemma evalV_smul (c : ℝ) (u : Vrad) {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 2) :
    evalV (c • u) r = c * evalV u r := by
  have h0 : ((c • u : Vrad) : ℝ → ℝ) 0 = c * (u : ℝ → ℝ) 0 :=
    ae_μV_at_zero (Lp.coeFn_smul c u)
  have hI : ((c • u : Vrad) : ℝ → ℝ) =ᵐ[μI] (fun s => c * (u : ℝ → ℝ) s) :=
    ae_μI_of_ae_μV (Lp.coeFn_smul c u)
  have hae_uIoc : ∀ᵐ s ∂volume, s ∈ Set.uIoc (1 : ℝ) r →
      ((c • u : Vrad) : ℝ → ℝ) s = c * (u : ℝ → ℝ) s := by
    have h1 : ∀ᵐ s ∂volume, s ∈ Set.Ioo (1 : ℝ) 2 →
        ((c • u : Vrad) : ℝ → ℝ) s = c * (u : ℝ → ℝ) s :=
      (ae_restrict_iff' measurableSet_Ioo).mp hI
    have h2 : ∀ᵐ s ∂volume, s ≠ (2 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [h1, h2] with s hs1 hs2 hsr
    rw [Set.uIoc_of_le hr.1] at hsr
    exact hs1 ⟨hsr.1, lt_of_le_of_ne (le_trans hsr.2 hr.2) hs2⟩
  simp only [evalV, h0, intervalIntegral.integral_congr_ae hae_uIoc, intervalIntegral.integral_const_mul]
  ring

lemma integral_abs_Ioc_le_sqrt_mul_L2 {g : ℝ → ℝ} (hg : MemLp g 2 μI)
    {r₁ r₂ : ℝ} (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ 2) :
    |∫ s in r₁..r₂, g s| ≤ √(r₂ - r₁) * √(∫ s in Set.Ioo (1 : ℝ) 2, g s ^ 2) := by
  set I2 := ∫ s in Set.Ioo (1 : ℝ) 2, g s ^ 2
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
  have hg_sq : IntegrableOn (fun s => g s ^ 2) (Set.Ioo (1 : ℝ) 2) :=
    integrableOn_sq_of_memLp hg
  have hg_int : IntegrableOn g (Set.Ioo (1 : ℝ) 2) := hg.integrable one_le_two
  have hsub_ae : Set.Ioc r₁ r₂ ≤ᵐ[volume] Set.Ioo (1 : ℝ) 2 := by
    have hne2 : ∀ᵐ s ∂volume, s ≠ (2 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne2] with s hs2 hs
    exact ⟨lt_of_le_of_lt h1 hs.1, lt_of_le_of_ne (le_trans hs.2 h2) hs2⟩
  have hIoc_sq_le : ∫ s in Set.Ioc r₁ r₂, g s ^ 2 ≤ I2 := by
    have h1' : IntegrableOn (fun s => g s ^ 2) (Set.Icc (1 : ℝ) 2) := by
      rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have h2' : ∫ s in Set.Ioc r₁ r₂, g s ^ 2 ≤ ∫ s in Set.Icc (1 : ℝ) 2, g s ^ 2 :=
      setIntegral_mono_set h1' (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (LE.le.eventuallyLE (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc h1 h2)))
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] at h2'
  have hAM : ∀ t : ℝ, 0 < t → |∫ s in r₁..r₂, g s| ≤ (r₂ - r₁) / (2 * t) + (t / 2) * I2 := by
    intro t ht
    rw [intervalIntegral.integral_of_le h12]
    have hpt : ∀ s ∈ Set.Ioc r₁ r₂, |g s| ≤ 1 / (2 * t) + (t / 2) * g s ^ 2 := by
      intro s _
      have hsq : 0 ≤ (t * |g s| - 1) ^ 2 := sq_nonneg _
      have : 2 * t * |g s| ≤ 1 + t ^ 2 * g s ^ 2 := by
        nlinarith [sq_abs (g s)]
      have h2t : 0 < 2 * t := by positivity
      rw [div_add', le_div_iff₀ h2t]
      · nlinarith
      · exact h2t.ne'
    have hg_Ioc : IntegrableOn g (Set.Ioc r₁ r₂) := by
      have h1' : IntegrableOn g (Set.Icc (1 : ℝ) 2) := by
        rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact h1'.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc h1 h2))
    have hgsq_Ioc : IntegrableOn (fun s => g s ^ 2) (Set.Ioc r₁ r₂) := by
      have h1' : IntegrableOn (fun s => g s ^ 2) (Set.Icc (1 : ℝ) 2) := by
        rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact h1'.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc h1 h2))
    have hc_Ioc : IntegrableOn (fun _ : ℝ => 1 / (2 * t)) (Set.Ioc r₁ r₂) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    calc |∫ s in Set.Ioc r₁ r₂, g s|
        ≤ ∫ s in Set.Ioc r₁ r₂, |g s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioc r₁ r₂, (1 / (2 * t) + (t / 2) * g s ^ 2) :=
          setIntegral_mono_on hg_Ioc.abs (hc_Ioc.add (hgsq_Ioc.const_mul _)) measurableSet_Ioc hpt
      _ = (r₂ - r₁) / (2 * t) + (t / 2) * ∫ s in Set.Ioc r₁ r₂, g s ^ 2 := by
          rw [integral_add hc_Ioc (hgsq_Ioc.const_mul _), setIntegral_const, smul_eq_mul,
            integral_const_mul]
          simp only [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr h12)]
          ring
      _ ≤ (r₂ - r₁) / (2 * t) + (t / 2) * I2 := by
          linarith [mul_le_mul_of_nonneg_left hIoc_sq_le (by positivity : 0 ≤ t / 2)]
  by_cases hL : r₂ - r₁ = 0
  · have heq : r₁ = r₂ := by linarith
    subst heq; simp
  · have hLpos : 0 < r₂ - r₁ := lt_of_le_of_ne (sub_nonneg.mpr h12) (Ne.symm hL)
    by_cases hI : I2 = 0
    · rw [hI, Real.sqrt_zero, mul_zero]
      by_contra hpos; push Not at hpos
      have hbad := hAM ((r₂ - r₁) / |∫ s in r₁..r₂, g s|) (by positivity)
      rw [hI, mul_zero, add_zero] at hbad
      have hsimp : (r₂ - r₁) / (2 * ((r₂ - r₁) / |∫ s in r₁..r₂, g s|)) = |∫ s in r₁..r₂, g s| / 2 := by
        field_simp [hLpos.ne', hpos.ne']
      linarith
    · have hIpos : 0 < I2 := lt_of_le_of_ne hI2_nn (Ne.symm hI)
      have h := hAM (√(r₂ - r₁) / √I2) (by positivity)
      have hsimp : (r₂ - r₁) / (2 * (√(r₂ - r₁) / √I2)) + (√(r₂ - r₁) / √I2 / 2) * I2 =
          √(r₂ - r₁) * √I2 := by
        have hs1 : √(r₂ - r₁) ≠ 0 := (Real.sqrt_pos.mpr hLpos).ne'
        have hs2 : √I2 ≠ 0 := (Real.sqrt_pos.mpr hIpos).ne'
        field_simp [hs1, hs2]
        rw [Real.sq_sqrt hLpos.le, Real.sq_sqrt hIpos.le]; ring
      linarith

lemma evalV_sub_abs_le (u : Vrad) {r₁ r₂ : ℝ} (h1 : r₁ ∈ Set.Icc (1 : ℝ) 2)
    (h2 : r₂ ∈ Set.Icc (1 : ℝ) 2) :
    |evalV u r₂ - evalV u r₁| ≤ √|r₂ - r₁| * ‖u‖ := by
  have hdiff : evalV u r₂ - evalV u r₁ = ∫ s in r₁..r₂, (u : ℝ → ℝ) s := by
    simp only [evalV]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_v u ⟨le_rfl, by norm_num⟩ h1)
      (intervalIntegrable_of_v u h1 h2)
    linarith
  rw [hdiff]
  have hL2_le : √(∫ s in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) s) ^ 2) ≤ ‖u‖ := by
    have hsq := v_norm_sq_eq u
    have hle : ∫ s in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) s) ^ 2 ≤ ‖u‖ ^ 2 := by
      nlinarith [sq_nonneg ((u : ℝ → ℝ) 0)]
    calc √(∫ s in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) s) ^ 2)
        ≤ √(‖u‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = ‖u‖ := Real.sqrt_sq (norm_nonneg u)
  rcases le_total r₁ r₂ with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (integral_abs_Ioc_le_sqrt_mul_L2 (memLp_μI_of_v u) h1.1 hle h2.2).trans
      (mul_le_mul_of_nonneg_left hL2_le (Real.sqrt_nonneg _))
  · rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (integral_abs_Ioc_le_sqrt_mul_L2 (memLp_μI_of_v u) h2.1 hle h1.2).trans
      (mul_le_mul_of_nonneg_left hL2_le (Real.sqrt_nonneg _))

lemma evalV_abs_le (u : Vrad) {r : ℝ} (hr : r ∈ Set.Icc (1 : ℝ) 2) :
    |evalV u r| ≤ √2 * ‖u‖ := by
  have h1 : |∫ s in (1 : ℝ)..r, (u : ℝ → ℝ) s| ≤ √(∫ s in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) s) ^ 2) := by
    have h := integral_abs_Ioc_le_sqrt_mul_L2 (memLp_μI_of_v u) le_rfl hr.1 hr.2
    have hsq : √(r - 1) ≤ 1 := by
      calc √(r - 1) ≤ √1 := Real.sqrt_le_sqrt (by linarith [hr.2])
        _ = 1 := Real.sqrt_one
    exact h.trans (by nlinarith [Real.sqrt_nonneg (∫ s in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) s) ^ 2)])
  have htri : |evalV u r| ≤ |(u : ℝ → ℝ) 0| + √(∫ s in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) s) ^ 2) := by
    unfold evalV
    exact (abs_add_le _ _).trans (by linarith)
  have hsq_nn : 0 ≤ ∫ s in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) s) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
  have hcs : (|(u : ℝ → ℝ) 0| + √(∫ s in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) s) ^ 2)) ^ 2 ≤ (√2 * ‖u‖) ^ 2 := by
    have hv := v_norm_sq_eq u
    have h2 : (√2 * ‖u‖) ^ 2 = 2 * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [h2, hv]
    nlinarith [sq_nonneg (|(u : ℝ → ℝ) 0| - √(∫ s in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) s) ^ 2)),
      sq_abs ((u : ℝ → ℝ) 0), Real.sq_sqrt hsq_nn]
  have hle_sqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hle_sqrt
  exact htri.trans hle_sqrt

noncomputable def toBCF : Vrad →L[ℝ] (Set.Icc (1 : ℝ) 2 →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        BoundedContinuousFunction.ofNormedAddCommGroup
          (fun r : Set.Icc (1 : ℝ) 2 => evalV u r.1)
          (by
            rw [Metric.continuous_iff]
            intro r ε hε
            refine ⟨(ε / (‖u‖ + 1)) ^ 2, by positivity, fun s hs => ?_⟩
            rw [Real.dist_eq]
            have hle := evalV_sub_abs_le u r.2 s.2
            have hdist : |s.1 - r.1| < (ε / (‖u‖ + 1)) ^ 2 := by
              simpa [Subtype.dist_eq, Real.dist_eq] using hs
            have hsqrt : √|s.1 - r.1| < ε / (‖u‖ + 1) := by
              calc √|s.1 - r.1| < √((ε / (‖u‖ + 1)) ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) hdist
                _ = ε / (‖u‖ + 1) := Real.sqrt_sq (by positivity)
            calc |evalV u s.1 - evalV u r.1|
                ≤ √|s.1 - r.1| * ‖u‖ := hle
              _ ≤ √|s.1 - r.1| * (‖u‖ + 1) := by nlinarith [Real.sqrt_nonneg |s.1 - r.1|]
              _ < (ε / (‖u‖ + 1)) * (‖u‖ + 1) := mul_lt_mul_of_pos_right hsqrt (by positivity)
              _ = ε := by field_simp [show ‖u‖ + 1 ≠ 0 by positivity])
          (√2 * ‖u‖)
          (fun r => by simpa [Real.norm_eq_abs] using evalV_abs_le u r.2)
      map_add' := fun u v => by
        ext r; exact evalV_add u v r.2
      map_smul' := fun c u => by
        ext r; exact evalV_smul c u r.2 }
    (√2)
    (fun u => by
      rw [BoundedContinuousFunction.norm_le (by positivity)]
      intro r
      simpa [Real.norm_eq_abs] using evalV_abs_le u r.2)

lemma isCompactOperator_toBCF : IsCompactOperator toBCF := by
  change IsCompactOperator toBCF.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall toBCF.toLinearMap zero_lt_one]
  refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-√2) (√2)) isCompact_Icc _ ?_ ?_
  · rintro _ r ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have habs := evalV_abs_le u r.2
    have hle : |evalV u r.1| ≤ √2 := habs.trans (by nlinarith [Real.sqrt_nonneg 2])
    exact abs_le.mp hle
  · refine Metric.equicontinuous_of_continuity_modulus Real.sqrt
      (by simpa [ContinuousAt] using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ)))) _ fun x y f => ?_
    rcases f.2 with ⟨u, hu, hfu⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [← hfu, Real.dist_eq]
    calc |evalV u x.1 - evalV u y.1|
        ≤ √|x.1 - y.1| * ‖u‖ := evalV_sub_abs_le u y.2 x.2
      _ ≤ √|x.1 - y.1| * 1 := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)
      _ = √(dist x y) := by simp [Subtype.dist_eq, Real.dist_eq]

noncomputable def bcfExt (f : Set.Icc (1 : ℝ) 2 →ᵇ ℝ) (r : ℝ) : ℝ :=
  f (Set.projIcc (1 : ℝ) 2 (by norm_num) r)

lemma bcfExt_memLp (f : Set.Icc (1 : ℝ) 2 →ᵇ ℝ) : MemLp (bcfExt f) 2 μRad := by
  have hcont : Continuous (bcfExt f) := f.continuous.comp continuous_projIcc
  exact MemLp.of_bound hcont.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun r => f.norm_coe_le_norm _)

noncomputable def bcfToHrad : (Set.Icc (1 : ℝ) 2 →ᵇ ℝ) →L[ℝ] Hrad :=
  LinearMap.mkContinuous
    { toFun := fun f => (bcfExt_memLp f).toLp (bcfExt f)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add (bcfExt_memLp f) (bcfExt_memLp g)]
        rfl
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul c (bcfExt_memLp f)]
        rfl }
    2
    (fun f => by
      have hsq : ‖(bcfExt_memLp f).toLp (bcfExt f)‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : ∫ r, inner ℝ (((bcfExt_memLp f).toLp (bcfExt f) : ℝ → ℝ) r)
            (((bcfExt_memLp f).toLp (bcfExt f) : ℝ → ℝ) r) ∂μRad =
            ∫ r, (bcfExt f r) ^ 2 ∂μRad := by
          refine integral_congr_ae ?_
          filter_upwards [(bcfExt_memLp f).coeFn_toLp] with r hr
          rw [hr]; simp [sq]
        rw [hcongr]
        have hint : Integrable (fun r => (bcfExt f r) ^ 2) μRad := by
          simpa [Real.norm_eq_abs, sq_abs] using (bcfExt_memLp f).integrable_norm_rpow (by norm_num) (by norm_num)
        have hbound : ∫ r, (bcfExt f r) ^ 2 ∂μRad ≤ ∫ _r, ‖f‖ ^ 2 ∂μRad := by
          refine integral_mono hint (integrable_const _) fun r => ?_
          have h1 := f.norm_coe_le_norm (Set.projIcc (1 : ℝ) 2 (by norm_num) r)
          rw [Real.norm_eq_abs] at h1
          change (f (Set.projIcc (1 : ℝ) 2 (by norm_num) r)) ^ 2 ≤ ‖f‖ ^ 2
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg f)])
        rw [integral_const, smul_eq_mul, Measure.real, μRad_univ_eq,
          ENNReal.toReal_ofReal (by norm_num)] at hbound
        nlinarith [sq_nonneg ‖f‖]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h)

noncomputable def Jrad : Vrad →L[ℝ] Hrad := bcfToHrad.comp toBCF

lemma isCompactOperator_Jrad : IsCompactOperator Jrad :=
  isCompactOperator_toBCF.clm_comp bcfToHrad

lemma Jrad_ae_eq (u : Vrad) : (Jrad u : ℝ → ℝ) =ᵐ[μRad] evalV u := by
  have h1 : (Jrad u : ℝ → ℝ) =ᵐ[μRad] bcfExt (toBCF u) :=
    (bcfExt_memLp (toBCF u)).coeFn_toLp
  have hmem : ∀ᵐ r ∂μRad, r ∈ Set.Ioo (1 : ℝ) 2 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [h1, hmem] with r hr hrI
  rw [hr, bcfExt, Set.projIcc_of_mem (by norm_num : (1 : ℝ) ≤ 2) (Ioo_subset_Icc_self hrI)]
  rfl

lemma inner_Hrad_eq (f g : Hrad) :
    inner ℝ f g = ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * ((f : ℝ → ℝ) r * (g : ℝ → ℝ) r) := by
  rw [L2.inner_def, μRad_integral_eq]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]; ring

lemma inner_Hrad_Jrad (f : Hrad) (u : Vrad) :
    inner ℝ f (Jrad u) = ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * ((f : ℝ → ℝ) r * evalV u r) := by
  rw [L2.inner_def]
  have hcongr : ∫ r, inner ℝ ((f : ℝ → ℝ) r) ((Jrad u : ℝ → ℝ) r) ∂μRad =
      ∫ r, (f : ℝ → ℝ) r * evalV u r ∂μRad := by
    refine integral_congr_ae ?_
    filter_upwards [Jrad_ae_eq u] with r hr
    rw [hr]; simp [mul_comm]
  rw [hcongr, μRad_integral_eq]

lemma Jrad_dense_orthog {f : Hrad} (hf : ∀ u : Vrad, inner ℝ f (Jrad u) = 0) : f = 0 := by

  have hpoly : ∀ n : ℕ, ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * ((f : ℝ → ℝ) r * r ^ n) = 0 := by
    intro n
    have hg_mem : MemLp (fun s : ℝ => (n : ℝ) * s ^ (n - 1)) 2 μI := by
      refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ((n : ℝ) * 2 ^ (n - 1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        have hs0 : 0 ≤ s := by linarith [hs.1]
        positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hs.1]) hs.2.le _) (Nat.cast_nonneg n)
    let u : Vrad := mkV 1 (fun s => (n : ℝ) * s ^ (n - 1)) hg_mem
    have heval : ∀ r ∈ Set.Icc (1 : ℝ) 2, evalV u r = r ^ n := by
      intro r hr
      unfold evalV
      rw [mkV_zero]
      have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (1 : ℝ) r →
          (u : ℝ → ℝ) s = (n : ℝ) * s ^ (n - 1) := by
        have h1 := (ae_restrict_iff' measurableSet_Ioo).mp (mkV_ae_Ioo 1 (fun s => (n : ℝ) * s ^ (n - 1)) hg_mem)
        have h2 : ∀ᵐ s ∂volume, s ≠ (2 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [h1, h2] with s hs1 hs2 hsr
        rw [Set.uIoc_of_le hr.1] at hsr
        exact hs1 ⟨hsr.1, lt_of_le_of_ne (le_trans hsr.2 hr.2) hs2⟩
      rw [intervalIntegral.integral_congr_ae hae]
      cases n with
      | zero => simp
      | succ k =>
        have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) r,
            HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * s ^ k) s :=
          fun s _ => hasDerivAt_pow (k + 1) s
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        simp only [Nat.add_sub_cancel] at hint ⊢
        rw [hint, one_pow]; ring
    have h0 := hf u
    rw [inner_Hrad_Jrad] at h0
    rw [← h0]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [heval r (Ioo_subset_Icc_self hr)]

  let μC : Measure (Set.Icc (1 : ℝ) 2) := Measure.comap Subtype.val μRad
  have hval_emb : MeasurableEmbedding (Subtype.val : Set.Icc (1 : ℝ) 2 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmp_val : MeasurePreserving (Subtype.val : Set.Icc (1 : ℝ) 2 → ℝ) μC μRad := by
    refine ⟨measurable_subtype_coe, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply measurable_subtype_coe hs,
      Measure.comap_apply Subtype.val Subtype.val_injective (fun t ht => hval_emb.measurableSet_image.mpr ht) _
        (measurable_subtype_coe hs)]
    have himg : Subtype.val '' (Subtype.val ⁻¹' s : Set (Set.Icc (1 : ℝ) 2)) = s ∩ Set.Icc (1 : ℝ) 2 := by
      ext r; simp only [mem_image, mem_preimage, mem_inter_iff, Subtype.exists]
      exact ⟨fun ⟨a, ha, has, h⟩ => h ▸ ⟨has, ha⟩, fun ⟨hs', hr⟩ => ⟨r, hr, hs', rfl⟩⟩
    rw [himg]
    have hsub : μRad (s ∩ Set.Icc (1 : ℝ) 2) = μRad s := by
      simp only [μRad, Measure.restrict_apply hs, Measure.restrict_apply (hs.inter measurableSet_Icc)]
      congr 1; ext r; simp only [mem_inter_iff, mem_Ioo, mem_Icc]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.1.le, h2.2.le⟩, h2⟩
    exact hsub
  have : IsFiniteMeasure μC := ⟨by
    have h := hmp_val.measure_preimage (MeasurableSet.univ (α := ℝ))
    rw [Set.preimage_univ] at h
    rw [h]; exact measure_lt_top μRad Set.univ⟩
  let fC_mem : MemLp (fun r : Set.Icc (1 : ℝ) 2 => (f : ℝ → ℝ) r.1) 2 μC :=
    (Lp.memLp f).comp_measurePreserving hmp_val
  let fC : Lp ℝ 2 μC := fC_mem.toLp (fun r => (f : ℝ → ℝ) r.1)

  let algHom : Polynomial ℝ →ₐ[ℝ] C(Set.Icc (1 : ℝ) 2, ℝ) :=
    { toFun := fun P => ⟨fun r => P.eval r.1, P.continuous.comp continuous_subtype_val⟩
      map_one' := by ext r; simp
      map_mul' := fun P Q => by ext r; simp
      map_zero' := by ext r; simp
      map_add' := fun P Q => by ext r; simp
      commutes' := fun c => by ext r; simp }
  let A : Subalgebra ℝ C(Set.Icc (1 : ℝ) 2, ℝ) := algHom.range
  have hsep : A.SeparatesPoints := by
    intro x y hne
    refine ⟨fun r : Set.Icc (1 : ℝ) 2 => r.1,
      ⟨algHom Polynomial.X, ⟨Polynomial.X, rfl⟩, by ext r; simp [algHom]⟩,
      fun h => hne (Subtype.ext h)⟩
  have hA_zero : ∀ h ∈ A, inner ℝ fC (ContinuousMap.toLp 2 μC ℝ h) = 0 := by
    rintro _ ⟨P, rfl⟩
    refine Polynomial.induction_on' P (fun P₁ P₂ ih1 ih2 => ?_) (fun n a => ?_)
    · rw [map_add, map_add, inner_add_right, ih1, ih2, add_zero]
    · have hinner_eq : inner ℝ fC (ContinuousMap.toLp 2 μC ℝ (algHom (Polynomial.monomial n a))) =
          a * ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * ((f : ℝ → ℝ) r * r ^ n) := by
        rw [L2.inner_def]
        have h1 : ∫ r, inner ℝ ((fC : Set.Icc (1 : ℝ) 2 → ℝ) r)
            ((ContinuousMap.toLp 2 μC ℝ (algHom (Polynomial.monomial n a)) : Set.Icc (1 : ℝ) 2 → ℝ) r) ∂μC =
            ∫ r, (f : ℝ → ℝ) r.1 * (a * r.1 ^ n) ∂μC := by
          refine integral_congr_ae ?_
          filter_upwards [fC_mem.coeFn_toLp,
            ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μC (algHom (Polynomial.monomial n a))]
            with r hr1 hr2
          rw [hr1, hr2]
          simp [algHom, Polynomial.eval_monomial, mul_comm]
        rw [h1]
        have h3 : ∫ r, (f : ℝ → ℝ) r.1 * (a * r.1 ^ n) ∂μC =
            ∫ r, (f : ℝ → ℝ) r * (a * r ^ n) ∂μRad := by
          let ff : ℝ → ℝ := fun r => (f : ℝ → ℝ) r * (a * r ^ n)
          have hff_meas : AEStronglyMeasurable ff μRad :=
            (Lp.aestronglyMeasurable f).mul (Continuous.aestronglyMeasurable (by fun_prop))
          change ∫ r, ff r.1 ∂μC = ∫ r, ff r ∂μRad
          rw [← hmp_val.map_eq, integral_map hmp_val.measurable.aemeasurable (by rwa [hmp_val.map_eq])]
        rw [h3, μRad_integral_eq, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
      change inner ℝ fC (ContinuousMap.toLp 2 μC ℝ (algHom (Polynomial.monomial n a))) = 0
      rw [hinner_eq, hpoly n, mul_zero]
  have hC_zero : ∀ h : C(Set.Icc (1 : ℝ) 2, ℝ), inner ℝ fC (ContinuousMap.toLp 2 μC ℝ h) = 0 := by
    intro h
    have hmem := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A hsep h
    have hclosed : IsClosed {h : C(Set.Icc (1 : ℝ) 2, ℝ) | inner ℝ fC (ContinuousMap.toLp 2 μC ℝ h) = 0} :=
      isClosed_eq (continuous_const.inner (ContinuousMap.toLp 2 μC ℝ).continuous) continuous_const
    exact closure_minimal hA_zero hclosed hmem
  have hdense : DenseRange (ContinuousMap.toLp 2 μC ℝ : C(Set.Icc (1 : ℝ) 2, ℝ) →L[ℝ] Lp ℝ 2 μC) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (μ := μC) ℝ (by norm_num)
  have hfC_zero : fC = 0 := by
    have hclosed : IsClosed {g : Lp ℝ 2 μC | inner ℝ fC g = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hsub : Set.range (ContinuousMap.toLp 2 μC ℝ : C(Set.Icc (1 : ℝ) 2, ℝ) →L[ℝ] Lp ℝ 2 μC) ⊆
        {g : Lp ℝ 2 μC | inner ℝ fC g = 0} := by
      rintro _ ⟨h, rfl⟩; exact hC_zero h
    exact inner_self_eq_zero.mp (closure_minimal hsub hclosed (hdense fC))

  have hnorm0 : ‖f‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hC0 : ∫ r, ((f : ℝ → ℝ) r.1) ^ 2 ∂μC = 0 := by
      have h0 : inner ℝ fC fC = 0 := by rw [hfC_zero, inner_zero_left]
      rw [L2.inner_def] at h0
      rw [← h0]
      refine integral_congr_ae ?_
      filter_upwards [fC_mem.coeFn_toLp] with r hr
      rw [hr]; simp [sq]
    have hmap : ∫ r, ((f : ℝ → ℝ) r) ^ 2 ∂μRad = ∫ r, ((f : ℝ → ℝ) r.1) ^ 2 ∂μC := by
      let ff : ℝ → ℝ := fun r => ((f : ℝ → ℝ) r) ^ 2
      have hff_meas : AEStronglyMeasurable ff μRad := (Lp.aestronglyMeasurable f).pow 2
      change ∫ r, ff r ∂μRad = ∫ r, ff r.1 ∂μC
      rw [← hmp_val.map_eq, integral_map hmp_val.measurable.aemeasurable (by rwa [hmp_val.map_eq])]
    have hrew : ∫ r, inner ℝ ((f : ℝ → ℝ) r) ((f : ℝ → ℝ) r) ∂μRad = ∫ r, ((f : ℝ → ℝ) r) ^ 2 ∂μRad :=
      integral_congr_ae (Filter.Eventually.of_forall fun r => by simp [sq])
    rw [hrew, hmap, hC0]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

lemma evalV_integrable_prod (u v : Vrad) {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun r => w r * evalV u r * evalV v r) (Set.Ioo (1 : ℝ) 2) := by
  have hcont_u : ContinuousOn (evalV u) (Set.Icc (1 : ℝ) 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (toBCF u).continuous
  have hcont_v : ContinuousOn (evalV v) (Set.Icc (1 : ℝ) 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (toBCF v).continuous
  exact ((hw.continuousOn.mul hcont_u).mul hcont_v).integrableOn_compact isCompact_Icc |>.mono_set
    Ioo_subset_Icc_self

lemma g_mul_g_integrable (u v : Vrad) {w : ℝ → ℝ} (hw : Continuous w) :
    IntegrableOn (fun r => w r * (u : ℝ → ℝ) r * (v : ℝ → ℝ) r) (Set.Ioo (1 : ℝ) 2) := by
  have hinner : IntegrableOn (fun r => (u : ℝ → ℝ) r * (v : ℝ → ℝ) r) (Set.Ioo (1 : ℝ) 2) := by
    have h := (L2.integrable_inner (𝕜 := ℝ) u v).mono_measure (Measure.le_add_left le_rfl)
    simpa [IntegrableOn, μI, RCLike.inner_apply, conj_trivial, mul_comm] using h
  have hbound : ∃ C : ℝ, ∀ r ∈ Set.Icc (1 : ℝ) 2, ‖w r‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hw).isBounded.subset_closedBall 0
    refine ⟨C, fun r hr => ?_⟩
    have := hC ⟨r, hr, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  rcases hbound with ⟨C, hC⟩
  have hsm : AEStronglyMeasurable (fun r => w r * (u : ℝ → ℝ) r * (v : ℝ → ℝ) r) μI :=
    ((hw.aestronglyMeasurable.mul (memLp_μI_of_v u).aestronglyMeasurable).mul
      (memLp_μI_of_v v).aestronglyMeasurable)
  refine Integrable.mono' (hinner.norm.const_mul (max C 0)) hsm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hCr : ‖w r‖ ≤ max C 0 := (hC r (Ioo_subset_Icc_self hr)).trans (le_max_left _ _)
  rw [mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_right hCr (norm_nonneg _)

noncomputable def BFormFun (ℓ : ℕ) (u v : Vrad) : ℝ :=
  (∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (u : ℝ → ℝ) r * (v : ℝ → ℝ) r) +
  (∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV v r)

lemma BFormFun_symm (ℓ : ℕ) (u v : Vrad) : BFormFun ℓ u v = BFormFun ℓ v u := by
  unfold BFormFun
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
  · refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring

lemma BFormFun_bound (ℓ : ℕ) (u v : Vrad) :
    |BFormFun ℓ u v| ≤ (8 + 2 * (2 * (ℓ * (ℓ + 2) : ℝ) + 8)) * ‖u‖ * ‖v‖ := by
  have h1 : |∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (u : ℝ → ℝ) r * (v : ℝ → ℝ) r| ≤ 8 * ‖u‖ * ‖v‖ := by
    have hinner : ∫ r in Set.Ioo (1 : ℝ) 2, |(u : ℝ → ℝ) r| * |(v : ℝ → ℝ) r| ≤ ‖u‖ * ‖v‖ := by
      have hu2 : IntegrableOn (fun r => ((u : ℝ → ℝ) r) ^ 2) (Set.Ioo (1 : ℝ) 2) :=
        integrableOn_sq_of_memLp (memLp_μI_of_v u)
      have hv2 : IntegrableOn (fun r => ((v : ℝ → ℝ) r) ^ 2) (Set.Ioo (1 : ℝ) 2) :=
        integrableOn_sq_of_memLp (memLp_μI_of_v v)
      have hprod : IntegrableOn (fun r => |(u : ℝ → ℝ) r| * |(v : ℝ → ℝ) r|) (Set.Ioo (1 : ℝ) 2) := by
        have h := (L2.integrable_inner (𝕜 := ℝ) u v).mono_measure (Measure.le_add_left le_rfl)
        simpa [IntegrableOn, μI, RCLike.inner_apply, conj_trivial, abs_mul, mul_comm] using h.abs
      have hAM : ∀ t : ℝ, 0 < t → ∫ r in Set.Ioo (1 : ℝ) 2, |(u : ℝ → ℝ) r| * |(v : ℝ → ℝ) r| ≤
          (t / 2) * ‖u‖ ^ 2 + (1 / (2 * t)) * ‖v‖ ^ 2 := by
        intro t ht
        have hrhs_int : IntegrableOn (fun r => (t / 2) * ((u : ℝ → ℝ) r) ^ 2 + (1 / (2 * t)) * ((v : ℝ → ℝ) r) ^ 2)
            (Set.Ioo (1 : ℝ) 2) :=
          (hu2.const_mul (t / 2)).add (hv2.const_mul (1 / (2 * t)))
        have hle := setIntegral_mono_on hprod hrhs_int
          measurableSet_Ioo fun r _ => by
            have h2t : 0 < 2 * t := by positivity
            have hsq : 0 ≤ (t * |(u : ℝ → ℝ) r| - |(v : ℝ → ℝ) r|) ^ 2 := sq_nonneg _
            have h0 : 2 * t * (|(u : ℝ → ℝ) r| * |(v : ℝ → ℝ) r|) ≤
                t ^ 2 * ((u : ℝ → ℝ) r) ^ 2 + ((v : ℝ → ℝ) r) ^ 2 := by
              nlinarith [sq_abs ((u : ℝ → ℝ) r), sq_abs ((v : ℝ → ℝ) r)]
            have hdiv : |(u : ℝ → ℝ) r| * |(v : ℝ → ℝ) r| ≤
                (t ^ 2 * ((u : ℝ → ℝ) r) ^ 2 + ((v : ℝ → ℝ) r) ^ 2) / (2 * t) :=
              (le_div_iff₀ h2t).mpr (by linarith)
            have hrew : (t ^ 2 * ((u : ℝ → ℝ) r) ^ 2 + ((v : ℝ → ℝ) r) ^ 2) / (2 * t) =
                t / 2 * ((u : ℝ → ℝ) r) ^ 2 + 1 / (2 * t) * ((v : ℝ → ℝ) r) ^ 2 := by
              field_simp [ht.ne']
            linarith
        rw [integral_add (hu2.const_mul _) (hv2.const_mul _), integral_const_mul, integral_const_mul] at hle
        have hu_le : ∫ r in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) r) ^ 2 ≤ ‖u‖ ^ 2 := by
          linarith [v_norm_sq_eq u, sq_nonneg ((u : ℝ → ℝ) 0)]
        have hv_le : ∫ r in Set.Ioo (1 : ℝ) 2, ((v : ℝ → ℝ) r) ^ 2 ≤ ‖v‖ ^ 2 := by
          linarith [v_norm_sq_eq v, sq_nonneg ((v : ℝ → ℝ) 0)]
        nlinarith [mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ t / 2),
          mul_le_mul_of_nonneg_left hv_le (by positivity : 0 ≤ 1 / (2 * t))]
      by_cases hu0 : ‖u‖ = 0
      · rw [norm_eq_zero.mp hu0, norm_zero, zero_mul]
        have hae : ((0 : Vrad) : ℝ → ℝ) =ᵐ[μI] 0 := ae_μI_of_ae_μV (Lp.coeFn_zero ℝ 2 μV)
        have : ∫ r in Set.Ioo (1 : ℝ) 2, |((0 : Vrad) : ℝ → ℝ) r| * |(v : ℝ → ℝ) r| = 0 :=
          integral_eq_zero_of_ae (by filter_upwards [hae] with r hr; rw [hr]; simp)
        exact le_of_eq this
      · by_cases hv0 : ‖v‖ = 0
        · rw [norm_eq_zero.mp hv0, norm_zero, mul_zero]
          have hae : ((0 : Vrad) : ℝ → ℝ) =ᵐ[μI] 0 := ae_μI_of_ae_μV (Lp.coeFn_zero ℝ 2 μV)
          have : ∫ r in Set.Ioo (1 : ℝ) 2, |(u : ℝ → ℝ) r| * |((0 : Vrad) : ℝ → ℝ) r| = 0 :=
            integral_eq_zero_of_ae (by filter_upwards [hae] with r hr; rw [hr]; simp)
          exact le_of_eq this
        · have hup : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
          have hvp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
          have h := hAM (‖v‖ / ‖u‖) (by positivity)
          have hsimp : ‖v‖ / ‖u‖ / 2 * ‖u‖ ^ 2 + 1 / (2 * (‖v‖ / ‖u‖)) * ‖v‖ ^ 2 = ‖u‖ * ‖v‖ := by
            field_simp [hup.ne', hvp.ne']; ring
          linarith
    have hint1 := g_mul_g_integrable u v (continuous_pow 3)
    have hint2 : IntegrableOn (fun r => 8 * (|(u : ℝ → ℝ) r| * |(v : ℝ → ℝ) r|)) (Set.Ioo (1 : ℝ) 2) := by
      have h := (L2.integrable_inner (𝕜 := ℝ) u v).mono_measure (Measure.le_add_left le_rfl)
      have h' : IntegrableOn (fun r => |(u : ℝ → ℝ) r| * |(v : ℝ → ℝ) r|) (Set.Ioo (1 : ℝ) 2) := by
        simpa [IntegrableOn, μI, RCLike.inner_apply, conj_trivial, abs_mul, mul_comm] using h.abs
      exact h'.const_mul 8
    calc |∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (u : ℝ → ℝ) r * (v : ℝ → ℝ) r|
        ≤ ∫ r in Set.Ioo (1 : ℝ) 2, |r ^ 3 * (u : ℝ → ℝ) r * (v : ℝ → ℝ) r| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ r in Set.Ioo (1 : ℝ) 2, 8 * (|(u : ℝ → ℝ) r| * |(v : ℝ → ℝ) r|) := by
          refine setIntegral_mono_on hint1.abs hint2 measurableSet_Ioo fun r hr => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by linarith [hr.1]) 3), mul_assoc]
          have hr3 : r ^ 3 ≤ 8 := by
            have hr2 : r ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2]
            nlinarith [hr.1, hr.2]
          exact mul_le_mul_of_nonneg_right hr3 (by positivity)
      _ = 8 * ∫ r in Set.Ioo (1 : ℝ) 2, |(u : ℝ → ℝ) r| * |(v : ℝ → ℝ) r| := integral_const_mul _ _
      _ ≤ 8 * (‖u‖ * ‖v‖) := by linarith
      _ = 8 * ‖u‖ * ‖v‖ := by ring
  have h2 : |∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV v r| ≤
      2 * (2 * (ℓ * (ℓ + 2) : ℝ) + 8) * ‖u‖ * ‖v‖ := by
    have hint := evalV_integrable_prod u v (by fun_prop : Continuous fun r : ℝ => (ℓ * (ℓ + 2) : ℝ) * r + r ^ 3)
    have hc : IntegrableOn (fun _ : ℝ => 2 * (2 * (ℓ * (ℓ + 2) : ℝ) + 8) * ‖u‖ * ‖v‖) (Set.Ioo (1 : ℝ) 2) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    calc |∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV v r|
        ≤ ∫ r in Set.Ioo (1 : ℝ) 2, |((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV v r| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _r in Set.Ioo (1 : ℝ) 2, 2 * (2 * (ℓ * (ℓ + 2) : ℝ) + 8) * ‖u‖ * ‖v‖ := by
          refine setIntegral_mono_on hint.abs hc measurableSet_Ioo fun r hr => ?_
          rw [abs_mul, abs_mul]
          have hr3_nn : 0 ≤ r ^ 3 := pow_nonneg (by linarith [hr.1]) 3
          have hr3_le : r ^ 3 ≤ 8 := by
            have hr2 : r ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2]
            nlinarith [hr.1, hr.2]
          have hw_nn : 0 ≤ (ℓ * (ℓ + 2) : ℝ) * r + r ^ 3 := by
            have : (0 : ℝ) ≤ (ℓ * (ℓ + 2) : ℝ) := by positivity
            nlinarith [hr.1]
          have hw_le : (ℓ * (ℓ + 2) : ℝ) * r + r ^ 3 ≤ 2 * (ℓ * (ℓ + 2) : ℝ) + 8 := by
            have : (0 : ℝ) ≤ (ℓ * (ℓ + 2) : ℝ) := by positivity
            nlinarith [hr.1, hr.2]
          rw [abs_of_nonneg hw_nn]
          have hu_le := evalV_abs_le u (Ioo_subset_Icc_self hr)
          have hv_le := evalV_abs_le v (Ioo_subset_Icc_self hr)
          have hprod_le : |evalV u r| * |evalV v r| ≤ 2 * ‖u‖ * ‖v‖ := by
            calc |evalV u r| * |evalV v r|
                ≤ (√2 * ‖u‖) * (√2 * ‖v‖) :=
                  mul_le_mul hu_le hv_le (abs_nonneg _) (by positivity)
              _ = (√2 * √2) * ‖u‖ * ‖v‖ := by ring
              _ = 2 * ‖u‖ * ‖v‖ := by rw [Real.mul_self_sqrt (by norm_num)]
          calc ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * |evalV u r| * |evalV v r|
              = ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * (|evalV u r| * |evalV v r|) := by ring
            _ ≤ (2 * (ℓ * (ℓ + 2) : ℝ) + 8) * (2 * ‖u‖ * ‖v‖) :=
                mul_le_mul hw_le hprod_le (by positivity) (by positivity)
            _ = 2 * (2 * (ℓ * (ℓ + 2) : ℝ) + 8) * ‖u‖ * ‖v‖ := by ring
      _ = 2 * (2 * (ℓ * (ℓ + 2) : ℝ) + 8) * ‖u‖ * ‖v‖ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
            show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  unfold BFormFun
  exact (abs_add_le _ _).trans (by linarith)

noncomputable def BForm (ℓ : ℕ) : Vrad →L[ℝ] Vrad →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u =>
        { toFun := fun v => BFormFun ℓ u v
          map_add' := fun v₁ v₂ => by
            unfold BFormFun
            have hI : ((v₁ + v₂ : Vrad) : ℝ → ℝ) =ᵐ[μI] (fun r => (v₁ : ℝ → ℝ) r + (v₂ : ℝ → ℝ) r) :=
              ae_μI_of_ae_μV (Lp.coeFn_add v₁ v₂)
            have h1 : ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (u : ℝ → ℝ) r * ((v₁ + v₂ : Vrad) : ℝ → ℝ) r =
                (∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (u : ℝ → ℝ) r * (v₁ : ℝ → ℝ) r) +
                (∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (u : ℝ → ℝ) r * (v₂ : ℝ → ℝ) r) := by
              rw [← integral_add (g_mul_g_integrable u v₁ (continuous_pow 3))
                (g_mul_g_integrable u v₂ (continuous_pow 3))]
              refine integral_congr_ae ?_
              filter_upwards [hI] with r hr
              rw [hr]; ring
            have h2 : ∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV (v₁ + v₂) r =
                (∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV v₁ r) +
                (∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV v₂ r) := by
              rw [← integral_add
                (evalV_integrable_prod u v₁ (by fun_prop))
                (evalV_integrable_prod u v₂ (by fun_prop))]
              refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
              rw [evalV_add v₁ v₂ (Ioo_subset_Icc_self hr)]; ring
            rw [h1, h2]; ring
          map_smul' := fun c v => by
            unfold BFormFun
            have hI : ((c • v : Vrad) : ℝ → ℝ) =ᵐ[μI] (fun r => c * (v : ℝ → ℝ) r) :=
              ae_μI_of_ae_μV (Lp.coeFn_smul c v)
            have h1 : ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (u : ℝ → ℝ) r * ((c • v : Vrad) : ℝ → ℝ) r =
                c * ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (u : ℝ → ℝ) r * (v : ℝ → ℝ) r := by
              rw [← integral_const_mul]
              refine integral_congr_ae ?_
              filter_upwards [hI] with r hr
              rw [hr]; ring
            have h2 : ∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV (c • v) r =
                c * ∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV v r := by
              rw [← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
              rw [evalV_smul c v (Ioo_subset_Icc_self hr)]; ring
            simp only [RingHom.id_apply, smul_eq_mul, h1, h2]; ring }
      map_add' := fun u₁ u₂ => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [BFormFun_symm, BFormFun_symm ℓ u₁ v, BFormFun_symm ℓ u₂ v]
        have hI : ((u₁ + u₂ : Vrad) : ℝ → ℝ) =ᵐ[μI] (fun r => (u₁ : ℝ → ℝ) r + (u₂ : ℝ → ℝ) r) :=
          ae_μI_of_ae_μV (Lp.coeFn_add u₁ u₂)
        unfold BFormFun
        have h1 : ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (v : ℝ → ℝ) r * ((u₁ + u₂ : Vrad) : ℝ → ℝ) r =
            (∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (v : ℝ → ℝ) r * (u₁ : ℝ → ℝ) r) +
            (∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (v : ℝ → ℝ) r * (u₂ : ℝ → ℝ) r) := by
          rw [← integral_add (g_mul_g_integrable v u₁ (continuous_pow 3))
            (g_mul_g_integrable v u₂ (continuous_pow 3))]
          refine integral_congr_ae ?_
          filter_upwards [hI] with r hr; rw [hr]; ring
        have h2 : ∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV v r * evalV (u₁ + u₂) r =
            (∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV v r * evalV u₁ r) +
            (∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV v r * evalV u₂ r) := by
          rw [← integral_add (evalV_integrable_prod v u₁ (by fun_prop))
            (evalV_integrable_prod v u₂ (by fun_prop))]
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          rw [evalV_add u₁ u₂ (Ioo_subset_Icc_self hr)]; ring
        rw [h1, h2]; ring
      map_smul' := fun c u => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [BFormFun_symm, BFormFun_symm ℓ u v]
        have hI : ((c • u : Vrad) : ℝ → ℝ) =ᵐ[μI] (fun r => c * (u : ℝ → ℝ) r) :=
          ae_μI_of_ae_μV (Lp.coeFn_smul c u)
        unfold BFormFun
        have h1 : ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (v : ℝ → ℝ) r * ((c • u : Vrad) : ℝ → ℝ) r =
            c * ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (v : ℝ → ℝ) r * (u : ℝ → ℝ) r := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hI] with r hr; rw [hr]; ring
        have h2 : ∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV v r * evalV (c • u) r =
            c * ∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV v r * evalV u r := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          rw [evalV_smul c u (Ioo_subset_Icc_self hr)]; ring
        rw [h1, h2]; ring }
    (8 + 2 * (2 * (ℓ * (ℓ + 2) : ℝ) + 8))
    (fun u v => by
      simpa [Real.norm_eq_abs] using BFormFun_bound ℓ u v)

lemma BForm_coercive (ℓ : ℕ) : IsCoercive (BForm ℓ) := by
  refine ⟨1 / 4, by norm_num, fun u => ?_⟩
  change (1 / 4 : ℝ) * ‖u‖ * ‖u‖ ≤ BFormFun ℓ u u
  set Ig := ∫ r in Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) r) ^ 2
  set If := ∫ r in Set.Ioo (1 : ℝ) 2, (evalV u r) ^ 2
  have hg_sq : IntegrableOn (fun r => ((u : ℝ → ℝ) r) ^ 2) (Set.Ioo (1 : ℝ) 2) :=
    integrableOn_sq_of_memLp (memLp_μI_of_v u)
  have hf_sq : IntegrableOn (fun r => (evalV u r) ^ 2) (Set.Ioo (1 : ℝ) 2) := by
    have h := evalV_integrable_prod u u (continuous_const (y := (1 : ℝ)))
    simpa [sq, one_mul] using h
  have h1 : Ig ≤ ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (u : ℝ → ℝ) r * (u : ℝ → ℝ) r := by
    refine setIntegral_mono_on hg_sq (g_mul_g_integrable u u (continuous_pow 3)) measurableSet_Ioo fun r hr => ?_
    have hr3 : 1 ≤ r ^ 3 := by
      have hr2 : 1 ≤ r ^ 2 := by nlinarith [hr.1]
      nlinarith [hr.1]
    nlinarith [sq_nonneg ((u : ℝ → ℝ) r)]
  have h2 : If ≤ ∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV u r := by
    refine setIntegral_mono_on hf_sq (evalV_integrable_prod u u (by fun_prop)) measurableSet_Ioo fun r hr => ?_
    have hr3 : 1 ≤ r ^ 3 := by
      have hr2 : 1 ≤ r ^ 2 := by nlinarith [hr.1]
      nlinarith [hr.1]
    have hw : 1 ≤ (ℓ * (ℓ + 2) : ℝ) * r + r ^ 3 := by
      have : (0 : ℝ) ≤ (ℓ * (ℓ + 2) : ℝ) := by positivity
      nlinarith [hr.1]
    nlinarith [sq_nonneg (evalV u r)]
  have ha_sq : ((u : ℝ → ℝ) 0) ^ 2 ≤ 2 * If + 2 * Ig := by
    have hpt : ∀ r ∈ Set.Ioo (1 : ℝ) 2, ((u : ℝ → ℝ) 0) ^ 2 ≤ 2 * (evalV u r) ^ 2 + 2 * Ig := by
      intro r hr
      have hint_le : |∫ s in (1 : ℝ)..r, (u : ℝ → ℝ) s| ≤ √Ig := by
        have h := integral_abs_Ioc_le_sqrt_mul_L2 (memLp_μI_of_v u) le_rfl hr.1.le hr.2.le
        have hsq : √(r - 1) ≤ 1 := by
          calc √(r - 1) ≤ √1 := Real.sqrt_le_sqrt (by linarith [hr.2])
            _ = 1 := Real.sqrt_one
        exact h.trans (by nlinarith [Real.sqrt_nonneg Ig])
      have hsq_int : (∫ s in (1 : ℝ)..r, (u : ℝ → ℝ) s) ^ 2 ≤ Ig := by
        have hnn : 0 ≤ Ig := setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
        have := pow_le_pow_left₀ (abs_nonneg _) hint_le 2
        rwa [sq_abs, Real.sq_sqrt hnn] at this
      have heq : (u : ℝ → ℝ) 0 = evalV u r - ∫ s in (1 : ℝ)..r, (u : ℝ → ℝ) s := by
        unfold evalV; ring
      rw [heq]
      nlinarith [sq_nonneg (evalV u r + ∫ s in (1 : ℝ)..r, (u : ℝ → ℝ) s)]
    have hc1 : IntegrableOn (fun _ : ℝ => ((u : ℝ → ℝ) 0) ^ 2) (Set.Ioo (1 : ℝ) 2) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hc2 : IntegrableOn (fun _ : ℝ => 2 * Ig) (Set.Ioo (1 : ℝ) 2) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hrhs_int : IntegrableOn (fun r => 2 * (evalV u r) ^ 2 + 2 * Ig) (Set.Ioo (1 : ℝ) 2) :=
      (hf_sq.const_mul 2).add hc2
    have hmono := setIntegral_mono_on hc1 hrhs_int measurableSet_Ioo hpt
    rw [integral_add (hf_sq.const_mul 2) hc2, integral_const_mul, setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul, Measure.real, Real.volume_Ioo,
      show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul, one_mul] at hmono
    exact hmono
  have hv := v_norm_sq_eq u
  have hIf_nn : 0 ≤ If := setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
  have hIg_nn : 0 ≤ Ig := setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
  unfold BFormFun
  nlinarith

lemma BForm_lower_Jrad (ℓ : ℕ) (u : Vrad) :
    ((ℓ * (ℓ + 2) : ℝ) / 4 + 1) * ‖Jrad u‖ ^ 2 ≤ BForm ℓ u u := by
  change ((ℓ * (ℓ + 2) : ℝ) / 4 + 1) * ‖Jrad u‖ ^ 2 ≤ BFormFun ℓ u u
  have hJsq : ‖Jrad u‖ ^ 2 = ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (evalV u r) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ r, inner ℝ ((Jrad u : ℝ → ℝ) r) ((Jrad u : ℝ → ℝ) r) ∂μRad =
        ∫ r, (evalV u r) ^ 2 ∂μRad := by
      refine integral_congr_ae ?_
      filter_upwards [Jrad_ae_eq u] with r hr
      rw [hr]; simp [sq]
    rw [hcongr, μRad_integral_eq]
  rw [hJsq]
  unfold BFormFun
  have hfirst_nn : 0 ≤ ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (u : ℝ → ℝ) r * (u : ℝ → ℝ) r := by
    refine setIntegral_nonneg measurableSet_Ioo fun r hr => ?_
    have hr3 : 0 ≤ r ^ 3 := pow_nonneg (by linarith [hr.1]) 3
    have hsq : r ^ 3 * (u : ℝ → ℝ) r * (u : ℝ → ℝ) r = r ^ 3 * ((u : ℝ → ℝ) r) ^ 2 := by ring
    rw [hsq]; positivity
  have hsecond : ((ℓ * (ℓ + 2) : ℝ) / 4 + 1) * ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (evalV u r) ^ 2 ≤
      ∫ r in Set.Ioo (1 : ℝ) 2, ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV u r := by
    rw [← integral_const_mul]
    have hint1 : IntegrableOn (fun r => ((ℓ * (ℓ + 2) : ℝ) / 4 + 1) * (r ^ 3 * (evalV u r) ^ 2)) (Set.Ioo (1 : ℝ) 2) := by
      have h := evalV_integrable_prod u u (continuous_pow 3)
      have h' : IntegrableOn (fun r => r ^ 3 * (evalV u r) ^ 2) (Set.Ioo (1 : ℝ) 2) := by
        simpa [sq, mul_assoc] using h
      exact h'.const_mul _
    refine setIntegral_mono_on hint1 (evalV_integrable_prod u u (by fun_prop)) measurableSet_Ioo fun r hr => ?_
    have hr2 : r ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2]
    have hcoeff : ((ℓ * (ℓ + 2) : ℝ) / 4 + 1) * r ^ 3 ≤ (ℓ * (ℓ + 2) : ℝ) * r + r ^ 3 := by
      have hℓ : (0 : ℝ) ≤ (ℓ * (ℓ + 2) : ℝ) := by positivity
      have hr3 : r ^ 3 / 4 ≤ r := by nlinarith [hr.1, hr.2]
      nlinarith
    have hsq : 0 ≤ (evalV u r) ^ 2 := sq_nonneg _
    have hl : ((ℓ * (ℓ + 2) : ℝ) / 4 + 1) * (r ^ 3 * (evalV u r) ^ 2) =
        (((ℓ * (ℓ + 2) : ℝ) / 4 + 1) * r ^ 3) * (evalV u r) ^ 2 := by ring
    have hr' : ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV u r =
        ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * (evalV u r) ^ 2 := by ring
    rw [hl, hr']
    exact mul_le_mul_of_nonneg_right hcoeff hsq
  linarith

noncomputable def LaxOp (ℓ : ℕ) : Vrad ≃L[ℝ] Vrad :=
  (BForm_coercive ℓ).continuousLinearEquivOfBilin

noncomputable def SolOp (ℓ : ℕ) : Hrad →L[ℝ] Vrad :=
  (LaxOp ℓ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint Jrad)

noncomputable def ResOp (ℓ : ℕ) : Hrad →L[ℝ] Hrad :=
  Jrad.comp (SolOp ℓ)

lemma BForm_SolOp (ℓ : ℕ) (f : Hrad) (v : Vrad) :
    BForm ℓ (SolOp ℓ f) v = inner ℝ f (Jrad v) := by
  have h1 : inner ℝ (LaxOp ℓ (SolOp ℓ f)) v = BForm ℓ (SolOp ℓ f) v :=
    (BForm_coercive ℓ).continuousLinearEquivOfBilin_apply (SolOp ℓ f) v
  rw [← h1]
  have h2 : LaxOp ℓ (SolOp ℓ f) = ContinuousLinearMap.adjoint Jrad f := by
    simp [SolOp]
  rw [h2, ContinuousLinearMap.adjoint_inner_left]

lemma isCompactOperator_ResOp (ℓ : ℕ) : IsCompactOperator (ResOp ℓ) :=
  isCompactOperator_Jrad.comp_clm (SolOp ℓ)

lemma isSymmetric_ResOp (ℓ : ℕ) : (ResOp ℓ : Hrad →ₗ[ℝ] Hrad).IsSymmetric := by
  intro f g
  calc inner ℝ (ResOp ℓ f) g
      = inner ℝ g (Jrad (SolOp ℓ f)) := real_inner_comm _ _
    _ = BForm ℓ (SolOp ℓ g) (SolOp ℓ f) := (BForm_SolOp ℓ g (SolOp ℓ f)).symm
    _ = BForm ℓ (SolOp ℓ f) (SolOp ℓ g) := BFormFun_symm ℓ _ _
    _ = inner ℝ f (Jrad (SolOp ℓ g)) := BForm_SolOp ℓ f (SolOp ℓ g)
    _ = inner ℝ f (ResOp ℓ g) := rfl

lemma ResOp_inner_self_pos (ℓ : ℕ) {f : Hrad} (hf : f ≠ 0) :
    0 < inner ℝ f (ResOp ℓ f) := by
  have h1 : inner ℝ f (ResOp ℓ f) = BForm ℓ (SolOp ℓ f) (SolOp ℓ f) :=
    (BForm_SolOp ℓ f (SolOp ℓ f)).symm
  rw [h1]
  rcases BForm_coercive ℓ with ⟨C, hCpos, hC⟩
  have hne : SolOp ℓ f ≠ 0 := by
    intro h0
    apply hf
    refine Jrad_dense_orthog fun v => ?_
    rw [← BForm_SolOp ℓ f v, h0, map_zero, zero_apply]
  have hnorm_pos : 0 < ‖SolOp ℓ f‖ := norm_pos_iff.mpr hne
  exact lt_of_lt_of_le (by positivity : 0 < C * ‖SolOp ℓ f‖ * ‖SolOp ℓ f‖) (hC (SolOp ℓ f))

lemma ResOp_hasEigenvalue_bounds (ℓ : ℕ) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ) :
    0 < μ ∧ μ ≤ 1 / ((ℓ * (ℓ + 2) : ℝ) / 4 + 1) := by
  obtain ⟨f, hf_mem, hf_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hf_mem
  have hpos : 0 < inner ℝ f (ResOp ℓ f) := ResOp_inner_self_pos ℓ hf_ne
  have hfn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf_ne)
  have hinner : inner ℝ f (ResOp ℓ f) = μ * ‖f‖ ^ 2 := by
    change inner ℝ f ((ResOp ℓ : Hrad →ₗ[ℝ] Hrad) f) = _
    rw [hf_mem, inner_smul_right, real_inner_self_eq_norm_sq]
  have hμpos : 0 < μ := by nlinarith
  refine ⟨hμpos, ?_⟩
  have hlow := BForm_lower_Jrad ℓ (SolOp ℓ f)
  have hJu : Jrad (SolOp ℓ f) = μ • f := hf_mem
  rw [hJu, norm_smul, Real.norm_eq_abs, abs_of_pos hμpos, mul_pow,
    BForm_SolOp ℓ f (SolOp ℓ f)] at hlow
  have hlow' : ((ℓ * (ℓ + 2) : ℝ) / 4 + 1) * (μ ^ 2 * ‖f‖ ^ 2) ≤ μ * ‖f‖ ^ 2 := by
    have hinner' : inner ℝ f (Jrad (SolOp ℓ f)) = μ * ‖f‖ ^ 2 := hinner
    linarith
  have hden : 0 < (ℓ * (ℓ + 2) : ℝ) / 4 + 1 := by positivity
  rw [le_div_iff₀ hden]
  nlinarith

lemma ResOp_finite_eigvals_ge (ℓ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Set.Finite {μ : ℝ | δ ≤ μ ∧ Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ} := by
  by_contra hinf
  have : Infinite {μ : ℝ // δ ≤ μ ∧ Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ} :=
    Set.infinite_coe_iff.mpr hinf
  let σ := Infinite.natEmbedding
    {μ : ℝ // δ ≤ μ ∧ Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ}
  have hσ_inj : Function.Injective σ := σ.injective
  have hex : ∀ n : ℕ, ∃ e : Hrad, ResOp ℓ e = (σ n).1 • e ∧ ‖e‖ = 1 := by
    intro n
    obtain ⟨v, hv_mem, hv_ne⟩ := (σ n).2.2.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [map_smul]
      change ‖v‖⁻¹ • (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) v = _
      rw [hv_mem, smul_comm]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  choose e he_eig he_norm using hex

  have hdist : ∀ m n : ℕ, m ≠ n → δ ≤ dist (ResOp ℓ (e m)) (ResOp ℓ (e n)) := by
    intro m n hmn
    have hσne : (σ m).1 ≠ (σ n).1 := fun h => hmn (hσ_inj (Subtype.ext h))
    have horth : inner ℝ (e m) (e n) = 0 := by
      have hsym := isSymmetric_ResOp ℓ (e m) (e n)
      change inner ℝ (ResOp ℓ (e m)) (e n) = inner ℝ (e m) (ResOp ℓ (e n)) at hsym
      rw [he_eig m, he_eig n, inner_smul_left, inner_smul_right] at hsym
      simp only [conj_trivial] at hsym
      have hmul : ((σ m).1 - (σ n).1) * inner ℝ (e m) (e n) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hσne)
    rw [dist_eq_norm, he_eig m, he_eig n]
    have hsq : ‖(σ m).1 • e m - (σ n).1 • e n‖ ^ 2 = (σ m).1 ^ 2 + (σ n).1 ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, he_norm m, he_norm n, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        inner_smul_left, inner_smul_right, horth]
      simp
    have hge : δ ^ 2 ≤ ‖(σ m).1 • e m - (σ n).1 • e n‖ ^ 2 := by
      rw [hsq]
      have hm := (σ m).2.1
      have hn := (σ n).2.1
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hge
    rwa [Real.sqrt_sq hδ.le, Real.sqrt_sq (norm_nonneg _)] at hsqrt

  have hcomp : IsCompact (closure (ResOp ℓ '' Metric.closedBall (0 : Hrad) 1)) :=
    (isCompactOperator_ResOp ℓ).isCompact_closure_image_closedBall 1
  have hmem : ∀ n : ℕ, ResOp ℓ (e n) ∈ closure (ResOp ℓ '' Metric.closedBall (0 : Hrad) 1) := by
    intro n
    refine subset_closure ⟨e n, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, he_norm n]
  obtain ⟨x, _, φ, hφ_mono, hφ_tendsto⟩ := hcomp.tendsto_subseq hmem
  have hcauchy : CauchySeq (fun n => ResOp ℓ (e (φ n))) := hφ_tendsto.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := (hφ_mono (Nat.lt_succ_self N)).ne
  linarith [hdist (φ N) (φ (N + 1)) hne]

lemma not_finiteDimensional_Hrad : ¬ FiniteDimensional ℝ Hrad := by
  intro hfin
  let M := Module.finrank ℝ Hrad + 1
  let I (k : Fin M) : Set ℝ := Set.Ioo (1 + (k.val : ℝ) / (M : ℝ)) (1 + ((k.val : ℝ) + 1) / (M : ℝ))
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hI_meas : ∀ k : Fin M, MeasurableSet (I k) := fun _ => measurableSet_Ioo
  have hI_sub : ∀ k : Fin M, I k ⊆ Set.Ioo (1 : ℝ) 2 := by
    intro k r hr
    have hk_lt : (k.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast k.isLt
    have hdiv_le : ((k.val : ℝ) + 1) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hk_lt
    exact ⟨by linarith [hr.1, show (0 : ℝ) ≤ (k.val : ℝ) / (M : ℝ) by positivity], by linarith [hr.2]⟩
  have hI_disj : ∀ k₁ k₂ : Fin M, k₁ ≠ k₂ → Disjoint (I k₁) (I k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro r h1 h2
    have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have : ((k₁.val : ℝ) + 1) / (M : ℝ) ≤ (k₂.val : ℝ) / (M : ℝ) := by
        rw [div_le_div_iff_of_pos_right hMpos]; exact_mod_cast hlt
      linarith [h1.2, h2.1]
    · have : ((k₂.val : ℝ) + 1) / (M : ℝ) ≤ (k₁.val : ℝ) / (M : ℝ) := by
        rw [div_le_div_iff_of_pos_right hMpos]; exact_mod_cast hgt
      linarith [h2.2, h1.1]
  have hmem : ∀ k : Fin M, MemLp ((I k).indicator (fun _ : ℝ => (1 : ℝ))) 2 μRad := fun k =>
    MemLp.of_bound (aestronglyMeasurable_const.indicator (hI_meas k)) 1
      (Filter.Eventually.of_forall fun r => by
        by_cases hr : r ∈ I k <;> simp [hr])
  let v : Fin M → Hrad := fun k => (hmem k).toLp _
  have hv_ne : ∀ k : Fin M, v k ≠ 0 := by
    intro k h0
    have hnorm0 : ‖v k‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def] at hnorm0
    have hcongr : ∫ r, inner ℝ ((v k : ℝ → ℝ) r) ((v k : ℝ → ℝ) r) ∂μRad =
        ∫ r in I k, r ^ 3 := by
      have h1 : ∫ r, inner ℝ ((v k : ℝ → ℝ) r) ((v k : ℝ → ℝ) r) ∂μRad =
          ∫ r, (I k).indicator (fun _ => (1 : ℝ)) r ∂μRad := by
        refine integral_congr_ae ?_
        filter_upwards [(hmem k).coeFn_toLp] with r hr
        rw [hr]
        by_cases h : r ∈ I k <;> simp [h]
      rw [h1, μRad_integral_eq]
      have h2 : ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (I k).indicator (fun _ => (1 : ℝ)) r =
          ∫ r in Set.Ioo (1 : ℝ) 2, (I k).indicator (fun r => r ^ 3) r := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
        by_cases h : r ∈ I k <;> simp [h]
      rw [h2, setIntegral_indicator (hI_meas k), Set.inter_eq_right.mpr (hI_sub k)]
    rw [hcongr] at hnorm0
    have hpos : (1 / (M : ℝ)) ≤ ∫ r in I k, r ^ 3 := by
      have hint1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (I k) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hint2 : IntegrableOn (fun r : ℝ => r ^ 3) (I k) :=
        ((continuous_pow 3).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          ((hI_sub k).trans Ioo_subset_Icc_self)
      have hmono := setIntegral_mono_on hint1 hint2 (hI_meas k) fun r hr => by
        have hr1 : 1 < r := (hI_sub k hr).1
        have hr2 : 1 ≤ r ^ 2 := by nlinarith
        nlinarith
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo] at hmono
      have hlen : 1 + ((k.val : ℝ) + 1) / (M : ℝ) - (1 + (k.val : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by ring
      rw [hlen, ENNReal.toReal_ofReal (by positivity)] at hmono
      exact hmono
    linarith [show (0 : ℝ) < 1 / (M : ℝ) by positivity]
  have hv_orth : ∀ k₁ k₂ : Fin M, k₁ ≠ k₂ → inner ℝ (v k₁) (v k₂) = 0 := by
    intro k₁ k₂ hne
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(hmem k₁).coeFn_toLp, (hmem k₂).coeFn_toLp] with r hr1 hr2
    rw [hr1, hr2]
    by_cases h1 : r ∈ I k₁
    · have h2 : r ∉ I k₂ := Set.disjoint_left.mp (hI_disj k₁ k₂ hne) h1
      simp [h1, h2]
    · simp [h1]
  have hv_linind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := congr_arg (fun x => inner ℝ (v k) x) hc
    rw [inner_zero_right, inner_sum] at h0
    have hterm : ∑ j : Fin M, inner ℝ (v k) (c j • v j) = c k * ‖v k‖ ^ 2 := by
      have h1 : ∀ j : Fin M, inner ℝ (v k) (c j • v j) = if j = k then c k * ‖v k‖ ^ 2 else 0 := by
        intro j
        rw [inner_smul_right]
        by_cases hjk : j = k
        · subst hjk; rw [if_pos rfl, real_inner_self_eq_norm_sq]
        · rw [if_neg hjk, hv_orth k j (Ne.symm hjk), mul_zero]
      simp_rw [h1]
      simp
    rw [hterm] at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hv_ne k)))
  have hcard := hv_linind.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

abbrev RadEigSub (ℓ : ℕ) :=
  {μ : ℝ // Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ}

noncomputable instance instFiniteDimensional_radEigenspace (ℓ : ℕ) (μ : RadEigSub ℓ) :
    FiniteDimensional ℝ (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ.1) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_ResOp ℓ) μ.1
    (ResOp_hasEigenvalue_bounds ℓ μ.2).1.ne'

abbrev RadEigIdx (ℓ : ℕ) :=
  Σ μ : RadEigSub ℓ, Fin (Module.finrank ℝ (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ.1))

lemma countable_RadEigSub (ℓ : ℕ) : Countable (RadEigSub ℓ) := by
  have hunion : {μ : ℝ | Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ} =
      ⋃ n : ℕ, {μ : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ μ ∧
        Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hμ
      have hpos := (ResOp_hasEigenvalue_bounds ℓ hμ).1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact ⟨n, hn.le, hμ⟩
    · rintro ⟨_, _, hμ⟩; exact hμ
  have hcount : Set.Countable {μ : ℝ | Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ} := by
    rw [hunion]
    exact Set.countable_iUnion fun n => (ResOp_finite_eigvals_ge ℓ (by positivity)).countable
  exact Set.countable_coe_iff.mpr hcount

instance instCountable_RadEigIdx (ℓ : ℕ) : Countable (RadEigIdx ℓ) :=
  haveI := countable_RadEigSub ℓ
  inferInstance

lemma infinite_RadEigIdx (ℓ : ℕ) : Infinite (RadEigIdx ℓ) := by
  by_contra hnot
  rw [not_infinite_iff_finite] at hnot
  have : Finite (RadEigIdx ℓ) := hnot
  let b : RadEigIdx ℓ → Hrad := fun idx =>
    ((stdOrthonormalBasis ℝ (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) idx.1.1) idx.2) : Hrad)
  let S : Submodule ℝ Hrad := Submodule.span ℝ (Set.range b)
  have hS_fin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  have hS_closed : IsClosed (S : Set Hrad) := Submodule.closed_of_finiteDimensional S
  have hS_compl : Sᗮ = ⊥ := by
    have hle : (⨆ μ : ℝ, Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ) ≤ S := by
      refine iSup_le fun μ => ?_
      by_cases hμ : Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ
      · intro v hv
        let μsub : RadEigSub ℓ := ⟨μ, hμ⟩
        have : FiniteDimensional ℝ (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μsub.1) :=
          instFiniteDimensional_radEigenspace ℓ μsub
        let B := stdOrthonormalBasis ℝ (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μsub.1)
        have hrepr := B.sum_repr ⟨v, hv⟩
        have hval := congr_arg Subtype.val hrepr
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
        rw [← hval]
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact ⟨⟨μsub, k⟩, rfl⟩
      · rw [Module.End.hasEigenvalue_iff, not_ne_iff] at hμ
        rw [hμ]; exact bot_le
    have hbot : (⨆ μ : ℝ, Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
        (isCompactOperator_ResOp ℓ) (isSymmetric_ResOp ℓ)
    exact eq_bot_iff.mpr ((Submodule.orthogonal_le hle).trans hbot.le)
  have hS_top : S = ⊤ := by
    have : CompleteSpace S := hS_closed.completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal S, hS_compl, Submodule.bot_orthogonal_eq_top]
  have hfin_H : FiniteDimensional ℝ Hrad := by
    have e := LinearEquiv.ofTop S hS_top
    exact Module.Finite.equiv e
  exact not_finiteDimensional_Hrad hfin_H

noncomputable def radEigEquiv (ℓ : ℕ) : ℕ ≃ RadEigIdx ℓ :=
  haveI : Infinite (RadEigIdx ℓ) := infinite_RadEigIdx ℓ
  Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := RadEigIdx ℓ))

noncomputable def radResEigval (ℓ m : ℕ) : ℝ := (radEigEquiv ℓ m).1.1

noncomputable def radEigval (ℓ m : ℕ) : ℝ := 1 / radResEigval ℓ m - 1

noncomputable def radEigVec (ℓ : ℕ) (idx : RadEigIdx ℓ) : Hrad :=
  (stdOrthonormalBasis ℝ (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) idx.1.1) idx.2 : Hrad)

noncomputable def radEigLp (ℓ m : ℕ) : Hrad :=
  radEigVec ℓ (radEigEquiv ℓ m)

lemma radResEigval_bounds (ℓ m : ℕ) :
    0 < radResEigval ℓ m ∧ radResEigval ℓ m ≤ 1 / ((ℓ * (ℓ + 2) : ℝ) / 4 + 1) :=
  ResOp_hasEigenvalue_bounds ℓ (radEigEquiv ℓ m).1.2

lemma radEigval_ge (ℓ m : ℕ) : (ℓ * (ℓ + 2) : ℝ) / 4 ≤ radEigval ℓ m := by
  have hb := radResEigval_bounds ℓ m
  have hden : 0 < (ℓ * (ℓ + 2) : ℝ) / 4 + 1 := by positivity
  have h1 : (ℓ * (ℓ + 2) : ℝ) / 4 + 1 ≤ 1 / radResEigval ℓ m := by
    rw [le_div_iff₀ hb.1]
    have h2 := (le_div_iff₀ hden).mp hb.2
    linarith
  unfold radEigval; linarith

lemma radEigLp_eig (ℓ m : ℕ) : ResOp ℓ (radEigLp ℓ m) = radResEigval ℓ m • radEigLp ℓ m := by
  have hmem := (stdOrthonormalBasis ℝ
    (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) (radEigEquiv ℓ m).1.1)
    (radEigEquiv ℓ m).2).2
  rw [Module.End.mem_eigenspace_iff] at hmem
  exact hmem

lemma radEigLp_orthonormal (ℓ : ℕ) : Orthonormal ℝ (radEigLp ℓ) := by
  refine ⟨fun m => ?_, fun m₁ m₂ hne => ?_⟩
  · exact (stdOrthonormalBasis ℝ
      (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) (radEigEquiv ℓ m).1.1)).orthonormal.1 _
  · by_cases hμ : (radEigEquiv ℓ m₁).1 = (radEigEquiv ℓ m₂).1
    · rcases e1_eq : radEigEquiv ℓ m₁ with ⟨μ₁, k₁⟩
      rcases e2_eq : radEigEquiv ℓ m₂ with ⟨μ₂, k₂⟩
      have hμ' : μ₁ = μ₂ := by simp [e1_eq, e2_eq] at hμ; exact hμ
      subst hμ'
      have hk_ne : k₁ ≠ k₂ := by
        intro hk; subst hk; apply hne; apply (radEigEquiv ℓ).injective; rw [e1_eq, e2_eq]
      have h1 : radEigLp ℓ m₁ = radEigVec ℓ ⟨μ₁, k₁⟩ := by unfold radEigLp; rw [e1_eq]
      have h2 : radEigLp ℓ m₂ = radEigVec ℓ ⟨μ₁, k₂⟩ := by unfold radEigLp; rw [e2_eq]
      rw [h1, h2]
      exact (stdOrthonormalBasis ℝ
        (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ₁.1)).orthonormal.2 hk_ne
    · have hμ_val : radResEigval ℓ m₁ ≠ radResEigval ℓ m₂ := fun h => hμ (Subtype.ext h)
      have hsym := isSymmetric_ResOp ℓ (radEigLp ℓ m₁) (radEigLp ℓ m₂)
      change inner ℝ (ResOp ℓ (radEigLp ℓ m₁)) (radEigLp ℓ m₂) =
        inner ℝ (radEigLp ℓ m₁) (ResOp ℓ (radEigLp ℓ m₂)) at hsym
      rw [radEigLp_eig ℓ m₁, radEigLp_eig ℓ m₂, inner_smul_left, inner_smul_right] at hsym
      simp only [conj_trivial] at hsym
      have hmul : (radResEigval ℓ m₁ - radResEigval ℓ m₂) * inner ℝ (radEigLp ℓ m₁) (radEigLp ℓ m₂) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hμ_val)

lemma radEigLp_total (ℓ : ℕ) {f : Hrad} (hf : ∀ m : ℕ, inner ℝ f (radEigLp ℓ m) = 0) : f = 0 := by
  have hmem : f ∈ (⨆ μ : ℝ, Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hle : (⨆ μ : ℝ, Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ) ≤
        Submodule.span ℝ (Set.range (radEigLp ℓ)) := by
      refine iSup_le fun μ => ?_
      by_cases hμ : Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ
      · intro w hw
        let μsub : RadEigSub ℓ := ⟨μ, hμ⟩
        have : FiniteDimensional ℝ (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μsub.1) :=
          instFiniteDimensional_radEigenspace ℓ μsub
        let B := stdOrthonormalBasis ℝ (Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μsub.1)
        have hrepr := congr_arg Subtype.val (B.sum_repr ⟨w, hw⟩)
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hrepr
        rw [← hrepr]
        refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine ⟨(radEigEquiv ℓ).symm ⟨μsub, k⟩, ?_⟩
        unfold radEigLp
        rw [Equiv.apply_symm_apply]; rfl
      · rw [Module.End.hasEigenvalue_iff, not_ne_iff] at hμ
        rw [hμ]; exact bot_le
    have hspan_mem : v ∈ Submodule.span ℝ (Set.range (radEigLp ℓ)) := hle hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan_mem
    · rintro _ ⟨m, rfl⟩; rw [real_inner_comm]; exact hf m
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  have hbot : (⨆ μ : ℝ, Module.End.eigenspace (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (isCompactOperator_ResOp ℓ) (isSymmetric_ResOp ℓ)
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

lemma radEigval_finite_le (ℓ : ℕ) (M : ℝ) : Set.Finite {m : ℕ | radEigval ℓ m ≤ M} := by
  let δ : ℝ := 1 / (max M 0 + 1)
  have hδ : 0 < δ := by positivity
  have hfin_μ : Set.Finite {μ : ℝ | δ ≤ μ ∧ Module.End.HasEigenvalue (ResOp ℓ : Hrad →ₗ[ℝ] Hrad) μ} :=
    ResOp_finite_eigvals_ge ℓ hδ
  let S_idx : Set (RadEigIdx ℓ) := {idx | δ ≤ idx.1.1}
  have hfin_sub : Set.Finite {μ : RadEigSub ℓ | δ ≤ μ.1} :=
    (hfin_μ.preimage Subtype.val_injective.injOn).subset fun μ hμ => ⟨hμ, μ.2⟩
  have hfin_idx : Set.Finite S_idx := by
    have heq : S_idx = ⋃ μ ∈ {μ : RadEigSub ℓ | δ ≤ μ.1},
        (fun k => (⟨μ, k⟩ : RadEigIdx ℓ)) '' Set.univ := by
      ext ⟨μ, k⟩
      simp [S_idx]
    rw [heq]
    exact hfin_sub.biUnion fun μ _ => (Set.finite_univ.image _)
  have hsub : {m : ℕ | radEigval ℓ m ≤ M} ⊆ (radEigEquiv ℓ) ⁻¹' S_idx := by
    intro m hm
    have hμpos := (radResEigval_bounds ℓ m).1
    have hleM : 1 / radResEigval ℓ m - 1 ≤ max M 0 := le_trans hm (le_max_left M 0)
    have h1 : 1 / radResEigval ℓ m ≤ max M 0 + 1 := by linarith
    have h2 : 1 ≤ (max M 0 + 1) * radResEigval ℓ m := (div_le_iff₀ hμpos).mp h1
    change δ ≤ radResEigval ℓ m
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < max M 0 + 1)]
    linarith
  exact (hfin_idx.preimage (radEigEquiv ℓ).injective.injOn).subset hsub

lemma exists_radEigval_ge (ℓ : ℕ) (M : ℝ) : ∃ m : ℕ, M ≤ radEigval ℓ m := by
  by_contra hall
  push Not at hall
  have huniv : {m : ℕ | radEigval ℓ m ≤ M} = Set.univ := by
    ext m; simp [(hall m).le]
  have hfin := radEigval_finite_le ℓ M
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

noncomputable def radEigfun (ℓ m : ℕ) (r : ℝ) : ℝ :=
  (radResEigval ℓ m)⁻¹ * evalV (SolOp ℓ (radEigLp ℓ m)) r

lemma radEigfun_ae_eq (ℓ m : ℕ) : (radEigLp ℓ m : ℝ → ℝ) =ᵐ[μRad] radEigfun ℓ m := by
  have hμpos := (radResEigval_bounds ℓ m).1
  have heig : Jrad (SolOp ℓ (radEigLp ℓ m)) = radResEigval ℓ m • radEigLp ℓ m := radEigLp_eig ℓ m
  have h1 : radEigLp ℓ m = (radResEigval ℓ m)⁻¹ • Jrad (SolOp ℓ (radEigLp ℓ m)) := by
    rw [heig, smul_smul, inv_mul_cancel₀ hμpos.ne', one_smul]
  have h2 : (radEigLp ℓ m : ℝ → ℝ) =ᵐ[μRad]
      fun r => (radResEigval ℓ m)⁻¹ * (Jrad (SolOp ℓ (radEigLp ℓ m)) : ℝ → ℝ) r := by
    conv_lhs => rw [h1]
    exact Lp.coeFn_smul _ _
  filter_upwards [h2, Jrad_ae_eq (SolOp ℓ (radEigLp ℓ m))] with r hr1 hr2
  rw [hr1, hr2]; rfl

lemma radEigfun_continuousOn (ℓ m : ℕ) : ContinuousOn (radEigfun ℓ m) (Set.Icc (1 : ℝ) 2) := by
  have h1 : ContinuousOn (evalV (SolOp ℓ (radEigLp ℓ m))) (Set.Icc (1 : ℝ) 2) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (toBCF (SolOp ℓ (radEigLp ℓ m))).continuous
  exact continuousOn_const.mul h1

lemma radEigfun_norm_sq (ℓ m : ℕ) :
    ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (radEigfun ℓ m r) ^ 2 = 1 := by
  have hnorm : ‖radEigLp ℓ m‖ = 1 := (radEigLp_orthonormal ℓ).1 m
  calc ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (radEigfun ℓ m r) ^ 2
      = ∫ r, (radEigfun ℓ m r) ^ 2 ∂μRad := μRad_integral_eq.symm
    _ = ∫ r, inner ℝ ((radEigLp ℓ m : ℝ → ℝ) r) ((radEigLp ℓ m : ℝ → ℝ) r) ∂μRad := by
        refine integral_congr_ae ?_
        filter_upwards [radEigfun_ae_eq ℓ m] with r hr
        rw [hr]; simp [sq]
    _ = inner ℝ (radEigLp ℓ m) (radEigLp ℓ m) := (L2.inner_def _ _).symm
    _ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]

lemma radEigfun_classical (ℓ m : ℕ) :
    ContDiffOn ℝ 2 (radEigfun ℓ m) (Set.Icc (1 : ℝ) 2) ∧
    (∀ r ∈ Set.Icc (1 : ℝ) 2,
      HasDerivWithinAt (radEigfun ℓ m)
        ((∫ s in (1 : ℝ)..r, ((ℓ * (ℓ + 2) : ℝ) * s - radEigval ℓ m * s ^ 3) * radEigfun ℓ m s) / r ^ 3)
        (Set.Icc (1 : ℝ) 2) r) ∧
    (∀ r ∈ Set.Ioo (1 : ℝ) 2,
      HasDerivAt (radEigfun ℓ m)
        ((∫ s in (1 : ℝ)..r, ((ℓ * (ℓ + 2) : ℝ) * s - radEigval ℓ m * s ^ 3) * radEigfun ℓ m s) / r ^ 3) r) ∧
    (∫ s in (1 : ℝ)..2, ((ℓ * (ℓ + 2) : ℝ) * s - radEigval ℓ m * s ^ 3) * radEigfun ℓ m s) = 0 := by
  set μ := radResEigval ℓ m
  set lam := radEigval ℓ m
  set u := SolOp ℓ (radEigLp ℓ m)
  set R := radEigfun ℓ m
  have hμpos : 0 < μ := (radResEigval_bounds ℓ m).1
  have hμinv : μ⁻¹ = lam + 1 := by simp only [lam, radEigval]; ring
  set Q : ℝ → ℝ := fun s => ((ℓ * (ℓ + 2) : ℝ) * s - lam * s ^ 3) * R s
  set W : ℝ → ℝ := fun r => ∫ s in (1 : ℝ)..r, Q s
  have hQ_cont : ContinuousOn Q (Set.Icc (1 : ℝ) 2) :=
    ((Continuous.continuousOn (by fun_prop)).mul (radEigfun_continuousOn ℓ m))

  have hweak : ∀ v : Vrad,
      (∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) r) * (v : ℝ → ℝ) r) +
      (∫ r in Set.Ioo (1 : ℝ) 2, Q r * evalV v r) = 0 := by
    intro v
    have hB := BForm_SolOp ℓ (radEigLp ℓ m) v
    change BFormFun ℓ u v = inner ℝ (radEigLp ℓ m) (Jrad v) at hB
    have hRhs : inner ℝ (radEigLp ℓ m) (Jrad v) =
        ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (R r * evalV v r) := by
      rw [L2.inner_def]
      have hcongr : ∫ r, inner ℝ ((radEigLp ℓ m : ℝ → ℝ) r) ((Jrad v : ℝ → ℝ) r) ∂μRad =
          ∫ r, R r * evalV v r ∂μRad := by
        refine integral_congr_ae ?_
        filter_upwards [radEigfun_ae_eq ℓ m, Jrad_ae_eq v] with r hr1 hr2
        rw [hr1, hr2]; simp [R, RCLike.inner_apply, mul_comm]
      rw [hcongr, μRad_integral_eq]
    rw [hRhs] at hB

    have hmul := congr_arg (fun t => μ⁻¹ * t) hB
    dsimp only [BFormFun] at hmul
    rw [mul_add, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul] at hmul
    have hterm1 : ∫ r in Set.Ioo (1 : ℝ) 2, μ⁻¹ * (r ^ 3 * (u : ℝ → ℝ) r * (v : ℝ → ℝ) r) =
        ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) r) * (v : ℝ → ℝ) r :=
      setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    have hterm2 : (∫ r in Set.Ioo (1 : ℝ) 2, μ⁻¹ * (((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV v r)) -
        (∫ r in Set.Ioo (1 : ℝ) 2, μ⁻¹ * (r ^ 3 * (R r * evalV v r))) =
        ∫ r in Set.Ioo (1 : ℝ) 2, Q r * evalV v r := by
      rw [← integral_sub
        ((evalV_integrable_prod u v (by fun_prop)).const_mul μ⁻¹)
        (((evalV_integrable_prod u v (continuous_pow 3)).const_mul μ⁻¹).const_mul μ⁻¹ |>.congr
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _; simp only [R, u, μ, radEigfun]; ring))]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
      have hRu : μ⁻¹ * evalV u r = R r := rfl
      calc μ⁻¹ * (((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * evalV u r * evalV v r) -
            μ⁻¹ * (r ^ 3 * (R r * evalV v r))
          = ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * (μ⁻¹ * evalV u r) * evalV v r -
            (lam + 1) * r ^ 3 * R r * evalV v r := by rw [← hμinv]; ring
        _ = ((ℓ * (ℓ + 2) : ℝ) * r + r ^ 3) * R r * evalV v r -
            (lam + 1) * r ^ 3 * R r * evalV v r := by rw [hRu]
        _ = Q r * evalV v r := by simp only [Q]; ring
    rw [hterm1] at hmul
    linarith

  have hW2 : W 2 = 0 := by
    let v1 : Vrad := mkV 1 (fun _ => 0) (memLp_const 0)
    have hv1_ae : (v1 : ℝ → ℝ) =ᵐ[μI] 0 := mkV_ae_Ioo 1 (fun _ => 0) (memLp_const 0)
    have hv1_eval : ∀ r ∈ Set.Icc (1 : ℝ) 2, evalV v1 r = 1 := by
      intro r hr
      unfold evalV
      rw [mkV_zero]
      have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (1 : ℝ) r → (v1 : ℝ → ℝ) s = 0 := by
        have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hv1_ae
        have h2 : ∀ᵐ s ∂volume, s ≠ (2 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [h1, h2] with s hs1 hs2 hsr
        rw [Set.uIoc_of_le hr.1] at hsr
        exact hs1 ⟨hsr.1, lt_of_le_of_ne (le_trans hsr.2 hr.2) hs2⟩
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero, add_zero]
    have h0 := hweak v1
    have hfirst0 : ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) r) * (v1 : ℝ → ℝ) r = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv1_ae] with r hr; simp [hr]
    rw [hfirst0, zero_add] at h0
    have hsec : ∫ r in Set.Ioo (1 : ℝ) 2, Q r * evalV v1 r = W 2 := by
      have h1 : ∫ r in Set.Ioo (1 : ℝ) 2, Q r * evalV v1 r = ∫ r in Set.Ioo (1 : ℝ) 2, Q r :=
        setIntegral_congr_fun measurableSet_Ioo fun r hr => by rw [hv1_eval r (Ioo_subset_Icc_self hr), mul_one]
      rw [h1, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    rw [hsec] at h0
    exact h0

  have hfubini : ∀ (g : ℝ → ℝ) (hg : MemLp g 2 μI),
      ∫ r in Set.Ioo (1 : ℝ) 2, Q r * (∫ s in (1 : ℝ)..r, g s) =
      -(∫ s in Set.Ioo (1 : ℝ) 2, W s * g s) := by
    intro g hg
    have hg_int : IntegrableOn g (Set.Ioo (1 : ℝ) 2) := hg.integrable one_le_two
    have hQ_int : IntegrableOn Q (Set.Ioo (1 : ℝ) 2) :=
      (hQ_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    let T : Set (ℝ × ℝ) := {p | p.2 < p.1}
    have hT_meas : MeasurableSet T := (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hF_int : Integrable (fun p : ℝ × ℝ => T.indicator (fun p => Q p.1 * g p.2) p) (μI.prod μI) := by
      have hprod : Integrable (fun p : ℝ × ℝ => Q p.1 * g p.2) (μI.prod μI) :=
        hQ_int.mul_prod hg_int
      exact hprod.indicator hT_meas
    have hlhs : ∫ p : ℝ × ℝ, T.indicator (fun p => Q p.1 * g p.2) p ∂(μI.prod μI) =
        ∫ r in Set.Ioo (1 : ℝ) 2, Q r * (∫ s in (1 : ℝ)..r, g s) := by
      rw [integral_prod _ hF_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hinner : ∫ s in Set.Ioo (1 : ℝ) 2, T.indicator (fun p => Q p.1 * g p.2) (r, s) =
          Q r * ∫ s in Set.Ioo (1 : ℝ) r, g s := by
        have hrew : ∀ s ∈ Set.Ioo (1 : ℝ) 2,
            T.indicator (fun p => Q p.1 * g p.2) (r, s) =
            Q r * (Set.Ioo (1 : ℝ) r).indicator g s := by
          intro s hs
          by_cases hsr : s < r
          · have hm1 : (r, s) ∈ T := hsr
            have hm2 : s ∈ Set.Ioo (1 : ℝ) r := ⟨hs.1, hsr⟩
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
          · have hm1 : (r, s) ∉ T := hsr
            have hm2 : s ∉ Set.Ioo (1 : ℝ) r := fun h => hsr h.2
            rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, mul_zero]
        rw [setIntegral_congr_fun measurableSet_Ioo hrew, integral_const_mul,
          setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo le_rfl hr.2.le)]
      rw [hinner, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hr.1.le]
    have hrhs : ∫ p : ℝ × ℝ, T.indicator (fun p => Q p.1 * g p.2) p ∂(μI.prod μI) =
        -(∫ s in Set.Ioo (1 : ℝ) 2, W s * g s) := by
      rw [integral_prod_symm _ hF_int, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hinner : ∫ r in Set.Ioo (1 : ℝ) 2, T.indicator (fun p => Q p.1 * g p.2) (r, s) =
          (∫ r in Set.Ioo s 2, Q r) * g s := by
        have hrew : ∀ r ∈ Set.Ioo (1 : ℝ) 2,
            T.indicator (fun p => Q p.1 * g p.2) (r, s) =
            (Set.Ioo s 2).indicator Q r * g s := by
          intro r hr
          by_cases hsr : s < r
          · have hm1 : (r, s) ∈ T := hsr
            have hm2 : r ∈ Set.Ioo s 2 := ⟨hsr, hr.2⟩
            rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
          · have hm1 : (r, s) ∉ T := hsr
            have hm2 : r ∉ Set.Ioo s 2 := fun h => hsr h.1
            rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, zero_mul]
        rw [setIntegral_congr_fun measurableSet_Ioo hrew, integral_mul_const,
          setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo hs.1.le le_rfl)]
      rw [hinner, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hs.2.le]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hQ_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ (Ioo_subset_Icc_self hs))).intervalIntegrable (μ := volume))
        ((hQ_cont.mono (Set.uIcc_subset_Icc (Ioo_subset_Icc_self hs) ⟨by norm_num, le_rfl⟩)).intervalIntegrable (μ := volume))
      have hdiff : ∫ r in s..2, Q r = -W s := by
        change W s + ∫ r in s..2, Q r = W 2 at hadd
        linarith [hW2]
      rw [hdiff]; ring
    exact hlhs.symm.trans hrhs

  have hW_cont : ContinuousOn W (Set.Icc (1 : ℝ) 2) := by
    have hQ_ii : ∀ r ∈ Set.Icc (1 : ℝ) 2, IntervalIntegrable Q volume 1 r := fun r hr =>
      (hQ_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hr)).intervalIntegrable
    have hQ_ii2 : IntervalIntegrable Q volume 1 2 := hQ_ii 2 ⟨by norm_num, le_rfl⟩
    have hcont_full : ContinuousOn (fun r => ∫ s in (1 : ℝ)..r, Q s) (Set.Icc (1 : ℝ) 2) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hQ_ii2 (by norm_num : (1 : ℝ) ∈ Set.uIcc 1 2)
      rwa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at h
    exact hcont_full
  have hW_mem : MemLp W 2 μI := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hW_cont).isBounded.subset_closedBall 0
    refine MemLp.of_bound
      ((hW_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have h1 := hC ⟨r, Ioo_subset_Icc_self hr, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  have hu_scaled_mem : MemLp (fun r : ℝ => r ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) r)) 2 μI := by
    have hsm : AEStronglyMeasurable (fun r : ℝ => r ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) r)) μI :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((memLp_μI_of_v u).aestronglyMeasurable.const_mul μ⁻¹)
    refine MemLp.mono' (((memLp_μI_of_v u).const_mul μ⁻¹).const_mul 8).norm hsm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith [hr.1]) 3)]
    have hr3 : r ^ 3 ≤ 8 := by
      have hr2 : r ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2]
      nlinarith [hr.1, hr.2]
    conv_rhs => rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    exact mul_le_mul_of_nonneg_right hr3 (norm_nonneg _)
  let diffFun : ℝ → ℝ := fun r => r ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) r) - W r
  have hdiff_mem : MemLp diffFun 2 μI := hu_scaled_mem.sub hW_mem
  have hdiff_sq_zero : ∫ r in Set.Ioo (1 : ℝ) 2, (diffFun r) ^ 2 = 0 := by
    let v_test : Vrad := mkV 0 diffFun hdiff_mem
    have hv_ae : (v_test : ℝ → ℝ) =ᵐ[μI] diffFun := mkV_ae_Ioo 0 diffFun hdiff_mem
    have hv_eval : ∀ r ∈ Set.Icc (1 : ℝ) 2, evalV v_test r = ∫ s in (1 : ℝ)..r, diffFun s := by
      intro r hr
      unfold evalV
      rw [mkV_zero, zero_add]
      have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (1 : ℝ) r → (v_test : ℝ → ℝ) s = diffFun s := by
        have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hv_ae
        have h2 : ∀ᵐ s ∂volume, s ≠ (2 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [h1, h2] with s hs1 hs2 hsr
        rw [Set.uIoc_of_le hr.1] at hsr
        exact hs1 ⟨hsr.1, lt_of_le_of_ne (le_trans hsr.2 hr.2) hs2⟩
      exact intervalIntegral.integral_congr_ae hae
    have h0 := hweak v_test
    have hfirst : ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) r) * (v_test : ℝ → ℝ) r =
        ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) r) * diffFun r := by
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with r hr; rw [hr]
    have hsecond : ∫ r in Set.Ioo (1 : ℝ) 2, Q r * evalV v_test r =
        -(∫ r in Set.Ioo (1 : ℝ) 2, W r * diffFun r) := by
      rw [setIntegral_congr_fun measurableSet_Ioo (fun r hr => by rw [hv_eval r (Ioo_subset_Icc_self hr)])]
      exact hfubini diffFun hdiff_mem
    rw [hfirst, hsecond] at h0
    have hint1 : IntegrableOn (fun r => r ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) r) * diffFun r) (Set.Ioo (1 : ℝ) 2) :=
      hu_scaled_mem.integrable_mul hdiff_mem
    have hint2 : IntegrableOn (fun r => W r * diffFun r) (Set.Ioo (1 : ℝ) 2) :=
      hW_mem.integrable_mul hdiff_mem
    have hsub := integral_sub hint1 hint2
    have hsq_eq : ∫ r in Set.Ioo (1 : ℝ) 2, (diffFun r) ^ 2 =
        (∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) r) * diffFun r) -
        (∫ r in Set.Ioo (1 : ℝ) 2, W r * diffFun r) := by
      rw [← hsub]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by simp only [diffFun]; ring
    linarith
  have hdiff_ae_zero : diffFun =ᵐ[μI] 0 := by
    have hsq_int : IntegrableOn (fun r => (diffFun r) ^ 2) (Set.Ioo (1 : ℝ) 2) :=
      integrableOn_sq_of_memLp hdiff_mem
    have hsq_ae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hsq_int).mp hdiff_sq_zero
    filter_upwards [hsq_ae] with r hr
    exact sq_eq_zero_iff.mp hr

  have hR_int : ∀ r ∈ Set.Icc (1 : ℝ) 2, R r = R 1 + ∫ s in (1 : ℝ)..r, W s / s ^ 3 := by
    intro r hr
    have h1 : R r = μ⁻¹ * (u : ℝ → ℝ) 0 + ∫ s in (1 : ℝ)..r, μ⁻¹ * (u : ℝ → ℝ) s := by
      change μ⁻¹ * evalV u r = _
      simp only [evalV, mul_add, intervalIntegral.integral_const_mul]
    have h2 : R 1 = μ⁻¹ * (u : ℝ → ℝ) 0 := by
      change μ⁻¹ * evalV u 1 = _
      simp [evalV]
    rw [h1, h2]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have h3 := (ae_restrict_iff' measurableSet_Ioo).mp hdiff_ae_zero
    have h4 : ∀ᵐ s ∂volume, s ≠ (2 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [h3, h4] with s hs1 hs2 hsr
    rw [Set.uIoc_of_le hr.1] at hsr
    have hsI : s ∈ Set.Ioo (1 : ℝ) 2 := ⟨hsr.1, lt_of_le_of_ne (le_trans hsr.2 hr.2) hs2⟩
    have hzero : diffFun s = 0 := hs1 hsI
    have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 (by linarith [hsI.1])
    have heq : s ^ 3 * (μ⁻¹ * (u : ℝ → ℝ) s) = W s := by simp only [diffFun] at hzero; linarith
    exact (eq_div_iff hs3).mpr (by linarith)

  have hW_over_cont : ContinuousOn (fun s => W s / s ^ 3) (Set.Icc (1 : ℝ) 2) :=
    hW_cont.div (continuous_pow 3).continuousOn (fun s hs => pow_ne_zero 3 (by linarith [hs.1]))
  have hR_deriv_within : ∀ r ∈ Set.Icc (1 : ℝ) 2,
      HasDerivWithinAt R (W r / r ^ 3) (Set.Icc (1 : ℝ) 2) r := by
    intro r hr
    have : Fact (r ∈ Set.Icc (1 : ℝ) 2) := ⟨hr⟩
    have hFTC : HasDerivWithinAt (fun t => ∫ s in (1 : ℝ)..t, W s / s ^ 3) (W r / r ^ 3) (Set.Icc (1 : ℝ) 2) r :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hW_over_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hr)).intervalIntegrable)
        (hW_over_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
        (hW_over_cont r hr)
    have hadd := (hasDerivWithinAt_const r (Set.Icc (1 : ℝ) 2) (R 1)).add hFTC
    rw [zero_add] at hadd
    exact hadd.congr (fun s hs => hR_int s hs) (hR_int r hr)
  have hR_deriv_Ioo : ∀ r ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt R (W r / r ^ 3) r := by
    intro r hr
    exact (hR_deriv_within r (Ioo_subset_Icc_self hr)).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self)
  have hW_deriv_within : ∀ r ∈ Set.Icc (1 : ℝ) 2, HasDerivWithinAt W (Q r) (Set.Icc (1 : ℝ) 2) r := by
    intro r hr
    have : Fact (r ∈ Set.Icc (1 : ℝ) 2) := ⟨hr⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hQ_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hr)).intervalIntegrable)
      (hQ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
      (hQ_cont r hr)
  have hW_cd1 : ContDiffOn ℝ 1 W (Set.Icc (1 : ℝ) 2) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2))]
    refine ⟨fun r hr => (hW_deriv_within r hr).differentiableWithinAt, fun h => by simp at h, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    refine hQ_cont.congr fun r hr => ?_
    exact (hW_deriv_within r hr).derivWithin (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) r hr)
  have hR'_cd1 : ContDiffOn ℝ 1 (fun r => W r / r ^ 3) (Set.Icc (1 : ℝ) 2) :=
    hW_cd1.div ((contDiff_id.pow 3).contDiffOn) (fun r hr => pow_ne_zero 3 (by linarith [hr.1]))
  have hR_cd2 : ContDiffOn ℝ 2 R (Set.Icc (1 : ℝ) 2) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2))]
    refine ⟨fun r hr => (hR_deriv_within r hr).differentiableWithinAt, fun h => by simp at h, ?_⟩
    exact hR'_cd1.congr fun r hr =>
      (hR_deriv_within r hr).derivWithin (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) r hr)
  exact ⟨hR_cd2, hR_deriv_within, hR_deriv_Ioo, hW2⟩

lemma radEigfun_contDiffOn_Ioo (ℓ m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radEigfun ℓ m) (Set.Ioo (1 : ℝ) 2) := by
  set lam := radEigval ℓ m
  set R := radEigfun ℓ m
  set Q : ℝ → ℝ := fun s => ((ℓ * (ℓ + 2) : ℝ) * s - lam * s ^ 3) * R s
  set W : ℝ → ℝ := fun r => ∫ s in (1 : ℝ)..r, Q s
  obtain ⟨_, _, hR_dIoo, _⟩ := radEigfun_classical ℓ m
  have hQ_cont : ContinuousOn Q (Set.Icc (1 : ℝ) 2) :=
    ((Continuous.continuousOn (by fun_prop)).mul (radEigfun_continuousOn ℓ m))
  have hW_dIoo : ∀ r ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt W (Q r) r := by
    intro r hr
    have : Fact (r ∈ Set.Icc (1 : ℝ) 2) := ⟨Ioo_subset_Icc_self hr⟩
    have hdw : HasDerivWithinAt W (Q r) (Set.Icc (1 : ℝ) 2) r :=
      intervalIntegral.integral_hasDerivWithinAt_right
        ((hQ_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ (Ioo_subset_Icc_self hr))).intervalIntegrable)
        (hQ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
        (hQ_cont r (Ioo_subset_Icc_self hr))
    exact hdw.hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self)
  have hnat : ∀ n : ℕ, ContDiffOn ℝ n R (Set.Ioo (1 : ℝ) 2) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (radEigfun_continuousOn ℓ m).mono Ioo_subset_Icc_self
    | succ n ih =>
      have hQ_cd : ContDiffOn ℝ n Q (Set.Ioo (1 : ℝ) 2) := by
        have hpoly : ContDiffOn ℝ n (fun s : ℝ => (ℓ * (ℓ + 2) : ℝ) * s - lam * s ^ 3) (Set.Ioo (1 : ℝ) 2) :=
          ((contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 3))).contDiffOn
        exact hpoly.mul ih
      have hW_cd : ContDiffOn ℝ (n + 1 : ℕ) W (Set.Ioo (1 : ℝ) 2) := by
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨fun r hr => (hW_dIoo r hr).differentiableAt.differentiableWithinAt, fun h => by simp at h, ?_⟩
        exact hQ_cd.congr fun r hr => (hW_dIoo r hr).deriv
      have hR'_cd : ContDiffOn ℝ n (fun r => W r / r ^ 3) (Set.Ioo (1 : ℝ) 2) :=
        (hW_cd.of_le (by exact_mod_cast Nat.le_succ n)).div
          ((contDiff_id.pow 3).contDiffOn) (fun r hr => pow_ne_zero 3 (by linarith [hr.1]))
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun r hr => (hR_dIoo r hr).differentiableAt.differentiableWithinAt, fun h => by simp at h, ?_⟩
      exact hR'_cd.congr fun r hr => (hR_dIoo r hr).deriv
  exact contDiffOn_infty.mpr hnat

private lemma sonin_polya_R'_bounds {ℓ m : ℕ} (hℓ : 25 ≤ ℓ)
    (hlam : 2 * ((ℓ : ℝ) + 1) ^ 2 ≤ radEigval ℓ m) :
    let R' : ℝ → ℝ := fun r =>
      (∫ s in (1 : ℝ)..r, ((ℓ * (ℓ + 2) : ℝ) * s - radEigval ℓ m * s ^ 3) * radEigfun ℓ m s) / r ^ 3
    ContinuousOn R' (Set.Icc (1 : ℝ) 2) ∧
    (∀ r ∈ Set.Icc (1 : ℝ) 2, r ^ 3 * R' r ^ 2 ≤ 13 * radEigval ℓ m) ∧
    (1 / 8 : ℝ) ≤ ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (R' r ^ 2 / radEigval ℓ m) := by
  set lam := radEigval ℓ m
  set R := radEigfun ℓ m
  set Q : ℝ → ℝ := fun s => ((ℓ * (ℓ + 2) : ℝ) * s - lam * s ^ 3) * R s
  set W : ℝ → ℝ := fun r => ∫ s in (1 : ℝ)..r, Q s
  obtain ⟨hR_cd2, hR_dw, hR_dIoo, hW2⟩ := radEigfun_classical ℓ m
  have hℓ_real : (25 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlam_ge : (1352 : ℝ) ≤ lam := by nlinarith
  have hlam_pos : 0 < lam := by linarith
  have hW1 : W 1 = 0 := intervalIntegral.integral_same
  have hQ_cont : ContinuousOn Q (Set.Icc (1 : ℝ) 2) :=
    ((Continuous.continuousOn (by fun_prop)).mul (radEigfun_continuousOn ℓ m))
  have hW_dw : ∀ r ∈ Set.Icc (1 : ℝ) 2, HasDerivWithinAt W (Q r) (Set.Icc (1 : ℝ) 2) r := fun r hr => by
    have : Fact (r ∈ Set.Icc (1 : ℝ) 2) := ⟨hr⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hQ_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hr)).intervalIntegrable)
      (hQ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
      (hQ_cont r hr)
  have hW_cont : ContinuousOn W (Set.Icc (1 : ℝ) 2) := fun r hr => (hW_dw r hr).continuousWithinAt

  let R' : ℝ → ℝ := fun r => W r / r ^ 3
  have hR'_eq_deriv : ∀ r ∈ Set.Ioo (1 : ℝ) 2, deriv R r = R' r := fun r hr => (hR_dIoo r hr).deriv
  have hR'_1 : R' 1 = 0 := by simp [R', hW1]
  have hR'_2 : R' 2 = 0 := by
    change W 2 / 2 ^ 3 = 0
    rw [show W 2 = 0 from hW2, zero_div]
  have hR'_dw : ∀ r ∈ Set.Icc (1 : ℝ) 2,
      HasDerivWithinAt R' ((Q r - 3 * r ^ 2 * R' r) / r ^ 3) (Set.Icc (1 : ℝ) 2) r := by
    intro r hr
    have hrpos : 0 < r := by linarith only [hr.1]
    have hpow : HasDerivWithinAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) (Set.Icc (1 : ℝ) 2) r := by
      simpa using (hasDerivAt_pow 3 r).hasDerivWithinAt
    refine ((hW_dw r hr).div hpow (pow_ne_zero 3 hrpos.ne')).congr_deriv ?_
    simp only [R']; field_simp [hrpos.ne']

  let u : ℝ → ℝ := fun r => r * √r * R r
  let u' : ℝ → ℝ := fun r => r * √r * R' r + (3 / 2 : ℝ) * √r * R r
  let c : ℝ := ((ℓ : ℝ) + 1) ^ 2 - 1 / 4
  let q : ℝ → ℝ := fun r => lam - c / r ^ 2
  have hc_pos : 0 < c := by simp only [c]; nlinarith only [hℓ_real]
  have hc_le : c ≤ lam / 2 := by simp only [c]; nlinarith only [hlam]
  have hq_bounds : ∀ r ∈ Set.Icc (1 : ℝ) 2, lam / 2 ≤ q r ∧ q r ≤ lam := by
    intro r hr
    have hr2_ge : 1 ≤ r ^ 2 := by nlinarith only [hr.1]
    have hdiv_le : c / r ^ 2 ≤ c := div_le_self hc_pos.le hr2_ge
    have hdiv_nn : 0 ≤ c / r ^ 2 := div_nonneg hc_pos.le (by positivity)
    exact ⟨by simp only [q]; linarith only [hdiv_le, hc_le], by simp only [q]; linarith only [hdiv_nn]⟩

  have hsqrt_dw : ∀ r ∈ Set.Icc (1 : ℝ) 2,
      HasDerivWithinAt Real.sqrt (1 / (2 * √r)) (Set.Icc (1 : ℝ) 2) r := fun r hr =>
    (Real.hasDerivAt_sqrt (by linarith only [hr.1] : r ≠ 0)).hasDerivWithinAt
  have hpow32_dw : ∀ r ∈ Set.Icc (1 : ℝ) 2,
      HasDerivWithinAt (fun t : ℝ => t * √t) ((3 / 2 : ℝ) * √r) (Set.Icc (1 : ℝ) 2) r := by
    intro r hr
    have hrpos : 0 < r := by linarith only [hr.1]
    have hsr : √r ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
    refine (((hasDerivAt_id' r).hasDerivWithinAt).mul (hsqrt_dw r hr)).congr_deriv ?_
    field_simp [hsr]
    rw [Real.sq_sqrt hrpos.le]; ring
  have hu_dw : ∀ r ∈ Set.Icc (1 : ℝ) 2, HasDerivWithinAt u (u' r) (Set.Icc (1 : ℝ) 2) r := by
    intro r hr
    refine ((hpow32_dw r hr).mul (hR_dw r hr)).congr_deriv ?_
    simp only [u', R']; ring
  have hu'_dw : ∀ r ∈ Set.Icc (1 : ℝ) 2, HasDerivWithinAt u' (-(q r * u r)) (Set.Icc (1 : ℝ) 2) r := by
    intro r hr
    have hrpos : 0 < r := by linarith only [hr.1]
    have hsr : √r ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
    have h1 := (hpow32_dw r hr).mul (hR'_dw r hr)
    have h2 := ((hsqrt_dw r hr).const_mul (3 / 2 : ℝ)).mul (hR_dw r hr)
    refine (h1.add h2).congr_deriv ?_
    have hR'_cancel : (3 / 2 : ℝ) * √r * R' r + r * √r * ((Q r - 3 * r ^ 2 * R' r) / r ^ 3) +
        ((3 / 2 : ℝ) * (1 / (2 * √r)) * R r + (3 / 2 : ℝ) * √r * R' r) =
        √r * Q r / r ^ 2 + (3 / 4 : ℝ) * R r / √r := by
      field_simp [hrpos.ne', hsr]; ring
    have hstep1 : √r * Q r / r ^ 2 + (3 / 4 : ℝ) * R r / √r =
        (r * √r * R r) * (((ℓ * (ℓ + 2) : ℝ) + 3 / 4) / r ^ 2 - lam) := by
      simp only [Q]
      have hsr_eq : (3 / 4 : ℝ) * R r / √r = (r * √r * R r) * ((3 / 4 : ℝ) / r ^ 2) := by
        field_simp [hrpos.ne', hsr]
        rw [Real.sq_sqrt hrpos.le]
      rw [hsr_eq]
      field_simp [hrpos.ne']; ring
    have hstep2 : (r * √r * R r) * (((ℓ * (ℓ + 2) : ℝ) + 3 / 4) / r ^ 2 - lam) = -(q r * u r) := by
      simp only [q, u, c]; ring
    linarith only [hR'_cancel, hstep1, hstep2]
  have hq_dw : ∀ r ∈ Set.Icc (1 : ℝ) 2, HasDerivWithinAt q (2 * c / r ^ 3) (Set.Icc (1 : ℝ) 2) r := by
    intro r hr
    have hrpos : 0 < r := by linarith only [hr.1]
    have hpow : HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * r) (Set.Icc (1 : ℝ) 2) r := by
      simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
    have hdiv := (hasDerivWithinAt_const r (Set.Icc (1 : ℝ) 2) c).div hpow (pow_ne_zero 2 hrpos.ne')
    refine ((hasDerivWithinAt_const r (Set.Icc (1 : ℝ) 2) lam).sub hdiv).congr_deriv ?_
    field_simp [hrpos.ne']; ring

  let E : ℝ → ℝ := fun r => u' r ^ 2 + q r * u r ^ 2
  have hE_dw : ∀ r ∈ Set.Icc (1 : ℝ) 2,
      HasDerivWithinAt E (2 * c / r ^ 3 * u r ^ 2) (Set.Icc (1 : ℝ) 2) r := by
    intro r hr
    have h1 := (hu'_dw r hr).pow 2
    have h2 := (hq_dw r hr).mul ((hu_dw r hr).pow 2)
    refine (h1.add h2).congr_deriv ?_
    simp only [Pi.pow_apply]; ring
  have hEq_dw : ∀ r ∈ Set.Icc (1 : ℝ) 2,
      HasDerivWithinAt (fun t => E t / q t) (-(2 * c / r ^ 3) * u' r ^ 2 / q r ^ 2) (Set.Icc (1 : ℝ) 2) r := by
    intro r hr
    have hqpos : 0 < q r := by linarith only [(hq_bounds r hr).1, hlam_pos]
    refine ((hE_dw r hr).div (hq_dw r hr) hqpos.ne').congr_deriv ?_
    simp only [E]; field_simp [hqpos.ne']; ring
  have hE_mono : MonotoneOn E (Set.Icc (1 : ℝ) 2) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 2)
      (fun r hr => (hE_dw r hr).continuousWithinAt)
      (fun r hr => (hE_dw r (interior_subset hr)).mono interior_subset)
      (fun r hr => ?_)
    have hr0 : 0 < r := by linarith only [(interior_subset hr).1]
    positivity
  have hEq_anti : AntitoneOn (fun t => E t / q t) (Set.Icc (1 : ℝ) 2) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 2)
      (fun r hr => (hEq_dw r hr).continuousWithinAt)
      (fun r hr => (hEq_dw r (interior_subset hr)).mono interior_subset)
      (fun r hr => ?_)
    have hr0 : 0 < r := by linarith only [(interior_subset hr).1]
    have hpos : 0 ≤ (2 * c / r ^ 3) * u' r ^ 2 / q r ^ 2 := by positivity
    rw [neg_mul, neg_div]
    linarith only [hpos]
  have hE_sandwich : ∀ r ∈ Set.Icc (1 : ℝ) 2, E 1 ≤ E r ∧ E r ≤ 2 * E 1 := by
    intro r hr
    have hlo : E 1 ≤ E r := hE_mono ⟨le_rfl, by norm_num⟩ hr hr.1
    have hanti : E r / q r ≤ E 1 / q 1 := hEq_anti ⟨le_rfl, by norm_num⟩ hr hr.1
    have hqr_pos : 0 < q r := by linarith only [(hq_bounds r hr).1, hlam_pos]
    have hq1_pos : 0 < q 1 := by linarith only [(hq_bounds 1 ⟨le_rfl, by norm_num⟩).1, hlam_pos]
    have hEr_le : E r ≤ q r * (E 1 / q 1) := (div_le_iff₀ hqr_pos).mp hanti |>.trans_eq (by ring)
    have hE1_nn : 0 ≤ E 1 := by
      have hq1 := (hq_bounds 1 ⟨le_rfl, by norm_num⟩).1
      simp only [E]; nlinarith only [hq1, hlam_pos, sq_nonneg (u' 1), sq_nonneg (u 1)]
    have hratio : q r / q 1 ≤ 2 := by
      rw [div_le_iff₀ hq1_pos]
      linarith only [(hq_bounds r hr).2, (hq_bounds 1 ⟨le_rfl, by norm_num⟩).1]
    have hhi : E r ≤ 2 * E 1 := by
      calc E r ≤ (q r / q 1) * E 1 := by linarith only [hEr_le, show q r * (E 1 / q 1) = (q r / q 1) * E 1 by ring]
        _ ≤ 2 * E 1 := mul_le_mul_of_nonneg_right hratio hE1_nn
    exact ⟨hlo, hhi⟩

  have hu_sq_int : ∫ r in (1 : ℝ)..2, u r ^ 2 = 1 := by
    calc ∫ r in (1 : ℝ)..2, u r ^ 2
        = ∫ r in Set.Ioc (1 : ℝ) 2, u r ^ 2 := intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)
      _ = ∫ r in Set.Ioo (1 : ℝ) 2, u r ^ 2 := by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      _ = ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * R r ^ 2 := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
          have hrpos : 0 ≤ r := by linarith only [hr.1]
          simp only [u]
          calc (r * √r * R r) ^ 2 = r ^ 2 * (√r) ^ 2 * R r ^ 2 := by ring
            _ = r ^ 2 * r * R r ^ 2 := by rw [Real.sq_sqrt hrpos]
            _ = r ^ 3 * R r ^ 2 := by ring
      _ = 1 := radEigfun_norm_sq ℓ m
  have hu_c : ContinuousOn u (Set.Icc (1 : ℝ) 2) := fun r hr => (hu_dw r hr).continuousWithinAt
  have hu'_c : ContinuousOn u' (Set.Icc (1 : ℝ) 2) := fun r hr => (hu'_dw r hr).continuousWithinAt
  have hq_c : ContinuousOn q (Set.Icc (1 : ℝ) 2) := fun r hr => (hq_dw r hr).continuousWithinAt
  have hR'_c : ContinuousOn R' (Set.Icc (1 : ℝ) 2) := fun r hr => (hR'_dw r hr).continuousWithinAt

  have hu'_sq_ibp : ∫ r in (1 : ℝ)..2, u' r ^ 2 =
      u 2 * u' 2 - u 1 * u' 1 + ∫ r in (1 : ℝ)..2, q r * u r ^ 2 := by
    have hderiv : ∀ r ∈ Set.uIcc (1 : ℝ) 2,
        HasDerivWithinAt (fun t => u t * u' t) (u' r ^ 2 - q r * u r ^ 2) (Set.Icc (1 : ℝ) 2) r := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hr
      refine ((hu_dw r hr).mul (hu'_dw r hr)).congr_deriv ?_; ring
    have hcont_d : ContinuousOn (fun r => u' r ^ 2 - q r * u r ^ 2) (Set.Icc (1 : ℝ) 2) :=
      (hu'_c.pow 2).sub (hq_c.mul (hu_c.pow 2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 : ℝ) ≤ 2)
      (fun r hr => (hu_dw r hr).continuousWithinAt.mul (hu'_dw r hr).continuousWithinAt)
      (fun r hr => (hderiv r (by rw [Set.uIcc_of_le (by norm_num)]; exact Ioo_subset_Icc_self hr)).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self))
      (hcont_d.intervalIntegrable_of_Icc (by norm_num))
    have hcont_u'2 : ContinuousOn (fun r => u' r ^ 2) (Set.Icc (1 : ℝ) 2) := hu'_c.pow 2
    have hcont_qu2 : ContinuousOn (fun r => q r * u r ^ 2) (Set.Icc (1 : ℝ) 2) := hq_c.mul (hu_c.pow 2)
    rw [intervalIntegral.integral_sub
      (hcont_u'2.intervalIntegrable_of_Icc (by norm_num))
      (hcont_qu2.intervalIntegrable_of_Icc (by norm_num))] at hftc
    simp only [Pi.mul_apply] at hftc
    linarith only [hftc]

  have hbd2 : 0 ≤ u 2 * u' 2 ∧ u 2 * u' 2 ≤ (3 / lam) * E 1 := by
    have heq : u 2 * u' 2 = (3 / 4 : ℝ) * u 2 ^ 2 := by
      simp only [u, u', hR'_2, mul_zero, zero_add]
      have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [hsq]
    have hq2 : lam / 2 ≤ q 2 := (hq_bounds 2 ⟨by norm_num, le_rfl⟩).1
    have hE2 : E 2 ≤ 2 * E 1 := (hE_sandwich 2 ⟨by norm_num, le_rfl⟩).2
    have hu2_le : u 2 ^ 2 ≤ (4 / lam) * E 1 := by
      have h1 : (lam / 2) * u 2 ^ 2 ≤ 2 * E 1 := by
        have h2 : q 2 * u 2 ^ 2 ≤ E 2 := by simp only [E]; linarith only [sq_nonneg (u' 2)]
        nlinarith only [hq2, hE2, h2, sq_nonneg (u 2)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam_pos]; linarith only [h1]
    have h34 : (3 / 4 : ℝ) * ((4 / lam) * E 1) = (3 / lam) * E 1 := by ring
    exact ⟨by rw [heq]; positivity, by rw [heq]; linarith only [hu2_le, h34]⟩
  have hbd1 : 0 ≤ u 1 * u' 1 ∧ u 1 * u' 1 ≤ (3 / lam) * E 1 := by
    have heq : u 1 * u' 1 = (3 / 2 : ℝ) * u 1 ^ 2 := by
      simp only [u, u', hR'_1, Real.sqrt_one]; ring
    have hq1 : lam / 2 ≤ q 1 := (hq_bounds 1 ⟨le_rfl, by norm_num⟩).1
    have hu1_le : u 1 ^ 2 ≤ (2 / lam) * E 1 := by
      have h1 : (lam / 2) * u 1 ^ 2 ≤ E 1 := by
        have h2 : q 1 * u 1 ^ 2 ≤ E 1 := by simp only [E]; linarith only [sq_nonneg (u' 1)]
        nlinarith only [hq1, h2, sq_nonneg (u 1)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam_pos]; linarith only [h1]
    have h32 : (3 / 2 : ℝ) * ((2 / lam) * E 1) = (3 / lam) * E 1 := by ring
    exact ⟨by rw [heq]; positivity, by rw [heq]; linarith only [hu1_le, h32]⟩

  have hqu2_bounds : lam / 2 ≤ ∫ r in (1 : ℝ)..2, q r * u r ^ 2 ∧
      ∫ r in (1 : ℝ)..2, q r * u r ^ 2 ≤ lam := by
    have hcont_u2 : ContinuousOn (fun r => u r ^ 2) (Set.Icc (1 : ℝ) 2) := hu_c.pow 2
    have hcont_qu2 : ContinuousOn (fun r => q r * u r ^ 2) (Set.Icc (1 : ℝ) 2) := hq_c.mul hcont_u2
    have hlo : lam / 2 ≤ ∫ r in (1 : ℝ)..2, q r * u r ^ 2 := by
      calc lam / 2 = ∫ r in (1 : ℝ)..2, (lam / 2) * u r ^ 2 := by
            rw [intervalIntegral.integral_const_mul, hu_sq_int, mul_one]
        _ ≤ ∫ r in (1 : ℝ)..2, q r * u r ^ 2 :=
            intervalIntegral.integral_mono_on (by norm_num)
              ((hcont_u2.const_mul _).intervalIntegrable_of_Icc (by norm_num))
              (hcont_qu2.intervalIntegrable_of_Icc (by norm_num))
              fun r hr => mul_le_mul_of_nonneg_right (hq_bounds r hr).1 (sq_nonneg _)
    have hhi : ∫ r in (1 : ℝ)..2, q r * u r ^ 2 ≤ lam := by
      calc ∫ r in (1 : ℝ)..2, q r * u r ^ 2
          ≤ ∫ r in (1 : ℝ)..2, lam * u r ^ 2 :=
            intervalIntegral.integral_mono_on (by norm_num)
              (hcont_qu2.intervalIntegrable_of_Icc (by norm_num))
              ((hcont_u2.const_mul _).intervalIntegrable_of_Icc (by norm_num))
              fun r hr => mul_le_mul_of_nonneg_right (hq_bounds r hr).2 (sq_nonneg _)
        _ = lam := by rw [intervalIntegral.integral_const_mul, hu_sq_int, mul_one]
    exact ⟨hlo, hhi⟩

  have hE1_le : E 1 ≤ 3 * lam := by
    have hcont_u'2 : ContinuousOn (fun r => u' r ^ 2) (Set.Icc (1 : ℝ) 2) := hu'_c.pow 2
    have hcont_qu2 : ContinuousOn (fun r => q r * u r ^ 2) (Set.Icc (1 : ℝ) 2) := hq_c.mul (hu_c.pow 2)
    have hE_int : E 1 ≤ ∫ r in (1 : ℝ)..2, E r := by
      have h1 : E 1 = ∫ _r in (1 : ℝ)..2, E 1 := by simp [intervalIntegral.integral_const]; ring
      rw [h1]
      exact intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const
        ((hcont_u'2.add hcont_qu2).intervalIntegrable_of_Icc (by norm_num))
        fun r hr => (hE_sandwich r hr).1
    have hE_split : ∫ r in (1 : ℝ)..2, E r =
        (∫ r in (1 : ℝ)..2, u' r ^ 2) + ∫ r in (1 : ℝ)..2, q r * u r ^ 2 :=
      intervalIntegral.integral_add
        (hcont_u'2.intervalIntegrable_of_Icc (by norm_num))
        (hcont_qu2.intervalIntegrable_of_Icc (by norm_num))
    have hE1_ineq : E 1 ≤ (3 / lam) * E 1 + 2 * lam := by
      linarith only [hE_int, hE_split, hu'_sq_ibp, hbd2.2, hbd1.1, hqu2_bounds.2]
    have h3lam : (3 / lam) * E 1 ≤ (1 / 3 : ℝ) * E 1 := by
      have hE1_nn : 0 ≤ E 1 := by
        have hq1 := (hq_bounds 1 ⟨le_rfl, by norm_num⟩).1
        simp only [E]; nlinarith only [hq1, hlam_pos, sq_nonneg (u' 1), sq_nonneg (u 1)]
      have hfrac : 3 / lam ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hlam_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hlam_ge]
      exact mul_le_mul_of_nonneg_right hfrac hE1_nn
    linarith only [hE1_ineq, h3lam]
  have hE_le : ∀ r ∈ Set.Icc (1 : ℝ) 2, E r ≤ 6 * lam := fun r hr =>
    (hE_sandwich r hr).2.trans (by linarith only [hE1_le])

  have hu'_sq_ge : lam / 3 ≤ ∫ r in (1 : ℝ)..2, u' r ^ 2 := by
    have hbd1_9 : u 1 * u' 1 ≤ 9 := by
      have h1 : (3 / lam) * E 1 ≤ (3 / lam) * (3 * lam) :=
        mul_le_mul_of_nonneg_left hE1_le (by positivity)
      have h2 : (3 / lam) * (3 * lam) = 9 := by field_simp [hlam_pos.ne']; ring
      linarith only [hbd1.2, h1, h2]
    linarith only [hu'_sq_ibp, hbd2.1, hqu2_bounds.1, hbd1_9, hlam_ge]

  have hR'_pt : ∀ r ∈ Set.Icc (1 : ℝ) 2,
      (1 / 2 : ℝ) * u' r ^ 2 - 27 ≤ r ^ 3 * R' r ^ 2 ∧ r ^ 3 * R' r ^ 2 ≤ 13 * lam := by
    intro r hr
    have hrpos : 0 < r := by linarith only [hr.1]
    have hu2_le : u r ^ 2 ≤ 12 := by
      have hq_lo := (hq_bounds r hr).1
      have hE_hi := hE_le r hr
      have h1 : (lam / 2) * u r ^ 2 ≤ 6 * lam := by
        have h2 : q r * u r ^ 2 ≤ E r := by simp only [E]; linarith only [sq_nonneg (u' r)]
        nlinarith only [hq_lo, hE_hi, h2, sq_nonneg (u r)]
      nlinarith only [h1, hlam_pos]
    have hu'2_le : u' r ^ 2 ≤ 6 * lam := by
      have hE_hi := hE_le r hr
      have hq_lo := (hq_bounds r hr).1
      simp only [E] at hE_hi
      nlinarith only [hE_hi, hq_lo, hlam_pos, sq_nonneg (u r)]
    have hrel : r * √r * R' r = u' r - (3 / (2 * r)) * u r := by
      simp only [u, u']
      field_simp [hrpos.ne']; ring
    have hsq_eq : r ^ 3 * R' r ^ 2 = (r * √r * R' r) ^ 2 := by
      symm
      calc (r * √r * R' r) ^ 2 = r ^ 2 * (√r) ^ 2 * R' r ^ 2 := by ring
        _ = r ^ 2 * r * R' r ^ 2 := by rw [Real.sq_sqrt hrpos.le]
        _ = r ^ 3 * R' r ^ 2 := by ring
    have hterm_le : ((3 / (2 * r)) * u r) ^ 2 ≤ 27 := by
      have h1 : (3 / (2 * r)) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        have hfrac : 3 / (2 * r) ≤ 3 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hr.1]
        exact pow_le_pow_left₀ (by positivity) hfrac 2
      rw [mul_pow]
      nlinarith only [h1, hu2_le, sq_nonneg (u r)]
    rw [hsq_eq, hrel]
    refine ⟨?_, ?_⟩
    · nlinarith only [hterm_le, sq_nonneg (u' r - 2 * ((3 / (2 * r)) * u r))]
    · nlinarith only [hu'2_le, hterm_le, hlam_ge, sq_nonneg (u' r + (3 / (2 * r)) * u r)]
  have hR'_int_ge : 1 / 8 ≤ ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (R' r ^ 2 / lam) := by
    have hcont_u'2 : ContinuousOn (fun r => u' r ^ 2) (Set.Icc (1 : ℝ) 2) := hu'_c.pow 2
    have hcont_r3R'2 : ContinuousOn (fun r => r ^ 3 * R' r ^ 2) (Set.Icc (1 : ℝ) 2) :=
      ((continuous_pow 3).continuousOn).mul (hR'_c.pow 2)
    have hint_ge : lam / 8 ≤ ∫ r in (1 : ℝ)..2, r ^ 3 * R' r ^ 2 := by
      have hmono : ∫ r in (1 : ℝ)..2, ((1 / 2 : ℝ) * u' r ^ 2 - 27) ≤
          ∫ r in (1 : ℝ)..2, r ^ 3 * R' r ^ 2 :=
        intervalIntegral.integral_mono_on (by norm_num)
          (((hcont_u'2.const_mul _).sub continuousOn_const).intervalIntegrable_of_Icc (by norm_num))
          (hcont_r3R'2.intervalIntegrable_of_Icc (by norm_num))
          fun r hr => (hR'_pt r hr).1
      rw [intervalIntegral.integral_sub ((hcont_u'2.const_mul _).intervalIntegrable_of_Icc (by norm_num))
        intervalIntegrable_const, intervalIntegral.integral_const_mul] at hmono
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith only [hmono, hu'_sq_ge, hlam_ge]
    have heq : ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (R' r ^ 2 / lam) =
        (∫ r in (1 : ℝ)..2, r ^ 3 * R' r ^ 2) / lam := by
      rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
    rw [heq, le_div_iff₀ hlam_pos]; linarith only [hint_ge]
  exact ⟨hR'_c, fun r hr => (hR'_pt r hr).2, hR'_int_ge⟩

lemma sonin_polya_measure_ge {ℓ m : ℕ} (hℓ : 25 ≤ ℓ)
    (hlam : 2 * ((ℓ : ℝ) + 1) ^ 2 ≤ radEigval ℓ m) :
    ENNReal.ofReal (1 / 120 : ℝ) ≤
      μRad {r ∈ Set.Ioo (1 : ℝ) 2 | (1 / 15 : ℝ) ≤ |deriv (radEigfun ℓ m) r| / √(radEigval ℓ m)} := by
  set lam := radEigval ℓ m
  set R := radEigfun ℓ m
  set R' : ℝ → ℝ := fun r =>
    (∫ s in (1 : ℝ)..r, ((ℓ * (ℓ + 2) : ℝ) * s - lam * s ^ 3) * R s) / r ^ 3
  obtain ⟨_, _, hR_dIoo, _⟩ := radEigfun_classical ℓ m
  obtain ⟨hR'_c, hR'_hi, hR'_int_ge⟩ := sonin_polya_R'_bounds hℓ hlam
  have hℓ_real : (25 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hlam_pos : 0 < lam := by nlinarith only [hℓ_real, hlam]
  have hR'_eq_deriv : ∀ r ∈ Set.Ioo (1 : ℝ) 2, deriv R r = R' r := fun r hr => (hR_dIoo r hr).deriv

  set A := {r ∈ Set.Ioo (1 : ℝ) 2 | (1 / 15 : ℝ) ≤ |deriv R r| / √lam}
  have hA_eq : A = {r ∈ Set.Ioo (1 : ℝ) 2 | (1 / 15 : ℝ) ≤ |R' r| / √lam} := by
    ext r
    simp only [A, Set.mem_ofPred_eq]
    constructor <;> (rintro ⟨hr, h⟩; refine ⟨hr, ?_⟩)
    · rwa [← hR'_eq_deriv r hr]
    · rwa [hR'_eq_deriv r hr]
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    have hA_rew : {r ∈ Set.Ioo (1 : ℝ) 2 | (1 / 15 : ℝ) ≤ |R' r| / √lam} =
        Set.Ioo (1 : ℝ) 2 ∩ (fun r => |R' r| / √lam) ⁻¹' Set.Ici (1 / 15 : ℝ) := by
      ext r; simp
    rw [hA_rew]
    have hclosed : IsClosed {r : Set.Ioo (1 : ℝ) 2 | (1 / 15 : ℝ) ≤ |R' r.1| / √lam} :=
      isClosed_le continuous_const
        (((continuousOn_iff_continuous_domRestrict.mp (hR'_c.mono Ioo_subset_Icc_self)).abs).div_const _)
    have himg : Set.Ioo (1 : ℝ) 2 ∩ (fun r => |R' r| / √lam) ⁻¹' Set.Ici (1 / 15 : ℝ) =
        Subtype.val '' {r : Set.Ioo (1 : ℝ) 2 | (1 / 15 : ℝ) ≤ |R' r.1| / √lam} := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici, Set.mem_image,
        Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨h1, h2⟩ => ⟨r, h1, h2, rfl⟩, fun ⟨a, h1, h2, h3⟩ => by subst h3; exact ⟨h1, h2⟩⟩
    rw [himg]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.mpr hclosed.measurableSet
  have hpt_markov : ∀ r ∈ Set.Ioo (1 : ℝ) 2,
      R' r ^ 2 / lam ≤ A.indicator (fun _ => (13 : ℝ)) r + 1 / 225 := by
    intro r hr
    by_cases hrA : r ∈ A
    · rw [Set.indicator_of_mem hrA]
      have h13 := hR'_hi r (Ioo_subset_Icc_self hr)
      have hr3_ge : 1 ≤ r ^ 3 := by
        have hr2 : 1 ≤ r ^ 2 := by nlinarith only [hr.1]
        nlinarith only [hr.1, hr2]
      have hR'2_le : R' r ^ 2 ≤ 13 * lam := by nlinarith only [h13, hr3_ge, sq_nonneg (R' r)]
      have hdiv : R' r ^ 2 / lam ≤ 13 := (div_le_iff₀ hlam_pos).mpr hR'2_le
      linarith only [hdiv]
    · rw [Set.indicator_of_notMem hrA, zero_add]
      rw [hA_eq] at hrA
      have hlt : |R' r| / √lam < 1 / 15 := by
        by_contra hge; push Not at hge; exact hrA ⟨hr, hge⟩
      have hsq : (|R' r| / √lam) ^ 2 ≤ (1 / 15 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlt.le 2
      rw [div_pow, sq_abs, Real.sq_sqrt hlam_pos.le] at hsq
      linarith only [hsq]
  have hcont_R'2 : ContinuousOn (fun r => R' r ^ 2 / lam) (Set.Icc (1 : ℝ) 2) :=
    (hR'_c.pow 2).div_const lam
  have hint_lhs : Integrable (fun r => R' r ^ 2 / lam) μRad := by
    have hsm : AEStronglyMeasurable (fun r => R' r ^ 2 / lam) μRad := by
      have h1 : AEStronglyMeasurable (fun r => R' r ^ 2 / lam) μI :=
        (hcont_R'2.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      have h2 : μRad ≪ μI := by
        simp only [μRad, μI, restrict_withDensity measurableSet_Ioo]
        exact withDensity_absolutelyContinuous _ _
      exact h1.mono_ac h2
    refine Integrable.of_bound hsm 13 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h13 := hR'_hi r (Ioo_subset_Icc_self hr)
    have hr3_ge : 1 ≤ r ^ 3 := by
      have hr2 : 1 ≤ r ^ 2 := by nlinarith only [hr.1]
      nlinarith only [hr.1, hr2]
    exact (div_le_iff₀ hlam_pos).mpr (by nlinarith only [h13, hr3_ge, sq_nonneg (R' r)])
  have hint_ind : Integrable (A.indicator (fun _ => (13 : ℝ))) μRad :=
    (integrable_const (13 : ℝ)).indicator hA_meas
  have hint_rhs : Integrable (fun r => A.indicator (fun _ => (13 : ℝ)) r + 1 / 225) μRad :=
    hint_ind.add (integrable_const _)
  have hmono : ∫ r, (R' r ^ 2 / lam) ∂μRad ≤ ∫ r, (A.indicator (fun _ => (13 : ℝ)) r + 1 / 225) ∂μRad :=
    integral_mono_ae hint_lhs hint_rhs
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; exact hpt_markov r hr)
  rw [μRad_integral_eq] at hmono
  rw [integral_add hint_ind (integrable_const _), integral_indicator hA_meas, setIntegral_const,
    integral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real, μRad_univ_eq,
    ENNReal.toReal_ofReal (by norm_num)] at hmono
  have hreal : (1 / 120 : ℝ) ≤ (μRad A).toReal := by linarith only [hmono, hR'_int_ge]
  calc ENNReal.ofReal (1 / 120 : ℝ)
      ≤ ENNReal.ofReal (μRad A).toReal := ENNReal.ofReal_le_ofReal hreal
    _ = μRad A := ENNReal.ofReal_toReal (measure_ne_top μRad A)

lemma exists_equiv_monotone_of_finite_sublevel {α : Type*} [Infinite α] (f : α → ℝ)
    (hfin : ∀ M : ℝ, Set.Finite {a : α | f a ≤ M}) :
    ∃ e : ℕ ≃ α, Monotone (f ∘ e) := by
  classical

  have hstep : ∀ S : Finset α, ∃ a : α, a ∉ S ∧ ∀ b : α, b ∉ S → f a ≤ f b := by
    intro S
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : α, a₀ ∉ S := Infinite.exists_notMem_finset S
    have hT_fin : Set.Finite {b : α | b ∉ S ∧ f b ≤ f a₀} :=
      (hfin (f a₀)).subset fun _ hb => hb.2
    let T : Finset α := hT_fin.toFinset
    have hT_ne : T.Nonempty := ⟨a₀, hT_fin.mem_toFinset.mpr ⟨ha₀, le_rfl⟩⟩
    obtain ⟨a, haT, hamin⟩ := Finset.exists_min_image T f hT_ne
    have ha_prop : a ∉ S ∧ f a ≤ f a₀ := hT_fin.mem_toFinset.mp haT
    refine ⟨a, ha_prop.1, fun b hb => ?_⟩
    by_cases hle : f b ≤ f a₀
    · exact hamin b (hT_fin.mem_toFinset.mpr ⟨hb, hle⟩)
    · linarith
  choose pick hpick_notMem hpick_min using hstep

  let seq : ℕ → α × Finset α :=
    Nat.rec (let a := pick ∅; (a, {a})) (fun _ prev => let a := pick prev.2; (a, insert a prev.2))
  let g : ℕ → α := fun n => (seq n).1
  let S : ℕ → Finset α := fun n =>
    match n with
    | 0 => ∅
    | n + 1 => (seq n).2
  have hS_eq : ∀ n : ℕ, S n = (Finset.range n).image g := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      cases n with
      | zero =>
        simp [S, g, seq]
      | succ m =>
        have h1 : S (m + 2) = insert (g (m + 1)) (S (m + 1)) := rfl
        rw [h1, ih]
        rw [Finset.range_add_one (n := m + 1), Finset.image_insert]
  have hg_notMem : ∀ n : ℕ, g n ∉ S n := by
    intro n
    cases n with
    | zero => exact hpick_notMem ∅
    | succ m => exact hpick_notMem (seq m).2
  have hg_min : ∀ n : ℕ, ∀ b : α, b ∉ S n → f (g n) ≤ f b := by
    intro n
    cases n with
    | zero => exact hpick_min ∅
    | succ m => exact hpick_min (seq m).2
  have hS_mono : ∀ m n : ℕ, m ≤ n → S m ⊆ S n := by
    intro m n hmn
    rw [hS_eq m, hS_eq n]
    exact Finset.image_subset_image (Finset.range_mono hmn)
  have hg_mem_S : ∀ m n : ℕ, m < n → g m ∈ S n := by
    intro m n hmn
    rw [hS_eq n]
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmn, rfl⟩
  have hg_inj : Function.Injective g := by
    intro m n heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hg_notMem n (heq ▸ hg_mem_S m n hlt)
    · exact hg_notMem m (heq.symm ▸ hg_mem_S n m hgt)
  have hg_mono : Monotone (f ∘ g) := by
    intro m n hmn
    by_cases heq : m = n
    · subst heq; exact le_rfl
    · have hlt : m < n := lt_of_le_of_ne hmn heq
      have hnot : g n ∉ S m := fun h => hg_notMem n (hS_mono m n hmn h)
      exact hg_min m (g n) hnot
  have hg_surj : Function.Surjective g := by
    intro a
    by_contra hnot
    have ha_notMem : ∀ n : ℕ, a ∉ S n := by
      intro n hmem
      rw [hS_eq n] at hmem
      rcases Finset.mem_image.mp hmem with ⟨m, _, hm⟩
      exact hnot ⟨m, hm⟩
    have hle_all : ∀ n : ℕ, f (g n) ≤ f a := fun n => hg_min n a (ha_notMem n)
    let F : Finset α := (hfin (f a)).toFinset
    let K := F.card + 1
    have himg_sub : (Finset.range K).image g ⊆ F := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨n, _, rfl⟩
      exact (hfin (f a)).mem_toFinset.mpr (hle_all n)
    have hcard := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_range] at hcard
    omega
  exact ⟨Equiv.ofBijective g ⟨hg_inj, hg_surj⟩, hg_mono⟩

def blockStart (d : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, d i

lemma blockStart_mono (d : ℕ → ℕ) : Monotone (blockStart d) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

lemma blockStart_succ (d : ℕ → ℕ) (n : ℕ) :
    blockStart d (n + 1) = blockStart d n + d n :=
  Finset.sum_range_succ d n

noncomputable def blockEquiv (d : ℕ → ℕ) (hunb : ∀ K : ℕ, ∃ n : ℕ, K < blockStart d n) :
    ℕ ≃ Σ n : ℕ, Fin (d n) := by
  classical
  have hex : ∀ j : ℕ, ∃ n : ℕ, j < blockStart d (n + 1) := by
    intro j
    obtain ⟨m, hm⟩ := hunb j
    cases m with
    | zero => simp [blockStart] at hm
    | succ n => exact ⟨n, hm⟩
  let toN : ℕ → ℕ := fun j => Nat.find (hex j)
  have htoN_lt : ∀ j : ℕ, j < blockStart d (toN j + 1) := fun j => Nat.find_spec (hex j)
  have htoN_ge : ∀ j : ℕ, blockStart d (toN j) ≤ j := by
    intro j
    cases h0 : toN j with
    | zero => simp [blockStart]
    | succ m =>
      have hmin := Nat.find_min (hex j) (show m < toN j by omega)
      push Not at hmin
      exact hmin
  let toFun : ℕ → Σ n : ℕ, Fin (d n) := fun j =>
    ⟨toN j, ⟨j - blockStart d (toN j), by
      have h1 := htoN_lt j
      have h2 := htoN_ge j
      rw [blockStart_succ] at h1
      omega⟩⟩
  let invFun : (Σ n : ℕ, Fin (d n)) → ℕ := fun p => blockStart d p.1 + p.2.val
  have hleft : Function.LeftInverse invFun toFun := by
    intro j
    simp only [invFun, toFun]
    have h := htoN_ge j
    omega
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨n, k⟩
    have hj_ge : blockStart d n ≤ blockStart d n + k.val := Nat.le_add_right _ _
    have hj_lt : blockStart d n + k.val < blockStart d (n + 1) := by
      rw [blockStart_succ]; omega
    have htoN_eq : toN (blockStart d n + k.val) = n := by
      have hle : toN (blockStart d n + k.val) ≤ n := Nat.find_min' (hex _) hj_lt
      by_contra hne
      have hlt : toN (blockStart d n + k.val) + 1 ≤ n := by omega
      have h1 := htoN_lt (blockStart d n + k.val)
      have h2 := blockStart_mono d hlt
      omega
    refine Sigma.ext htoN_eq ?_
    refine (Fin.heq_ext_iff (by dsimp only [toFun, invFun]; rw [htoN_eq])).mpr ?_
    change blockStart d n + k.val - blockStart d (toN (blockStart d n + k.val)) = k.val
    rw [htoN_eq]
    omega
  exact ⟨toFun, invFun, hleft, hright⟩

lemma exists_tendsto_orthog_series {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {v : ℕ → E} (horth : ∀ i j : ℕ, i ≠ j → inner ℝ (v i) (v j) = 0)
    (hsumm : Summable (fun j => ‖v j‖ ^ 2)) :
    ∃ S : E, Tendsto (fun K : ℕ => ∑ j ∈ Finset.range K, v j) atTop (𝓝 S) := by
  have hpyth : ∀ s : Finset ℕ, ‖∑ j ∈ s, v j‖ ^ 2 = ∑ j ∈ s, ‖v j‖ ^ 2 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih]
      have hinner0 : inner ℝ (v a) (∑ j ∈ s, v j) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj => horth a j (fun h => ha (h ▸ hj))
      rw [hinner0]; ring
  have hcauchy : CauchySeq (fun K : ℕ => ∑ j ∈ Finset.range K, v j) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcs := hsumm.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at hcs
    obtain ⟨N, hN⟩ := hcs (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hsym : ∀ a b : ℕ, N ≤ a → a ≤ b → dist (∑ j ∈ Finset.range a, v j) (∑ j ∈ Finset.range b, v j) < ε := by
      intro a b ha hab
      rw [dist_eq_norm, norm_sub_rev]
      have hdiff : ∑ j ∈ Finset.range b, v j - ∑ j ∈ Finset.range a, v j =
          ∑ j ∈ Finset.Ico a b, v j := by
        rw [← Finset.sum_range_add_sum_Ico v hab, add_sub_cancel_left]
      rw [hdiff]
      have hsq : ‖∑ j ∈ Finset.Ico a b, v j‖ ^ 2 =
          (∑ j ∈ Finset.range b, ‖v j‖ ^ 2) - (∑ j ∈ Finset.range a, ‖v j‖ ^ 2) := by
        rw [hpyth, ← Finset.sum_range_add_sum_Ico (fun j => ‖v j‖ ^ 2) hab, add_sub_cancel_left]
      have hdist := hN b (le_trans ha hab) a ha
      rw [Real.dist_eq, abs_of_nonneg (by
        rw [← hsq]; exact sq_nonneg _)] at hdist
      have hlt_sq : ‖∑ j ∈ Finset.Ico a b, v j‖ ^ 2 < ε ^ 2 := by linarith
      have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at hsqrt
    rcases le_total m n with hmn | hnm
    · exact hsym m n hm hmn
    · rw [dist_comm]; exact hsym n m hn hnm
  exact cauchySeq_tendsto_of_complete hcauchy

noncomputable def radEps (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 2))

noncomputable def radCutoff (n : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition ((r - (1 + radEps n)) / radEps n) *
    Real.smoothTransition (((2 - radEps n) - r) / radEps n)

lemma radCutoff_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (radCutoff n) := by
  unfold radCutoff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => (r - (1 + radEps n)) / radEps n) := by fun_prop
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => (2 - radEps n - r) / radEps n) := by fun_prop
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

lemma radCutoff_bounds (n : ℕ) (r : ℝ) : 0 ≤ radCutoff n r ∧ radCutoff n r ≤ 1 := by
  unfold radCutoff
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

lemma radCutoff_zero_of_le (n : ℕ) {r : ℝ} (hr : r ≤ 1 + radEps n) :
    radCutoff n r = 0 := by
  unfold radCutoff
  have hε : 0 < radEps n := by unfold radEps; positivity
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), zero_mul]

lemma radCutoff_zero_of_ge (n : ℕ) {r : ℝ} (hr : 2 - radEps n ≤ r) :
    radCutoff n r = 0 := by
  unfold radCutoff
  have hε : 0 < radEps n := by unfold radEps; positivity
  rw [Real.smoothTransition.zero_of_nonpos (x := ((2 - radEps n) - r) / radEps n)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), mul_zero]

lemma radCutoff_one_of_mem (n : ℕ) {r : ℝ}
    (h1 : 1 + 2 * radEps n ≤ r) (h2 : r ≤ 2 - 2 * radEps n) :
    radCutoff n r = 1 := by
  unfold radCutoff
  have hε : 0 < radEps n := by unfold radEps; positivity
  have ha : 1 ≤ (r - (1 + radEps n)) / radEps n := by
    rw [one_le_div hε]; linarith
  have hb : 1 ≤ (2 - radEps n - r) / radEps n := by
    rw [one_le_div hε]; linarith
  rw [Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb, mul_one]

lemma radCutoff_deriv_mul_bound {R' : ℝ → ℝ} (hR'_cd : ContDiffOn ℝ 1 R' (Set.Icc (1 : ℝ) 2))
    (hR'_1 : R' 1 = 0) (hR'_2 : R' 2 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (r : ℝ), r ∈ Set.Ioo (1 : ℝ) 2 →
      |deriv (radCutoff n) r * R' r| ≤ C := by
  have hst_cont : Continuous (fun t => |deriv Real.smoothTransition t|) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).abs
  obtain ⟨M0, hM0_nn, hM0⟩ : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M0 := by
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hst_cont).isBounded.subset_closedBall 0
    refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · have h1 := hB ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have h0 : deriv Real.smoothTransition t = 0 := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        rcases ht with hlt | hgt
        · have hEq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hlt] with s hs
            exact Real.smoothTransition.zero_of_nonpos hs.le
          rw [hEq.deriv_eq, deriv_const]
        · have hEq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hgt] with s hs
            exact Real.smoothTransition.one_of_one_le hs.le
          rw [hEq.deriv_eq, deriv_const]
      rw [h0, abs_zero]; exact le_max_right _ _

  have hR'_deriv_cont : ContinuousOn (derivWithin R' (Set.Icc (1 : ℝ) 2)) (Set.Icc (1 : ℝ) 2) :=
    hR'_cd.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2)) le_rfl
  obtain ⟨MR, hMR_nn, hMR⟩ : ∃ MR : ℝ, 0 ≤ MR ∧ ∀ r ∈ Set.Icc (1 : ℝ) 2,
      ‖derivWithin R' (Set.Icc (1 : ℝ) 2) r‖ ≤ MR := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hR'_deriv_cont.norm).isBounded.subset_closedBall 0
    refine ⟨max B 0, le_max_right _ _, fun r hr => ?_⟩
    have h1 := hB ⟨r, hr, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  have hR'_mvt : ∀ r ∈ Set.Icc (1 : ℝ) 2, |R' r| ≤ MR * (r - 1) ∧ |R' r| ≤ MR * (2 - r) := by
    intro r hr
    have h1 := Convex.norm_image_sub_le_of_norm_derivWithin_le
      (hR'_cd.differentiableOn (by simp)) hMR (convex_Icc (1 : ℝ) 2) ⟨le_rfl, by norm_num⟩ hr
    have h2 := Convex.norm_image_sub_le_of_norm_derivWithin_le
      (hR'_cd.differentiableOn (by simp)) hMR (convex_Icc (1 : ℝ) 2) ⟨by norm_num, le_rfl⟩ hr
    rw [hR'_1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      show |r - 1| = r - 1 from abs_of_nonneg (by linarith [hr.1])] at h1
    rw [hR'_2, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
      show |2 - r| = 2 - r from abs_of_nonneg (by linarith [hr.2])] at h2
    exact ⟨h1, h2⟩
  refine ⟨4 * M0 * MR, by positivity, fun n r hr => ?_⟩
  set ε : ℝ := radEps n
  have hε_pos : 0 < ε := by unfold ε radEps; positivity
  have hε_le : ε ≤ 1 / 8 := by
    simp only [ε, radEps]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

  have hderiv_val : deriv (radCutoff n) r =
      (deriv Real.smoothTransition ((r - (1 + ε)) / ε) / ε) * Real.smoothTransition (((2 - ε) - r) / ε) -
      Real.smoothTransition ((r - (1 + ε)) / ε) * (deriv Real.smoothTransition (((2 - ε) - r) / ε) / ε) := by
    have hd1 : HasDerivAt (fun s : ℝ => Real.smoothTransition ((s - (1 + ε)) / ε))
        (deriv Real.smoothTransition ((r - (1 + ε)) / ε) / ε) r := by
      have ha : HasDerivAt (fun s : ℝ => (s - (1 + ε)) / ε) (1 / ε) r := by
        simpa using ((hasDerivAt_id r).sub_const (1 + ε)).div_const ε
      refine (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp r ha).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun s : ℝ => Real.smoothTransition (((2 - ε) - s) / ε))
        (-(deriv Real.smoothTransition (((2 - ε) - r) / ε) / ε)) r := by
      have hb : HasDerivAt (fun s : ℝ => ((2 - ε) - s) / ε) (-(1 / ε)) r := by
        refine (((hasDerivAt_const r (2 - ε)).sub (hasDerivAt_id r)).div_const ε).congr_deriv ?_
        ring
      refine (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp r hb).congr_deriv ?_
      ring
    have hmul : HasDerivAt (radCutoff n)
        (deriv Real.smoothTransition ((r - (1 + ε)) / ε) / ε * Real.smoothTransition (((2 - ε) - r) / ε) +
         Real.smoothTransition ((r - (1 + ε)) / ε) * -(deriv Real.smoothTransition (((2 - ε) - r) / ε) / ε)) r :=
      hd1.mul hd2
    rw [hmul.deriv]; ring
  rw [hderiv_val, abs_mul]

  by_cases hleft : r ≤ 1 + 2 * ε
  · have hderiv_le : |(deriv Real.smoothTransition ((r - (1 + ε)) / ε) / ε) *
        Real.smoothTransition (((2 - ε) - r) / ε) -
        Real.smoothTransition ((r - (1 + ε)) / ε) *
        (deriv Real.smoothTransition (((2 - ε) - r) / ε) / ε)| ≤ 2 * M0 / ε := by
      have h1 : |(deriv Real.smoothTransition ((r - (1 + ε)) / ε) / ε) *
          Real.smoothTransition (((2 - ε) - r) / ε)| ≤ M0 / ε := by
        rw [abs_mul, abs_div, abs_of_pos hε_pos, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        calc |deriv Real.smoothTransition _| / ε * Real.smoothTransition _
            ≤ (M0 / ε) * 1 := mul_le_mul (div_le_div_of_nonneg_right (hM0 _) hε_pos.le)
              (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (by positivity)
          _ = M0 / ε := mul_one _
      have h2 : |Real.smoothTransition ((r - (1 + ε)) / ε) *
          (deriv Real.smoothTransition (((2 - ε) - r) / ε) / ε)| ≤ M0 / ε := by
        rw [abs_mul, abs_div, abs_of_pos hε_pos, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        calc Real.smoothTransition _ * (|deriv Real.smoothTransition _| / ε)
            ≤ 1 * (M0 / ε) := mul_le_mul (Real.smoothTransition.le_one _)
              (div_le_div_of_nonneg_right (hM0 _) hε_pos.le) (by positivity) zero_le_one
          _ = M0 / ε := one_mul _
      have htri := abs_sub ((deriv Real.smoothTransition ((r - (1 + ε)) / ε) / ε) *
        Real.smoothTransition (((2 - ε) - r) / ε))
        (Real.smoothTransition ((r - (1 + ε)) / ε) *
        (deriv Real.smoothTransition (((2 - ε) - r) / ε) / ε))
      have hsum : M0 / ε + M0 / ε = 2 * M0 / ε := by ring
      linarith
    have hR_le : |R' r| ≤ MR * (2 * ε) :=
      (hR'_mvt r (Ioo_subset_Icc_self hr)).1.trans (mul_le_mul_of_nonneg_left (by linarith) hMR_nn)
    calc _ ≤ (2 * M0 / ε) * (MR * (2 * ε)) :=
          mul_le_mul hderiv_le hR_le (abs_nonneg _) (by positivity)
      _ = 4 * M0 * MR := by field_simp [hε_pos.ne']; ring
  · by_cases hright : 2 - 2 * ε ≤ r
    · have hderiv_le : |(deriv Real.smoothTransition ((r - (1 + ε)) / ε) / ε) *
          Real.smoothTransition (((2 - ε) - r) / ε) -
          Real.smoothTransition ((r - (1 + ε)) / ε) *
          (deriv Real.smoothTransition (((2 - ε) - r) / ε) / ε)| ≤ 2 * M0 / ε := by
        have h1 : |(deriv Real.smoothTransition ((r - (1 + ε)) / ε) / ε) *
            Real.smoothTransition (((2 - ε) - r) / ε)| ≤ M0 / ε := by
          rw [abs_mul, abs_div, abs_of_pos hε_pos, abs_of_nonneg (Real.smoothTransition.nonneg _)]
          calc |deriv Real.smoothTransition _| / ε * Real.smoothTransition _
              ≤ (M0 / ε) * 1 := mul_le_mul (div_le_div_of_nonneg_right (hM0 _) hε_pos.le)
                (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (by positivity)
            _ = M0 / ε := mul_one _
        have h2 : |Real.smoothTransition ((r - (1 + ε)) / ε) *
            (deriv Real.smoothTransition (((2 - ε) - r) / ε) / ε)| ≤ M0 / ε := by
          rw [abs_mul, abs_div, abs_of_pos hε_pos, abs_of_nonneg (Real.smoothTransition.nonneg _)]
          calc Real.smoothTransition _ * (|deriv Real.smoothTransition _| / ε)
              ≤ 1 * (M0 / ε) := mul_le_mul (Real.smoothTransition.le_one _)
                (div_le_div_of_nonneg_right (hM0 _) hε_pos.le) (by positivity) zero_le_one
            _ = M0 / ε := one_mul _
        have htri := abs_sub ((deriv Real.smoothTransition ((r - (1 + ε)) / ε) / ε) *
          Real.smoothTransition (((2 - ε) - r) / ε))
          (Real.smoothTransition ((r - (1 + ε)) / ε) *
          (deriv Real.smoothTransition (((2 - ε) - r) / ε) / ε))
        have hsum : M0 / ε + M0 / ε = 2 * M0 / ε := by ring
        linarith
      have hR_le : |R' r| ≤ MR * (2 * ε) :=
        (hR'_mvt r (Ioo_subset_Icc_self hr)).2.trans (mul_le_mul_of_nonneg_left (by linarith) hMR_nn)
      calc _ ≤ (2 * M0 / ε) * (MR * (2 * ε)) :=
            mul_le_mul hderiv_le hR_le (abs_nonneg _) (by positivity)
        _ = 4 * M0 * MR := by field_simp [hε_pos.ne']; ring
    ·
      push Not at hleft hright
      have hEq : radCutoff n =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
        have hopen : IsOpen (Set.Ioo (1 + 2 * ε) (2 - 2 * ε)) := isOpen_Ioo
        filter_upwards [hopen.mem_nhds ⟨hleft, hright⟩] with s hs
        exact radCutoff_one_of_mem n hs.1.le hs.2.le
      have h0 : deriv (radCutoff n) r = 0 := by rw [hEq.deriv_eq, deriv_const]
      rw [hderiv_val] at h0
      rw [h0, abs_zero, zero_mul]
      positivity

lemma hasFDerivAt_norm_space4 {x : Space 4} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space 4 => ‖y‖)
      ((1 / (2 * ‖x‖)) • ∑ j : Fin 4, (2 * x.ofLp j) • (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ)) x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_eq : (fun y : Space 4 => ‖y‖ ^ 2) = (fun y : Space 4 => ∑ j : Fin 4, y.ofLp j ^ 2) := by
    ext y
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
  have hnorm_eq : (fun y : Space 4 => ‖y‖) = (fun y : Space 4 => √(∑ j : Fin 4, y.ofLp j ^ 2)) := by
    ext y; rw [← congr_fun hsq_eq y, Real.sqrt_sq (norm_nonneg y)]
  have hsum_d : HasFDerivAt (fun y : Space 4 => ∑ j : Fin 4, y.ofLp j ^ 2)
      (∑ j : Fin 4, (2 * x.ofLp j) • (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ)) x := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have hproj : HasFDerivAt (fun y : Space 4 => y.ofLp j) (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ).hasFDerivAt
    refine (hproj.pow 2).congr_fderiv ?_
    ext v; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hsum_pos : ∑ j : Fin 4, x.ofLp j ^ 2 ≠ 0 := by
    rw [← congr_fun hsq_eq x]; exact pow_ne_zero 2 hnorm_pos.ne'
  have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * √(∑ j : Fin 4, x.ofLp j ^ 2))) (∑ j : Fin 4, x.ofLp j ^ 2) :=
    Real.hasDerivAt_sqrt hsum_pos
  rw [hnorm_eq]
  have h1 : √(∑ j : Fin 4, x.ofLp j ^ 2) = ‖x‖ := (congr_fun hnorm_eq x).symm
  rw [h1] at hsqrt_d
  exact hsqrt_d.comp_hasFDerivAt x hsum_d

lemma fderiv_radial_comp_single {f : ℝ → ℝ} {f' : ℝ} {x : Space 4} (hx : x ≠ 0)
    (hf : HasDerivAt f f' ‖x‖) (i : Fin 4) :
    HasFDerivAt (fun y : Space 4 => f ‖y‖)
      (f' • ((1 / (2 * ‖x‖)) • ∑ j : Fin 4, (2 * x.ofLp j) • (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ))) x ∧
    fderiv ℝ (fun y : Space 4 => f ‖y‖) x (EuclideanSpace.single i 1) = f' * (x.ofLp i / ‖x‖) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := hf.comp_hasFDerivAt x (hasFDerivAt_norm_space4 hx)
  refine ⟨hcomp, ?_⟩
  change fderiv ℝ (f ∘ norm) x (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hproj : ∀ j : Fin 4, (EuclideanSpace.proj j : Space 4 →L[ℝ] ℝ) (EuclideanSpace.single i 1) =
      if j = i then 1 else 0 := fun j => PiLp.single_apply 2 ℝ i 1 j
  simp_rw [hproj]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  field_simp [hnorm_pos.ne']

noncomputable def modeVal (R : ℝ → ℝ) (ℓ : ℕ) (P : P4) (x : Space 4) : ℝ :=
  if x = 0 then 0 else (R ‖x‖ / ‖x‖ ^ ℓ) * evalP P x

noncomputable def modeGradCoord (R R' : ℝ → ℝ) (ℓ : ℕ) (P : P4) (i : Fin 4) (x : Space 4) : ℝ :=
  if x = 0 then 0 else
    ((R' ‖x‖ * ‖x‖ - (ℓ : ℝ) * R ‖x‖) / ‖x‖ ^ (ℓ + 2)) * x.ofLp i * evalP P x +
    (R ‖x‖ / ‖x‖ ^ ℓ) * evalP (MvPolynomial.pderiv i P) x

noncomputable def modeGrad (R R' : ℝ → ℝ) (ℓ : ℕ) (P : P4) (x : Space 4) : Space 4 :=
  WithLp.toLp 2 (fun i : Fin 4 => modeGradCoord R R' ℓ P i x)

lemma inner_radial_modeGrad (R R' : ℝ → ℝ) {ℓ : ℕ} {P : P4}
    (heuler : ∀ x : Space 4, ∑ i : Fin 4, x.ofLp i * evalP (MvPolynomial.pderiv i P) x = (ℓ : ℝ) * evalP P x)
    (hhom : ∀ (r : ℝ) (x : Space 4), evalP P (r • x) = r ^ ℓ * evalP P x)
    {x : Space 4} (hx : x ≠ 0) :
    inner ℝ (‖x‖⁻¹ • x) (modeGrad R R' ℓ P x) = R' ‖x‖ * evalP P (‖x‖⁻¹ • x) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_sq : ∑ i : Fin 4, x.ofLp i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
  rw [PiLp.inner_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, modeGrad, WithLp.ofLp_toLp, modeGradCoord, hx, ↓reduceIte,
    RCLike.inner_apply, conj_trivial]
  have hrew : ∑ i : Fin 4,
      (((R' ‖x‖ * ‖x‖ - (ℓ : ℝ) * R ‖x‖) / ‖x‖ ^ (ℓ + 2)) * x.ofLp i * evalP P x +
       (R ‖x‖ / ‖x‖ ^ ℓ) * evalP (MvPolynomial.pderiv i P) x) * (‖x‖⁻¹ * x.ofLp i) =
      (((R' ‖x‖ * ‖x‖ - (ℓ : ℝ) * R ‖x‖) / ‖x‖ ^ (ℓ + 2)) * ‖x‖⁻¹ * evalP P x) * (∑ i : Fin 4, x.ofLp i ^ 2) +
      ((R ‖x‖ / ‖x‖ ^ ℓ) * ‖x‖⁻¹) * (∑ i : Fin 4, x.ofLp i * evalP (MvPolynomial.pderiv i P) x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew, hnorm_sq, heuler x, hhom ‖x‖⁻¹ x, inv_pow]
  have hne : ‖x‖ ≠ 0 := hnorm_pos.ne'
  have hpow : ‖x‖ ^ (ℓ + 2) = ‖x‖ ^ ℓ * ‖x‖ ^ 2 := by rw [pow_add]
  rw [hpow]
  field_simp [hne]
  ring

lemma fderiv_modeVal_single {R R' : ℝ → ℝ} {ℓ : ℕ} {P : P4}
    (hR : ∀ r ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt R (R' r) r)
    (hP_diff : ∀ x : Space 4, DifferentiableAt ℝ (evalP P) x)
    (hP_deriv : ∀ (x : Space 4) (i : Fin 4), fderiv ℝ (evalP P) x (EuclideanSpace.single i 1) = evalP (MvPolynomial.pderiv i P) x)
    {x : Space 4} (hx : x ∈ shell4) (i : Fin 4) :
    fderiv ℝ (modeVal R ℓ P) x (EuclideanSpace.single i 1) = modeGradCoord R R' ℓ P i x := by
  have hxne : x ≠ 0 := by intro h0; subst h0; simp [shell4] at hx; linarith
  have hnorm_pos : 0 < ‖x‖ := by linarith [hx.1]

  let f : ℝ → ℝ := fun r => R r / r ^ ℓ
  let f' : ℝ := (R' ‖x‖ * ‖x‖ - (ℓ : ℝ) * R ‖x‖) / ‖x‖ ^ (ℓ + 1)
  have hf_deriv : HasDerivAt f f' ‖x‖ := by
    have hpow : HasDerivAt (fun r : ℝ => r ^ ℓ) ((ℓ : ℝ) * ‖x‖ ^ (ℓ - 1)) ‖x‖ := hasDerivAt_pow ℓ ‖x‖
    refine ((hR ‖x‖ hx).div hpow (pow_ne_zero ℓ hnorm_pos.ne')).congr_deriv ?_
    simp only [f']
    cases ℓ with
    | zero => simp; field_simp [hnorm_pos.ne']
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have h1 : ‖x‖ ^ (k + 1 + 1) = ‖x‖ ^ (k + 1) * ‖x‖ := pow_succ _ _
      have h2 : ‖x‖ ^ (k + 1) = ‖x‖ ^ k * ‖x‖ := pow_succ _ _
      field_simp [hnorm_pos.ne']
      rw [h1, h2]; ring
  have hfrad := fderiv_radial_comp_single hxne hf_deriv i
  have hmul : HasFDerivAt (fun y : Space 4 => f ‖y‖ * evalP P y)
      (f ‖x‖ • fderiv ℝ (evalP P) x + evalP P x • fderiv ℝ (fun y => f ‖y‖) x) x := by
    have h1 : HasFDerivAt (fun y : Space 4 => f ‖y‖) (fderiv ℝ (fun y => f ‖y‖) x) x := by
      rw [hfrad.1.fderiv]; exact hfrad.1
    exact h1.mul (hP_diff x).hasFDerivAt
  have hEq : modeVal R ℓ P =ᶠ[𝓝 x] (fun y : Space 4 => f ‖y‖ * evalP P y) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm_pos] with y hy
    have hyne : y ≠ 0 := norm_pos_iff.mp hy
    simp [modeVal, f, hyne]
  rw [hEq.fderiv_eq, hmul.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hP_deriv x i, hfrad.2, modeGradCoord, hxne, ↓reduceIte, f, f']
  have hpow : ‖x‖ ^ (ℓ + 2) = ‖x‖ ^ (ℓ + 1) * ‖x‖ := pow_succ _ _
  rw [hpow]
  field_simp [hnorm_pos.ne']
  ring

lemma div_modeGrad_eq_neg_lam_mul {R R' : ℝ → ℝ} {ℓ : ℕ} {lam : ℝ} {P : P4}
    (hR : ∀ r ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt R (R' r) r)
    (hR' : ∀ r ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt R' ((((ℓ * (ℓ + 2) : ℝ) * r - lam * r ^ 3) * R r - 3 * r ^ 2 * R' r) / r ^ 3) r)
    (hP_diff : ∀ (p : P4) (x : Space 4), DifferentiableAt ℝ (evalP p) x)
    (hP_deriv : ∀ (p : P4) (x : Space 4) (i : Fin 4), fderiv ℝ (evalP p) x (EuclideanSpace.single i 1) = evalP (MvPolynomial.pderiv i p) x)
    (heuler : ∀ x : Space 4, ∑ i : Fin 4, x.ofLp i * evalP (MvPolynomial.pderiv i P) x = (ℓ : ℝ) * evalP P x)
    (hlap : ∀ x : Space 4, ∑ i : Fin 4, evalP (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) x = 0)
    {x : Space 4} (hx : x ∈ shell4) :
    ∑ i : Fin 4, fderiv ℝ (modeGradCoord R R' ℓ P i) x (EuclideanSpace.single i 1) =
      -lam * modeVal R ℓ P x := by
  have hxne : x ≠ 0 := by intro h0; subst h0; simp [shell4] at hx; linarith
  have hnorm_pos : 0 < ‖x‖ := by linarith [hx.1]
  have hnorm_sq : ∑ i : Fin 4, x.ofLp i ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]

  let f : ℝ → ℝ := fun r => R r / r ^ ℓ
  let g : ℝ → ℝ := fun r => (R' r * r - (ℓ : ℝ) * R r) / r ^ (ℓ + 2)
  have hf_d : HasDerivAt f (g ‖x‖ * ‖x‖) ‖x‖ := by
    have hpow : HasDerivAt (fun r : ℝ => r ^ ℓ) ((ℓ : ℝ) * ‖x‖ ^ (ℓ - 1)) ‖x‖ := hasDerivAt_pow ℓ ‖x‖
    refine ((hR ‖x‖ hx).div hpow (pow_ne_zero ℓ hnorm_pos.ne')).congr_deriv ?_
    simp only [g]
    cases ℓ with
    | zero => simp; field_simp [hnorm_pos.ne']
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have h1 : ‖x‖ ^ (k + 1 + 2) = ‖x‖ ^ (k + 1) * ‖x‖ ^ 2 := pow_add _ _ _
      have h2 : ‖x‖ ^ (k + 1) = ‖x‖ ^ k * ‖x‖ := pow_succ _ _
      field_simp [hnorm_pos.ne']
      rw [h1, h2]; ring
  set g' : ℝ :=
    (((((ℓ * (ℓ + 2) : ℝ) * ‖x‖ - lam * ‖x‖ ^ 3) * R ‖x‖ - 3 * ‖x‖ ^ 2 * R' ‖x‖) / ‖x‖ ^ 3 * ‖x‖ +
      R' ‖x‖ - (ℓ : ℝ) * R' ‖x‖) * ‖x‖ ^ (ℓ + 2) -
     (R' ‖x‖ * ‖x‖ - (ℓ : ℝ) * R ‖x‖) * (((ℓ + 2 : ℕ) : ℝ) * ‖x‖ ^ (ℓ + 1))) / (‖x‖ ^ (ℓ + 2)) ^ 2
  have hg_d : HasDerivAt g g' ‖x‖ := by
    have hnum : HasDerivAt (fun r => R' r * r - (ℓ : ℝ) * R r)
        ((((ℓ * (ℓ + 2) : ℝ) * ‖x‖ - lam * ‖x‖ ^ 3) * R ‖x‖ - 3 * ‖x‖ ^ 2 * R' ‖x‖) / ‖x‖ ^ 3 * ‖x‖ +
          R' ‖x‖ - (ℓ : ℝ) * R' ‖x‖) ‖x‖ := by
      have h1 := (hR' ‖x‖ hx).mul (hasDerivAt_id' ‖x‖)
      have h2 := (hR ‖x‖ hx).const_mul (ℓ : ℝ)
      refine (h1.sub h2).congr_deriv ?_; ring
    have hden : HasDerivAt (fun r : ℝ => r ^ (ℓ + 2)) (((ℓ + 2 : ℕ) : ℝ) * ‖x‖ ^ (ℓ + 1)) ‖x‖ := by
      simpa using hasDerivAt_pow (ℓ + 2) ‖x‖
    exact hnum.div hden (pow_ne_zero (ℓ + 2) hnorm_pos.ne')

  have hrad_id : g' * ‖x‖ + (2 * (ℓ : ℝ) + 4) * g ‖x‖ = -lam * f ‖x‖ := by
    simp only [g', g, f]
    have h1 : ‖x‖ ^ (ℓ + 2) = ‖x‖ ^ ℓ * ‖x‖ ^ 2 := pow_add _ _ _
    have h2 : ‖x‖ ^ (ℓ + 1) = ‖x‖ ^ ℓ * ‖x‖ := pow_succ _ _
    rw [h1, h2]
    push_cast
    field_simp [hnorm_pos.ne']
    ring

  have hterm : ∀ i : Fin 4,
      fderiv ℝ (modeGradCoord R R' ℓ P i) x (EuclideanSpace.single i 1) =
      g' * (x.ofLp i ^ 2 / ‖x‖) * evalP P x +
      g ‖x‖ * evalP P x +
      2 * g ‖x‖ * x.ofLp i * evalP (MvPolynomial.pderiv i P) x +
      f ‖x‖ * evalP (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) x := by
    intro i
    have hEq : modeGradCoord R R' ℓ P i =ᶠ[𝓝 x]
        (fun y : Space 4 => (g ‖y‖ * y.ofLp i) * evalP P y + f ‖y‖ * evalP (MvPolynomial.pderiv i P) y) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hnorm_pos] with y hy
      have hyne : y ≠ 0 := norm_pos_iff.mp hy
      simp [modeGradCoord, g, f, hyne]
    rw [hEq.fderiv_eq]
    have hfr := fderiv_radial_comp_single hxne hf_d i
    have hgr := fderiv_radial_comp_single hxne hg_d i
    have h1_d : HasFDerivAt (fun y : Space 4 => g ‖y‖) (fderiv ℝ (fun y => g ‖y‖) x) x := by
      rw [hgr.1.fderiv]; exact hgr.1
    have h2_d : HasFDerivAt (fun y : Space 4 => f ‖y‖) (fderiv ℝ (fun y => f ‖y‖) x) x := by
      rw [hfr.1.fderiv]; exact hfr.1
    have hproj_d : HasFDerivAt (fun y : Space 4 => y.ofLp i) (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ).hasFDerivAt
    have hsum_d : HasFDerivAt
        (fun y : Space 4 => (g ‖y‖ * y.ofLp i) * evalP P y + f ‖y‖ * evalP (MvPolynomial.pderiv i P) y) _ x :=
      ((h1_d.mul hproj_d).mul (hP_diff P x).hasFDerivAt).add
        (h2_d.mul (hP_diff (MvPolynomial.pderiv i P) x).hasFDerivAt)
    rw [hsum_d.fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul, hgr.2, hfr.2, hP_deriv P x i, hP_deriv (MvPolynomial.pderiv i P) x i]
    have hproj_single : (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ) (EuclideanSpace.single i 1) = 1 := by
      simp
    rw [hproj_single]
    field_simp [hnorm_pos.ne']
    ring
  simp_rw [hterm]
  have hsum : ∑ i : Fin 4,
      (g' * (x.ofLp i ^ 2 / ‖x‖) * evalP P x + g ‖x‖ * evalP P x +
       2 * g ‖x‖ * x.ofLp i * evalP (MvPolynomial.pderiv i P) x +
       f ‖x‖ * evalP (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) x) =
      (g' / ‖x‖ * evalP P x) * (∑ i : Fin 4, x.ofLp i ^ 2) +
      4 * g ‖x‖ * evalP P x +
      (2 * g ‖x‖) * (∑ i : Fin 4, x.ofLp i * evalP (MvPolynomial.pderiv i P) x) +
      f ‖x‖ * (∑ i : Fin 4, evalP (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) x) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, Finset.mul_sum]
    congr 1; congr 1; congr 1
    · refine Finset.sum_congr rfl fun i _ => by ring
    · ring
    · refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, hnorm_sq, heuler x, hlap x, mul_zero, add_zero]
  simp only [modeVal, hxne, ↓reduceIte]
  have hsimpl : g' / ‖x‖ * evalP P x * ‖x‖ ^ 2 + 4 * g ‖x‖ * evalP P x + 2 * g ‖x‖ * ((ℓ : ℝ) * evalP P x) =
      (g' * ‖x‖ + (2 * (ℓ : ℝ) + 4) * g ‖x‖) * evalP P x := by
    field_simp [hnorm_pos.ne']; ring
  rw [hsimpl, hrad_id]
  simp only [f]; ring

lemma blockEquiv_symm_apply (d : ℕ → ℕ) (hunb : ∀ K : ℕ, ∃ n : ℕ, K < blockStart d n)
    (n : ℕ) (k : Fin (d n)) :
    (blockEquiv d hunb).symm ⟨n, k⟩ = blockStart d n + k.val := rfl

lemma blockEquiv_fst_mono (d : ℕ → ℕ) (hunb : ∀ K : ℕ, ∃ n : ℕ, K < blockStart d n) :
    Monotone (fun j => (blockEquiv d hunb j).1) := by
  intro j₁ j₂ hj
  by_contra hlt
  push Not at hlt
  set e := blockEquiv d hunb
  have h1 : j₁ = blockStart d (e j₁).1 + (e j₁).2.val := (e.symm_apply_apply j₁).symm
  have h2 : j₂ = blockStart d (e j₂).1 + (e j₂).2.val := (e.symm_apply_apply j₂).symm
  have hlt2 : j₂ < blockStart d ((e j₂).1 + 1) := by
    rw [blockStart_succ]; omega
  have hle : blockStart d ((e j₂).1 + 1) ≤ blockStart d (e j₁).1 :=
    blockStart_mono d (by omega)
  omega

noncomputable def pairEigval (p : ℕ × ℕ) : ℝ := radEigval p.1 p.2

lemma finite_pairEigval_le (M : ℝ) : Set.Finite {p : ℕ × ℕ | pairEigval p ≤ M} := by
  let L : ℕ := Nat.ceil (4 * max M 0) + 1
  have hsub : {p : ℕ × ℕ | pairEigval p ≤ M} ⊆
      ⋃ ℓ ∈ (Finset.range L : Set ℕ), (fun m : ℕ => (ℓ, m)) '' {m : ℕ | radEigval ℓ m ≤ M} := by
    rintro ⟨ℓ, m⟩ hlm
    have hge := radEigval_ge ℓ m
    have hleM : (ℓ * (ℓ + 2) : ℝ) / 4 ≤ max M 0 := le_trans (le_trans hge hlm) (le_max_left M 0)
    have hℓ_le : (ℓ : ℝ) ≤ 4 * max M 0 := by
      have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      nlinarith
    have hℓ_lt : ℓ < L := lt_of_le_of_lt (Nat.le_ceil _ |> le_trans (by exact_mod_cast (by
      have : (ℓ : ℝ) ≤ (Nat.ceil (4 * max M 0) : ℝ) := le_trans hℓ_le (Nat.le_ceil _)
      exact_mod_cast this : ℓ ≤ Nat.ceil (4 * max M 0)))) (Nat.lt_succ_self _)
    exact Set.mem_biUnion (Finset.mem_range.mpr hℓ_lt) ⟨m, hlm, rfl⟩
  exact ((Finset.finite_toSet (Finset.range L)).biUnion fun ℓ _ =>
    (radEigval_finite_le ℓ M).image _).subset hsub

noncomputable def pairEnum : ℕ ≃ ℕ × ℕ :=
  Classical.choose (exists_equiv_monotone_of_finite_sublevel pairEigval finite_pairEigval_le)

lemma pairEnum_mono : Monotone (fun n => pairEigval (pairEnum n)) :=
  Classical.choose_spec (exists_equiv_monotone_of_finite_sublevel pairEigval finite_pairEigval_le)

noncomputable def pairDim (n : ℕ) : ℕ := dimH (pairEnum n).1

lemma pairDim_unbounded (K : ℕ) : ∃ n : ℕ, K < blockStart pairDim n := by
  let n₀ : ℕ := pairEnum.symm (blockDeg K, 0)
  refine ⟨n₀ + 1, ?_⟩
  rw [blockStart_succ]
  have hdim : pairDim n₀ = dimH (blockDeg K) := by
    simp [pairDim, n₀]
  have hge := dimH_blockDeg_ge K
  have hltK : K < blockSize K := by
    calc K < 2 ^ K := Nat.lt_two_pow_self
      _ ≤ 2 ^ (2 * 4 ^ K + 4) := Nat.pow_le_pow_right (by norm_num) (by
          have h4 : K ≤ 4 ^ K := le_trans (Nat.lt_two_pow_self.le)
            (Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) K)
          omega)
  omega

noncomputable def fullEnum : ℕ ≃ Σ n : ℕ, Fin (pairDim n) :=
  blockEquiv pairDim pairDim_unbounded

noncomputable def idxPair (j : ℕ) : ℕ × ℕ := pairEnum (fullEnum j).1
noncomputable def idxDeg (j : ℕ) : ℕ := (idxPair j).1
noncomputable def idxRad (j : ℕ) : ℕ := (idxPair j).2
noncomputable def idxAng (j : ℕ) : Fin (dimH (idxDeg j)) := (fullEnum j).2

noncomputable def radEigDeriv (ℓ m : ℕ) (r : ℝ) : ℝ :=
  (∫ s in (1 : ℝ)..r, ((ℓ * (ℓ + 2) : ℝ) * s - radEigval ℓ m * s ^ 3) * radEigfun ℓ m s) / r ^ 3

lemma radEigDeriv_zero_endpoints (ℓ m : ℕ) :
    radEigDeriv ℓ m 1 = 0 ∧ radEigDeriv ℓ m 2 = 0 := by
  refine ⟨by simp [radEigDeriv], ?_⟩
  simp [radEigDeriv, (radEigfun_classical ℓ m).2.2.2]

lemma radEigDeriv_eq_deriv_Ioo (ℓ m : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) 2) :
    deriv (radEigfun ℓ m) r = radEigDeriv ℓ m r :=
  ((radEigfun_classical ℓ m).2.2.1 r hr).deriv

lemma radEigDeriv_contDiffOn_Icc (ℓ m : ℕ) :
    ContDiffOn ℝ 1 (radEigDeriv ℓ m) (Set.Icc (1 : ℝ) 2) := by
  obtain ⟨hcd2, hdw, _, _⟩ := radEigfun_classical ℓ m
  have h1 : ContDiffOn ℝ 1 (derivWithin (radEigfun ℓ m) (Set.Icc (1 : ℝ) 2)) (Set.Icc (1 : ℝ) 2) := by
    have h := hcd2.derivWithin (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2)) (m := 1) (by norm_num)
    exact h
  exact h1.congr fun r hr =>
    ((hdw r hr).derivWithin (uniqueDiffOn_Icc (by norm_num : (1 : ℝ) < 2) r hr)).symm

lemma radEigDeriv_contDiffOn_Ioo (ℓ m : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radEigDeriv ℓ m) (Set.Ioo (1 : ℝ) 2) := by
  have h1 := (radEigfun_contDiffOn_Ioo ℓ m).deriv_of_isOpen isOpen_Ioo (m := (⊤ : ℕ∞)) (by simp)
  exact h1.congr fun r hr => (radEigDeriv_eq_deriv_Ioo ℓ m hr).symm

lemma radEigDeriv_hasDerivAt_Ioo (ℓ m : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) 2) :
    HasDerivAt (radEigDeriv ℓ m)
      ((((ℓ * (ℓ + 2) : ℝ) * r - radEigval ℓ m * r ^ 3) * radEigfun ℓ m r -
        3 * r ^ 2 * radEigDeriv ℓ m r) / r ^ 3) r := by
  set Q : ℝ → ℝ := fun s => ((ℓ * (ℓ + 2) : ℝ) * s - radEigval ℓ m * s ^ 3) * radEigfun ℓ m s
  have hQ_cont : ContinuousOn Q (Set.Icc (1 : ℝ) 2) :=
    (Continuous.continuousOn (by fun_prop)).mul (radEigfun_continuousOn ℓ m)
  have hrpos : 0 < r := by linarith [hr.1]
  have : Fact (r ∈ Set.Icc (1 : ℝ) 2) := ⟨Ioo_subset_Icc_self hr⟩
  have hW_dw : HasDerivWithinAt (fun t => ∫ s in (1 : ℝ)..t, Q s) (Q r) (Set.Icc (1 : ℝ) 2) r :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hQ_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ (Ioo_subset_Icc_self hr))).intervalIntegrable)
      (hQ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
      (hQ_cont r (Ioo_subset_Icc_self hr))
  have hW_d : HasDerivAt (fun t => ∫ s in (1 : ℝ)..t, Q s) (Q r) r :=
    hW_dw.hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self)
  have hpow : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by simpa using hasDerivAt_pow 3 r
  refine (hW_d.div hpow (pow_ne_zero 3 hrpos.ne')).congr_deriv ?_
  simp only [radEigDeriv, Q]
  field_simp [hrpos.ne']

noncomputable def eigVal (j : ℕ) : ℝ := radEigval (idxDeg j) (idxRad j)

noncomputable def eigFun (j : ℕ) : Space 4 → ℝ :=
  modeVal (radEigfun (idxDeg j) (idxRad j)) (idxDeg j) (harmPoly (idxDeg j) (idxAng j))

noncomputable def eigGrad (j : ℕ) : Space 4 → Space 4 :=
  modeGrad (radEigfun (idxDeg j) (idxRad j)) (radEigDeriv (idxDeg j) (idxRad j))
    (idxDeg j) (harmPoly (idxDeg j) (idxAng j))

def closedShell4 : Set (Space 4) := {x : Space 4 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

lemma isCompact_closedShell4 : IsCompact closedShell4 :=
  (isCompact_closedBall (0 : Space 4) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun x hx => by simp [Metric.mem_closedBall, dist_zero_right, hx.2]

lemma shell4_subset_closedShell4 : shell4 ⊆ closedShell4 :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

instance instIsFiniteMeasure_volume_shell4 : IsFiniteMeasure (volume.restrict shell4) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hsub : shell4 ⊆ Metric.closedBall (0 : Space 4) 2 := fun x hx => by
    simp [Metric.mem_closedBall, dist_zero_right, hx.2.le]
  exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top

lemma memLp_shell4_of_continuousOn_closedShell4 {E : Type*} [NormedAddCommGroup E]
    {f : Space 4 → E} (hf : ContinuousOn f closedShell4) :
    MemLp f 2 (volume.restrict shell4) := by
  obtain ⟨C, hC⟩ := (isCompact_closedShell4.image_of_continuousOn hf.norm).isBounded.subset_closedBall 0
  refine MemLp.of_bound
    ((hf.mono shell4_subset_closedShell4).aestronglyMeasurable isOpen_shell4.measurableSet)
    (max C 0) ?_
  filter_upwards [ae_restrict_mem isOpen_shell4.measurableSet] with x hx
  have h1 := hC ⟨x, shell4_subset_closedShell4 hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
  exact h1.trans (le_max_left _ _)

lemma continuousOn_eigFun_closedShell4 (j : ℕ) : ContinuousOn (eigFun j) closedShell4 := by
  have hR := radEigfun_continuousOn (idxDeg j) (idxRad j)
  have h1 : ContinuousOn (fun x : Space 4 =>
      (radEigfun (idxDeg j) (idxRad j) ‖x‖ / ‖x‖ ^ idxDeg j) * evalP (harmPoly (idxDeg j) (idxAng j)) x)
      closedShell4 := by
    have hRcomp : ContinuousOn (fun x : Space 4 => radEigfun (idxDeg j) (idxRad j) ‖x‖) closedShell4 :=
      hR.comp continuous_norm.continuousOn fun x hx => hx
    have hpow : ContinuousOn (fun x : Space 4 => ‖x‖ ^ idxDeg j) closedShell4 :=
      (continuous_norm.pow _).continuousOn
    exact (hRcomp.div hpow fun x hx => pow_ne_zero _ (by linarith [hx.1])).mul
      (contDiff_evalP _).continuous.continuousOn
  refine h1.congr fun x hx => ?_
  have hxne : x ≠ 0 := by intro h0; subst h0; simp [closedShell4] at hx; linarith
  simp [eigFun, modeVal, hxne]

lemma continuousOn_eigGrad_closedShell4 (j : ℕ) : ContinuousOn (eigGrad j) closedShell4 := by
  have hR := radEigfun_continuousOn (idxDeg j) (idxRad j)
  have hR' := (radEigDeriv_contDiffOn_Icc (idxDeg j) (idxRad j)).continuousOn
  have hcoord : ∀ i : Fin 4, ContinuousOn (fun x : Space 4 => (eigGrad j x).ofLp i) closedShell4 := by
    intro i
    have hRcomp : ContinuousOn (fun x : Space 4 => radEigfun (idxDeg j) (idxRad j) ‖x‖) closedShell4 :=
      hR.comp continuous_norm.continuousOn fun _ hx => hx
    have hR'comp : ContinuousOn (fun x : Space 4 => radEigDeriv (idxDeg j) (idxRad j) ‖x‖) closedShell4 :=
      hR'.comp continuous_norm.continuousOn fun _ hx => hx
    have ht1 : ContinuousOn (fun x : Space 4 =>
        ((radEigDeriv (idxDeg j) (idxRad j) ‖x‖ * ‖x‖ -
          (idxDeg j : ℝ) * radEigfun (idxDeg j) (idxRad j) ‖x‖) / ‖x‖ ^ (idxDeg j + 2)) *
          x.ofLp i * evalP (harmPoly (idxDeg j) (idxAng j)) x +
        (radEigfun (idxDeg j) (idxRad j) ‖x‖ / ‖x‖ ^ idxDeg j) *
          evalP (MvPolynomial.pderiv i (harmPoly (idxDeg j) (idxAng j))) x) closedShell4 := by
      have hnum : ContinuousOn (fun x : Space 4 =>
          radEigDeriv (idxDeg j) (idxRad j) ‖x‖ * ‖x‖ -
          (idxDeg j : ℝ) * radEigfun (idxDeg j) (idxRad j) ‖x‖) closedShell4 :=
        (hR'comp.mul continuous_norm.continuousOn).sub (continuousOn_const.mul hRcomp)
      have hden1 : ContinuousOn (fun x : Space 4 => ‖x‖ ^ (idxDeg j + 2)) closedShell4 :=
        (continuous_norm.pow _).continuousOn
      have hden2 : ContinuousOn (fun x : Space 4 => ‖x‖ ^ idxDeg j) closedShell4 :=
        (continuous_norm.pow _).continuousOn
      have hxi : ContinuousOn (fun x : Space 4 => x.ofLp i) closedShell4 :=
        (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).continuousOn
      exact (((hnum.div hden1 fun x hx => pow_ne_zero _ (by linarith [hx.1])).mul hxi).mul
        (contDiff_evalP _).continuous.continuousOn).add
        ((hRcomp.div hden2 fun x hx => pow_ne_zero _ (by linarith [hx.1])).mul
          (contDiff_evalP _).continuous.continuousOn)
    refine ht1.congr fun x hx => ?_
    have hxne : x ≠ 0 := by intro h0; subst h0; simp [closedShell4] at hx; linarith
    simp [eigGrad, modeGrad, modeGradCoord, hxne]
  have hpi : ContinuousOn (fun x : Space 4 => fun i : Fin 4 => (eigGrad j x).ofLp i) closedShell4 :=
    continuousOn_pi.mpr hcoord
  have hcomp := (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).continuousOn.comp hpi
    (fun _ _ => Set.mem_univ _)
  exact hcomp.congr fun _ _ => rfl

lemma eigFun_contDiffOn_shell4 (j : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (eigFun j) shell4 := by
  have hR := radEigfun_contDiffOn_Ioo (idxDeg j) (idxRad j)
  have hnorm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Space 4 => ‖x‖) shell4 :=
    fun x hx => (contDiffAt_norm ℝ (by intro h0; subst h0; simp [shell4] at hx; linarith)).contDiffWithinAt
  have hRcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Space 4 => radEigfun (idxDeg j) (idxRad j) ‖x‖) shell4 :=
    hR.comp hnorm fun _ hx => hx
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Space 4 =>
      (radEigfun (idxDeg j) (idxRad j) ‖x‖ / ‖x‖ ^ idxDeg j) * evalP (harmPoly (idxDeg j) (idxAng j)) x)
      shell4 :=
    (hRcomp.div (hnorm.pow _) fun x hx => pow_ne_zero _ (by linarith [hx.1])).mul
      (contDiff_evalP _).contDiffOn
  refine h1.congr fun x hx => ?_
  have hxne : x ≠ 0 := by intro h0; subst h0; simp [shell4] at hx; linarith
  simp [eigFun, modeVal, hxne]

lemma eigGradCoord_contDiffOn_shell4 (j : ℕ) (i : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Space 4 => (eigGrad j x).ofLp i) shell4 := by
  have hR := radEigfun_contDiffOn_Ioo (idxDeg j) (idxRad j)
  have hR' := radEigDeriv_contDiffOn_Ioo (idxDeg j) (idxRad j)
  have hnorm : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Space 4 => ‖x‖) shell4 :=
    fun x hx => (contDiffAt_norm ℝ (by intro h0; subst h0; simp [shell4] at hx; linarith)).contDiffWithinAt
  have hRcomp := hR.comp hnorm fun _ hx => hx
  have hR'comp := hR'.comp hnorm fun _ hx => hx
  have hxi : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Space 4 => x.ofLp i) shell4 :=
    (EuclideanSpace.proj i : Space 4 →L[ℝ] ℝ).contDiff.contDiffOn
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Space 4 =>
      ((radEigDeriv (idxDeg j) (idxRad j) ‖x‖ * ‖x‖ -
        (idxDeg j : ℝ) * radEigfun (idxDeg j) (idxRad j) ‖x‖) / ‖x‖ ^ (idxDeg j + 2)) *
        x.ofLp i * evalP (harmPoly (idxDeg j) (idxAng j)) x +
      (radEigfun (idxDeg j) (idxRad j) ‖x‖ / ‖x‖ ^ idxDeg j) *
        evalP (MvPolynomial.pderiv i (harmPoly (idxDeg j) (idxAng j))) x) shell4 :=
    ((((hR'comp.mul hnorm).sub (contDiffOn_const.mul hRcomp)).div (hnorm.pow _)
        fun x hx => pow_ne_zero _ (by linarith [hx.1])).mul hxi).mul (contDiff_evalP _).contDiffOn |>.add
      ((hRcomp.div (hnorm.pow _) fun x hx => pow_ne_zero _ (by linarith [hx.1])).mul
        (contDiff_evalP _).contDiffOn)
  refine h1.congr fun x hx => ?_
  have hxne : x ≠ 0 := by intro h0; subst h0; simp [shell4] at hx; linarith
  simp [eigGrad, modeGrad, modeGradCoord, hxne]

lemma eigFun_hasWeakGradient (j : ℕ) : HasWeakGradient shell4 (eigFun j) (eigGrad j) := by
  refine ⟨memLp_shell4_of_continuousOn_closedShell4 (continuousOn_eigFun_closedShell4 j),
    memLp_shell4_of_continuousOn_closedShell4 (continuousOn_eigGrad_closedShell4 j), ?_⟩
  intro φ hφ_cd hφ_supp hφ_comp i
  let ψ : Space 4 → ℝ := fun x => eigFun j x * φ x
  have hψ_cd : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ shell4
    · exact ((eigFun_contDiffOn_shell4 j).of_le (by simp) |>.contDiffAt
        (isOpen_shell4.mem_nhds hx)).mul ((hφ_cd.of_le (by simp)).contDiffAt)
    · have hnot : x ∉ tsupport φ := fun h => hx (hφ_supp h)
      have hEq : ψ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        simp [ψ, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  have hψ_comp : HasCompactSupport ψ := hφ_comp.mul_left
  have hzero := integral_fderiv_single_eq_zero hψ_cd hψ_comp i
  have hpt : ∀ x : Space 4,
      fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      shell4.indicator (fun y => (eigGrad j y).ofLp i * φ y +
        eigFun j y * fderiv ℝ φ y (EuclideanSpace.single i 1)) x := by
    intro x
    by_cases hx : x ∈ shell4
    · rw [Set.indicator_of_mem hx]
      have hdu : DifferentiableAt ℝ (eigFun j) x :=
        ((eigFun_contDiffOn_shell4 j).contDiffAt (isOpen_shell4.mem_nhds hx)).differentiableAt (by simp)
      have hdφ : DifferentiableAt ℝ φ x := (hφ_cd.differentiable (by simp)) x
      have hmul : HasFDerivAt ψ (eigFun j x • fderiv ℝ φ x + φ x • fderiv ℝ (eigFun j) x) x :=
        hdu.hasFDerivAt.mul hdφ.hasFDerivAt
      rw [hmul.fderiv]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hfderiv_u : fderiv ℝ (eigFun j) x (EuclideanSpace.single i 1) = (eigGrad j x).ofLp i := by
        change fderiv ℝ (modeVal _ _ _) x (EuclideanSpace.single i 1) = modeGradCoord _ _ _ _ i x
        exact fderiv_modeVal_single (radEigfun_classical (idxDeg j) (idxRad j)).2.2.1
          (fun y => ((contDiff_evalP _).differentiable (by simp)) y)
          (fun y k => fderiv_evalP_single _ y k) hx i
      rw [hfderiv_u]; ring
    · rw [Set.indicator_of_notMem hx]
      have hnot : x ∉ tsupport φ := fun h => hx (hφ_supp h)
      have hEq : ψ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        simp [ψ, image_eq_zero_of_notMem_tsupport hy]
      rw [hEq.fderiv_eq, fderiv_const_apply]; rfl
  simp_rw [hpt] at hzero
  rw [integral_indicator isOpen_shell4.measurableSet] at hzero
  have hint1 : IntegrableOn (fun y => (eigGrad j y).ofLp i * φ y) shell4 := by
    have hφ_mem : MemLp φ 2 (volume.restrict shell4) :=
      memLp_shell4_of_continuousOn_closedShell4 hφ_cd.continuous.continuousOn
    have hg_mem : MemLp (fun y => (eigGrad j y).ofLp i) 2 (volume.restrict shell4) :=
      memLp_shell4_of_continuousOn_closedShell4
        ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).continuousOn.comp
          (continuousOn_eigGrad_closedShell4 j) fun _ _ => Set.mem_univ _)
    exact hg_mem.integrable_mul hφ_mem
  have hint2 : IntegrableOn (fun y => eigFun j y * fderiv ℝ φ y (EuclideanSpace.single i 1)) shell4 := by
    have hdφ_mem : MemLp (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) 2 (volume.restrict shell4) :=
      memLp_shell4_of_continuousOn_closedShell4
        ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
    exact (memLp_shell4_of_continuousOn_closedShell4 (continuousOn_eigFun_closedShell4 j)).integrable_mul hdφ_mem
  rw [integral_add hint1 hint2] at hzero
  linarith

lemma eigFun_sphereRad (j : ℕ) {w : Metric.sphere (0 : Space 4) 1} {r : ℝ} (hr : r ∈ Set.Ioo (1 : ℝ) 2) :
    eigFun j (sphereRad (w, r)) = radEigfun (idxDeg j) (idxRad j) r * evalP (harmPoly (idxDeg j) (idxAng j)) w.1 := by
  have hrpos : 0 < r := by linarith [hr.1]
  have hnorm : ‖r • (w : Space 4)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]; simp
  have hne : r • (w : Space 4) ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; linarith
  simp only [eigFun, modeVal, sphereRad, hne, ↓reduceIte, hnorm]
  rw [evalP_smul_hom (harmPoly_mem (idxDeg j) (idxAng j)).1 r w.1]
  field_simp [pow_ne_zero (idxDeg j) hrpos.ne']

lemma eigFun_orthonormal :
    Orthonormal ℝ (fun j => (eigFun_hasWeakGradient j).1.toLp (eigFun j)) := by
  classical
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  rw [L2.inner_def]
  have hcongr : ∫ x in shell4, inner ℝ
      (((eigFun_hasWeakGradient j₁).1.toLp (eigFun j₁) : Space 4 → ℝ) x)
      (((eigFun_hasWeakGradient j₂).1.toLp (eigFun j₂) : Space 4 → ℝ) x) =
      ∫ x in shell4, eigFun j₁ x * eigFun j₂ x := by
    refine integral_congr_ae ?_
    filter_upwards [(eigFun_hasWeakGradient j₁).1.coeFn_toLp,
      (eigFun_hasWeakGradient j₂).1.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]; simp [mul_comm]
  rw [hcongr]
  have hint : IntegrableOn (fun x => eigFun j₁ x * eigFun j₂ x) shell4 :=
    (eigFun_hasWeakGradient j₁).1.integrable_mul (eigFun_hasWeakGradient j₂).1
  rw [integral_shell4_eq_sphere_rad hint]
  have hinner : ∀ w : Metric.sphere (0 : Space 4) 1,
      ∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (eigFun j₁ (r • (w : Space 4)) * eigFun j₂ (r • (w : Space 4))) =
      (evalP (harmPoly (idxDeg j₁) (idxAng j₁)) w.1 * evalP (harmPoly (idxDeg j₂) (idxAng j₂)) w.1) *
      (∫ r in Set.Ioo (1 : ℝ) 2, r ^ 3 * (radEigfun (idxDeg j₁) (idxRad j₁) r * radEigfun (idxDeg j₂) (idxRad j₂) r)) := by
    intro w
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [show r • (w : Space 4) = sphereRad (w, r) from rfl,
      eigFun_sphereRad j₁ hr, eigFun_sphereRad j₂ hr]
    ring
  simp_rw [hinner]
  rw [integral_mul_const, ← inner_evalSLp, inner_evalSLp_harmPoly]
  by_cases hdeg : idxDeg j₁ = idxDeg j₂
  · by_cases hang : HEq (idxAng j₁) (idxAng j₂)
    · rw [if_pos ⟨hdeg, hang⟩, one_mul]
      have hrad : ∫ r in Set.Ioo (1 : ℝ) 2,
          r ^ 3 * (radEigfun (idxDeg j₁) (idxRad j₁) r * radEigfun (idxDeg j₂) (idxRad j₂) r) =
          if idxRad j₁ = idxRad j₂ then 1 else 0 := by
        have hr_eq : ∫ r in Set.Ioo (1 : ℝ) 2,
            r ^ 3 * (radEigfun (idxDeg j₁) (idxRad j₁) r * radEigfun (idxDeg j₂) (idxRad j₂) r) =
            inner ℝ (radEigLp (idxDeg j₁) (idxRad j₁)) (radEigLp (idxDeg j₁) (idxRad j₂)) := by
          have hcongr' : ∫ r, inner ℝ ((radEigLp (idxDeg j₁) (idxRad j₁) : ℝ → ℝ) r)
              ((radEigLp (idxDeg j₁) (idxRad j₂) : ℝ → ℝ) r) ∂μRad =
              ∫ r, radEigfun (idxDeg j₁) (idxRad j₁) r * radEigfun (idxDeg j₁) (idxRad j₂) r ∂μRad := by
            refine integral_congr_ae ?_
            filter_upwards [radEigfun_ae_eq (idxDeg j₁) (idxRad j₁),
              radEigfun_ae_eq (idxDeg j₁) (idxRad j₂)] with r hr1 hr2
            rw [hr1, hr2]; simp [mul_comm]
          rw [L2.inner_def, hcongr', μRad_integral_eq]
          refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
          rw [hdeg]
        rw [hr_eq]
        exact orthonormal_iff_ite.mp (radEigLp_orthonormal (idxDeg j₁)) (idxRad j₁) (idxRad j₂)
      rw [hrad]
      by_cases hrad_eq : idxRad j₁ = idxRad j₂
      · have hj : j₁ = j₂ := by
          apply fullEnum.injective
          have hp : idxPair j₁ = idxPair j₂ := Prod.ext hdeg hrad_eq
          have hn : (fullEnum j₁).1 = (fullEnum j₂).1 := pairEnum.injective hp
          exact Sigma.ext hn hang
        rw [if_pos hrad_eq, if_pos hj]
      · have hj : j₁ ≠ j₂ := fun h => hrad_eq (by rw [h])
        rw [if_neg hrad_eq, if_neg hj]
    · have hj : j₁ ≠ j₂ := fun h => hang (by subst h; rfl)
      simp [hang, hj]
  · have hj : j₁ ≠ j₂ := fun h => hdeg (by rw [h])
    simp [hdeg, hj]

private lemma harmPoly_congr {ℓ₁ ℓ₂ : ℕ} {k₁ : Fin (dimH ℓ₁)} {k₂ : Fin (dimH ℓ₂)}
    (hℓ : ℓ₁ = ℓ₂) (hk : HEq k₁ k₂) : harmPoly ℓ₁ k₁ = harmPoly ℓ₂ k₂ := by
  subst hℓ
  rw [eq_of_heq hk]

lemma eigFun_total :
    Dense (Submodule.span ℝ (Set.range
      (fun j => (eigFun_hasWeakGradient j).1.toLp (eigFun j))) :
      Set (Lp ℝ 2 (volume.restrict shell4))) := by
  set S : Submodule ℝ (Lp ℝ 2 (volume.restrict shell4)) :=
    Submodule.span ℝ (Set.range (fun j => (eigFun_hasWeakGradient j).1.toLp (eigFun j)))
  have htot : ∀ F : Lp ℝ 2 (volume.restrict shell4),
      (∀ j : ℕ, inner ℝ F ((eigFun_hasWeakGradient j).1.toLp (eigFun j)) = 0) → F = 0 := by
    intro F hF
    let Fp : Metric.sphere (0 : Space 4) 1 × ℝ → ℝ := fun p => (F : Space 4 → ℝ) (sphereRad p)
    have hFp_mem : MemLp Fp 2 (μS.prod μRad) :=
      (Lp.memLp F).comp_measurePreserving measurePreserving_sphereRad
    have hFp_int : Integrable Fp (μS.prod μRad) := hFp_mem.integrable one_le_two
    have hFp_sq_int : Integrable (fun p => Fp p ^ 2) (μS.prod μRad) := by
      simpa [Real.norm_eq_abs, sq_abs] using hFp_mem.integrable_norm_rpow (by norm_num) (by norm_num)
    have hslice_mem : ∀ᵐ r ∂μRad, MemLp (fun w => Fp (w, r)) 2 μS := by
      filter_upwards [hFp_int.prod_left_ae, hFp_sq_int.prod_left_ae] with r hr1 hr2
      refine ⟨hr1.aestronglyMeasurable, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
      have hfin : ∫⁻ w, ‖Fp (w, r)‖ₑ ^ 2 ∂μS < (⊤ : ℝ≥0∞) := by
        have h := hr2.hasFiniteIntegral
        simp only [HasFiniteIntegral, enorm_pow] at h
        exact h
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

    have hslice_orth : ∀ (ℓ : ℕ) (k : Fin (dimH ℓ)),
        ∀ᵐ r ∂μRad, ∫ w, Fp (w, r) * evalP (harmPoly ℓ k) w.1 ∂μS = 0 := by
      intro ℓ k
      let g : ℝ → ℝ := fun r => ∫ w, Fp (w, r) * evalP (harmPoly ℓ k) w.1 ∂μS
      have hY_cont : Continuous (fun w : Metric.sphere (0 : Space 4) 1 => evalP (harmPoly ℓ k) w.1) :=
        (contDiff_evalP _).continuous.comp continuous_subtype_val
      have hY_mem : MemLp (fun p : Metric.sphere (0 : Space 4) 1 × ℝ => evalP (harmPoly ℓ k) p.1.1)
          2 (μS.prod μRad) := by
        obtain ⟨CY, hCY⟩ := ((isCompact_sphere (0 : Space 4) 1).image
          (contDiff_evalP (harmPoly ℓ k)).continuous.norm).isBounded.subset_closedBall 0
        refine MemLp.of_bound (hY_cont.comp continuous_fst).aestronglyMeasurable (max CY 0) ?_
        filter_upwards with p
        have h1 := hCY ⟨p.1.1, p.1.2, rfl⟩
        dsimp only at h1
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      have hprod_int : Integrable (fun p : Metric.sphere (0 : Space 4) 1 × ℝ =>
          Fp p * evalP (harmPoly ℓ k) p.1.1) (μS.prod μRad) :=
        hFp_mem.integrable_mul hY_mem
      have hg_int : Integrable g μRad := hprod_int.integral_prod_right
      have hg_sq_int : Integrable (fun r => g r ^ 2) μRad := by
        refine Integrable.mono' hFp_sq_int.integral_prod_right (hg_int.aestronglyMeasurable.pow 2) ?_
        filter_upwards [hslice_mem] with r hr_mem
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hinner_eq : g r = inner ℝ (hr_mem.toLp (fun w => Fp (w, r))) (evalSLp (harmPoly ℓ k)) := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hr_mem.coeFn_toLp,
            ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μS (evalSC (harmPoly ℓ k))] with w hw1 hw2
          unfold evalSLp
          rw [hw1, hw2]; simp [evalSC, mul_comm]
        have hY_norm : ‖evalSLp (harmPoly ℓ k)‖ = 1 := by
          have h1 : ‖evalSLp (harmPoly ℓ k)‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq, inner_evalSLp_harmPoly]; simp
          nlinarith [norm_nonneg (evalSLp (harmPoly ℓ k))]
        have hcs : |g r| ≤ ‖hr_mem.toLp (fun w => Fp (w, r))‖ := by
          rw [hinner_eq]
          calc |inner ℝ (hr_mem.toLp (fun w => Fp (w, r))) (evalSLp (harmPoly ℓ k))|
              ≤ ‖hr_mem.toLp (fun w => Fp (w, r))‖ * ‖evalSLp (harmPoly ℓ k)‖ := abs_real_inner_le_norm _ _
            _ = ‖hr_mem.toLp (fun w => Fp (w, r))‖ := by rw [hY_norm, mul_one]
        have hsq_le : g r ^ 2 ≤ ‖hr_mem.toLp (fun w => Fp (w, r))‖ ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
        have hnorm_sq : ‖hr_mem.toLp (fun w => Fp (w, r))‖ ^ 2 = ∫ w, Fp (w, r) ^ 2 ∂μS := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hr_mem.coeFn_toLp] with w hw
          rw [hw]; simp [sq]
        linarith
      have hg_mem : MemLp g 2 μRad := by
        refine ⟨hg_int.aestronglyMeasurable, ?_⟩
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
        have hfin : ∫⁻ r, ‖g r‖ₑ ^ 2 ∂μRad < (⊤ : ℝ≥0∞) := by
          have h := hg_sq_int.hasFiniteIntegral
          simp only [HasFiniteIntegral, enorm_pow] at h
          exact h
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne
      have hg_orth : ∀ m : ℕ, inner ℝ (hg_mem.toLp g) (radEigLp ℓ m) = 0 := by
        intro m
        let n : ℕ := pairEnum.symm (ℓ, m)
        have hpair : pairEnum n = (ℓ, m) := pairEnum.apply_symm_apply (ℓ, m)
        have hdim_eq : pairDim n = dimH ℓ := by simp [pairDim, hpair]
        let k' : Fin (pairDim n) := ⟨k.val, hdim_eq.symm ▸ k.isLt⟩
        let j : ℕ := fullEnum.symm ⟨n, k'⟩
        have hj_full : fullEnum j = ⟨n, k'⟩ := fullEnum.apply_symm_apply ⟨n, k'⟩
        have hj_deg : idxDeg j = ℓ := by simp [idxDeg, idxPair, hj_full, hpair]
        have hj_rad : idxRad j = m := by simp [idxRad, idxPair, hj_full, hpair]
        have hj_poly : harmPoly (idxDeg j) (idxAng j) = harmPoly ℓ k := by
          have hk_heq : HEq (idxAng j) k := by
            have h2 : HEq (fullEnum j).2 k' := by rw [hj_full]
            have h3 : HEq k' k := (Fin.heq_ext_iff hdim_eq).mpr rfl
            exact h2.trans h3
          exact harmPoly_congr hj_deg hk_heq
        have hinner0 : inner ℝ F ((eigFun_hasWeakGradient j).1.toLp (eigFun j)) = 0 := hF j
        rw [L2.inner_def] at hinner0
        have hcongr1 : ∫ x in shell4, inner ℝ ((F : Space 4 → ℝ) x)
            (((eigFun_hasWeakGradient j).1.toLp (eigFun j) : Space 4 → ℝ) x) =
            ∫ x in shell4, (F : Space 4 → ℝ) x * eigFun j x := by
          refine integral_congr_ae ?_
          filter_upwards [(eigFun_hasWeakGradient j).1.coeFn_toLp] with x hx
          rw [hx]; simp [mul_comm]
        rw [hcongr1] at hinner0
        have hprod_int_j : Integrable (fun p => Fp p * eigFun j (sphereRad p)) (μS.prod μRad) := by
          have hint_s : Integrable (fun x => (F : Space 4 → ℝ) x * eigFun j x) (volume.restrict shell4) :=
            (Lp.memLp F).integrable_mul (eigFun_hasWeakGradient j).1
          have hsm : AEStronglyMeasurable (fun x => (F : Space 4 → ℝ) x * eigFun j x)
              (Measure.map sphereRad (μS.prod μRad)) := by
            rw [measurePreserving_sphereRad.map_eq]; exact hint_s.aestronglyMeasurable
          exact (integrable_map_measure hsm continuous_sphereRad.measurable.aemeasurable).mp
            (by rwa [measurePreserving_sphereRad.map_eq])
        have hmap_j : ∫ x in shell4, (F : Space 4 → ℝ) x * eigFun j x =
            ∫ p, Fp p * eigFun j (sphereRad p) ∂(μS.prod μRad) := by
          let ff : Space 4 → ℝ := fun x => (F : Space 4 → ℝ) x * eigFun j x
          have hint_s : Integrable ff (volume.restrict shell4) :=
            (Lp.memLp F).integrable_mul (eigFun_hasWeakGradient j).1
          have hsm : AEStronglyMeasurable ff (Measure.map sphereRad (μS.prod μRad)) := by
            rw [measurePreserving_sphereRad.map_eq]; exact hint_s.aestronglyMeasurable
          change ∫ x, ff x ∂volume.restrict shell4 = ∫ p, ff (sphereRad p) ∂(μS.prod μRad)
          rw [← measurePreserving_sphereRad.map_eq,
            integral_map continuous_sphereRad.measurable.aemeasurable hsm]
        rw [hmap_j, integral_prod_symm _ hprod_int_j] at hinner0
        have hrad_eq : ∫ r, (∫ w, Fp (w, r) * eigFun j (sphereRad (w, r)) ∂μS) ∂μRad =
            inner ℝ (hg_mem.toLp g) (radEigLp ℓ m) := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_mem.coeFn_toLp, radEigfun_ae_eq ℓ m]
            with r hrI hgr hrr
          rw [hgr, hrr]
          have hinner_w : ∫ w, Fp (w, r) * eigFun j (sphereRad (w, r)) ∂μS =
              radEigfun ℓ m r * g r := by
            have hrew : ∀ w : Metric.sphere (0 : Space 4) 1,
                Fp (w, r) * eigFun j (sphereRad (w, r)) =
                radEigfun ℓ m r * (Fp (w, r) * evalP (harmPoly ℓ k) w.1) := fun w => by
              rw [eigFun_sphereRad j hrI, hj_poly, hj_deg, hj_rad]; ring
            simp_rw [hrew, integral_const_mul]; rfl
          rw [hinner_w]; simp [RCLike.inner_apply]
        rw [← hrad_eq, hinner0]
      have hg_zero : hg_mem.toLp g = 0 := radEigLp_total ℓ hg_orth
      have h1 : (hg_mem.toLp g : ℝ → ℝ) =ᵐ[μRad] 0 := by rw [hg_zero]; exact Lp.coeFn_zero ℝ 2 μRad
      exact hg_mem.coeFn_toLp.symm.trans h1

    have hall_orth : ∀ᵐ r ∂μRad, ∀ (ℓ : ℕ) (k : Fin (dimH ℓ)),
        ∫ w, Fp (w, r) * evalP (harmPoly ℓ k) w.1 ∂μS = 0 := by
      rw [ae_all_iff]; intro ℓ; rw [ae_all_iff]; intro k; exact hslice_orth ℓ k
    have hslice_sq_zero : ∀ᵐ r ∂μRad, ∫ w, Fp (w, r) ^ 2 ∂μS = 0 := by
      filter_upwards [hslice_mem, hall_orth] with r hr_mem hr_orth
      have hzero_lp : hr_mem.toLp (fun w => Fp (w, r)) = 0 := by
        refine harmPoly_total fun ℓ k => ?_
        rw [L2.inner_def]
        have hcongr : ∫ w, inner ℝ ((hr_mem.toLp (fun w => Fp (w, r)) : Metric.sphere (0 : Space 4) 1 → ℝ) w)
            ((evalSLp (harmPoly ℓ k) : Metric.sphere (0 : Space 4) 1 → ℝ) w) ∂μS =
            ∫ w, Fp (w, r) * evalP (harmPoly ℓ k) w.1 ∂μS := by
          refine integral_congr_ae ?_
          filter_upwards [hr_mem.coeFn_toLp,
            ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) μS (evalSC (harmPoly ℓ k))] with w hw1 hw2
          unfold evalSLp
          rw [hw1, hw2]; simp [evalSC, mul_comm]
        rw [hcongr, hr_orth ℓ k]
      have hnorm0 : ‖hr_mem.toLp (fun w => Fp (w, r))‖ ^ 2 = 0 := by rw [hzero_lp]; simp
      rw [← real_inner_self_eq_norm_sq, L2.inner_def] at hnorm0
      rw [← hnorm0]
      refine integral_congr_ae ?_
      filter_upwards [hr_mem.coeFn_toLp] with w hw
      rw [hw]; simp [sq]
    have hnormF : ‖F‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : ∫ x in shell4, inner ℝ ((F : Space 4 → ℝ) x) ((F : Space 4 → ℝ) x) =
          ∫ x in shell4, (F : Space 4 → ℝ) x ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp [sq])
      rw [h1]
      let ff2 : Space 4 → ℝ := fun x => (F : Space 4 → ℝ) x ^ 2
      have hsm : AEStronglyMeasurable ff2 (Measure.map sphereRad (μS.prod μRad)) := by
        rw [measurePreserving_sphereRad.map_eq]; exact (Lp.aestronglyMeasurable F).pow 2
      change ∫ x, ff2 x ∂volume.restrict shell4 = 0
      rw [← measurePreserving_sphereRad.map_eq,
        integral_map continuous_sphereRad.measurable.aemeasurable hsm]
      change ∫ p, Fp p ^ 2 ∂(μS.prod μRad) = 0
      rw [integral_prod_symm _ hFp_sq_int]
      exact integral_eq_zero_of_ae hslice_sq_zero
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnormF)
  have hcompl : S.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro F hF
    rw [Submodule.mem_orthogonal] at hF
    apply htot F
    intro j
    rw [real_inner_comm]
    exact hF _ (S.le_topologicalClosure (Submodule.subset_span ⟨j, rfl⟩))
  have : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  have htop : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal S.topologicalClosure, hcompl, Submodule.bot_orthogonal_eq_top]
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

lemma eigFun_equation (j : ℕ) (v : Space 4 → ℝ) (dv : Space 4 → Space 4)
    (hv : HasWeakGradient shell4 v dv) :
    (∫ x in shell4, inner ℝ (eigGrad j x) (dv x)) =
      eigVal j * ∫ x in shell4, eigFun j x * v x := by
  set ℓ := idxDeg j
  set m := idxRad j
  set P := harmPoly ℓ (idxAng j)
  set R := radEigfun ℓ m
  set R' := radEigDeriv ℓ m
  set lam := radEigval ℓ m
  have hP_harm : P ∈ HarmP ℓ := harmPoly_mem ℓ (idxAng j)

  let φ (n : ℕ) (i : Fin 4) (x : Space 4) : ℝ :=
    radCutoff n ‖x‖ * modeGradCoord R R' ℓ P i x
  have hφ_cd : ∀ n i, ContDiff ℝ (⊤ : ℕ∞) (φ n i) := by
    intro n i
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ shell4
    · have hxne : x ≠ 0 := by intro h0; subst h0; simp [shell4] at hx; linarith
      have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Space 4 => radCutoff n ‖y‖) x :=
        (radCutoff_smooth n).contDiffAt.comp x (contDiffAt_norm ℝ hxne)
      have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (modeGradCoord R R' ℓ P i) x :=
        (eigGradCoord_contDiffOn_shell4 j i).contDiffAt (isOpen_shell4.mem_nhds hx)
      exact hc1.mul hc2
    · have hεpos : 0 < radEps n := by unfold radEps; positivity
      have hEq : φ n i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        by_cases hle : ‖x‖ ≤ 1
        · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
            (show ‖x‖ < 1 + radEps n by linarith)] with y hy
          simp [φ, radCutoff_zero_of_le n hy.le]
        · have hge : 2 ≤ ‖x‖ := by by_contra hlt; push Not at hlt; exact hx ⟨by linarith, hlt⟩
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (show 2 - radEps n < ‖x‖ by linarith)] with y hy
          simp [φ, radCutoff_zero_of_ge n hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  have hφ_supp_comp : ∀ n i, tsupport (φ n i) ⊆ shell4 ∧ HasCompactSupport (φ n i) := by
    intro n i
    have hεpos : 0 < radEps n := by unfold radEps; positivity
    let K : Set (Space 4) := {x : Space 4 | 1 + radEps n ≤ ‖x‖ ∧ ‖x‖ ≤ 2 - radEps n}
    have hK_closed : IsClosed K :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hK_sub : K ⊆ shell4 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hK_comp : IsCompact K := isCompact_closedShell4.of_isClosed_subset hK_closed
      (hK_sub.trans shell4_subset_closedShell4)
    have hsupp : Function.support (φ n i) ⊆ K := by
      intro x hx
      rw [Function.mem_support] at hx
      refine ⟨?_, ?_⟩
      · by_contra hlt; push Not at hlt
        exact hx (by simp [φ, radCutoff_zero_of_le n hlt.le])
      · by_contra hgt; push Not at hgt
        exact hx (by simp [φ, radCutoff_zero_of_ge n hgt.le])
    exact ⟨(closure_minimal hsupp hK_closed).trans hK_sub,
      HasCompactSupport.of_support_subset_isCompact hK_comp hsupp⟩

  have hweak_n : ∀ n : ℕ,
      (∫ x in shell4, v x * (deriv (radCutoff n) ‖x‖ * R' ‖x‖ * evalP P (‖x‖⁻¹ • x) -
        radCutoff n ‖x‖ * (lam * eigFun j x))) =
      -(∫ x in shell4, radCutoff n ‖x‖ * inner ℝ (eigGrad j x) (dv x)) := by
    intro n
    have hsum_eq : ∑ i : Fin 4, ∫ x in shell4, v x * fderiv ℝ (φ n i) x (EuclideanSpace.single i 1) =
        -(∑ i : Fin 4, ∫ x in shell4, dv x i * φ n i x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ =>
        hv.2.2 (φ n i) (hφ_cd n i) (hφ_supp_comp n i).1 (hφ_supp_comp n i).2 i
    have hint_lhs : ∀ i : Fin 4,
        IntegrableOn (fun x => v x * fderiv ℝ (φ n i) x (EuclideanSpace.single i 1)) shell4 := fun i =>
      hv.1.integrable_mul (memLp_shell4_of_continuousOn_closedShell4
        (((hφ_cd n i).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
    have hint_rhs : ∀ i : Fin 4, IntegrableOn (fun x => dv x i * φ n i x) shell4 := fun i => by
      have hdv_i : MemLp (fun x : Space 4 => (dv x).ofLp i) 2 (volume.restrict shell4) :=
        MemLp.mono' hv.2.1.norm
          ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp_aestronglyMeasurable hv.2.1.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => PiLp.norm_apply_le (dv x) i)
      exact hdv_i.integrable_mul (memLp_shell4_of_continuousOn_closedShell4 (hφ_cd n i).continuous.continuousOn)
    rw [← integral_finsetSum _ (fun i _ => hint_lhs i),
      ← integral_finsetSum _ (fun i _ => hint_rhs i)] at hsum_eq
    have hlhs_pt : ∀ x ∈ shell4,
        ∑ i : Fin 4, v x * fderiv ℝ (φ n i) x (EuclideanSpace.single i 1) =
        v x * (deriv (radCutoff n) ‖x‖ * R' ‖x‖ * evalP P (‖x‖⁻¹ • x) -
          radCutoff n ‖x‖ * (lam * eigFun j x)) := by
      intro x hx
      have hxne : x ≠ 0 := by intro h0; subst h0; simp [shell4] at hx; linarith
      rw [← Finset.mul_sum]
      congr 1
      have hterm : ∀ i : Fin 4,
          fderiv ℝ (φ n i) x (EuclideanSpace.single i 1) =
          deriv (radCutoff n) ‖x‖ * (x.ofLp i / ‖x‖) * modeGradCoord R R' ℓ P i x +
          radCutoff n ‖x‖ * fderiv ℝ (modeGradCoord R R' ℓ P i) x (EuclideanSpace.single i 1) := by
        intro i
        have hrad := fderiv_radial_comp_single hxne
          (((radCutoff_smooth n).differentiable (by simp) ‖x‖).hasDerivAt) i
        have h1_d : HasFDerivAt (fun y : Space 4 => radCutoff n ‖y‖)
            (fderiv ℝ (fun y => radCutoff n ‖y‖) x) x := by
          rw [hrad.1.fderiv]; exact hrad.1
        have h2_d : HasFDerivAt (modeGradCoord R R' ℓ P i)
            (fderiv ℝ (modeGradCoord R R' ℓ P i) x) x :=
          ((eigGradCoord_contDiffOn_shell4 j i).contDiffAt
            (isOpen_shell4.mem_nhds hx) |>.differentiableAt (by simp)).hasFDerivAt
        have hmul : HasFDerivAt (φ n i) _ x := h1_d.mul h2_d
        rw [hmul.fderiv]
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrad.2]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hrad_sum : ∑ i : Fin 4, deriv (radCutoff n) ‖x‖ * (x.ofLp i / ‖x‖) * modeGradCoord R R' ℓ P i x =
          deriv (radCutoff n) ‖x‖ * inner ℝ (‖x‖⁻¹ • x) (modeGrad R R' ℓ P x) := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [PiLp.smul_apply, smul_eq_mul, modeGrad, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
        ring
      have hR_d : ∀ r ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt R (R' r) r := (radEigfun_classical ℓ m).2.2.1
      rw [hrad_sum,
        inner_radial_modeGrad R R' (fun y => euler_evalP hP_harm.1 y) (fun r y => evalP_smul_hom hP_harm.1 r y) hxne,
        div_modeGrad_eq_neg_lam_mul hR_d
          (fun r hr => radEigDeriv_hasDerivAt_Ioo ℓ m hr)
          (fun p y => ((contDiff_evalP p).differentiable (by simp)) y)
          (fun p y k => fderiv_evalP_single p y k)
          (fun y => euler_evalP hP_harm.1 y)
          (fun y => by
            have hlap0 : algLap P = 0 := hP_harm.2
            have h0 : evalP (algLap P) y = 0 := by rw [hlap0]; simp [evalP]
            simpa [algLap, evalP, LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp,
              Function.comp_apply, Derivation.coeFn_coe, map_sum] using h0)
          hx]
      change deriv (radCutoff n) ‖x‖ * (R' ‖x‖ * evalP P (‖x‖⁻¹ • x)) +
        radCutoff n ‖x‖ * (-lam * eigFun j x) = _
      ring
    have hrhs_pt : ∀ x ∈ shell4,
        ∑ i : Fin 4, dv x i * φ n i x = radCutoff n ‖x‖ * inner ℝ (eigGrad j x) (dv x) := by
      intro x _
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [φ, eigGrad, modeGrad, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
      ring
    rw [setIntegral_congr_fun isOpen_shell4.measurableSet hlhs_pt,
      setIntegral_congr_fun isOpen_shell4.measurableSet hrhs_pt] at hsum_eq
    exact hsum_eq

  have hrad_ev_1 : ∀ x ∈ shell4, ∀ᶠ n : ℕ in atTop,
      radCutoff n ‖x‖ = 1 ∧ deriv (radCutoff n) ‖x‖ = 0 := by
    intro x hx
    have hδ : 0 < min (‖x‖ - 1) (2 - ‖x‖) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min (‖x‖ - 1) (2 - ‖x‖))
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hε : 2 * radEps n < min (‖x‖ - 1) (2 - ‖x‖) := by
      have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hgt : 1 / min (‖x‖ - 1) (2 - ‖x‖) < (n : ℝ) + 2 := by linarith
      unfold radEps
      have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
      have hrew : 2 * (1 / (4 * ((n : ℝ) + 2))) = 1 / (2 * ((n : ℝ) + 2)) := by
        field_simp [hne]; ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hδ).mp hgt
      nlinarith
    have hlo : 1 + 2 * radEps n < ‖x‖ := by linarith [min_le_left (‖x‖ - 1) (2 - ‖x‖)]
    have hhi : ‖x‖ < 2 - 2 * radEps n := by linarith [min_le_right (‖x‖ - 1) (2 - ‖x‖)]
    refine ⟨radCutoff_one_of_mem n hlo.le hhi.le, ?_⟩
    have hEq : radCutoff n =ᶠ[𝓝 ‖x‖] (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo, hhi⟩] with r hr
      exact radCutoff_one_of_mem n hr.1.le hr.2.le
    rw [hEq.deriv_eq, deriv_const]

  have hRHS_lim : Tendsto (fun n : ℕ => -(∫ x in shell4, radCutoff n ‖x‖ * inner ℝ (eigGrad j x) (dv x)))
      atTop (𝓝 (-(∫ x in shell4, inner ℝ (eigGrad j x) (dv x)))) := by
    apply Tendsto.neg
    have hinner_int : Integrable (fun x : Space 4 => inner ℝ (eigGrad j x) (dv x)) (volume.restrict shell4) := by
      have h := L2.integrable_inner (𝕜 := ℝ) ((eigFun_hasWeakGradient j).2.1.toLp (eigGrad j)) (hv.2.1.toLp dv)
      refine h.congr ?_
      filter_upwards [(eigFun_hasWeakGradient j).2.1.coeFn_toLp, hv.2.1.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖inner ℝ (eigGrad j x) (dv x)‖)
      (fun n => ((radCutoff_smooth n).continuous.comp continuous_norm).aestronglyMeasurable.mul
        hinner_int.aestronglyMeasurable)
      hinner_int.norm
      (fun n => Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (radCutoff_bounds n ‖x‖).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (radCutoff_bounds n ‖x‖).2)
      ?_
    filter_upwards [ae_restrict_mem isOpen_shell4.measurableSet] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hrad_ev_1 x hx] with n hn
    rw [hn.1, one_mul]

  obtain ⟨Cbd, hCbd_nn, hCbd⟩ := radCutoff_deriv_mul_bound
    (radEigDeriv_contDiffOn_Icc ℓ m) (radEigDeriv_zero_endpoints ℓ m).1 (radEigDeriv_zero_endpoints ℓ m).2
  obtain ⟨CP, hCP⟩ := ((isCompact_sphere (0 : Space 4) 1).image
    (contDiff_evalP P).continuous.norm).isBounded.subset_closedBall 0
  set MP := max CP 0
  have hP_le : ∀ x ∈ shell4, |evalP P (‖x‖⁻¹ • x)| ≤ MP := fun x hx => by
    have hxne : x ≠ 0 := by intro h0; subst h0; simp [shell4] at hx; linarith
    have hw : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : Space 4) 1 := by simp [norm_smul, hxne]
    have h1 := hCP ⟨‖x‖⁻¹ • x, hw, rfl⟩
    dsimp only at h1
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨Cu, hCu⟩ := (isCompact_closedShell4.image_of_continuousOn
    (continuousOn_eigFun_closedShell4 j).norm).isBounded.subset_closedBall 0
  set Mu := max Cu 0
  have hu_le : ∀ x ∈ shell4, |eigFun j x| ≤ Mu := fun x hx => by
    have h1 := hCu ⟨x, shell4_subset_closedShell4 hx, rfl⟩
    dsimp only at h1
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have hLHS_lim : Tendsto (fun n : ℕ =>
      ∫ x in shell4, v x * (deriv (radCutoff n) ‖x‖ * R' ‖x‖ * evalP P (‖x‖⁻¹ • x) -
        radCutoff n ‖x‖ * (lam * eigFun j x)))
      atTop (𝓝 (∫ x in shell4, -(lam * (eigFun j x * v x)))) := by
    have hbound_int : Integrable (fun x : Space 4 => (Cbd * MP + |lam| * Mu) * ‖v x‖)
        (volume.restrict shell4) :=
      (hv.1.integrable one_le_two).norm.const_mul _
    refine tendsto_integral_of_dominated_convergence (fun x => (Cbd * MP + |lam| * Mu) * ‖v x‖)
      (fun n => ?_) hbound_int (fun n => ?_) ?_
    · have hc1 : AEStronglyMeasurable (fun x : Space 4 => deriv (radCutoff n) ‖x‖ * R' ‖x‖ * evalP P (‖x‖⁻¹ • x))
          (volume.restrict shell4) := by
        have hcont_on : ContinuousOn (fun x : Space 4 => deriv (radCutoff n) ‖x‖ * R' ‖x‖ * evalP P (‖x‖⁻¹ • x))
            shell4 := by
          have hd_c : ContinuousOn (fun x : Space 4 => deriv (radCutoff n) ‖x‖) shell4 :=
            (((radCutoff_smooth n).continuous_deriv (by simp)).comp continuous_norm).continuousOn
          have hR'_c : ContinuousOn (fun x : Space 4 => R' ‖x‖) shell4 :=
            ((radEigDeriv_contDiffOn_Icc ℓ m).continuousOn).comp continuous_norm.continuousOn
              fun _ hx => shell4_subset_closedShell4 hx
          have hP_c : ContinuousOn (fun x : Space 4 => evalP P (‖x‖⁻¹ • x)) shell4 :=
            (contDiff_evalP P).continuous.continuousOn.comp
              (((continuousOn_const (c := (1 : ℝ))).div continuous_norm.continuousOn fun x hx => by linarith [hx.1]).smul
                continuousOn_id |>.congr fun x _ => by simp)
              fun _ _ => Set.mem_univ _
          exact (hd_c.mul hR'_c).mul hP_c
        exact hcont_on.aestronglyMeasurable isOpen_shell4.measurableSet
      have hc2 : AEStronglyMeasurable (fun x : Space 4 => radCutoff n ‖x‖ * (lam * eigFun j x))
          (volume.restrict shell4) :=
        (((radCutoff_smooth n).continuous.comp continuous_norm).aestronglyMeasurable).mul
          ((eigFun_hasWeakGradient j).1.aestronglyMeasurable.const_mul lam)
      exact hv.1.aestronglyMeasurable.mul (hc1.sub hc2)
    · filter_upwards [ae_restrict_mem isOpen_shell4.measurableSet] with x hx
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |v x|]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |deriv (radCutoff n) ‖x‖ * R' ‖x‖ * evalP P (‖x‖⁻¹ • x) - radCutoff n ‖x‖ * (lam * eigFun j x)|
          ≤ |deriv (radCutoff n) ‖x‖ * R' ‖x‖ * evalP P (‖x‖⁻¹ • x)| +
            |radCutoff n ‖x‖ * (lam * eigFun j x)| := abs_sub _ _
        _ = |deriv (radCutoff n) ‖x‖ * R' ‖x‖| * |evalP P (‖x‖⁻¹ • x)| +
            |radCutoff n ‖x‖| * (|lam| * |eigFun j x|) := by simp only [abs_mul]
        _ ≤ Cbd * MP + 1 * (|lam| * Mu) := by
            apply add_le_add
            · exact mul_le_mul (hCbd n ‖x‖ hx) (hP_le x hx) (abs_nonneg _) hCbd_nn
            · rw [abs_of_nonneg (radCutoff_bounds n ‖x‖).1]
              exact mul_le_mul (radCutoff_bounds n ‖x‖).2
                (mul_le_mul_of_nonneg_left (hu_le x hx) (abs_nonneg _)) (by positivity) zero_le_one
        _ = Cbd * MP + |lam| * Mu := by ring
    · filter_upwards [ae_restrict_mem isOpen_shell4.measurableSet] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hrad_ev_1 x hx] with n hn
      rw [hn.1, hn.2]; ring
  have hEq_lim : (∫ x in shell4, -(lam * (eigFun j x * v x))) =
      -(∫ x in shell4, inner ℝ (eigGrad j x) (dv x)) :=
    tendsto_nhds_unique hLHS_lim (hRHS_lim.congr (fun n => (hweak_n n).symm))
  rw [integral_neg, integral_const_mul] at hEq_lim
  change -(eigVal j * ∫ x in shell4, eigFun j x * v x) = _ at hEq_lim
  linarith only [hEq_lim]

noncomputable def neumannBasisShell4 : NeumannBasis shell4 where
  eigenvalue := eigVal
  value := eigFun
  gradient := eigGrad
  ordered := fun _ _ h => pairEnum_mono (blockEquiv_fst_mono pairDim pairDim_unbounded h)
  weakGradient := eigFun_hasWeakGradient
  orthonormal := eigFun_orthonormal
  total := eigFun_total
  equation := eigFun_equation

noncomputable def blockRadIdx (q : ℕ) : ℕ :=
  Classical.choose (exists_radEigval_ge (blockDeg q) (2 * ((blockDeg q : ℝ) + 1) ^ 2))

lemma blockRadEigval_ge (q : ℕ) :
    2 * ((blockDeg q : ℝ) + 1) ^ 2 ≤ radEigval (blockDeg q) (blockRadIdx q) :=
  Classical.choose_spec (exists_radEigval_ge (blockDeg q) (2 * ((blockDeg q : ℝ) + 1) ^ 2))

lemma blockRadEigval_pos (q : ℕ) : 0 < radEigval (blockDeg q) (blockRadIdx q) := by
  have hge := blockRadEigval_ge q
  have h25 : (25 : ℝ) ≤ (blockDeg q : ℝ) := by exact_mod_cast blockDeg_ge_25 q
  nlinarith

lemma blockRadEigval_ge_one (q : ℕ) : (1 : ℝ) ≤ radEigval (blockDeg q) (blockRadIdx q) := by
  have hge := blockRadEigval_ge q
  have h25 : (25 : ℝ) ≤ (blockDeg q : ℝ) := by exact_mod_cast blockDeg_ge_25 q
  nlinarith

noncomputable def blockPairIdx (q : ℕ) : ℕ :=
  pairEnum.symm (blockDeg q, blockRadIdx q)

lemma blockPairIdx_injective : Function.Injective blockPairIdx := by
  intro q₁ q₂ h
  have h1 := congr_arg pairEnum h
  simp only [blockPairIdx, Equiv.apply_symm_apply, Prod.mk.injEq] at h1
  exact blockDeg_injective h1.1

noncomputable def blockStartIdx (q : ℕ) : ℕ :=
  blockStart pairDim (blockPairIdx q)

lemma fullEnum_blockStartIdx_add (q : ℕ) (r : Fin (blockSize q)) :
    fullEnum (blockStartIdx q + r.val) =
      ⟨blockPairIdx q, ⟨r.val, by
        have hdim : pairDim (blockPairIdx q) = dimH (blockDeg q) := by
          simp [pairDim, blockPairIdx]
        rw [hdim]
        have hge := dimH_blockDeg_ge q
        omega⟩⟩ := by
  have hdim : pairDim (blockPairIdx q) = dimH (blockDeg q) := by
    simp [pairDim, blockPairIdx]
  let k : Fin (pairDim (blockPairIdx q)) := ⟨r.val, by rw [hdim]; have := dimH_blockDeg_ge q; omega⟩
  have hsymm : fullEnum.symm ⟨blockPairIdx q, k⟩ = blockStartIdx q + r.val := rfl
  rw [← hsymm, fullEnum.apply_symm_apply]

lemma blockStartIdx_injective : Function.Injective blockStartIdx := by
  intro q₁ q₂ h
  have h0_1 : 0 < blockSize q₁ := by have := blockSize_ge_16 q₁; omega
  have h0_2 : 0 < blockSize q₂ := by have := blockSize_ge_16 q₂; omega
  have hfe : fullEnum (blockStartIdx q₁ + 0) = fullEnum (blockStartIdx q₂ + 0) := by
    simp [h]
  rw [fullEnum_blockStartIdx_add q₁ ⟨0, h0_1⟩, fullEnum_blockStartIdx_add q₂ ⟨0, h0_2⟩] at hfe
  exact blockPairIdx_injective (congr_arg Sigma.fst hfe)

lemma blockStartIdx_props (q : ℕ) (r : Fin (blockSize q)) :
    idxDeg (blockStartIdx q + r.val) = blockDeg q ∧
    idxRad (blockStartIdx q + r.val) = blockRadIdx q ∧
    eigVal (blockStartIdx q + r.val) = radEigval (blockDeg q) (blockRadIdx q) ∧
    harmPoly (idxDeg (blockStartIdx q + r.val)) (idxAng (blockStartIdx q + r.val)) =
      rotHarmPoly q ⟨r.val, by omega⟩ := by
  have hfe := fullEnum_blockStartIdx_add q r
  have hpair : idxPair (blockStartIdx q + r.val) = (blockDeg q, blockRadIdx q) := by
    simp [idxPair, hfe, blockPairIdx]
  have hdeg : idxDeg (blockStartIdx q + r.val) = blockDeg q := congr_arg Prod.fst hpair
  have hrad : idxRad (blockStartIdx q + r.val) = blockRadIdx q := congr_arg Prod.snd hpair
  refine ⟨hdeg, hrad, by simp [eigVal, hdeg, hrad], ?_⟩
  have hk_heq : HEq (idxAng (blockStartIdx q + r.val))
      (⟨r.val, lt_of_lt_of_le (show r.val < 2 * blockSize q by omega) (dimH_blockDeg_ge q)⟩ :
        Fin (dimH (blockDeg q))) := by
    have h1 : HEq (idxAng (blockStartIdx q + r.val))
        ((⟨r.val, by
          have hdim : pairDim (blockPairIdx q) = dimH (blockDeg q) := by simp [pairDim, blockPairIdx]
          rw [hdim]; have := dimH_blockDeg_ge q; omega⟩ : Fin (pairDim (blockPairIdx q)))) := by
      change HEq (fullEnum (blockStartIdx q + r.val)).2 _
      rw [hfe]
    have hdim_eq : pairDim (blockPairIdx q) = dimH (blockDeg q) := by simp [pairDim, blockPairIdx]
    exact h1.trans ((Fin.heq_ext_iff hdim_eq).mpr rfl)
  have hpoly_eq : harmPoly (idxDeg (blockStartIdx q + r.val)) (idxAng (blockStartIdx q + r.val)) =
      harmPoly (blockDeg q)
        ⟨r.val, lt_of_lt_of_le (show r.val < 2 * blockSize q by omega) (dimH_blockDeg_ge q)⟩ :=
    harmPoly_congr hdeg hk_heq
  rw [hpoly_eq]
  exact harmPoly_block_eq q ⟨r.val, by omega⟩

open Classical in
noncomputable def ceCoeff (j : ℕ) : ℝ :=
  if h : ∃ q : ℕ, (fullEnum j).1 = blockPairIdx q ∧ (fullEnum j).2.val < blockSize q then
    let q := Classical.choose h
    ((2 : ℝ)⁻¹ ^ q) / √((blockSize q : ℝ) * radEigval (blockDeg q) (blockRadIdx q))
  else 0

lemma ceCoeff_block (q : ℕ) (r : Fin (blockSize q)) :
    ceCoeff (blockStartIdx q + r.val) =
      ((2 : ℝ)⁻¹ ^ q) / √((blockSize q : ℝ) * radEigval (blockDeg q) (blockRadIdx q)) := by
  classical
  have hfe := fullEnum_blockStartIdx_add q r
  have hex : ∃ q' : ℕ, (fullEnum (blockStartIdx q + r.val)).1 = blockPairIdx q' ∧
      (fullEnum (blockStartIdx q + r.val)).2.val < blockSize q' := by
    refine ⟨q, ?_, ?_⟩
    · rw [hfe]
    · rw [hfe]; exact r.isLt
  have hchoose : Classical.choose hex = q := by
    have h1 : (fullEnum (blockStartIdx q + r.val)).1 = blockPairIdx (Classical.choose hex) :=
      (Classical.choose_spec hex).1
    have h2 : (fullEnum (blockStartIdx q + r.val)).1 = blockPairIdx q := by rw [hfe]
    exact blockPairIdx_injective (h1.symm.trans h2)
  unfold ceCoeff
  rw [dif_pos hex]
  dsimp only
  rw [hchoose]

lemma ceCoeff_sq_mul_eigVal_summable :
    Summable (fun j : ℕ => ceCoeff j ^ 2 * eigVal j) := by
  classical
  have hnn : ∀ j : ℕ, 0 ≤ ceCoeff j ^ 2 * eigVal j := fun j => by
    have heig : 0 ≤ eigVal j := by
      have h := radEigval_ge (idxDeg j) (idxRad j)
      have h0 : (0 : ℝ) ≤ (idxDeg j * (idxDeg j + 2) : ℝ) / 4 := by positivity
      exact le_trans h0 h
    exact mul_nonneg (sq_nonneg _) heig
  have hgeom : Summable (fun q : ℕ => (4 : ℝ)⁻¹ ^ q) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine summable_of_sum_le hnn (c := ∑' q : ℕ, (4 : ℝ)⁻¹ ^ q) fun F => ?_
  let qOf (j : ℕ) : ℕ :=
    if h : ∃ q : ℕ, (fullEnum j).1 = blockPairIdx q ∧ (fullEnum j).2.val < blockSize q then
      Classical.choose h
    else 0
  let Q : ℕ := F.sup qOf + 1
  let blockFinset (q : ℕ) : Finset ℕ :=
    Finset.univ.image (fun r : Fin (blockSize q) => blockStartIdx q + r.val)
  let U : Finset ℕ := (Finset.range Q).biUnion blockFinset
  have hF_sub : F.filter (fun j => ceCoeff j ≠ 0) ⊆ U := by
    intro j hj
    simp only [Finset.mem_filter] at hj
    have hex : ∃ q : ℕ, (fullEnum j).1 = blockPairIdx q ∧ (fullEnum j).2.val < blockSize q := by
      by_contra hnot
      exact hj.2 (by unfold ceCoeff; rw [dif_neg hnot])
    set q := Classical.choose hex
    have hspec := Classical.choose_spec hex
    have hq_lt : q < Q := by
      have hle : qOf j ≤ F.sup qOf := Finset.le_sup (f := qOf) hj.1
      have hqeq : qOf j = q := by unfold qOf; rw [dif_pos hex]
      omega
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq_lt, ?_⟩
    simp only [blockFinset, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨⟨(fullEnum j).2.val, hspec.2⟩, ?_⟩
    apply fullEnum.injective
    rw [fullEnum_blockStartIdx_add]
    have hdim_eq : pairDim (blockPairIdx q) = pairDim (fullEnum j).1 :=
      congr_arg pairDim hspec.1.symm
    exact Sigma.ext hspec.1.symm ((Fin.heq_ext_iff hdim_eq).mpr rfl)
  have hdisj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) blockFinset := by
    intro q₁ _ q₂ _ hne
    change Disjoint (blockFinset q₁) (blockFinset q₂)
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hj2 with ⟨r₂, _, hr2⟩
    have hfe : fullEnum (blockStartIdx q₂ + r₂.val) = fullEnum (blockStartIdx q₁ + r₁.val) :=
      congr_arg fullEnum hr2
    rw [fullEnum_blockStartIdx_add, fullEnum_blockStartIdx_add] at hfe
    exact hne (blockPairIdx_injective (congr_arg Sigma.fst hfe)).symm
  have hblock_sum : ∀ q : ℕ, ∑ j ∈ blockFinset q, ceCoeff j ^ 2 * eigVal j = (4 : ℝ)⁻¹ ^ q := by
    intro q
    rw [Finset.sum_image (by
      intro r₁ _ r₂ _ heq
      dsimp only at heq
      exact Fin.ext (by omega))]
    have hterm : ∀ r : Fin (blockSize q),
        ceCoeff (blockStartIdx q + r.val) ^ 2 * eigVal (blockStartIdx q + r.val) =
        (4 : ℝ)⁻¹ ^ q / (blockSize q : ℝ) := by
      intro r
      rw [ceCoeff_block q r, (blockStartIdx_props q r).2.2.1]
      have hNpos : (0 : ℝ) < (blockSize q : ℝ) := Nat.cast_pos.mpr (by have := blockSize_ge_16 q; omega)
      have hlampos : 0 < radEigval (blockDeg q) (blockRadIdx q) := blockRadEigval_pos q
      rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm q 2, pow_mul]
      have h2sq : ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ := by norm_num
      rw [h2sq]
      field_simp [hNpos.ne', hlampos.ne']
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNne : (blockSize q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by have := blockSize_ge_16 q; omega)).ne'
    field_simp [hNne]
  calc ∑ j ∈ F, ceCoeff j ^ 2 * eigVal j
      = ∑ j ∈ F.filter (fun j => ceCoeff j ≠ 0), ceCoeff j ^ 2 * eigVal j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h0 : ceCoeff j = 0
        · simp [h0]
        · simp [h0]
    _ ≤ ∑ j ∈ U, ceCoeff j ^ 2 * eigVal j :=
        Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun j _ _ => hnn j
    _ = ∑ q ∈ Finset.range Q, ∑ j ∈ blockFinset q, ceCoeff j ^ 2 * eigVal j :=
        Finset.sum_biUnion hdisj
    _ = ∑ q ∈ Finset.range Q, (4 : ℝ)⁻¹ ^ q :=
        Finset.sum_congr rfl fun q _ => hblock_sum q
    _ ≤ ∑' q : ℕ, (4 : ℝ)⁻¹ ^ q :=
        hgeom.sum_le_tsum (Finset.range Q) (fun q _ => by positivity)

lemma ceCoeff_sq_summable : Summable (fun j : ℕ => ceCoeff j ^ 2) := by
  classical
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) ceCoeff_sq_mul_eigVal_summable
  by_cases h : ∃ q : ℕ, (fullEnum j).1 = blockPairIdx q ∧ (fullEnum j).2.val < blockSize q
  · set q := Classical.choose h
    have h1 : (fullEnum j).1 = blockPairIdx q := (Classical.choose_spec h).1
    have hp : idxPair j = (blockDeg q, blockRadIdx q) := by
      unfold idxPair; rw [h1]; simp [blockPairIdx]
    have heig : eigVal j = radEigval (blockDeg q) (blockRadIdx q) := by
      simp [eigVal, idxDeg, idxRad, hp]
    rw [heig]
    have hge1 := blockRadEigval_ge_one q
    nlinarith [sq_nonneg (ceCoeff j)]
  · have h0 : ceCoeff j = 0 := by unfold ceCoeff; rw [dif_neg h]
    rw [h0]; norm_num

theorem not_main_statement :
    ¬ (∀ (d : ℕ) (_hd : 0 < d) (Ω : Set (Space d)),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      ∀ (basis : NeumannBasis Ω) (u : Space d → ℝ) (g : Space d → Space d),
        HasWeakGradient Ω u g →
        ∀ᵐ x ∂volume.restrict Ω,
          Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
            (∫ y in Ω, u y * basis.value j y) • basis.gradient j x) atTop (𝓝 (g x))) := by
  intro hmain
  set basis : NeumannBasis shell4 := neumannBasisShell4
  let uLp (j : ℕ) : Lp ℝ 2 (volume.restrict shell4) := (basis.weakGradient j).1.toLp (basis.value j)
  let gLp (j : ℕ) : Lp (Space 4) 2 (volume.restrict shell4) := (basis.weakGradient j).2.1.toLp (basis.gradient j)

  have hu_orth : ∀ i j : ℕ, i ≠ j → inner ℝ (ceCoeff i • uLp i) (ceCoeff j • uLp j) = 0 := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, basis.orthonormal.2 hij, mul_zero, mul_zero]
  have hu_norm_sq : ∀ j : ℕ, ‖ceCoeff j • uLp j‖ ^ 2 = ceCoeff j ^ 2 := by
    intro j
    rw [norm_smul, Real.norm_eq_abs, basis.orthonormal.1 j, mul_one, sq_abs]
  have hg_inner : ∀ i j : ℕ, inner ℝ (gLp i) (gLp j) =
      if i = j then basis.eigenvalue i else 0 := by
    intro i j
    rw [L2.inner_def]
    have h1 : ∫ x in shell4, inner ℝ ((gLp i : Space 4 → Space 4) x) ((gLp j : Space 4 → Space 4) x) =
        ∫ x in shell4, inner ℝ (basis.gradient i x) (basis.gradient j x) := by
      refine integral_congr_ae ?_
      filter_upwards [(basis.weakGradient i).2.1.coeFn_toLp,
        (basis.weakGradient j).2.1.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    rw [h1, basis.equation i (basis.value j) (basis.gradient j) (basis.weakGradient j)]
    have h2 : ∫ x in shell4, basis.value i x * basis.value j x = inner ℝ (uLp i) (uLp j) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(basis.weakGradient i).1.coeFn_toLp,
        (basis.weakGradient j).1.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]; simp [mul_comm]
    rw [h2, orthonormal_iff_ite.mp basis.orthonormal i j]
    split_ifs <;> ring
  have hg_orth : ∀ i j : ℕ, i ≠ j → inner ℝ (ceCoeff i • gLp i) (ceCoeff j • gLp j) = 0 := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, hg_inner i j, if_neg hij, mul_zero, mul_zero]
  have hg_norm_sq : ∀ j : ℕ, ‖ceCoeff j • gLp j‖ ^ 2 = ceCoeff j ^ 2 * eigVal j := by
    intro j
    rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, hg_inner j j, if_pos rfl]
    simp only [conj_trivial]
    change ceCoeff j * (ceCoeff j * eigVal j) = ceCoeff j ^ 2 * eigVal j
    ring

  obtain ⟨U, hU_lim⟩ := exists_tendsto_orthog_series hu_orth
    (by simpa only [hu_norm_sq] using ceCoeff_sq_summable)
  obtain ⟨G, hG_lim⟩ := exists_tendsto_orthog_series hg_orth
    (by simpa only [hg_norm_sq] using ceCoeff_sq_mul_eigVal_summable)
  let u : Space 4 → ℝ := (U : Space 4 → ℝ)
  let g : Space 4 → Space 4 := (G : Space 4 → Space 4)

  have hug : HasWeakGradient shell4 u g := by
    refine ⟨Lp.memLp U, Lp.memLp G, fun φ hφ_cd hφ_supp hφ_comp i => ?_⟩
    have hdφ_mem : MemLp (fun x : Space 4 => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2
        (volume.restrict shell4) :=
      memLp_shell4_of_continuousOn_closedShell4
        (((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
    have hφvec_mem : MemLp (fun x : Space 4 => φ x • EuclideanSpace.single i (1 : ℝ)) 2
        (volume.restrict shell4) :=
      memLp_shell4_of_continuousOn_closedShell4
        (hφ_cd.continuous.smul continuous_const).continuousOn
    let dφLp := hdφ_mem.toLp (fun x : Space 4 => fderiv ℝ φ x (EuclideanSpace.single i 1))
    let φvecLp := hφvec_mem.toLp (fun x : Space 4 => φ x • EuclideanSpace.single i (1 : ℝ))
    have hK_eq : ∀ K : ℕ,
        inner ℝ (∑ j ∈ Finset.range K, ceCoeff j • uLp j) dφLp =
        -(inner ℝ (∑ j ∈ Finset.range K, ceCoeff j • gLp j) φvecLp) := by
      intro K
      rw [sum_inner, sum_inner, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_left, ← mul_neg]
      congr 1
      have hL : inner ℝ (uLp j) dφLp =
          ∫ x in shell4, basis.value j x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(basis.weakGradient j).1.coeFn_toLp, hdφ_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]; simp [mul_comm]
      have hR : inner ℝ (gLp j) φvecLp = ∫ x in shell4, basis.gradient j x i * φ x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(basis.weakGradient j).2.1.coeFn_toLp, hφvec_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
      rw [hL, hR]
      exact (basis.weakGradient j).2.2 φ hφ_cd hφ_supp hφ_comp i
    have hlimL : Tendsto (fun K : ℕ => inner ℝ (∑ j ∈ Finset.range K, ceCoeff j • uLp j) dφLp)
        atTop (𝓝 (inner ℝ U dφLp)) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hU_lim
    have hlimR : Tendsto (fun K : ℕ => -(inner ℝ (∑ j ∈ Finset.range K, ceCoeff j • gLp j) φvecLp))
        atTop (𝓝 (-(inner ℝ G φvecLp))) :=
      ((continuous_id.inner continuous_const).neg).continuousAt.tendsto.comp hG_lim
    have heq_in : inner ℝ U dφLp = -(inner ℝ G φvecLp) :=
      tendsto_nhds_unique hlimL (hlimR.congr fun K => (hK_eq K).symm)
    have hU_eq : inner ℝ U dφLp = ∫ x in shell4, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdφ_mem.coeFn_toLp] with x hx
      rw [hx]; simp [u, mul_comm]
    have hG_eq : inner ℝ G φvecLp = ∫ x in shell4, g x i * φ x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφvec_mem.coeFn_toLp] with x hx
      rw [hx, inner_smul_right, EuclideanSpace.inner_single_right]; simp [g, mul_comm]
    rw [← hU_eq, ← hG_eq]
    exact heq_in

  have hcoeff_eq : ∀ j : ℕ, ∫ y in shell4, u y * basis.value j y = ceCoeff j := by
    intro j
    have h1 : ∫ y in shell4, u y * basis.value j y = inner ℝ U (uLp j) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(basis.weakGradient j).1.coeFn_toLp] with y hy
      rw [hy]; simp [u, mul_comm]
    rw [h1]
    have hlim : Tendsto (fun K : ℕ => inner ℝ (∑ k ∈ Finset.range K, ceCoeff k • uLp k) (uLp j))
        atTop (𝓝 (inner ℝ U (uLp j))) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hU_lim
    have hev : ∀ᶠ K : ℕ in atTop,
        inner ℝ (∑ k ∈ Finset.range K, ceCoeff k • uLp k) (uLp j) = ceCoeff j := by
      filter_upwards [Filter.eventually_gt_atTop j] with K hK
      rw [sum_inner]
      have hterm : ∀ k ∈ Finset.range K,
          inner ℝ (ceCoeff k • uLp k) (uLp j) = if k = j then ceCoeff j else 0 := by
        intro k _
        rw [inner_smul_left, conj_trivial, orthonormal_iff_ite.mp basis.orthonormal k j]
        split_ifs with hk
        · subst hk; ring
        · ring
      rw [Finset.sum_congr rfl hterm]
      simp [Finset.mem_range.mpr hK]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

  let Arad (q : ℕ) : Set ℝ :=
    {r ∈ Set.Ioo (1 : ℝ) 2 |
      (1 / 15 : ℝ) ≤ |deriv (radEigfun (blockDeg q) (blockRadIdx q)) r| /
        √(radEigval (blockDeg q) (blockRadIdx q))}
  have hArad_meas : ∀ q : ℕ, MeasurableSet (Arad q) := by
    intro q
    have hR'_cont : ContinuousOn (radEigDeriv (blockDeg q) (blockRadIdx q)) (Set.Ioo (1 : ℝ) 2) :=
      (radEigDeriv_contDiffOn_Icc _ _).continuousOn.mono Ioo_subset_Icc_self
    have heq : Arad q = Subtype.val '' {r : Set.Ioo (1 : ℝ) 2 |
        (1 / 15 : ℝ) ≤ |radEigDeriv (blockDeg q) (blockRadIdx q) r.1| /
          √(radEigval (blockDeg q) (blockRadIdx q))} := by
      ext r
      simp only [Arad, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨hr, h⟩
        refine ⟨r, hr, ?_, rfl⟩
        rwa [← radEigDeriv_eq_deriv_Ioo (blockDeg q) (blockRadIdx q) hr]
      · rintro ⟨_, hr, h, rfl⟩
        refine ⟨hr, ?_⟩
        rwa [radEigDeriv_eq_deriv_Ioo (blockDeg q) (blockRadIdx q) hr]
    rw [heq]
    have hclosed : IsClosed {r : Set.Ioo (1 : ℝ) 2 |
        (1 / 15 : ℝ) ≤ |radEigDeriv (blockDeg q) (blockRadIdx q) r.1| /
          √(radEigval (blockDeg q) (blockRadIdx q))} :=
      isClosed_le continuous_const
        (((continuousOn_iff_continuous_domRestrict.mp hR'_cont).abs).div_const _)
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.mpr hclosed.measurableSet
  let E (q : ℕ) : Set (Space 4) :=
    {x ∈ shell4 | ‖x‖ ∈ Arad q ∧ normUnit x ∈ badAngularSet (blockSize q)}
  have hE_meas : ∀ q : ℕ, MeasurableSet (E q) := fun q =>
    isOpen_shell4.measurableSet.inter
      ((continuous_norm.measurable (hArad_meas q)).inter
        (measurable_normUnit (measurableSet_badAngularSet (blockSize q))))
  have hE_vol : ∀ q : ℕ, ENNReal.ofReal (Real.pi ^ 2 / 61440) ≤ volume.restrict shell4 (E q) := by
    intro q
    have h1 := measure_badAngularSet_ge (blockSize_ge_16 q)
    have h2 := sonin_polya_measure_ge (blockDeg_ge_25 q) (blockRadEigval_ge q)
    have h3 := volume_shell4_prod_ge (fun _ hr => hr.1) (hArad_meas q)
      (measurableSet_badAngularSet (blockSize q))
    calc ENNReal.ofReal (Real.pi ^ 2 / 61440)
        = ENNReal.ofReal (Real.pi ^ 2 / 512) * ENNReal.ofReal (1 / 120) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ μS (badAngularSet (blockSize q)) * μRad (Arad q) := mul_le_mul' h1 h2
      _ ≤ volume.restrict shell4 (E q) := h3

  let S (N : ℕ) (x : Space 4) : Space 4 :=
    ∑ j ∈ Finset.range N, (∫ y in shell4, u y * basis.value j y) • basis.gradient j x
  have hE_osc : ∀ (q : ℕ) (x : Space 4), x ∈ E q →
      ∃ j₀ : Fin (blockSize q),
        (2 : ℝ) ^ q / 300 ≤ ‖S (blockStartIdx q + j₀.val) x - S (blockStartIdx q) x‖ := by
    intro q x ⟨hx_shell, hx_rad, hx_ang⟩
    have hxne : x ≠ 0 := by intro h0; subst h0; simp [shell4] at hx_shell; linarith
    rcases hx_ang with ⟨j₀, _, hj₀_lb⟩
    refine ⟨j₀, ?_⟩
    set w : Metric.sphere (0 : Space 4) 1 := normUnit x
    have hw_val : (w : Space 4) = ‖x‖⁻¹ • x := normUnit_coe_of_ne_zero hxne
    have hw_norm : ‖(w : Space 4)‖ = 1 := by simp [w]
    have hdiff : S (blockStartIdx q + j₀.val) x - S (blockStartIdx q) x =
        ∑ r ∈ Finset.range j₀.val, ceCoeff (blockStartIdx q + r) • basis.gradient (blockStartIdx q + r) x := by
      simp only [S, hcoeff_eq, Finset.sum_range_add, add_sub_cancel_left]
    have hcs : |inner ℝ (w : Space 4) (S (blockStartIdx q + j₀.val) x - S (blockStartIdx q) x)| ≤
        ‖S (blockStartIdx q + j₀.val) x - S (blockStartIdx q) x‖ := by
      have h := abs_real_inner_le_norm (w : Space 4) (S (blockStartIdx q + j₀.val) x - S (blockStartIdx q) x)
      rwa [hw_norm, one_mul] at h
    have hinner_val : inner ℝ (w : Space 4) (S (blockStartIdx q + j₀.val) x - S (blockStartIdx q) x) =
        ((2 : ℝ)⁻¹ ^ q) *
        (deriv (radEigfun (blockDeg q) (blockRadIdx q)) ‖x‖ / √(radEigval (blockDeg q) (blockRadIdx q))) *
        ((1 / √(blockSize q : ℝ)) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin (blockSize q) => r.val < j₀.val),
            ((∑ j : Fin (blockSize q), hilbertMat (blockSize q) r j *
                ySphere (blockDeg q) (mainIdx (blockSize q) j) w) +
             (∑ j : Fin (blockSize q), menshovAux (blockSize q) r j *
                ySphere (blockDeg q) (auxIdx (blockSize q) j) w))) := by
      rw [hdiff, inner_sum]
      have hNpos : (0 : ℝ) < (blockSize q : ℝ) := Nat.cast_pos.mpr (by have := blockSize_ge_16 q; omega)
      have hlampos : 0 < radEigval (blockDeg q) (blockRadIdx q) := blockRadEigval_pos q
      have hterm : ∀ r ∈ Finset.range j₀.val,
          inner ℝ (w : Space 4) (ceCoeff (blockStartIdx q + r) • basis.gradient (blockStartIdx q + r) x) =
          (((2 : ℝ)⁻¹ ^ q) *
            (deriv (radEigfun (blockDeg q) (blockRadIdx q)) ‖x‖ / √(radEigval (blockDeg q) (blockRadIdx q))) *
            (1 / √(blockSize q : ℝ))) *
          (if hr : r < 2 * blockSize q then evalP (rotHarmPoly q ⟨r, hr⟩) w.1 else 0) := by
        intro r hr
        have hr_lt : r < blockSize q := lt_trans (Finset.mem_range.mp hr) j₀.isLt
        have hr2 : r < 2 * blockSize q := by omega
        rw [dif_pos hr2]
        let rFin : Fin (blockSize q) := ⟨r, hr_lt⟩
        have hprops := blockStartIdx_props q rFin
        rw [inner_smul_right, ceCoeff_block q rFin]
        have hgrad_in : inner ℝ (w : Space 4) (basis.gradient (blockStartIdx q + r) x) =
            deriv (radEigfun (blockDeg q) (blockRadIdx q)) ‖x‖ * evalP (rotHarmPoly q ⟨r, hr2⟩) w.1 := by
          rw [hw_val]
          change inner ℝ (‖x‖⁻¹ • x) (modeGrad _ _ _ _ x) = _
          rw [inner_radial_modeGrad _ _
            (fun y => euler_evalP (harmPoly_mem _ _).1 y)
            (fun s y => evalP_smul_hom (harmPoly_mem _ _).1 s y) hxne]
          rw [hprops.2.2.2, hprops.1, hprops.2.1, ← radEigDeriv_eq_deriv_Ioo (blockDeg q) (blockRadIdx q) hx_shell,
            ← hw_val]
        rw [hgrad_in, Real.sqrt_mul hNpos.le]
        have hsn : √(blockSize q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
        have hsl : √(radEigval (blockDeg q) (blockRadIdx q)) ≠ 0 := (Real.sqrt_pos.mpr hlampos).ne'
        field_simp [hsn, hsl]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hbij : ∑ r ∈ Finset.range j₀.val,
            (if hr : r < 2 * blockSize q then evalP (rotHarmPoly q ⟨r, hr⟩) w.1 else 0) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin (blockSize q) => r.val < j₀.val),
            ((∑ j : Fin (blockSize q), hilbertMat (blockSize q) r j *
                ySphere (blockDeg q) (mainIdx (blockSize q) j) w) +
             (∑ j : Fin (blockSize q), menshovAux (blockSize q) r j *
                ySphere (blockDeg q) (auxIdx (blockSize q) j) w)) := by
        refine Finset.sum_bij (fun r hr => ⟨r, lt_trans (Finset.mem_range.mp hr) j₀.isLt⟩) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_range.mp hr
        · intro r₁ _ r₂ _ h; exact congr_arg Fin.val h
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact ⟨r.val, Finset.mem_range.mpr hr, Fin.ext rfl⟩
        · intro r hr
          have hr_lt : r < blockSize q := lt_trans (Finset.mem_range.mp hr) j₀.isLt
          have hr2 : r < 2 * blockSize q := by omega
          rw [dif_pos hr2]
          exact evalP_rotHarmPoly_inl q ⟨r, hr_lt⟩ w
      rw [hbij]; ring
    have hlb : (2 : ℝ) ^ q / 300 ≤
        |inner ℝ (w : Space 4) (S (blockStartIdx q + j₀.val) x - S (blockStartIdx q) x)| := by
      rw [hinner_val, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ q)]
      have hrad_lb : (1 / 15 : ℝ) ≤
          |deriv (radEigfun (blockDeg q) (blockRadIdx q)) ‖x‖ / √(radEigval (blockDeg q) (blockRadIdx q))| := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (blockRadEigval_pos q))]
        exact hx_rad.2
      have hlog_lb : (1 / 20 : ℝ) * (4 : ℝ) ^ q ≤ (1 / 20 : ℝ) * Real.log (blockSize q : ℝ) :=
        mul_le_mul_of_nonneg_left (four_pow_le_log_blockSize q) (by norm_num)
      have hang_lb : (1 / 20 : ℝ) * (4 : ℝ) ^ q ≤
          |(1 / √(blockSize q : ℝ)) *
            ∑ r ∈ Finset.univ.filter (fun r : Fin (blockSize q) => r.val < j₀.val),
              ((∑ j : Fin (blockSize q), hilbertMat (blockSize q) r j *
                  ySphere (blockDeg q) (mainIdx (blockSize q) j) w) +
               (∑ j : Fin (blockSize q), menshovAux (blockSize q) r j *
                  ySphere (blockDeg q) (auxIdx (blockSize q) j) w))| :=
        hlog_lb.trans hj₀_lb
      have hprod := mul_le_mul
        (mul_le_mul_of_nonneg_left hrad_lb (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ q))
        hang_lb (by positivity) (by positivity)
      have hpow_eq : ((2 : ℝ)⁻¹ ^ q * (1 / 15 : ℝ)) * ((1 / 20 : ℝ) * (4 : ℝ) ^ q) = (2 : ℝ) ^ q / 300 := by
        have h24 : (2 : ℝ)⁻¹ ^ q * (4 : ℝ) ^ q = (2 : ℝ) ^ q := by
          rw [← mul_pow]; norm_num
        calc ((2 : ℝ)⁻¹ ^ q * (1 / 15 : ℝ)) * ((1 / 20 : ℝ) * (4 : ℝ) ^ q)
            = ((2 : ℝ)⁻¹ ^ q * (4 : ℝ) ^ q) / 300 := by ring
          _ = (2 : ℝ) ^ q / 300 := by rw [h24]
      linarith
    exact hlb.trans hcs

  let F (n : ℕ) : Set (Space 4) := ⋃ q : ℕ, ⋃ (_ : n ≤ q), E q
  let L : Set (Space 4) := ⋂ n : ℕ, F n
  have hF_meas : ∀ n : ℕ, MeasurableSet (F n) := fun n =>
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => hE_meas q
  have hF_anti : Antitone F := by
    intro m n hmn x hx
    rcases Set.mem_iUnion.mp hx with ⟨q, hq⟩
    rcases Set.mem_iUnion.mp hq with ⟨hge, hmem⟩
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨le_trans hmn hge, hmem⟩⟩
  have hL_pos : 0 < volume.restrict shell4 L := by
    have hL_eq : volume.restrict shell4 L = ⨅ n : ℕ, volume.restrict shell4 (F n) :=
      hF_anti.measure_iInter (fun n => (hF_meas n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
    rw [hL_eq]
    have hle : ENNReal.ofReal (Real.pi ^ 2 / 61440) ≤ ⨅ n : ℕ, volume.restrict shell4 (F n) := by
      refine le_iInf fun n => (hE_vol n).trans (measure_mono ?_)
      intro x hx
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨le_rfl, hx⟩⟩
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hle

  have hL_div : ∀ x ∈ L, ¬ Tendsto (fun N : ℕ => S N x) atTop (𝓝 (g x)) := by
    intro x hx htend
    have hev : ∀ᶠ N : ℕ in atTop, ‖S N x - g x‖ < (1 / 2 : ℝ) := by
      have h := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
      rw [Filter.eventually_atTop]
      rcases h with ⟨M, hM⟩
      exact ⟨M, fun N hN => by simpa [dist_eq_norm] using hM N hN⟩
    rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
    have hfin : Set.Finite {q : ℕ | blockStartIdx q < M} :=
      ((Finset.finite_toSet (Finset.range M)).preimage blockStartIdx_injective.injOn).subset
        fun q hq => Finset.mem_range.mpr hq
    let n₀ : ℕ := max (hfin.toFinset.sup id + 1) 10
    have hx_n0 : x ∈ F n₀ := Set.mem_iInter.mp hx n₀
    rcases Set.mem_iUnion.mp hx_n0 with ⟨q, hq⟩
    rcases Set.mem_iUnion.mp hq with ⟨hq_ge, hx_q⟩
    have hq_M : M ≤ blockStartIdx q := by
      by_contra hlt; push Not at hlt
      have hmem : q ∈ hfin.toFinset := hfin.mem_toFinset.mpr hlt
      have hle : q ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      have : hfin.toFinset.sup id + 1 ≤ q := le_trans (le_max_left _ _) hq_ge
      omega
    obtain ⟨j₀, hj₀⟩ := hE_osc q x hx_q
    have h1 : ‖S (blockStartIdx q) x - g x‖ < 1 / 2 := hM _ hq_M
    have h2 : ‖S (blockStartIdx q + j₀.val) x - g x‖ < 1 / 2 := hM _ (by omega)
    have htri : ‖S (blockStartIdx q + j₀.val) x - S (blockStartIdx q) x‖ < 1 := by
      have hsub : S (blockStartIdx q + j₀.val) x - S (blockStartIdx q) x =
          (S (blockStartIdx q + j₀.val) x - g x) - (S (blockStartIdx q) x - g x) := by abel
      rw [hsub]
      calc ‖(S (blockStartIdx q + j₀.val) x - g x) - (S (blockStartIdx q) x - g x)‖
          ≤ ‖S (blockStartIdx q + j₀.val) x - g x‖ + ‖S (blockStartIdx q) x - g x‖ := norm_sub_le _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h2 h1
        _ = 1 := by norm_num
    have hq10 : 10 ≤ q := le_trans (le_max_right _ _) hq_ge
    have hpow : (1024 : ℝ) ≤ (2 : ℝ) ^ q := by
      calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq10
    linarith

  have hae := hmain 4 (by norm_num) shell4 isOpen_shell4 isConnected_shell4 isBounded_shell4
    basis u g hug
  have hL_null : volume.restrict shell4 L = 0 :=
    measure_mono_null (fun x hx => hL_div x hx) (ae_iff.mp hae)
  rw [hL_null] at hL_pos
  exact lt_irrefl 0 hL_pos

end OMA.Disproof_mo_203629

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203629.main) :=
  OMA.Disproof_mo_203629.not_main_statement
