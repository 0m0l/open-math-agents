import OMAStatements.S_mo_363142
import Mathlib
-- Credit: @pankajarm

namespace X211W4D

open OMA.S_mo_363142 Polynomial

theorem refl_poly (R : ℂ[X]) (n : ℕ) (hn : R.natDegree ≤ n) (c : ℂ) (hc : c ≠ 0) :
    ∃ T : ℂ[X], (∀ z : ℂ, z ≠ 0 → T.eval z = z ^ n * R.eval (c / z)) ∧
      T.eval 0 = c ^ n * R.coeff n := by
  refine ⟨C (c ^ n) * (reflect n R).comp (C c⁻¹ * X), fun z hz => ?_, ?_⟩
  · have hx : c / z ≠ 0 := div_ne_zero hc hz
    letI : Invertible (c / z) := invertibleOfNonzero hx
    have h := eval₂_reflect_mul_pow (RingHom.id ℂ) (c / z) n R hn
    rw [← eval, ← eval] at h
    rw [invOf_eq_inv] at h
    simp only [eval_mul, eval_C, eval_comp, eval_X]
    rw [← h, inv_div]
    have : c⁻¹ * z = z / c := by field_simp
    rw [this, div_pow]
    field_simp
  · simp only [eval_mul, eval_C, eval_comp, eval_X, mul_zero]
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le n), Nat.sub_zero]

theorem eval_eq_of_cofinite (p r : ℂ[X]) (a b : ℂ) (h : ∀ z, z ≠ a → z ≠ b → p.eval z = r.eval z) :
    p = r := by
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ (Set.toFinite ({a, b} : Set ℂ)).infinite_compl
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  exact h z hz.1 hz.2

abbrev ι : ℤ →+* ℂ := Int.castRingHom ℂ

theorem part1a (q g₁ g₂ : ℕ) (P₁ P₂ : Polynomial ℤ)
    (h1 : IsWeilQPoly q g₁ P₁) (h2 : IsWeilQPoly q g₂ P₂) : IsWeilQPoly q (g₁ + g₂) (P₁ * P₂) := by
  obtain ⟨m1, d1, r1, f1⟩ := h1
  obtain ⟨m2, d2, r2, f2⟩ := h2
  refine ⟨m1.mul m2, ?_, ?_, ?_⟩
  · rw [m1.natDegree_mul m2, d1, d2]; ring
  · intro α hα
    rw [Polynomial.map_mul, eval_mul, mul_eq_zero] at hα
    rcases hα with h | h
    · exact r1 α h
    · exact r2 α h
  · intro z hz
    rw [Polynomial.map_mul, eval_mul, eval_mul]
    have e1 := f1 z hz
    have e2 := f2 z hz
    calc z ^ (2 * (g₁ + g₂)) * ((P₁.map ι).eval (↑q / z) * (P₂.map ι).eval (↑q / z))
        = (z ^ (2 * g₁) * (P₁.map ι).eval (↑q / z)) * (z ^ (2 * g₂) * (P₂.map ι).eval (↑q / z)) := by
          ring
      _ = _ := by rw [e1, e2]; ring

theorem part1b (q g : ℕ) (hq : 1 ≤ q) (P : Polynomial ℤ) (hP : IsWeilQPoly q g P) :
    P.eval 0 = (q : ℤ) ^ g := by
  obtain ⟨hm, hd, _, hf⟩ := hP
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hmc : (P.map ι).Monic := hm.map ι
  have hdc : (P.map ι).natDegree = 2 * g := by rw [hm.natDegree_map]; exact hd
  obtain ⟨T, hT, hT0⟩ := refl_poly (P.map ι) (2 * g) hdc.le (q : ℂ) hqc
  have heq : T = C ((q : ℂ) ^ g) * P.map ι := by
    apply eval_eq_of_cofinite _ _ 0 0
    intro z hz _
    rw [hT z hz, hf z hz, eval_mul, eval_C]
  have h0 := congrArg (eval 0) heq
  rw [hT0, eval_mul, eval_C] at h0
  have hc : (P.map ι).coeff (2 * g) = 1 := by
    rw [← hdc]; exact hmc.leadingCoeff
  rw [hc, mul_one, pow_mul] at h0
  have h1 : (P.map ι).eval 0 = (q : ℂ) ^ g := by
    have hqg : (q : ℂ) ^ g ≠ 0 := pow_ne_zero _ hqc
    have : (q : ℂ) ^ g * (q : ℂ) ^ g = (q : ℂ) ^ g * (P.map ι).eval 0 := by
      rw [← h0]; ring
    exact (mul_left_cancel₀ hqg this).symm
  rw [eval_map, eval₂_at_zero] at h1
  rw [← coeff_zero_eq_eval_zero]
  have : ((P.coeff 0 : ℤ) : ℂ) = (((q : ℤ) ^ g : ℤ) : ℂ) := by
    push_cast; exact h1
  exact_mod_cast this

theorem even_mult (q g : ℕ) (hq : 1 ≤ q) (P : Polynomial ℤ) (hP : IsWeilQPoly q g P)
    (α : ℂ) (hα : α ^ 2 = (q : ℂ)) : Even ((P.map ι).rootMultiplicity α) := by
  obtain ⟨hm, hd, _, hf⟩ := hP
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hα0 : α ≠ 0 := by rintro rfl; apply hqc; rw [← hα]; ring
  have hmc : (P.map ι).Monic := hm.map ι
  have hdc : (P.map ι).natDegree = 2 * g := by rw [hm.natDegree_map]; exact hd
  have hne : P.map ι ≠ 0 := hmc.ne_zero
  set k := (P.map ι).rootMultiplicity α with hk
  obtain ⟨R, hR, hRd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (P.map ι) hne α
  rw [← hk] at hR
  have hRα : R.eval α ≠ 0 := by
    intro h; apply hRd; rw [dvd_iff_isRoot]; exact h
  have hR0 : R ≠ 0 := by rintro rfl; simp at hRα
  have hdeg : k + R.natDegree = 2 * g := by
    rw [← hdc, hR, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero α)) hR0, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  set n := 2 * g - k with hn
  have hkn : k + n = 2 * g := by omega
  obtain ⟨T, hT, _⟩ := refl_poly R n (by omega) (q : ℂ) hqc
  have heq : C ((-α) ^ k) * T = C ((q : ℂ) ^ g) * R := by
    apply eval_eq_of_cofinite _ _ 0 α
    intro z hz0 hzα
    have hfz := hf z hz0
    rw [hR] at hfz
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hfz
    simp only [eval_mul, eval_C]
    rw [hT z hz0]
    have hsub : (q : ℂ) / z - α = (-α) * (z - α) / z := by
      rw [← hα]; field_simp; ring
    rw [hsub] at hfz
    have hzk : (z - α) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hzα)
    apply mul_left_cancel₀ hzk
    rw [← hkn, pow_add] at hfz
    have hw : z ^ k * ((-α) * (z - α) / z) ^ k = (-α) ^ k * (z - α) ^ k := by
      rw [div_pow, mul_pow]; field_simp
    linear_combination hfz - (z ^ n * eval ((q : ℂ) / z) R) * hw
  have h2 := congrArg (eval α) heq
  simp only [eval_mul, eval_C] at h2
  have hTα := hT α hα0
  have hqa : (q : ℂ) / α = α := by rw [← hα]; field_simp
  rw [hqa] at hTα
  rw [hTα, ← hα, ← pow_mul, ← hkn] at h2
  have h3 : ((-1) ^ k - 1) * (α ^ (k + n) * R.eval α) = 0 := by
    rw [neg_pow] at h2
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · have : (-1 : ℂ) ^ k = 1 := by linear_combination h
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp this
  · exfalso
    rcases mul_eq_zero.mp h with h | h
    · exact pow_ne_zero _ hα0 h
    · exact hRα h

end X211W4D

namespace X211W4D

open OMA.S_mo_363142 Polynomial

theorem conj_mult (F : ℤ[X]) (hF : F.Monic) (hFd : 0 < F.natDegree) (a b : ℂ)
    (hFa : (F.map ι).eval a = 0) (hFb : (F.map ι).eval b = 0)
    (hrem : ∀ r : ℤ[X], r.degree < F.degree →
      ((r.map ι).eval a = 0 ∨ (r.map ι).eval b = 0) → r = 0)
    (hFab : (F.map ι).rootMultiplicity a = (F.map ι).rootMultiplicity b) :
    ∀ P : ℤ[X], (P.map ι).rootMultiplicity a = (P.map ι).rootMultiplicity b := by
  intro P
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hP : P = 0
  · simp [hP]
  by_cases hroot : (P.map ι).eval a = 0 ∨ (P.map ι).eval b = 0
  · have hdiv := modByMonic_add_div P F
    have hr : P %ₘ F = 0 := by
      apply hrem _ (degree_modByMonic_lt P hF)
      have e : ∀ x, (F.map ι).eval x = 0 → ((P %ₘ F).map ι).eval x = (P.map ι).eval x := by
        intro x hx
        conv_rhs => rw [← hdiv]
        simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hx, zero_mul,
          add_zero]
      rcases hroot with h | h
      · left; rw [e a hFa, h]
      · right; rw [e b hFb, h]
    rw [hr, zero_add] at hdiv
    have hQ : P /ₘ F ≠ 0 := by
      intro hQ; rw [hQ, mul_zero] at hdiv; exact hP hdiv.symm
    have hQd : (P /ₘ F).natDegree < n := by
      have e2 := congrArg natDegree hdiv
      rw [hF.natDegree_mul' hQ] at e2; omega
    have hmapne : (F.map ι) * ((P /ₘ F).map ι) ≠ 0 := by
      rw [← Polynomial.map_mul, hdiv]
      exact (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP
    rw [← hdiv, Polynomial.map_mul, rootMultiplicity_mul hmapne, rootMultiplicity_mul hmapne,
      hFab, ih _ hQd (P /ₘ F) rfl]
  · push Not at hroot
    rw [rootMultiplicity_eq_zero (by exact hroot.1), rootMultiplicity_eq_zero (by exact hroot.2)]

theorem irr_lin {s : ℝ} (hs : Irrational s) (a b : ℤ) (h : (a : ℝ) + b * s = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb; simp at h; exact ⟨h, rfl⟩
  · exact absurd h ((hs.intCast_mul hb).intCast_add a).ne_zero

theorem eval_small (r : ℤ[X]) (N : ℕ) (hr : r.natDegree < N) (x : ℂ) :
    (r.map ι).eval x = ∑ i ∈ Finset.range N, ((r.coeff i : ℤ) : ℂ) * x ^ i := by
  rw [eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) hr)]
  simp [coeff_map]

theorem zero_of_coeffs (r : ℤ[X]) (N : ℕ) (hr : r.natDegree < N)
    (h : ∀ i < N, r.coeff i = 0) : r = 0 := by
  ext i
  by_cases hi : i < N
  · simp [h i hi]
  · simp only [coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem natDeg_lt (r F : ℤ[X]) (hr0 : r ≠ 0) (h : r.degree < F.degree) :
    r.natDegree < F.natDegree := natDegree_lt_natDegree hr0 h

theorem rm_pow (p : ℂ[X]) (hp : p ≠ 0) (n : ℕ) (x : ℂ) :
    (p ^ n).rootMultiplicity x = n * p.rootMultiplicity x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih]; ring

theorem rm_mul (p r : ℂ[X]) (hp : p ≠ 0) (hr : r ≠ 0) (x : ℂ) :
    (p * r).rootMultiplicity x = p.rootMultiplicity x + r.rootMultiplicity x :=
  rootMultiplicity_mul (mul_ne_zero hp hr)

/-- the primitive cube root of unity -/
noncomputable def om : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
/-- its conjugate -/
noncomputable def omb : ℂ := ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩

theorem t_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem t_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem om_eq : Complex.exp (2 * Real.pi * Complex.I / 3) = om := by
  have h1 : 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; norm_num
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  apply Complex.ext <;> simp [om]

theorem om_add : om + omb = -1 := by
  apply Complex.ext <;> simp [om, omb]

theorem om_mul : om * omb = 1 := by
  apply Complex.ext <;> simp [om, omb] <;> nlinarith [t_sq]

theorem om_sq : om ^ 2 = omb := by
  apply Complex.ext <;> simp [om, omb, pow_two] <;> nlinarith [t_sq]

theorem omb_sq : omb ^ 2 = om := by
  apply Complex.ext <;> simp [om, omb, pow_two] <;> nlinarith [t_sq]

theorem nsq_om : Complex.normSq om = 1 := by
  simp [om, Complex.normSq_apply]; nlinarith [t_sq]

theorem nsq_omb : Complex.normSq omb = 1 := by
  simp [omb, Complex.normSq_apply]; nlinarith [t_sq]

/-- real multiples: distinctness via imaginary parts -/
theorem im_ofReal_mul (r : ℝ) (w : ℂ) : ((r : ℂ) * w).im = r * w.im := by simp

end X211W4D

namespace X211W4D

open OMA.S_mo_363142 Polynomial

theorem rm_lin_pow (a : ℂ) (n : ℕ) (x : ℂ) :
    ((X - C a) ^ n).rootMultiplicity x = n * if x = a then 1 else 0 := by
  rw [rm_pow _ (X_sub_C_ne_zero a), rootMultiplicity_X_sub_C]

theorem rm_two (a b : ℂ) (x : ℂ) :
    ((X - C a) * (X - C b)).rootMultiplicity x =
      (if x = a then 1 else 0) + if x = b then 1 else 0 := by
  rw [rm_mul _ _ (X_sub_C_ne_zero a) (X_sub_C_ne_zero b), rootMultiplicity_X_sub_C,
    rootMultiplicity_X_sub_C]

theorem two_ne (a b : ℂ) : (X - C a) * (X - C b) ≠ 0 :=
  mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)

theorem rm_four (a b c d : ℂ) (x : ℂ) :
    ((X - C a) * (X - C b) * (X - C c) * (X - C d)).rootMultiplicity x =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) + (if x = c then 1 else 0) +
        if x = d then 1 else 0 := by
  have h3 : (X - C a) * (X - C b) * (X - C c) ≠ 0 :=
    mul_ne_zero (two_ne a b) (X_sub_C_ne_zero c)
  rw [rm_mul _ _ h3 (X_sub_C_ne_zero d), rm_mul _ _ (two_ne a b) (X_sub_C_ne_zero c), rm_two,
    rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]

theorem four_ne (a b c d : ℂ) : (X - C a) * (X - C b) * (X - C c) * (X - C d) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (two_ne a b) (X_sub_C_ne_zero c)) (X_sub_C_ne_zero d)

theorem fac2 (s q : ℂ) (hs : s ^ 2 = q) : (X ^ 2 - C q : ℂ[X]) = (X - C s) * (X - C (-s)) := by
  have e : (C s) ^ 2 = C q := by rw [← map_pow, hs]
  rw [map_neg]
  linear_combination e

theorem fac4 (s q : ℂ) (hs : s ^ 2 = q) :
    (X ^ 4 + C q * X ^ 2 + C q ^ 2 : ℂ[X]) =
      (X - C (s * om)) * (X - C (-(s * om))) * (X - C (s * omb)) * (X - C (-(s * omb))) := by
  have e1 : (C (s * om)) ^ 2 + (C (s * omb)) ^ 2 = - C q := by
    rw [← map_pow, ← map_pow, ← map_add, ← map_neg]
    congr 1
    linear_combination s ^ 2 * om_sq + s ^ 2 * omb_sq + s ^ 2 * om_add - hs
  have e2 : (C (s * om)) ^ 2 * (C (s * omb)) ^ 2 = (C q) ^ 2 := by
    rw [← map_pow, ← map_pow, ← map_mul, ← map_pow]
    congr 1
    linear_combination s ^ 4 * (om * omb + 1) * om_mul + (s ^ 2 + q) * hs
  rw [map_neg, map_neg]
  linear_combination ((X : ℂ[X]) ^ 2) * e1 - e2

theorem facq (m : ℂ) :
    (X ^ 2 + C m * X + C m ^ 2 : ℂ[X]) = (X - C (m * om)) * (X - C (m * omb)) := by
  have e1 : C (m * om) + C (m * omb) = - C m := by
    rw [← map_add, ← map_neg]; congr 1; linear_combination m * om_add
  have e2 : C (m * om) * C (m * omb) = C m ^ 2 := by
    rw [← map_mul, ← map_pow]; congr 1; linear_combination m ^ 2 * om_mul
  linear_combination (X : ℂ[X]) * e1 - e2

theorem sqrt_facts (q : ℕ) (hq : 1 ≤ q) :
    0 < Real.sqrt q ∧ ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
  refine ⟨Real.sqrt_pos.mpr (by exact_mod_cast hq), ?_⟩
  have : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
  exact_mod_cast this

theorem irr_of (q : ℕ) (hns : ∀ m : ℕ, m ^ 2 ≠ q) : Irrational (Real.sqrt q) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨r, hr⟩
  exact hns r (by rw [hr]; ring)

theorem part2b (q : ℕ) (hns : ∀ m : ℕ, m ^ 2 ≠ q) (P : Polynomial ℤ) :
    (P.map ι).rootMultiplicity ((Real.sqrt q : ℝ) : ℂ) =
      (P.map ι).rootMultiplicity (-((Real.sqrt q : ℝ) : ℂ)) := by
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exact absurd (by rw [h]; rfl) (hns 0)
    · exact h
  obtain ⟨hs0, hs2⟩ := sqrt_facts q hq
  have hirr := irr_of q hns
  set s := Real.sqrt q
  have hFm : (X ^ 2 - C (q : ℤ)).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hFd : (X ^ 2 - C (q : ℤ)).natDegree = 2 := natDegree_X_pow_sub_C
  have hFc : (X ^ 2 - C (q : ℤ)).map ι = (X - C (s : ℂ)) * (X - C (-(s : ℂ))) := by
    rw [← fac2 (s : ℂ) q hs2]; simp
  have hsn : (s : ℂ) ≠ -(s : ℂ) := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  apply conj_mult _ hFm (by rw [hFd]; norm_num) _ _
  · rw [hFc]; simp
  · rw [hFc]; simp
  · intro r hr hroot
    by_cases hr0 : r = 0
    · exact hr0
    have hrd : r.natDegree < 2 := hFd ▸ natDeg_lt r _ hr0 hr
    rw [eval_small r 2 hrd, eval_small r 2 hrd] at hroot
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at hroot
    have hc : r.coeff 0 = 0 ∧ r.coeff 1 = 0 := by
      rcases hroot with h | h
      · have h' := congrArg Complex.re h
        simp at h'
        exact irr_lin hirr _ _ h'
      · have h' := congrArg Complex.re h
        simp at h'
        have := irr_lin hirr (r.coeff 0) (-r.coeff 1) (by push_cast; linarith)
        exact ⟨this.1, by simpa using this.2⟩
    apply zero_of_coeffs r 2 hrd
    intro i hi
    interval_cases i
    · exact hc.1
    · exact hc.2
  · rw [hFc, rm_two, rm_two]
    simp [hsn, Ne.symm hsn]

theorem quart_monic (q : ℤ) : (X ^ 4 + C q * X ^ 2 + C (q ^ 2) : ℤ[X]).Monic := by
  monicity!

theorem quart_deg (q : ℤ) : (X ^ 4 + C q * X ^ 2 + C (q ^ 2) : ℤ[X]).natDegree = 4 := by
  compute_degree!

theorem quad_monic (m : ℤ) : (X ^ 2 + C m * X + C (m ^ 2) : ℤ[X]).Monic := by
  monicity!

theorem quad_deg (m : ℤ) : (X ^ 2 + C m * X + C (m ^ 2) : ℤ[X]).natDegree = 2 := by
  compute_degree!

theorem part3c (q : ℕ) (hq : 1 ≤ q) (hns : ∀ m : ℕ, m ^ 2 ≠ q) (P : Polynomial ℤ) :
    (P.map ι).rootMultiplicity
        (((Real.sqrt q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) =
      (P.map ι).rootMultiplicity
        (-(((Real.sqrt q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3))) := by
  obtain ⟨hs0, hs2⟩ := sqrt_facts q hq
  have hirr := irr_of q hns
  rw [om_eq]
  set s := Real.sqrt q
  have hFc : (X ^ 4 + C (q : ℤ) * X ^ 2 + C ((q : ℤ) ^ 2)).map ι =
      (X - C ((s : ℂ) * om)) * (X - C (-((s : ℂ) * om))) * (X - C ((s : ℂ) * omb)) *
        (X - C (-((s : ℂ) * omb))) := by
    rw [← fac4 (s : ℂ) q hs2]; simp
  have hpos : 0 < s * Real.sqrt 3 := mul_pos hs0 t_pos
  have n1 : (s : ℂ) * om ≠ -((s : ℂ) * om) := by
    intro e; have h2 := congrArg Complex.im e; simp [om] at h2; nlinarith
  have n2 : (s : ℂ) * om ≠ (s : ℂ) * omb := by
    intro e; have h2 := congrArg Complex.im e; simp [om, omb] at h2; nlinarith
  have n3 : (s : ℂ) * om ≠ -((s : ℂ) * omb) := by
    intro e; have h2 := congrArg Complex.re e; simp [om, omb] at h2; nlinarith
  have n4 : -((s : ℂ) * om) ≠ (s : ℂ) * omb := by
    intro e; have h2 := congrArg Complex.re e; simp [om, omb] at h2; nlinarith
  have n5 : -((s : ℂ) * om) ≠ -((s : ℂ) * omb) := by
    intro e; have h2 := congrArg Complex.im e; simp [om, omb] at h2; nlinarith
  have hsq : ((s : ℂ) * om) ^ 2 = (q : ℂ) * omb := by rw [mul_pow, om_sq, hs2]
  have hcube : ((s : ℂ) * om) ^ 3 = (q : ℂ) * s := by
    have : ((s : ℂ) * om) ^ 3 = (s : ℂ) ^ 2 * s * (om * om ^ 2) := by ring
    rw [this, om_sq, om_mul, hs2, mul_one]
  apply conj_mult _ (quart_monic (q : ℤ)) (by rw [quart_deg]; norm_num) _ _
  · rw [hFc]; simp
  · rw [hFc]; simp
  · intro r hr hroot
    by_cases hr0 : r = 0
    · exact hr0
    have hrd : r.natDegree < 4 := quart_deg (q : ℤ) ▸ natDeg_lt r _ hr0 hr
    rw [eval_small r 4 hrd, eval_small r 4 hrd] at hroot
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one] at hroot
    have hneg3 : (-((s : ℂ) * om)) ^ 3 = -(((s : ℂ) * om) ^ 3) := by ring
    rw [neg_sq, hneg3, hsq, hcube] at hroot
    have hc : r.coeff 0 = 0 ∧ r.coeff 1 = 0 ∧ r.coeff 2 = 0 ∧ r.coeff 3 = 0 := by
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have ht0 : Real.sqrt 3 ≠ 0 := t_pos.ne'
      rcases hroot with h | h
      · have hre := congrArg Complex.re h
        have him := congrArg Complex.im h
        simp [om, omb] at hre him
        have him' : ((-(r.coeff 2 * q) : ℤ) : ℝ) + (r.coeff 1 : ℤ) * s = 0 := by
          push_cast
          have : (r.coeff 1 * s - r.coeff 2 * q) * Real.sqrt 3 = 0 := by linarith
          rcases mul_eq_zero.mp this with h' | h'
          · linarith
          · exact absurd h' ht0
        obtain ⟨h2, h1⟩ := irr_lin hirr _ _ him'
        have h2' : r.coeff 2 = 0 := by
          rcases mul_eq_zero.mp (neg_eq_zero.mp h2) with h | h
          · exact h
          · exact absurd h hq0
        have hre' : ((r.coeff 0 : ℤ) : ℝ) + ((r.coeff 3 * q : ℤ) : ℝ) * s = 0 := by
          rw [h1, h2'] at hre; push_cast at hre ⊢; linarith
        obtain ⟨h0, h3⟩ := irr_lin hirr _ _ hre'
        refine ⟨h0, h1, h2', ?_⟩
        rcases mul_eq_zero.mp h3 with h | h
        · exact h
        · exact absurd h hq0
      · have hre := congrArg Complex.re h
        have him := congrArg Complex.im h
        simp [om, omb] at hre him
        have him' : ((-(r.coeff 2 * q) : ℤ) : ℝ) + ((-r.coeff 1 : ℤ) : ℝ) * s = 0 := by
          push_cast
          have : (-r.coeff 1 * s - r.coeff 2 * q) * Real.sqrt 3 = 0 := by linarith
          rcases mul_eq_zero.mp this with h' | h'
          · linarith
          · exact absurd h' ht0
        obtain ⟨h2, h1⟩ := irr_lin hirr _ _ him'
        have h1' : r.coeff 1 = 0 := neg_eq_zero.mp h1
        have h2' : r.coeff 2 = 0 := by
          rcases mul_eq_zero.mp (neg_eq_zero.mp h2) with h | h
          · exact h
          · exact absurd h hq0
        have hre' : ((r.coeff 0 : ℤ) : ℝ) + ((-(r.coeff 3 * q) : ℤ) : ℝ) * s = 0 := by
          rw [h1', h2'] at hre; push_cast at hre ⊢; linarith
        obtain ⟨h0, h3⟩ := irr_lin hirr _ _ hre'
        refine ⟨h0, h1', h2', ?_⟩
        rcases mul_eq_zero.mp (neg_eq_zero.mp h3) with h | h
        · exact h
        · exact absurd h hq0
    apply zero_of_coeffs r 4 hrd
    intro i hi
    interval_cases i
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2
  · rw [hFc, rm_four, rm_four]
    simp [n1, n2, n3, n4, n5, Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm n4, Ne.symm n5]

end X211W4D

namespace X211W4D

open OMA.S_mo_363142 Polynomial

theorem pz (y : ℂ) (n : ℕ) (h : y ^ n = 0) : y = 0 := by
  rcases n with _ | n
  · simp at h
  · exact pow_eq_zero_iff (Nat.succ_ne_zero n) |>.mp h

theorem part3a (m k₁ k₂ : ℕ) (hm : 1 ≤ m) :
    ∃ P : Polynomial ℤ,
      IsWeilQPoly (m ^ 2) (k₁ + k₂) P ∧
      (P.map (Int.castRingHom ℂ)).rootMultiplicity (m : ℂ) = 2 * k₁ ∧
      (P.map (Int.castRingHom ℂ)).rootMultiplicity
        ((m : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) = k₂ ∧
      (P.map (Int.castRingHom ℂ)).rootMultiplicity (-(m : ℂ)) = 0 := by
  rw [om_eq]
  set mc : ℂ := (m : ℂ)
  refine ⟨(X - C (m : ℤ)) ^ (2 * k₁) * (X ^ 2 + C (m : ℤ) * X + C ((m : ℤ) ^ 2)) ^ k₂, ?_⟩
  have hP0 : ((X - C (m : ℤ)) ^ (2 * k₁) * (X ^ 2 + C (m : ℤ) * X + C ((m : ℤ) ^ 2)) ^ k₂).map ι =
      (X - C mc) ^ (2 * k₁) * (X ^ 2 + C mc * X + C mc ^ 2) ^ k₂ := by
    simp [mc]
  have hP : ((X - C (m : ℤ)) ^ (2 * k₁) * (X ^ 2 + C (m : ℤ) * X + C ((m : ℤ) ^ 2)) ^ k₂).map ι =
      (X - C mc) ^ (2 * k₁) * ((X - C (mc * om)) * (X - C (mc * omb))) ^ k₂ := by
    rw [hP0, facq]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) * Real.sqrt 3 := mul_pos hm0 t_pos
  have n1 : mc ≠ mc * om := by
    intro e; have h2 := congrArg Complex.im e; simp [mc, om] at h2; nlinarith
  have n2 : mc ≠ mc * omb := by
    intro e; have h2 := congrArg Complex.im e; simp [mc, omb] at h2; nlinarith
  have n3 : mc * om ≠ mc * omb := by
    intro e; have h2 := congrArg Complex.im e; simp [mc, om, omb] at h2; nlinarith
  have n4 : -mc ≠ mc := by
    intro e; have h2 := congrArg Complex.re e; simp [mc] at h2; linarith
  have n5 : -mc ≠ mc * om := by
    intro e; have h2 := congrArg Complex.im e; simp [mc, om] at h2; nlinarith
  have n6 : -mc ≠ mc * omb := by
    intro e; have h2 := congrArg Complex.im e; simp [mc, omb] at h2; nlinarith
  have hne1 : (X - C mc) ^ (2 * k₁) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have hne2 : ((X - C (mc * om)) * (X - C (mc * omb))) ^ k₂ ≠ 0 := pow_ne_zero _ (two_ne _ _)
  have hrm : ∀ x : ℂ, (((X - C (m : ℤ)) ^ (2 * k₁) *
      (X ^ 2 + C (m : ℤ) * X + C ((m : ℤ) ^ 2)) ^ k₂).map ι).rootMultiplicity x =
      2 * k₁ * (if x = mc then 1 else 0) +
        k₂ * ((if x = mc * om then 1 else 0) + if x = mc * omb then 1 else 0) := by
    intro x
    rw [hP, rm_mul _ _ hne1 hne2, rm_lin_pow, rm_pow _ (two_ne _ _), rm_two]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ((monic_X_sub_C _).pow _).mul ((quad_monic _).pow _)
  · rw [((monic_X_sub_C _).pow _).natDegree_mul ((quad_monic _).pow _),
      (monic_X_sub_C _).natDegree_pow, (quad_monic _).natDegree_pow, natDegree_X_sub_C,
      quad_deg]
    ring
  · intro α hα
    rw [hP] at hα
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero] at hα
    rw [Complex.sq_norm]
    push_cast
    rcases hα with h | h
    · rw [sub_eq_zero.mp (pz _ _ h)]; simp [mc, Complex.normSq_apply]; ring
    · rcases mul_eq_zero.mp (pz _ _ h) with h' | h'
      · rw [sub_eq_zero.mp h', Complex.normSq_mul, nsq_om]; simp [mc, Complex.normSq_apply]; ring
      · rw [sub_eq_zero.mp h', Complex.normSq_mul, nsq_omb]; simp [mc, Complex.normSq_apply]; ring
  · intro z hz
    rw [hP0]
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C]
    push_cast
    have h1 : z ^ 2 * (mc ^ 2 / z - mc) ^ 2 = mc ^ 2 * (z - mc) ^ 2 := by
      field_simp; ring
    have h2 : z ^ 2 * ((mc ^ 2 / z) ^ 2 + mc * (mc ^ 2 / z) + mc ^ 2) =
        mc ^ 2 * (z ^ 2 + mc * z + mc ^ 2) := by
      field_simp; ring
    calc z ^ (2 * (k₁ + k₂)) * ((mc ^ 2 / z - mc) ^ (2 * k₁) *
          ((mc ^ 2 / z) ^ 2 + mc * (mc ^ 2 / z) + mc ^ 2) ^ k₂)
        = (z ^ 2 * (mc ^ 2 / z - mc) ^ 2) ^ k₁ *
          (z ^ 2 * ((mc ^ 2 / z) ^ 2 + mc * (mc ^ 2 / z) + mc ^ 2)) ^ k₂ := by
          generalize (mc ^ 2 / z - mc) = A
          generalize ((mc ^ 2 / z) ^ 2 + mc * (mc ^ 2 / z) + mc ^ 2) = B
          ring
      _ = (mc ^ 2) ^ (k₁ + k₂) * ((z - mc) ^ (2 * k₁) * (z ^ 2 + mc * z + mc ^ 2) ^ k₂) := by
        rw [h1, h2]
        generalize (z - mc) = A
        generalize (z ^ 2 + mc * z + mc ^ 2) = B
        ring
  · rw [hrm]; simp [n1, n2]
  · rw [hrm]; simp [Ne.symm n1, n3]
  · rw [hrm]; simp [n4, n5, n6]

theorem part3b (q k₁ k₂ : ℕ) (hq : 1 ≤ q) :
    ∃ P : Polynomial ℤ,
      IsWeilQPoly q (2 * k₁ + 2 * k₂) P ∧
      (P.map (Int.castRingHom ℂ)).rootMultiplicity ((Real.sqrt q : ℝ) : ℂ) = 2 * k₁ ∧
      (P.map (Int.castRingHom ℂ)).rootMultiplicity
        (((Real.sqrt q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)) = k₂ := by
  obtain ⟨hs0, hs2⟩ := sqrt_facts q hq
  rw [om_eq]
  set s := Real.sqrt q
  set qc : ℂ := (q : ℂ)
  refine ⟨(X ^ 2 - C (q : ℤ)) ^ (2 * k₁) * (X ^ 4 + C (q : ℤ) * X ^ 2 + C ((q : ℤ) ^ 2)) ^ k₂, ?_⟩
  have hP0 : ((X ^ 2 - C (q : ℤ)) ^ (2 * k₁) *
      (X ^ 4 + C (q : ℤ) * X ^ 2 + C ((q : ℤ) ^ 2)) ^ k₂).map ι =
      (X ^ 2 - C qc) ^ (2 * k₁) * (X ^ 4 + C qc * X ^ 2 + C qc ^ 2) ^ k₂ := by
    simp [qc]
  have hP : ((X ^ 2 - C (q : ℤ)) ^ (2 * k₁) *
      (X ^ 4 + C (q : ℤ) * X ^ 2 + C ((q : ℤ) ^ 2)) ^ k₂).map ι =
      ((X - C (s : ℂ)) * (X - C (-(s : ℂ)))) ^ (2 * k₁) *
      ((X - C ((s : ℂ) * om)) * (X - C (-((s : ℂ) * om))) * (X - C ((s : ℂ) * omb)) *
        (X - C (-((s : ℂ) * omb)))) ^ k₂ := by
    rw [hP0, fac2 (s : ℂ) qc hs2, fac4 (s : ℂ) qc hs2]
  have hpos : 0 < s * Real.sqrt 3 := mul_pos hs0 t_pos
  have n1 : (s : ℂ) ≠ -(s : ℂ) := by
    intro e; have h2 := congrArg Complex.re e; simp at h2; linarith
  have n2 : (s : ℂ) ≠ (s : ℂ) * om := by
    intro e; have h2 := congrArg Complex.im e; simp [om] at h2; nlinarith
  have n3 : (s : ℂ) ≠ -((s : ℂ) * om) := by
    intro e; have h2 := congrArg Complex.im e; simp [om] at h2; nlinarith
  have n4 : (s : ℂ) ≠ (s : ℂ) * omb := by
    intro e; have h2 := congrArg Complex.im e; simp [omb] at h2; nlinarith
  have n5 : (s : ℂ) ≠ -((s : ℂ) * omb) := by
    intro e; have h2 := congrArg Complex.im e; simp [omb] at h2; nlinarith
  have m1 : (s : ℂ) * om ≠ -(s : ℂ) := by
    intro e; have h2 := congrArg Complex.im e; simp [om] at h2; nlinarith
  have m2 : (s : ℂ) * om ≠ -((s : ℂ) * om) := by
    intro e; have h2 := congrArg Complex.im e; simp [om] at h2; nlinarith
  have m3 : (s : ℂ) * om ≠ (s : ℂ) * omb := by
    intro e; have h2 := congrArg Complex.im e; simp [om, omb] at h2; nlinarith
  have m4 : (s : ℂ) * om ≠ -((s : ℂ) * omb) := by
    intro e; have h2 := congrArg Complex.re e; simp [om, omb] at h2; nlinarith
  have hne1 : ((X - C (s : ℂ)) * (X - C (-(s : ℂ)))) ^ (2 * k₁) ≠ 0 := pow_ne_zero _ (two_ne _ _)
  have hne2 : ((X - C ((s : ℂ) * om)) * (X - C (-((s : ℂ) * om))) * (X - C ((s : ℂ) * omb)) *
        (X - C (-((s : ℂ) * omb)))) ^ k₂ ≠ 0 := pow_ne_zero _ (four_ne _ _ _ _)
  have hrm : ∀ x : ℂ, (((X ^ 2 - C (q : ℤ)) ^ (2 * k₁) *
      (X ^ 4 + C (q : ℤ) * X ^ 2 + C ((q : ℤ) ^ 2)) ^ k₂).map ι).rootMultiplicity x =
      2 * k₁ * ((if x = (s : ℂ) then 1 else 0) + if x = -(s : ℂ) then 1 else 0) +
        k₂ * ((if x = (s : ℂ) * om then 1 else 0) + (if x = -((s : ℂ) * om) then 1 else 0) +
          (if x = (s : ℂ) * omb then 1 else 0) + if x = -((s : ℂ) * omb) then 1 else 0) := by
    intro x
    rw [hP, rm_mul _ _ hne1 hne2, rm_pow _ (two_ne _ _), rm_two, rm_pow _ (four_ne _ _ _ _),
      rm_four]
  have hFm : (X ^ 2 - C (q : ℤ)).Monic := monic_X_pow_sub_C _ (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (hFm.pow _).mul ((quart_monic _).pow _)
  · rw [(hFm.pow _).natDegree_mul ((quart_monic _).pow _),
      hFm.natDegree_pow, (quart_monic _).natDegree_pow, natDegree_X_pow_sub_C, quart_deg]
    ring
  · intro α hα
    rw [hP] at hα
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero] at hα
    rw [Complex.sq_norm]
    have hss : s * s = (q : ℝ) := Real.mul_self_sqrt (by positivity)
    have key : ∀ w : ℂ, α - w = 0 → Complex.normSq w = q → Complex.normSq α = q := by
      intro w hw hn; rw [sub_eq_zero.mp hw, hn]
    have hpz : ∀ (y : ℂ) (n : ℕ), y ^ n = 0 → y = 0 := fun y n h => by
      rcases n with _ | n
      · simp at h
      · exact pow_eq_zero_iff (Nat.succ_ne_zero n) |>.mp h
    have nS : Complex.normSq (s : ℂ) = q := by simp [Complex.normSq_apply, hss]
    have nA : Complex.normSq ((s : ℂ) * om) = q := by rw [Complex.normSq_mul, nsq_om, nS, mul_one]
    have nB : Complex.normSq ((s : ℂ) * omb) = q := by
      rw [Complex.normSq_mul, nsq_omb, nS, mul_one]
    rcases hα with h | h
    · rcases mul_eq_zero.mp (hpz _ _ h) with h | h
      · exact key _ h nS
      · exact key _ h (by rw [Complex.normSq_neg, nS])
    · rcases mul_eq_zero.mp (hpz _ _ h) with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · exact key _ h nA
          · exact key _ h (by rw [Complex.normSq_neg, nA])
        · exact key _ h nB
      · exact key _ h (by rw [Complex.normSq_neg, nB])
  · intro z hz
    rw [hP0]
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C]
    have h1 : z ^ 4 * ((qc / z) ^ 2 - qc) ^ 2 = qc ^ 2 * (z ^ 2 - qc) ^ 2 := by
      field_simp; ring
    have h2 : z ^ 4 * ((qc / z) ^ 4 + qc * (qc / z) ^ 2 + qc ^ 2) =
        qc ^ 2 * (z ^ 4 + qc * z ^ 2 + qc ^ 2) := by
      field_simp; ring
    calc z ^ (2 * (2 * k₁ + 2 * k₂)) * (((qc / z) ^ 2 - qc) ^ (2 * k₁) *
          ((qc / z) ^ 4 + qc * (qc / z) ^ 2 + qc ^ 2) ^ k₂)
        = (z ^ 4 * ((qc / z) ^ 2 - qc) ^ 2) ^ k₁ *
          (z ^ 4 * ((qc / z) ^ 4 + qc * (qc / z) ^ 2 + qc ^ 2)) ^ k₂ := by
          generalize ((qc / z) ^ 2 - qc) = A
          generalize ((qc / z) ^ 4 + qc * (qc / z) ^ 2 + qc ^ 2) = B
          ring
      _ = qc ^ (2 * k₁ + 2 * k₂) * ((z ^ 2 - qc) ^ (2 * k₁) *
          (z ^ 4 + qc * z ^ 2 + qc ^ 2) ^ k₂) := by
        rw [h1, h2]
        generalize (z ^ 2 - qc) = A
        generalize (z ^ 4 + qc * z ^ 2 + qc ^ 2) = B
        ring
  · rw [hrm]; simp [n1, n2, n3, n4, n5]
  · rw [hrm]; simp [m1, m2, m3, m4, Ne.symm n2]

end X211W4D

theorem OMA.solution : type_of% @OMA.S_mo_363142.main :=
  ⟨⟨X211W4D.part1a, X211W4D.part1b⟩,
   ⟨fun q g hq P hP => ⟨X211W4D.even_mult q g hq P hP _ (X211W4D.sqrt_facts q hq).2,
      X211W4D.even_mult q g hq P hP _ (by rw [neg_sq]; exact (X211W4D.sqrt_facts q hq).2)⟩,
    X211W4D.part2b⟩,
   ⟨X211W4D.part3a, X211W4D.part3b, X211W4D.part3c⟩⟩
