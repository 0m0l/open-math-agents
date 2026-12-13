import OMAStatements.S_oeis_a277640

/-!
For `F = 1 + X + X²`, the quotient `F^(p * n) / F(X^p)^n` is the exponential of
`p * n` times the part of `log F` supported on indices prime to `p`. In degree `p * n`,
the linear term vanishes and the terms of exponential degree at least three are divisible
by `p` after normalization by `(p * n)^2`. For prime-power indices, the quadratic term
reduces to a sum of inverse squares over multiples of three. Faulhaber's identity and
reflection of the odd Bernoulli polynomial evaluate that sum in `ZMod p`.
-/

namespace OMA.TrinomialCongruence

open Finset PowerSeries
open scoped PowerSeries

noncomputable section

private abbrev tri (R : Type*) [CommRing R] : R⟦X⟧ := 1 + X + X ^ 2

-- The coefficient identification is the one used in OeisA2426.conjecture.R1.H1.
private lemma centralPoly (n : ℕ) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ) ^ n).coeff n =
      (S_oeis_a277640.T n : ℚ) := by
  have double (j : ℕ) : (1 + Polynomial.X ^ 2 : Polynomial ℚ) ^ j =
      Polynomial.expand ℚ 2 ((1 + Polynomial.X) ^ j) := by simp
  rw [show (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ) =
    (1 + Polynomial.X ^ 2) + Polynomial.X by ring, add_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_mul_natCast, Polynomial.coeff_mul_X_pow', Nat.sub_le, if_true]
  calc
    _ = ∑ j ∈ (range (n + 1)).filter (fun j => 2 ∣ j),
          (j.choose (j / 2) : ℚ) * n.choose j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hj)), double,
        Polynomial.coeff_expand (by decide), Polynomial.coeff_one_add_X_pow]
      split_ifs <;> simp
    _ = _ := by
      unfold S_oeis_a277640.T
      push_cast
      refine sum_bij' (fun j _ => j / 2) (fun k _ => 2 * k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have := mem_range.mp (mem_filter.mp hj).1
        exact mem_range.mpr (by omega)
      · intro k hk
        have := mem_range.mp hk
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right _ _⟩
      · intro j hj
        exact Nat.mul_div_cancel' (mem_filter.mp hj).2
      · intro k _
        omega
      · intro j hj
        rw [Nat.mul_div_cancel' (mem_filter.mp hj).2, mul_comm]

private lemma central (n : ℕ) : coeff n (tri ℚ ^ n) = (S_oeis_a277640.T n : ℚ) := by
  rw [← centralPoly]
  symm
  rw [← Polynomial.coeff_coe]
  simp [tri]

private lemma ode_unique {f g h : ℚ⟦X⟧}
    (hf : derivative ℚ f = f * h) (hg : derivative ℚ g = g * h)
    (h₀ : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h₀
    | succ n =>
      have he : coeff n (f * h) = coeff n (g * h) := by
        simp only [coeff_mul]
        refine sum_congr rfl fun ij hij => ?_
        rw [ih _ (by have := mem_antidiagonal.mp hij; omega)]
      rw [← hf, ← hg, coeff_derivative, coeff_derivative] at he
      exact mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0) (by simpa using he)

/-- The series ∑ x^i/i with zero constant coefficient. -/
private def harmonic : ℚ⟦X⟧ := mk fun i => (i : ℚ)⁻¹

private def triLog : ℚ⟦X⟧ := harmonic - expand 3 (by decide) harmonic

private lemma derivative_harmonic :
    derivative ℚ harmonic = mk (1 : ℕ → ℚ) := by
  ext n
  rw [coeff_derivative, harmonic, coeff_mk, coeff_mk, Pi.one_apply]
  simpa only [Nat.cast_add, Nat.cast_one] using
    inv_mul_cancel₀ (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0)

private lemma derivative_tri : derivative ℚ (tri ℚ) = tri ℚ * derivative ℚ triLog := by
  let g : ℚ⟦X⟧ := derivative ℚ harmonic
  let g₃ : ℚ⟦X⟧ := expand 3 (by decide) g
  have hg : g * (1 - X) = 1 := by
    rw [show g = mk (1 : ℕ → ℚ) from derivative_harmonic]
    exact mk_one_mul_one_sub_eq_one ℚ
  have hg₃ : g₃ * (1 - X ^ 3) = 1 := by
    simpa [g₃, expand_X] using congrArg (expand (R := ℚ) 3 (by decide)) hg
  have htri : tri ℚ * (1 - X) = 1 - X ^ 3 := by dsimp [tri]; ring
  have hlog : derivative ℚ triLog = g - g₃ * (3 * X ^ 2) := by
    unfold triLog
    rw [map_sub, expand_apply, derivative_subst (.X_pow (by decide)), ← expand_apply (hp := by decide)]
    simp [g, g₃]
  have hD : derivative ℚ (tri ℚ) = 1 + 2 * X := by
    simp [tri]
  have hunit : IsUnit (1 - X : ℚ⟦X⟧) := by
    exact isUnit_iff_exists_inv.mpr ⟨g, by simpa [mul_comm] using hg⟩
  apply hunit.mul_right_cancel
  rw [hD, hlog]
  calc
    _ = tri ℚ - 3 * X ^ 2 := by dsimp [tri]; ring
    _ = tri ℚ * (g * (1 - X)) - 3 * X ^ 2 * (g₃ * (1 - X ^ 3)) := by rw [hg, hg₃]; ring
    _ = _ := by rw [← htri]; ring

private lemma derivative_pow_log {f h : ℚ⟦X⟧}
    (hf : derivative ℚ f = f * derivative ℚ h) (n : ℕ) :
    derivative ℚ (f ^ n) = f ^ n * (C (n : ℚ) * derivative ℚ h) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow, hf, Nat.succ_sub_one, pow_succ]
    simp only [map_natCast]
    ring

private def scaledExp (n : ℕ) : ℚ⟦X⟧ := rescale (n : ℚ) (exp ℚ)

private lemma derivative_scaledExp (n : ℕ) :
    derivative ℚ (scaledExp n) = C (n : ℚ) * scaledExp n := by
  ext j
  simp only [scaledExp, coeff_derivative, coeff_rescale, coeff_C_mul, coeff_exp,
    Algebra.algebraMap_self_apply, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hj : (↑(j + 1) : ℚ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

private def logDiff (p : ℕ) : ℚ⟦X⟧ :=
  mk fun i => if p ∣ i then 0 else (1 - if 3 ∣ i then 3 else 0) / (i : ℚ)

private lemma logDiff_coeff (p i : ℕ) :
    coeff i (logDiff p) = if p ∣ i then 0 else (1 - if 3 ∣ i then 3 else 0) / (i : ℚ) :=
  coeff_mk _ _

private lemma logDiff_zero (p : ℕ) : constantCoeff (logDiff p) = 0 := by
  simp [← coeff_zero_eq_constantCoeff, logDiff_coeff]

private lemma triLog_coeff (i : ℕ) :
    coeff i triLog = (1 - if 3 ∣ i then 3 else 0) / (i : ℚ) := by
  simp only [triLog, map_sub, harmonic, coeff_mk, coeff_expand]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    push_cast
    by_cases hj : (j : ℚ) = 0
    · simp [hj]
    · field_simp
  · simp [one_div]

private lemma logDiff_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) :
    C ((p * n : ℕ) : ℚ) * logDiff p =
      C ((p * n : ℕ) : ℚ) * triLog - C (n : ℚ) * expand p hp.ne_zero triLog := by
  ext j
  simp only [map_sub, coeff_C_mul, logDiff_coeff, coeff_expand, triLog_coeff]
  by_cases hj : p ∣ j
  · rw [if_pos hj, if_pos hj]
    obtain ⟨j, rfl⟩ := hj
    rw [Nat.mul_div_cancel_left _ hp.pos]
    have hpnd : ¬ 3 ∣ p := by
      intro h
      rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
    have h3 : 3 ∣ p * j ↔ 3 ∣ j := by
      rw [Nat.prime_three.dvd_mul]
      exact or_iff_right hpnd
    rw [if_congr h3 rfl rfl]
    push_cast
    by_cases hj₀ : (j : ℚ) = 0
    · simp [hj₀]
    · have hp₀ : (p : ℚ) ≠ 0 := by positivity
      field_simp
      ring
  · simp [hj]

private lemma derivative_C_mul (a : ℚ) (f : ℚ⟦X⟧) :
    derivative ℚ (C a * f) = C a * derivative ℚ f := by
  simp [Derivation.leibniz, smul_eq_mul]

private lemma trinomial_exp {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) :
    (tri ℚ) ^ (p * n) = expand p hp.ne_zero ((tri ℚ) ^ n) * (scaledExp (p * n)).subst (logDiff p) := by
  let E := expand (R := ℚ) p hp.ne_zero
  let a : ℚ⟦X⟧ := (scaledExp (p * n)).subst (logDiff p)
  let b := E (tri ℚ ^ n)
  change tri ℚ ^ (p * n) = b * a
  have hsub := HasSubst.of_constantCoeff_zero' (logDiff_zero p)
  have hb : derivative ℚ b = b * derivative ℚ (C (n : ℚ) * E triLog) := by
    dsimp [b, E]
    simp only [derivative_C_mul, expand_apply, derivative_subst (.X_pow hp.ne_zero),
      derivative_pow_log derivative_tri, subst_mul (.X_pow hp.ne_zero), subst_C]
    simp only [PowerSeries.C]
    ring
  have ha : derivative ℚ a = a * derivative ℚ (C ((p * n : ℕ) : ℚ) * logDiff p) := by
    dsimp [a]
    rw [derivative_subst hsub, derivative_scaledExp, subst_mul hsub, subst_C]
    rw [derivative_C_mul]
    simp only [PowerSeries.C]
    ring
  have hab : derivative ℚ (b * a) = (b * a) * (C ((p * n : ℕ) : ℚ) * derivative ℚ triLog) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, hb]
    have he := congrArg (derivative ℚ) (logDiff_eq hp hp3 n)
    change derivative ℚ (C ((p * n : ℕ) : ℚ) * logDiff p) =
      derivative ℚ (C ((p * n : ℕ) : ℚ) * triLog - C (n : ℚ) * E triLog) at he
    rw [map_sub] at he
    rw [he]
    simp only [derivative_C_mul]
    ring
  apply ode_unique (derivative_pow_log derivative_tri _) hab
  have ha₀ : constantCoeff a = 1 := by
    change MvPowerSeries.constantCoeff ((scaledExp (p * n)).subst (logDiff p)) = 1
    rw [constantCoeff_subst hsub, finsum_eq_single _ 0]
    · simp [scaledExp, coeff_rescale, coeff_exp]
    · intro j hj
      change _ • PowerSeries.constantCoeff (logDiff p ^ j) = 0
      simp [logDiff_zero, zero_pow hj]
  simp [b, E, tri, ha₀, hp.ne_zero]

private abbrev localRing (p : ℕ) [Fact p.Prime] : Subring ℚ :=
  (PadicInt.subring p).comap (Rat.castHom ℚ_[p])

variable {p : ℕ} [hp : Fact p.Prime]

private lemma mem_local {x : ℚ} : x ∈ localRing p ↔ 0 ≤ padicValRat p x := by
  change ‖(x : ℚ_[p])‖ ≤ 1 ↔ _
  rw [Padic.norm_le_one_iff_val_nonneg, Padic.valuation_ratCast]

private lemma den_local (x : localRing p) : ¬ p ∣ (x : ℚ).den := by
  apply Rat.padicValuation_le_one_iff.mp
  have hx := mem_local.mp x.property
  by_cases h : (x : ℚ) = 0
  · simp [h]
  · change (if (x : ℚ) = 0 then 0 else WithZero.exp (-padicValRat p x)) ≤ 1
    rw [if_neg h, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

private lemma isPInt_local (x : localRing p) : S_oeis_a277640.IsPInt (x : ℚ) p :=
  ⟨(x : ℚ).num, (x : ℚ).den, by exact_mod_cast den_local x, by
    rw [Int.cast_natCast, Rat.num_div_den]⟩

private def toPadicInt : localRing p →+* ℤ_[p] where
  toFun x := ⟨((x : ℚ) : ℚ_[p]), x.property⟩
  map_zero' := by apply PadicInt.ext; simp
  map_one' := by apply PadicInt.ext; simp
  map_add' x y := by
    apply PadicInt.ext
    exact Rat.cast_add (x : ℚ) (y : ℚ)
  map_mul' x y := by
    apply PadicInt.ext
    exact Rat.cast_mul (x : ℚ) (y : ℚ)

private abbrev red (p : ℕ) [Fact p.Prime] : localRing p →+* ZMod p :=
  PadicInt.toZMod.comp toPadicInt

private lemma qCong_of_red {x y : localRing p} (h : red p x = red p y) :
    S_oeis_a277640.QCong (x : ℚ) (y : ℚ) p 1 := by
  have hk : toPadicInt (x - y) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    change red p (x - y) = 0
    rw [map_sub, h, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hk
  obtain ⟨a, ha⟩ := hk
  have ha' : ((x : ℚ) : ℚ_[p]) - ((y : ℚ) : ℚ_[p]) = (p : ℚ_[p]) * (a : ℚ_[p]) := by
    have h := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) ha
    change (((x - y : localRing p) : ℚ) : ℚ_[p]) = _ at h
    simpa using h
  have hp₀ : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ha'' : (((x : ℚ) - (y : ℚ)) / p : ℚ) ∈ localRing p := by
    change ‖((((x : ℚ) - (y : ℚ)) / p : ℚ) : ℚ_[p])‖ ≤ 1
    push_cast
    rw [ha', mul_comm, mul_div_cancel_right₀ _ hp₀]
    exact a.property
  obtain ⟨u, v, hv, he⟩ := isPInt_local (⟨_, ha''⟩ : localRing p)
  change ((x : ℚ) - (y : ℚ)) / p = _ at he
  refine ⟨u, v, hv, ?_⟩
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [pow_one, mul_div_assoc, ← he, mul_comm, div_mul_cancel₀ _ hpq]

private def invNat (i : ℕ) (hi : ¬ p ∣ i) : localRing p :=
  ⟨(i : ℚ)⁻¹, mem_local.mpr (by
    rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hi]
    norm_num)⟩

private lemma red_invNat (i : ℕ) (hi : ¬ p ∣ i) : red p (invNat i hi) = (i : ZMod p)⁻¹ := by
  have hi₀ : i ≠ 0 := fun h => hi (h ▸ dvd_zero _)
  have hm : (i : localRing p) * invNat i hi = 1 := by
    apply Subtype.ext
    change (i : ℚ) * (i : ℚ)⁻¹ = 1
    simp [hi₀]
  have e := congrArg (red p) hm
  simp only [map_mul, map_natCast, map_one] at e
  exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using e)

omit hp in
private lemma prime_nondvd {a : ℕ} (ha : 0 < a) (hlt : a < p) :
    ¬ p ∣ a := fun h => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd ha h)

private def localLog (p : ℕ) [Fact p.Prime] : (localRing p)⟦X⟧ :=
  mk fun i => if h : p ∣ i then 0 else (1 - if 3 ∣ i then 3 else 0) * invNat i h

private lemma localLog_coe : PowerSeries.map (localRing p).subtype (localLog p) = logDiff p := by
  ext i
  simp only [coeff_map, localLog, coeff_mk, logDiff_coeff]
  by_cases hi : p ∣ i
  · simp [hi]
  · rw [dif_neg hi, if_neg hi, map_mul, map_sub, map_one]
    split_ifs <;> simp [invNat, div_eq_mul_inv, map_ofNat]

private lemma localLog_red (i : ℕ) :
    coeff i (PowerSeries.map (red p) (localLog p)) = (1 - if 3 ∣ i then 3 else 0) * (i : ZMod p)⁻¹ := by
  simp only [coeff_map, localLog, coeff_mk]
  by_cases hi : p ∣ i
  · simp [hi, (ZMod.natCast_eq_zero_iff i p).mpr hi]
  · rw [dif_neg hi, map_mul, map_sub, map_one, red_invNat]
    split_ifs <;> simp only [map_ofNat, map_zero]

private lemma localLog_zero : constantCoeff (localLog p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [localLog]

private lemma tail_coefficient_mem (hp3 : 3 < p) {N j : ℕ} (hN : 0 < N) (hpN : p ∣ N)
    (hj : 3 ≤ j) : (N : ℚ) ^ (j - 2) / ((p : ℚ) * (j.factorial : ℚ)) ∈ localRing p := by
  have hfac := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (show j ≠ 0 by omega)
  have hp4 : p ≠ 4 := fun e => by
    have h : Nat.Prime 4 := e ▸ hp.out
    norm_num at h
  have hfour : 4 * padicValNat p j.factorial ≤ (p - 1) * padicValNat p j.factorial :=
    Nat.mul_le_mul_right _ (show 4 ≤ p - 1 by omega)
  have hbound : padicValNat p j.factorial + 1 ≤ j - 2 := by omega
  have hv : 1 ≤ padicValNat p N := (padicValNat_dvd_iff_le hN.ne').mp (by simpa using hpN)
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hNq : (N : ℚ) ≠ 0 := by positivity
  have hjq : (j.factorial : ℚ) ≠ 0 := by positivity
  apply mem_local.mpr
  rw [padicValRat.div (pow_ne_zero _ hNq) (mul_ne_zero hpq hjq), padicValRat.pow,
    padicValRat.mul hpq hjq, padicValRat.self hp.out.one_lt, padicValRat.of_nat,
    padicValRat.of_nat, sub_nonneg]
  calc
    _ ≤ ((j - 2 : ℕ) : ℤ) := by exact_mod_cast (show 1 + padicValNat p j.factorial ≤ j - 2 by omega)
    _ ≤ _ := by
      nth_rw 1 [← mul_one ((j - 2 : ℕ) : ℤ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv) (Int.natCast_nonneg _)

private def expTail (hp3 : 3 < p) {N : ℕ} (hN : 0 < N) (hpN : p ∣ N) : (localRing p)⟦X⟧ :=
  mk fun j => if hj : 3 ≤ j then
    ⟨(N : ℚ) ^ (j - 2) / ((p : ℚ) * (j.factorial : ℚ)), tail_coefficient_mem hp3 hN hpN hj⟩
    else 0

private lemma scaledExp_split (hp3 : 3 < p) {N : ℕ} (hN : 0 < N) (hpN : p ∣ N) :
    scaledExp N = 1 + C (N : ℚ) * X + C ((N : ℚ)^2) *
      (C (1 / 2 : ℚ) * X ^ 2 + C (p : ℚ) * PowerSeries.map (localRing p).subtype (expTail hp3 hN hpN)) := by
  ext j
  simp only [scaledExp, coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply, map_add,
    coeff_C_mul, coeff_X, coeff_X_pow, coeff_one, coeff_map, expTail, coeff_mk]
  by_cases hj : 3 ≤ j
  · simp [hj, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hjq : (j.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hpq, hjq]
    rw [← pow_add, show 2 + (j - 2) = j by omega]
  · interval_cases j <;> norm_num

private lemma localLog_subst_map (f : (localRing p)⟦X⟧) :
    PowerSeries.map (localRing p).subtype (f.subst (localLog p)) =
      (PowerSeries.map (localRing p).subtype f).subst (logDiff p) := by
  have h := map_subst (h := (localRing p).subtype) (HasSubst.of_constantCoeff_zero' localLog_zero) f
  exact h.trans (congrArg (fun a : ℚ⟦X⟧ => (PowerSeries.map (localRing p).subtype f).subst a)
    localLog_coe)

private lemma scaledExp_comp (hp3 : 3 < p) {N : ℕ} (hN : 0 < N) (hpN : p ∣ N) :
    (scaledExp N).subst (logDiff p) = 1 + C (N : ℚ) * logDiff p + C ((N : ℚ) ^ 2) *
      (C (1 / 2 : ℚ) * (logDiff p) ^ 2 + C (p : ℚ) *
        PowerSeries.map (localRing p).subtype ((expTail hp3 hN hpN).subst (localLog p))) := by
  have hsub := HasSubst.of_constantCoeff_zero' (logDiff_zero p)
  rw [scaledExp_split hp3 hN hpN, localLog_subst_map]
  simp only [subst_add hsub, subst_mul hsub, subst_pow hsub, subst_C, subst_X hsub]
  rw [← coe_substAlgHom hsub, map_one]
  rfl

private lemma linear_term_zero {n : ℕ} (f : ℚ⟦X⟧) :
    coeff (p * n) (expand p hp.out.ne_zero f * logDiff p) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun ij hij => ?_
  by_cases hi : p ∣ ij.1
  · have hij' : p ∣ ij.1 + ij.2 := (mem_antidiagonal.mp hij).symm ▸ dvd_mul_right p n
    have hj : p ∣ ij.2 := (Nat.dvd_add_right hi).mp hij'
    simp [logDiff_coeff, hj]
  · rw [coeff_expand_of_not_dvd _ _ _ hi, zero_mul]

/-- The normalized difference is represented by the quadratic term and a multiple of `p`. -/
private def correction (hp3 : 3 < p) (n : ℕ) (hn : 0 < n) : localRing p :=
  coeff (p * n) (expand p hp.out.ne_zero (tri (localRing p) ^ n) *
    (C (invNat 2 (prime_nondvd (by decide) (by omega))) * (localLog p) ^ 2 +
      C (p : localRing p) *
        (expTail hp3 (Nat.mul_pos hp.out.pos hn) (dvd_mul_right p n)).subst (localLog p)))

private lemma correction_coe (hp3 : 3 < p) {n : ℕ} (hn : 0 < n) :
    (correction hp3 n hn : ℚ) =
      ((S_oeis_a277640.T (p * n) : ℚ) - S_oeis_a277640.T n) / ((p : ℚ) * n) ^ 2 := by
  let N := p * n
  have hN : 0 < N := Nat.mul_pos hp.out.pos hn
  let b := expand p hp.out.ne_zero (tri ℚ ^ n)
  let tail := (expTail hp3 hN (dvd_mul_right p n)).subst (localLog p)
  let A := C (1 / 2 : ℚ) * (logDiff p) ^ 2 + C (p : ℚ) * PowerSeries.map (localRing p).subtype tail
  have hc : (correction hp3 n hn : ℚ) = coeff N (b * A) := by
    change (localRing p).subtype (correction hp3 n hn) = _
    rw [correction, ← coeff_map]
    have hinv (h : ¬ p ∣ 2) : (localRing p).subtype (invNat 2 h) = (1 / 2 : ℚ) := by
      change (2 : ℚ)⁻¹ = 1 / 2
      exact (one_div _).symm
    simp only [b, A, tail, map_mul, map_add, map_C, map_pow, map_expand, localLog_coe,
      map_natCast, map_one, map_X, tri, hinv]
    rfl
  have h : tri ℚ ^ N = b + C (N : ℚ) * (b * logDiff p) + C ((N : ℚ) ^ 2) * (b * A) := by
    rw [trinomial_exp hp.out hp3 n, scaledExp_comp hp3 hN (dvd_mul_right p n)]
    change b * (1 + C (N : ℚ) * logDiff p + C ((N : ℚ) ^ 2) * A) = _
    ring
  have he := congrArg (coeff N) h
  rw [map_add, map_add, coeff_C_mul, coeff_C_mul, central] at he
  have hb : coeff N b = (S_oeis_a277640.T n : ℚ) := by
    exact (coeff_expand_mul p hp.out.ne_zero (tri ℚ ^ n) n).trans (central n)
  have hl : coeff N (b * logDiff p) = 0 := linear_term_zero _
  rw [hb, hl, mul_zero, add_zero, ← hc, show (N : ℚ) = (p : ℚ) * n by simp [N]] at he
  have hq : ((p : ℚ) * n) ^ 2 ≠ 0 := by
    have := hp.out.pos
    positivity
  apply (eq_div_iff hq).2
  linear_combination -he

private lemma correction_red (hp3 : 3 < p) {n : ℕ} (hn : 0 < n) :
    red p (correction hp3 n hn) =
      (2 : ZMod p)⁻¹ * coeff (p * n) (expand p hp.out.ne_zero (tri (ZMod p) ^ n) *
        PowerSeries.map (red p) (localLog p) ^ 2) := by
  rw [correction, ← coeff_map]
  simp only [map_mul, map_add, map_C, map_pow, map_expand, red_invNat, map_natCast, map_one, map_X, tri]
  have hz : (p : (ZMod p)⟦X⟧) = 0 := by
    rw [← map_natCast (C (R := ZMod p)) p, ZMod.natCast_self, map_zero]
  rw [hz, zero_mul, add_zero, mul_left_comm, coeff_C_mul]
  norm_num

private lemma correction_prime_power_red (hp3 : 3 < p) (r : ℕ) :
    red p (correction hp3 (p ^ r) (pow_pos hp.out.pos r)) =
      (2 : ZMod p)⁻¹ * coeff (p ^ (r + 1)) (PowerSeries.map (red p) (localLog p) ^ 2) := by
  let N := p ^ (r + 1)
  let L := PowerSeries.map (red p) (localLog p)
  have hN : 0 < N := pow_pos hp.out.pos _
  have hL : coeff 0 (L ^ 2) = 0 := by
    rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, coeff_map,
      coeff_zero_eq_constantCoeff, localLog_zero, map_zero, zero_pow (by decide)]
  have hb : expand p hp.out.ne_zero (tri (ZMod p) ^ (p ^ r)) = 1 + X ^ N + X ^ (2 * N) := by
    let : CharP (ZMod p)⟦X⟧ p := charP_of_injective_ringHom C_injective p
    simp only [tri, add_pow_char_pow (p := p), one_pow, map_add, map_one, expand_X, map_pow, ← pow_mul,
      N, pow_succ' p r]
    rw [mul_left_comm p]
  rw [correction_red, hb, ← pow_succ' p r]
  change (2 : ZMod p)⁻¹ * coeff N ((1 + X ^ N + X ^ (2 * N)) * L ^ 2) = _
  simp only [add_mul, map_add, one_mul, coeff_X_pow_mul', Nat.le_refl, if_true, Nat.sub_self, hL,
    add_zero, if_neg (show ¬ 2 * N ≤ N by omega)]
  rfl

private lemma inv_sq_eq_power (hp3 : 3 < p) (a : ZMod p) :
    (a⁻¹) ^ 2 = a ^ (p - 3) := by
  by_cases ha : a = 0
  · simp [ha, zero_pow (show p - 3 ≠ 0 by omega)]
  · have hf := ZMod.pow_card_sub_one_eq_one ha
    rw [show p - 1 = 2 + (p - 3) by omega, pow_add] at hf
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [← mul_pow, mul_inv_cancel₀ ha, one_pow, hf]

private lemma sum_multiples_three {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ i ∈ range (N + 1), if 3 ∣ i then f i else 0) = ∑ j ∈ range (N / 3 + 1), f (3 * j) := by
  rw [← sum_filter]
  refine sum_bij' (fun i _ => i / 3) (fun j _ => 3 * j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_range.mp (mem_filter.mp hi).1
    exact mem_range.mpr (by omega)
  · intro j hj
    have := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right _ _⟩
  · intro i hi
    exact Nat.mul_div_cancel' (mem_filter.mp hi).2
  · intro j _
    omega
  · intro i hi
    rw [Nat.mul_div_cancel' (mem_filter.mp hi).2]

/-- The two terms in the convolution cannot both have indices divisible by three. -/
private lemma logSq_red (hp3 : 3 < p) {N : ℕ} (hpN : p ∣ N) (h3N : ¬ 3 ∣ N) :
    coeff N (PowerSeries.map (red p) (localLog p) ^ 2) =
      -(∑ i ∈ range (N + 1), (i : ZMod p) ^ (p - 3)) +
      6 * (3 : ZMod p)⁻¹ ^ 2 * ∑ i ∈ range (N / 3 + 1), (i : ZMod p) ^ (p - 3) := by
  let s (i : ℕ) : ZMod p := (i : ZMod p) ^ (p - 3)
  let w (i : ℕ) : ZMod p := if 3 ∣ i then 3 else 0
  have conv (ij : ℕ × ℕ) (hij : ij ∈ antidiagonal N) :
      coeff ij.1 (PowerSeries.map (red p) (localLog p)) *
        coeff ij.2 (PowerSeries.map (red p) (localLog p)) =
      -s ij.1 + (w ij.1 * s ij.1 + w ij.2 * s ij.2) := by
    have hN := mem_antidiagonal.mp hij
    have hcast : ((ij.2 : ℕ) : ZMod p) = -(ij.1 : ZMod p) := by
      have he : (ij.1 : ZMod p) + (ij.2 : ZMod p) = 0 := by
        rw [← Nat.cast_add, hN, ZMod.natCast_eq_zero_iff]
        exact hpN
      exact eq_neg_of_add_eq_zero_right he
    have hs : s ij.2 = s ij.1 := by
      simp only [s, ← inv_sq_eq_power hp3, hcast, inv_neg, neg_sq]
    have hw : w ij.1 * w ij.2 = 0 := by
      by_cases h : 3 ∣ ij.1
      · have : ¬ 3 ∣ ij.2 := fun hd => h3N (hN ▸ dvd_add h hd)
        simp [w, this]
      · simp [w, h]
    rw [localLog_red, localLog_red]
    change ((1 - w ij.1) * (ij.1 : ZMod p)⁻¹) * ((1 - w ij.2) * (ij.2 : ZMod p)⁻¹) = _
    rw [hcast, inv_neg, hs]
    calc
      _ = -(1 - w ij.1) * (1 - w ij.2) * ((ij.1 : ZMod p)⁻¹) ^ 2 := by ring
      _ = _ := by
        rw [inv_sq_eq_power hp3]
        change -(1 - w ij.1) * (1 - w ij.2) * s ij.1 = _
        linear_combination -(s ij.1) * hw
  rw [pow_two, coeff_mul, sum_congr rfl conv, sum_add_distrib, sum_neg_distrib, sum_add_distrib]
  have hswap : (∑ ij ∈ antidiagonal N, w ij.2 * s ij.2) = ∑ ij ∈ antidiagonal N, w ij.1 * s ij.1 :=
    Finset.Nat.sum_antidiagonal_swap (f := fun ij => w ij.1 * s ij.1)
  rw [hswap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.succ_eq_add_one]
  have hw : (∑ i ∈ range (N + 1), w i * s i) =
      3 * ((3 : ZMod p)⁻¹ ^ 2 * ∑ j ∈ range (N / 3 + 1), s j) := by
    calc
      _ = 3 * ∑ i ∈ range (N + 1), if 3 ∣ i then s i else 0 := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by by_cases hi : 3 ∣ i <;> simp [w, hi]
      _ = _ := by
        rw [sum_multiples_three, mul_sum _ _ ((3 : ZMod p)⁻¹ ^ 2)]
        congr 1
        exact sum_congr rfl fun j _ => by
          simp only [s, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← inv_sq_eq_power hp3 (3 : ZMod p)]
  rw [hw]
  change -(∑ i ∈ range (N + 1), s i) + _ = -(∑ i ∈ range (N + 1), s i) + _
  ring

private lemma bernoulli_mem {d : ℕ} (hd : d + 1 < p) : bernoulli d ∈ localRing p := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd₀ : d = 0
    · simp [hd₀]
    have he := _root_.sum_bernoulli (d + 1)
    rw [sum_range_succ, Nat.choose_succ_self_right, if_neg (by omega)] at he
    have heq : bernoulli d = -(∑ j ∈ range d, ((d + 1).choose j : ℚ) * bernoulli j) *
        ((d + 1 : ℕ) : ℚ)⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff (by positivity)]
      linear_combination he
    rw [heq]
    apply (localRing p).mul_mem
    · apply (localRing p).neg_mem
      refine (localRing p).sum_mem fun j hj => ?_
      have hj' := mem_range.mp hj
      exact (localRing p).mul_mem (natCast_mem (localRing p) _) (ih j hj' (by omega))
    · exact (invNat (d + 1) (prime_nondvd (by omega) hd)).property

private def bernoulliR {d : ℕ} (hd : d + 1 < p) : Polynomial (localRing p) :=
  ∑ j ∈ range (d + 1), Polynomial.monomial j
    (⟨bernoulli (d - j), bernoulli_mem (by omega)⟩ * (d.choose j : localRing p))

private lemma bernoulliR_map {d : ℕ} (hd : d + 1 < p) :
    (bernoulliR hd).map (localRing p).subtype = Polynomial.bernoulli d := by
  rw [bernoulliR, Polynomial.bernoulli_def]
  simp only [Polynomial.map_sum, Polynomial.map_monomial, map_mul, map_natCast]
  rfl

private lemma bernoulliR_eval {d : ℕ} (hd : d + 1 < p) (x : localRing p) :
    (((bernoulliR hd).eval x : localRing p) : ℚ) = (Polynomial.bernoulli d).eval (x : ℚ) := by
  change (localRing p).subtype ((bernoulliR hd).eval x) = _
  rw [← Polynomial.eval_map_apply, bernoulliR_map]
  rfl

private lemma odd_degree (hp3 : 3 < p) : Odd (p - 2) :=
  Nat.Odd.sub_even (by omega) (hp.out.odd_of_ne_two (by omega)) (by decide)

private abbrev bernoulliF (hp3 : 3 < p) : Polynomial (ZMod p) :=
  (bernoulliR (show p - 2 + 1 < p by omega)).map (red p)

private lemma faulhaber_red (hp3 : 3 < p) (n : ℕ) :
    -(2 : ZMod p) * ∑ i ∈ range n, (i : ZMod p) ^ (p - 3) = (bernoulliF hp3).eval (n : ZMod p) := by
  have hd : p - 2 + 1 < p := by omega
  have hR : ((p - 2 : ℕ) : localRing p) * ∑ i ∈ range n, (i : localRing p) ^ (p - 3) =
      (bernoulliR hd).eval (n : localRing p) := by
    apply Subtype.ext
    change (localRing p).subtype (_ * _) = (((bernoulliR hd).eval (n : localRing p) : localRing p) : ℚ)
    rw [bernoulliR_eval]
    simp only [map_mul, map_sum, map_pow, map_natCast, Subring.coe_natCast]
    have h := Polynomial.sum_range_pow_eq_bernoulli_sub n (p - 3)
    rw [show (p - 3).succ = p - 2 by omega, bernoulli_eq_zero_of_odd (odd_degree hp3) (by omega), sub_zero] at h
    convert h using 2
    rw [Nat.cast_sub (show 2 ≤ p by omega), Nat.cast_sub (show 3 ≤ p by omega)]
    push_cast
    ring
  have h := congrArg (red p) hR
  rw [← Polynomial.eval_map_apply] at h
  simp only [map_mul, map_sum, map_pow, map_natCast] at h
  rw [Nat.cast_sub (show 2 ≤ p by omega), ZMod.natCast_self, zero_sub, Nat.cast_ofNat] at h
  exact h

private lemma bernoulliF_one (hp3 : 3 < p) : (bernoulliF hp3).eval 1 = 0 := by
  simpa [sum_range_one, zero_pow (show p - 3 ≠ 0 by omega)] using (faulhaber_red hp3 1).symm

private lemma bernoulliF_reflect (hp3 : 3 < p) (x : localRing p) :
    (bernoulliF hp3).eval (1 - red p x) = -(bernoulliF hp3).eval (red p x) := by
  have hd : p - 2 + 1 < p := by omega
  have hR : (bernoulliR hd).eval (1 - x) = -(bernoulliR hd).eval x := by
    apply Subtype.ext
    rw [Subring.coe_neg, bernoulliR_eval (p := p), bernoulliR_eval (p := p)]
    change (Polynomial.bernoulli (p - 2)).eval ((localRing p).subtype (1 - x)) = _
    rw [map_sub, map_one, Polynomial.bernoulli_eval_one_sub, (odd_degree hp3).neg_one_pow, neg_one_mul]
    rfl
  have h := congrArg (red p) hR
  rw [map_neg, ← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply, map_sub, map_one] at h
  exact h

private lemma not_dvd_three (hp3 : 3 < p) : ¬ 3 ∣ p := by
  intro h
  rcases hp.out.eq_one_or_self_of_dvd 3 h with h | h <;> omega

private lemma jacobi_three {N : ℕ} (hN : ¬ 3 ∣ N) :
    jacobiSym (N : ℤ) 3 = if N % 3 = 1 then 1 else -1 := by
  rw [jacobiSym.mod_left, ← Int.natCast_mod]
  have hpos : N % 3 ≠ 0 := fun h => hN (Nat.dvd_of_mod_eq_zero h)
  have hcases : N % 3 = 1 ∨ N % 3 = 2 := by omega
  rcases hcases with h | h
  · simp [h, jacobiSym.one_left]
  · simp only [h, Nat.cast_ofNat, OfNat.ofNat_ne_one, if_false]
    rw [jacobiSym.mod_left' (a₂ := -1) (by decide), jacobiSym.at_neg_one (by decide),
      ZMod.χ₄_nat_three_mod_four (by decide : 3 % 4 = 3)]

private def formulaR (hp3 : 3 < p) (N : ℕ) : localRing p :=
  invNat 6 (by
    have h2 : ¬ p ∣ 2 := prime_nondvd (by decide) (by omega)
    have h3 : ¬ p ∣ 3 := prime_nondvd (by decide) hp3
    exact hp.out.not_dvd_mul h2 h3) * (jacobiSym (N : ℤ) 3 : localRing p) *
  (bernoulliR (show p - 2 + 1 < p by omega)).eval (invNat 3 (prime_nondvd (by decide) hp3))

private lemma formulaR_coe (hp3 : 3 < p) (N : ℕ) :
    (formulaR hp3 N : ℚ) = 1 / 6 * (jacobiSym (N : ℤ) 3 : ℚ) *
      (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ) := by
  rw [formulaR, Subring.coe_mul, Subring.coe_mul, Subring.coe_intCast, bernoulliR_eval]
  simp only [invNat, one_div]
  rfl

private lemma formulaR_red (hp3 : 3 < p) (N : ℕ) :
    red p (formulaR hp3 N) = (6 : ZMod p)⁻¹ * (jacobiSym (N : ℤ) 3 : ZMod p) *
      (bernoulliF hp3).eval (3 : ZMod p)⁻¹ := by
  rw [formulaR, map_mul, map_mul, ← Polynomial.eval_map_apply, red_invNat, red_invNat, map_intCast]
  norm_num

private lemma residue_formula (hp3 : 3 < p) {N : ℕ} (hpN : p ∣ N) (h3N : ¬ 3 ∣ N) :
    (2 : ZMod p)⁻¹ * coeff N (PowerSeries.map (red p) (localLog p) ^ 2) = red p (formulaR hp3 N) := by
  have hN : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr (prime_nondvd (by decide) (by omega))
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 3 p).not.mpr (prime_nondvd (by decide) hp3)
  have h6 : (6 : ZMod p) ≠ 0 := by rw [show (6 : ZMod p) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  have hsum : ∑ i ∈ range (N + 1), (i : ZMod p) ^ (p - 3) = 0 := by
    have h := faulhaber_red hp3 (N + 1)
    have hcast : ((N + 1 : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_add, hN, Nat.cast_one, zero_add]
    rw [hcast, bernoulliF_one] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr h2)
  have hdiv : ((N / 3 + 1 : ℕ) : ZMod p) = 1 - ((N % 3 : ℕ) : ZMod p) * (3 : ZMod p)⁻¹ := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.mod_add_div N 3)
    push_cast at h ⊢
    rw [hN] at h
    field_simp [h3]
    linear_combination h
  have hv : (bernoulliF hp3).eval ((N / 3 + 1 : ℕ) : ZMod p) =
      -(jacobiSym (N : ℤ) 3 : ZMod p) * (bernoulliF hp3).eval (3 : ZMod p)⁻¹ := by
    have hcases : N % 3 = 1 ∨ N % 3 = 2 := by
      have : N % 3 ≠ 0 := fun h => h3N (Nat.dvd_of_mod_eq_zero h)
      omega
    rw [hdiv, jacobi_three h3N]
    rcases hcases with h | h
    · simp only [h, if_true, Nat.cast_one, one_mul, Int.cast_one, neg_one_mul]
      have hf := bernoulliF_reflect hp3 (invNat 3 (prime_nondvd (by decide) hp3))
      rwa [red_invNat, Nat.cast_ofNat] at hf
    · simp only [h, OfNat.ofNat_ne_one, if_false, Nat.cast_ofNat, Int.cast_neg, Int.cast_one,
        neg_neg, one_mul]
      congr 1
      field_simp [h3]
      ring
  have hf := faulhaber_red hp3 (N / 3 + 1)
  rw [hv] at hf
  have hsum' : (2 : ZMod p) * ∑ i ∈ range (N / 3 + 1), (i : ZMod p) ^ (p - 3) =
      (jacobiSym (N : ℤ) 3 : ZMod p) * (bernoulliF hp3).eval (3 : ZMod p)⁻¹ := by
    apply neg_injective
    simpa only [neg_mul] using hf
  have hfactor : (2 : ZMod p)⁻¹ * (6 * (3 : ZMod p)⁻¹ ^ 2) = (6 : ZMod p)⁻¹ * 2 := by
    field_simp [h2, h3, h6]
    ring
  rw [logSq_red hp3 hpN h3N, hsum, neg_zero, zero_add, formulaR_red]
  calc
    _ = (6 : ZMod p)⁻¹ * ((2 : ZMod p) * ∑ i ∈ range (N / 3 + 1), (i : ZMod p) ^ (p - 3)) := by
      rw [← mul_assoc, hfactor, mul_assoc]
    _ = _ := by rw [hsum', ← mul_assoc]

end
end OMA.TrinomialCongruence

open OMA.TrinomialCongruence in
theorem OMA.solution : type_of% @OMA.S_oeis_a277640.main := by
  constructor
  · intro p hp hp3 n hn
    let : Fact p.Prime := ⟨hp⟩
    rw [← correction_coe hp3 hn]
    exact isPInt_local (correction hp3 n hn)
  · intro p hp hp3 k hk
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
    let N := p ^ (r + 1)
    have hpN : p ∣ N := dvd_pow_self p (by omega)
    have h3N : ¬ 3 ∣ N := fun h => not_dvd_three hp3 (Nat.prime_three.dvd_of_dvd_pow h)
    have hn : 0 < p ^ r := pow_pos hp.pos r
    have hr : red p (correction hp3 (p ^ r) hn) = red p (formulaR hp3 N) := by
      rw [correction_prime_power_red hp3 r]
      exact residue_formula hp3 hpN h3N
    have h := qCong_of_red hr
    rw [correction_coe hp3 hn, formulaR_coe, show p * p ^ r = N by exact (pow_succ' p r).symm,
      Nat.cast_pow, ← pow_succ', ← pow_mul] at h
    simpa [N, Nat.mul_comm (r + 1) 2] using h
