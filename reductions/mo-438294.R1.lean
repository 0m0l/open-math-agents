import OMAStatements.S_mo_438294

/-!
Algebraic independence of `π` and `e^{πi√d}` — R1 Reduction

Source: https://mathoverflow.net/questions/438294
Credit: @petepp2

This reduction establishes unconditional arithmetic, Diophantine, and multiplicative-order
foundations for `z_d := exp(π i √d)` at squarefree `d ≥ 2`, verifies the `d = 1` degeneracy
`z_1 = -1`, proves `d % 4 ≠ 0` for squarefree `d`, and splits the conjecture by congruence class
modulo `4` (corresponding to fundamental imaginary quadratic discriminants `-4d` with `d ≡ 2` vs
odd squarefree `d`):
1. Non-squareness and irrationality of `√d`:
   - `exp_pi_sqrt_one`: `exp(π i √1) = -1`, showing `2 ≤ d` is sharp.
   - `not_isSquare_of_squarefree` and `irrational_sqrt_of_squarefree`: for `2 ≤ d` and
     `Squarefree d`, `¬ IsSquare d` and `Irrational (Real.sqrt d)`.
2. Unit-circle geometry, non-torsion, and irrationality of `z_d = exp(π i √d)`:
   - `norm_exp_pi_sqrt_eq_one` and `exp_pi_sqrt_ne_zero`: `‖z_d‖ = 1` and `z_d ≠ 0`.
   - `exp_pi_sqrt_pow_ne_one` and `not_isOfFinOrder_exp_pi_sqrt`: `z_d^k ≠ 1` for all `1 ≤ k`
     (`¬ IsOfFinOrder z_d`, proved via `Complex.exp_eq_one_iff` and `Irrational (Real.sqrt d)`).
   - `exp_pi_sqrt_ne_one`, `exp_pi_sqrt_ne_neg_one`, `exp_pi_sqrt_im_ne_zero`, and
     `exp_pi_sqrt_ne_rat`: `(z_d).im ≠ 0` and `∀ q : ℚ, z_d ≠ (q : ℂ)`.
3. Squarefree residue classification modulo `4` (`mod_four_ne_zero_of_squarefree` and
   `squarefree_mod_four_dichotomy`):
   - `H1`: Even squarefree `d ≥ 2` (`d % 4 = 2`).
   - `H2`: Odd squarefree `d ≥ 3` (`d % 4 = 1 ∨ d % 4 = 3`).
-/

namespace OMA.R_mo_438294_R1

private lemma exp_pi_sqrt_one :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt (1 : ℕ) : ℂ)) = -1 := by
  rw [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]

private lemma not_isSquare_of_squarefree {d : ℕ} (hd2 : 2 ≤ d) (hsf : Squarefree d) :
    ¬ IsSquare d := by
  rintro ⟨m, rfl⟩
  have hp : (m * m).minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd_mm : (m * m).minFac ∣ m * m := Nat.minFac_dvd (m * m)
  have hdvd_m : (m * m).minFac ∣ m := by
    rcases hp.dvd_mul.mp hdvd_mm with h | h <;> exact h
  have hunit : IsUnit (m * m).minFac := hsf (m * m).minFac (mul_dvd_mul hdvd_m hdvd_m)
  exact hp.not_isUnit hunit

private lemma irrational_sqrt_of_squarefree {d : ℕ} (hd2 : 2 ≤ d) (hsf : Squarefree d) :
    Irrational (Real.sqrt d) := by
  rintro ⟨q, hq⟩
  have hq_nn_r : (0 : ℝ) ≤ (q : ℝ) := by
    rw [hq]
    exact Real.sqrt_nonneg d
  have hq_nn : (0 : ℚ) ≤ q := Rat.cast_nonneg.mp hq_nn_r
  have hnum_nn : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr hq_nn
  have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hsq_r : (q.num : ℝ) ^ 2 = (d : ℝ) * (q.den : ℝ) ^ 2 := by
    have h1 : ((q.num : ℝ) / (q.den : ℝ)) ^ 2 = (d : ℝ) := by
      rw [← Rat.cast_def, hq, Real.sq_sqrt (Nat.cast_nonneg d)]
    field_simp [hden_ne] at h1
    linarith
  have hnum_abs : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg hnum_nn).symm
  have hsq_nat : q.num.natAbs ^ 2 = d * q.den ^ 2 := by
    rw [hnum_abs] at hsq_r
    exact_mod_cast hsq_r
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := q.reduced.symm.pow 2 2
  have hdvd_sq : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨d, by rw [hsq_nat, mul_comm]⟩
  have hden_sq_one : q.den ^ 2 = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd_sq
  have hd_sq : IsSquare d := by
    refine ⟨q.num.natAbs, ?_⟩
    rw [← sq, hsq_nat, hden_sq_one, mul_one]
  exact not_isSquare_of_squarefree hd2 hsf hd_sq

private lemma norm_exp_pi_sqrt_eq_one (d : ℕ) :
    ‖Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))‖ = 1 := by
  have heq : (Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ) =
      (((Real.pi * Real.sqrt d : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi * Real.sqrt d)

private lemma exp_pi_sqrt_ne_zero (d : ℕ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ)) ≠ 0 :=
  Complex.exp_ne_zero _

private lemma exp_pi_sqrt_pow_ne_one {d k : ℕ} (hd2 : 2 ≤ d) (hsf : Squarefree d)
    (hk : 1 ≤ k) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ)) ^ k ≠ 1 := by
  intro hpow
  rw [← Complex.exp_nat_mul] at hpow
  rcases Complex.exp_eq_one_iff.mp hpow with ⟨m, hm⟩
  have hpiI_ne : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hmul_eq : ((Real.pi : ℂ) * Complex.I) * (((k : ℝ) * Real.sqrt d : ℝ) : ℂ) =
      ((Real.pi : ℂ) * Complex.I) * ((2 * (m : ℝ) : ℝ) : ℂ) := by
    calc ((Real.pi : ℂ) * Complex.I) * (((k : ℝ) * Real.sqrt d : ℝ) : ℂ)
        = (k : ℂ) * ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ)) := by
            push_cast
            ring
      _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
      _ = ((Real.pi : ℂ) * Complex.I) * ((2 * (m : ℝ) : ℝ) : ℂ) := by
            push_cast
            ring
  have hreal_eq : (k : ℝ) * Real.sqrt d = 2 * (m : ℝ) :=
    Complex.ofReal_inj.mp (mul_left_cancel₀ hpiI_ne hmul_eq)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : (((2 * (m : ℚ)) / (k : ℚ) : ℚ) : ℝ) = Real.sqrt d := by
    push_cast
    field_simp [hk_ne]
    linarith
  exact irrational_sqrt_of_squarefree hd2 hsf ⟨(2 * (m : ℚ)) / (k : ℚ), hrat⟩

private lemma not_isOfFinOrder_exp_pi_sqrt {d : ℕ} (hd2 : 2 ≤ d) (hsf : Squarefree d) :
    ¬ IsOfFinOrder (Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk_pos, hpow⟩
  exact exp_pi_sqrt_pow_ne_one hd2 hsf hk_pos hpow

private lemma exp_pi_sqrt_ne_one {d : ℕ} (hd2 : 2 ≤ d) (hsf : Squarefree d) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ)) ≠ 1 := by
  simpa using exp_pi_sqrt_pow_ne_one hd2 hsf (le_rfl : 1 ≤ 1)

private lemma exp_pi_sqrt_ne_neg_one {d : ℕ} (hd2 : 2 ≤ d) (hsf : Squarefree d) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ)) ≠ -1 := by
  intro hneg1
  apply exp_pi_sqrt_pow_ne_one hd2 hsf (by decide : 1 ≤ 2)
  rw [hneg1]
  norm_num

private lemma exp_pi_sqrt_im_ne_zero {d : ℕ} (hd2 : 2 ≤ d) (hsf : Squarefree d) :
    (Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))).im ≠ 0 := by
  let z : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))
  intro him
  have hz_re : z = (z.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp
      exact him
  have habs : |z.re| = 1 := by
    have hnorm : ‖z‖ = 1 := norm_exp_pi_sqrt_eq_one d
    rw [hz_re, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  rcases abs_eq zero_le_one |>.mp habs with h1 | hm1
  · apply exp_pi_sqrt_ne_one hd2 hsf
    change z = 1
    rw [hz_re, h1, Complex.ofReal_one]
  · apply exp_pi_sqrt_ne_neg_one hd2 hsf
    change z = -1
    rw [hz_re, hm1, Complex.ofReal_neg, Complex.ofReal_one]

private lemma exp_pi_sqrt_ne_rat {d : ℕ} (hd2 : 2 ≤ d) (hsf : Squarefree d) (q : ℚ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ)) ≠ (q : ℂ) := by
  intro hq
  have him : (Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))).im = 0 := by
    rw [hq, ← Complex.ofReal_ratCast, Complex.ofReal_im]
  exact exp_pi_sqrt_im_ne_zero hd2 hsf him

private lemma mod_four_ne_zero_of_squarefree {d : ℕ} (hsf : Squarefree d) :
    d % 4 ≠ 0 := by
  intro hmod
  have hdvd : 2 * 2 ∣ d := Nat.dvd_of_mod_eq_zero hmod
  have hunit : IsUnit (2 : ℕ) := hsf 2 hdvd
  have h1 : (2 : ℕ) = 1 := Nat.isUnit_iff.mp hunit
  exact absurd h1 (by decide)

private lemma squarefree_mod_four_dichotomy {d : ℕ} (hd2 : 2 ≤ d) (hsf : Squarefree d) :
    d % 4 = 2 ∨ (3 ≤ d ∧ (d % 4 = 1 ∨ d % 4 = 3)) := by
  have hne0 : d % 4 ≠ 0 := mod_four_ne_zero_of_squarefree hsf
  have hlt4 : d % 4 < 4 := Nat.mod_lt d (by decide)
  by_cases hd_eq2 : d = 2
  · subst hd_eq2
    left
    rfl
  · omega

/-- Algebraic independence of `π` and `exp(π i √d)` over `ℚ` for even squarefree `d ≥ 2`
(`d % 4 = 2`, fundamental discriminant `-4d`). -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → Squarefree d → d % 4 = 2 →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

/-- Algebraic independence of `π` and `exp(π i √d)` over `ℚ` for odd squarefree `d ≥ 3`
(`d % 4 = 1` or `d % 4 = 3`). -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → Squarefree d → (d % 4 = 1 ∨ d % 4 = 3) →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

theorem main :
    H1 → H2 → type_of% @OMA.S_mo_438294.main := by
  intro h1 h2 d hd2 hsf
  rcases squarefree_mod_four_dichotomy hd2 hsf with hmod2 | ⟨hd3, hodd_mod⟩
  · exact h1 d hd2 hsf hmod2
  · exact h2 d hd3 hsf hodd_mod

end OMA.R_mo_438294_R1
