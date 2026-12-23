import OMAReductions.R_Erdos420_erdos_420_variants_log_frequently_lt_two_R1
open ArithmeticFunction renaming sigma_zero_apply → qz
open Filter renaming atTop → zb,eventually_ge_atTop → ze,Tendsto → zy,eventually_gt_atTop → jn
open Finset renaming mem_filter → z2,sum_le_sum → z4,sum_le_sum_of_subset_of_nonneg → z9,univ → zc,expect → zh,mul_sum → zj,range → zl,sum_congr → zm,prod_mul_distrib → zn,prod_congr → zo,sum_sub_distrib → zu,sum_add_distrib → zz,Icc → x2,sum_comm → x3,abs_sum_le_sum_abs → x9,sum_filter → xc,mem_Icc → xd,expect_eq_sum_div_card → xg,mem_univ → xj,sum_div → xm,sum_erase_add → xn,single_le_sum → xo,filter_subset → xp,mem_range → xs,prod_le_prod → xu,prod_pos → xw,sum_mul → qb,sum_attach → qi,mul_expect → qj,mem_erase → ql,prod_div_distrib → qm,squarefree_prod_of_pairwise_isCoprime → qn,card_le_card → qv,subset_univ → j0,prod_filter → j1,sum_nonneg → j6,mem_insert → j7,sum_boole → ja,mem_sdiff → jb,abs_prod → jf,Ioc → ji,mem_Ioc → jl,mem_of_mem_erase → jv,ne_of_mem_erase → k0,filter_insert → kb,sum_coe_sort → kd,Ico → ke
open Fintype renaming expect_eq_sum_div_card → xf,card → xz,prod_sum → q4,card_fin → qk,sum_prod_type → k6
open Function renaming Injective → z6,update → je,update_of_ne → k5
open Nat renaming cast_nonneg → z3,prime_of_mem_primeFactors → z5,lcmUpto → z8,mem_primeFactors → zd,dvd_of_mem_divisors → zf,mem_primesLE → zk,pos_of_mem_divisors → zr,cast_one → zs,Coprime → zw,one_mem_divisors → zx,lt_floor_add_one → x0,cast_add → x6,prod_primeFactors_of_squarefree → x7,mem_divisors → xe,floor_le → xi,cast_prod → xk,dvd_of_mem_primeFactors → xl,mul_le_mul_left → xt,le_of_dvd → xv,add_right_comm → xx,primeCounting → q1,mod_eq_of_lt → q3,le_trans → q6,cast_mul → q7,mod_lt → q9,cast_ofNat → qa,pos_of_ne_zero → qc,coprime_primes → qd,coprime_iff_isRelPrime → qe,succ_le_of_lt → qg,floor_natCast → qh,le_of_mem_primesLE → qp,factorial_ne_zero → qt,add_le_add → qu,cast_sub → j3,lt_succ_of_le → j5,Prime → j8,lt_of_not_ge → j9,count_eq_card_filter_range → jc,lcmUpto_pos → jd,mem_smoothNumbers_of_lt → jh,floor_mono → jk,divisors_subset_of_dvd → jm,prod_primeFactors_dvd → jo,cast_zero → jq,exists_prime_and_dvd → jr,dvd_mul_right_of_dvd → js,ModEq → jt,dvd_div_iff_mul_dvd → ju,le_floor → jw,cast_pos → jx,add_comm → jy,primeFactors_prod → k2,floor_div_natCast → k3,factorization_mul → k4,dvd_add → k7,pow_le_pow_right → k8,mul_le_mul_right → k9,count_modEq_card → ka,mul_div_cancel' → kc,mod_mod_of_dvd → kg
open Nat.Prime renaming not_coprime_iff_dvd → q5
open Real renaming log → z0,exp → z1,log_le_log → z7,rpow_lt_one_of_one_lt_of_neg → za,exp_le_exp → zg,rpow_nonneg → zi,rpow_def_of_pos → zp,log_pos → zq,tendsto_log_atTop → zt,add_one_le_exp → zv,tendsto_pow_log_div_mul_add_atTop → x1,norm_of_nonneg → x4,exp_pos → x5,log_le_sub_one_of_pos → x8,exp_nonneg → xa,log_exp → xb,log_mul → xh,exp_log → xq,exp_nat_mul → xr,log_div → xy,rpow_neg_one → q0,rpow_le_rpow_of_exponent_le → q2,sqrt → q8,rpow_natCast → qf,exp_add → qo,one_le_exp → qq,log_nonneg → qr,rpow_add → qw,one_rpow → qx,log_prod → qy,log_pow → j2,rpow_le_rpow → j4,rpow_le_rpow_of_nonpos → jg,rpow_zero → jj,rpow_neg → jp,summable_nat_rpow → jz,log_two_gt_d9 → kf
open ZMod renaming natCast_zmod_val → k1


/-! # Infinitely many factorial windows below the Rankin doubling threshold

A finite prime-power budget produces an LCM seed. The simultaneous-residue theorem
fills the exceptional offsets, and the resulting divisor certificates control the
factorial-divisor ratio throughout the window.
-/

/- The finite certificate helpers are from Jordan Pollard's companion formalization,
with the simultaneous-root theorem attributed in the excerpt below. -/

/-
Formalization of "Improved Long Gaps Between Primes" by OpenAI.

We prove that, for all sufficiently large X,
  G(X) >> log(X) * log(log(X))^2 * log(log(log(log(X))))
          / log(log(log(X)))^2,
where G(X) is the largest gap between consecutive primes not exceeding X.
Here, log denotes the natural logarithm and >> denotes a lower bound up to
a positive multiplicative constant independent of X.

The main results are `short_translates` (Proposition 1.2) and
`long_gap_theorem` (Theorem 1.1). The proof uses weak Mertens estimates,
κ = 1/8, and a larger fixed constant in the auxiliary smoothness cutoff.

Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

namespace LongGapsBetweenPrimes
noncomputable section

/-- The j-fold natural logarithm used in the statement of Theorem 1.1. -/
def iteratedLog (j : ℕ) (x : ℝ) : ℝ := (z0^[j]) x

/-- The function on the right hand side of Theorem 1.1, without its constant. -/
def gapScale (x : ℝ) : ℝ :=
  z0 x * (iteratedLog 2 x) ^ 2 * iteratedLog 4 x / (iteratedLog 3 x) ^ 2

/-- Consecutive primes, specified without choosing an enumeration. -/
def ConsecutivePrimes (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬r.Prime

/-- The precise conclusion to be proved. -/
def LongGapTheorem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in zb,
    ∃ p q : ℕ, ConsecutivePrimes p q ∧ (q : ℝ) ≤ X ∧ c * gapScale X ≤ (q - p : ℕ)

/-- The short-translate assertion of Proposition 1.2. -/
def ShortTranslates : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ᶠ x : ℝ in zb,
    ∀ H : ℕ, x < H → (H : ℝ) ≤ x * (z0 x) ^ 2 →
    ∀ S : Finset ℕ, S ⊆ x2 1 H → (S.card : ℝ) ≤ δ * x →
    ∀ b : ℕ, b < primorial ⌊x⌋₊ →
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ z1 x ∧
      ∀ s ∈ S, ¬j8 (b + primorial ⌊x⌋₊ * t + s)

/-- The normalization B in (3.1). -/
def normalizer (P : ℕ) : ℝ :=
  ∑ d ∈ P.divisors.erase 1, 1 / ((d.totient : ℝ) * z0 d)

/-- The coefficient a(d) in (3.1). -/
def coefficient (P d : ℕ) : ℝ :=
  if d = 1 then 1 else -1 / (normalizer P * z0 d)

/-- A divisor other than one is greater than one. -/
lemma one_lt_of_mem_divisors_erase_one {P d : ℕ}
    (hd : d ∈ P.divisors.erase 1) : 1 < d := by
  exact lt_of_le_of_ne (zr (jv hd))
    (k0 hd).symm

/-- The normalizer is positive when `P > 1`. -/
lemma normalizer_pos {P : ℕ} (hP : 1 < P) : 0 < normalizer P := by
  unfold normalizer
  apply Finset.sum_pos
  · intro d hd
    have hd' := one_lt_of_mem_divisors_erase_one hd
    have ht : 0 < (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
    exact one_div_pos.mpr (mul_pos ht (zq (by exact_mod_cast hd')))
  · exact ⟨P, ql.mpr ⟨ne_of_gt hP, Nat.mem_divisors_self P (by omega)⟩⟩

/-- For `P > 1`, coefficients at `d > 1` are negative. -/
lemma coefficient_neg {P d : ℕ} (hP : 1 < P) (hd : 1 < d) :
    coefficient P d < 0 := by
  rw [coefficient, if_neg (ne_of_gt hd)]
  exact div_neg_of_neg_of_pos (by norm_num)
    (mul_pos (normalizer_pos hP) (zq (by exact_mod_cast hd)))

/-- Exact cancellation, equations (3.2) and (3.5). -/
theorem coefficient_cancellation {P : ℕ} (hP : 1 < P) :
    ∑ d ∈ P.divisors, coefficient P d / d.totient = 0 := by
  have hB : normalizer P ≠ 0 := ne_of_gt (normalizer_pos hP)
  have hsum : ∑ d ∈ P.divisors.erase 1, coefficient P d / d.totient =
      -(normalizer P)⁻¹ * normalizer P := by
    change _ = -(normalizer P)⁻¹ *
      ∑ d ∈ P.divisors.erase 1, 1 / ((d.totient : ℝ) * z0 d)
    rw [zj]
    apply zm rfl
    intro d hd
    simp only [coefficient, if_neg (k0 hd)]
    ring
  rw [← xn _ _ (zx.mpr (by omega : P ≠ 0)),
    hsum]
  simp [coefficient, hB]

/-- The omitted terms in (3.11) have positive total mass. -/
theorem partial_cancellation {P : ℕ} (hP : 1 < P)
    (E : Finset ℕ) (hE : E ⊆ P.divisors) (h1 : 1 ∈ E) :
    ∑ d ∈ E, coefficient P d / d.totient =
      ∑ d ∈ P.divisors \ E, |coefficient P d| / d.totient := by
  have hsum := Finset.sum_sdiff hE (f := fun d => coefficient P d / d.totient)
  rw [coefficient_cancellation hP] at hsum
  rw [eq_neg_of_add_eq_zero_right hsum, ← Finset.sum_neg_distrib]
  apply zm rfl
  intro d hd
  rcases jb.mp hd with ⟨hd, hdE⟩
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact hdE h1
  rw [abs_of_neg (coefficient_neg hP
    (one_lt_of_mem_divisors_erase_one (ql.mpr ⟨hd1, hd⟩))), neg_div]

/-- A divisor subsum containing one has nonnegative weighted coefficient sum. -/
lemma partial_cancellation_nonneg {P : ℕ} (hP : 1 < P)
    (E : Finset ℕ) (hE : E ⊆ P.divisors) (h1 : 1 ∈ E) :
    0 ≤ ∑ d ∈ E, coefficient P d / d.totient := by
  rw [partial_cancellation hP E hE h1]
  positivity

/-- The local factor as a function of a residue class with specified root. -/
def residueFactor {p : ℕ} (a t : Fin p) : ℝ :=
  if t = a then -1 else 1 / ((p : ℝ) - 1)

/-- Sum a constant function with one exceptional value. -/
lemma sum_one_exception {p : ℕ} (a : Fin p) (c d : ℝ) :
    (∑ t : Fin p, if t = a then c else d) = c + ((p : ℝ) - 1) * d := by
  simp [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne',
    j3 (qg (Fin.pos a))]

/-- The local mean is zero (Section 3.1). -/
theorem sum_residueFactor {p : ℕ} (hp : 1 < p) (a : Fin p) :
    ∑ t : Fin p, residueFactor a t = 0 := by
  have hp' : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hp)
  simp [residueFactor, sum_one_exception, hp']

/-- The local square mean is 1/(p-1), before dividing the sum by p. -/
theorem sum_residueFactor_sq {p : ℕ} (hp : 1 < p) (a : Fin p) :
    (∑ t : Fin p, (residueFactor a t) ^ 2) = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp' : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hp)
  simp only [residueFactor, ite_pow, neg_one_sq, sum_one_exception]
  field_simp
  ring

/-- Distinct roots have negative covariance, as used in (3.9). -/
theorem sum_residueFactor_mul {p : ℕ} (hp : 1 < p) (a b : Fin p) (hab : a ≠ b) :
    (∑ t : Fin p, residueFactor a t * residueFactor b t) =
      -(p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
  have hmul (t : Fin p) :
      residueFactor a t * residueFactor b t =
        (1 / ((p : ℝ) - 1)) * (residueFactor a t + residueFactor b t) -
          (1 / ((p : ℝ) - 1)) ^ 2 := by
    unfold residueFactor
    split_ifs with ha hb
    · exact (hab (ha.symm.trans hb)).elim
    all_goals ring
  simp_rw [hmul]
  rw [zu, ← zj, zz,
    sum_residueFactor hp a, sum_residueFactor hp b]
  simp
  ring

/-- For squarefree `d`, its totient is the product of `p - 1` over its prime factors. -/
lemma totient_eq_prod_sub_one_of_squarefree {d : ℕ} (hd : Squarefree d) :
    d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors d
  rw [x7 hd] at h
  exact mul_right_cancel₀ hd.ne_zero (h.trans (mul_comm _ _))

/-- A_gamma in Lemma 3.1; A is its value at gamma = 0. -/
def coefficientMoment (P : ℕ) (γ : ℝ) : ℝ :=
  ∑ d ∈ P.divisors, coefficient P d ^ 2 * (d : ℝ) ^ γ / d.totient

/-- The absolute coefficient moment over nontrivial divisors. -/
def coefficientAbsMoment (P : ℕ) (γ : ℝ) : ℝ :=
  ∑ d ∈ P.divisors.erase 1, |coefficient P d| * (d : ℝ) ^ γ / d.totient

/-- Expand the coefficient moment at exponent zero. -/
lemma coefficientMoment_zero (P : ℕ) :
    coefficientMoment P 0 = ∑ d ∈ P.divisors, coefficient P d ^ 2 / d.totient := by
  simp [coefficientMoment]

/-- The divisor one gives a lower bound of one for the coefficient moment. -/
lemma coefficientMoment_ge_one {P : ℕ} (hP : P ≠ 0) (γ : ℝ) :
    1 ≤ coefficientMoment P γ := by
  have h := xo
    (f := fun d => coefficient P d ^ 2 * (d : ℝ) ^ γ / d.totient)
    (fun d _ => div_nonneg (mul_nonneg (sq_nonneg _) (zi (z3 _) _))
      (z3 _)) (zx.mpr hP)
  simpa [coefficientMoment, coefficient] using h

/-- The exponential increment is at most `x * exp x`. -/
lemma exp_sub_one_le_mul_exp (x : ℝ) : z1 x - 1 ≤ x * z1 x := by
  have h := mul_le_mul_of_nonneg_right (zv (-x)) (xa x)
  rw [← qo, neg_add_cancel, Real.exp_zero] at h
  linarith

/-- The power increment is at most `γ * v ^ γ * log v`. -/
lemma rpow_sub_one_le {v γ : ℝ} (hv : 0 < v) :
    v ^ γ - 1 ≤ γ * v ^ γ * z0 v := by
  rw [zp hv]
  nlinarith [exp_sub_one_le_mul_exp (z0 v * γ)]

/-- A squared coefficient times `log d` equals its normalized absolute value. -/
lemma coefficient_sq_mul_log {P d : ℕ} (hP : 1 < P) (hd : 1 < d) :
    coefficient P d ^ 2 * z0 d = |coefficient P d| / normalizer P := by
  rw [abs_of_neg (coefficient_neg hP hd), coefficient, if_neg (ne_of_gt hd)]
  have hB := ne_of_gt (normalizer_pos hP)
  have hlog := ne_of_gt (zq (by exact_mod_cast hd : (1 : ℝ) < d))
  field_simp

/-- Control the change in the squared moment by the absolute moment. -/
lemma coefficientMoment_sub_le {P : ℕ} (hP : 1 < P) (γ : ℝ) :
    coefficientMoment P γ - coefficientMoment P 0 ≤
      (γ / normalizer P) * coefficientAbsMoment P γ := by
  rw [coefficientMoment, coefficientMoment_zero, ← zu,
    ← xn _ _ (zx.mpr (by omega : P ≠ 0))]
  simp only [zs, qx, Nat.totient_one, mul_one, div_one,
    sub_self, add_zero]
  unfold coefficientAbsMoment
  rw [zj]
  apply z4
  intro d hd
  have hd' := one_lt_of_mem_divisors_erase_one hd
  calc
    coefficient P d ^ 2 * (d : ℝ) ^ γ / d.totient -
        coefficient P d ^ 2 / d.totient =
        coefficient P d ^ 2 * ((d : ℝ) ^ γ - 1) / d.totient := by ring
    _ ≤ coefficient P d ^ 2 * (γ * (d : ℝ) ^ γ * z0 d) / d.totient :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (rpow_sub_one_le (by exact_mod_cast (zero_lt_one.trans hd'))) (sq_nonneg _))
        (z3 _)
    _ = (coefficient P d ^ 2 * z0 d) * (γ * (d : ℝ) ^ γ) / d.totient := by ring
    _ = (γ / normalizer P) * (|coefficient P d| * (d : ℝ) ^ γ / d.totient) := by
      rw [coefficient_sq_mul_log hP hd']
      ring

/-- Rankin's tail estimate, in the finite form needed for (3.10). -/
theorem moment_tail_le {α : Type*} (s : Finset α) (f v : α → ℝ) (D β : ℝ)
    (hD : 0 < D) (hβ : 0 ≤ β) (hf : ∀ a ∈ s, 0 ≤ f a)
    (hv : ∀ a ∈ s, 0 ≤ v a) :
    (∑ a ∈ s.filter (fun a => D < v a), f a) ≤
      D ^ (-β) * ∑ a ∈ s, f a * (v a) ^ β := by
  rw [jp hD.le, ← div_eq_inv_mul]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hD β)).mpr
  rw [qb]
  calc
    _ ≤ ∑ a ∈ s.filter (fun a => D < v a), f a * (v a) ^ β := by
      apply z4
      intro a ha
      obtain ⟨has, hav⟩ := z2.mp ha
      exact mul_le_mul_of_nonneg_left
        (j4 hD.le hav.le hβ) (hf a has)
    _ ≤ _ := z9 (xp _ _)
      (fun a ha _ => mul_nonneg (hf a ha) (zi (hv a ha) _))

/-- Divisors regarded as a finite index type. -/
abbrev DivisorIndex (P : ℕ) := {d : ℕ // d ∈ P.divisors}

/-- Tuples of `k` divisors of `P`. -/
abbrev DivisorTuple (P k : ℕ) := Fin k → DivisorIndex P

/-- The product of the divisors in a tuple. -/
def tupleProduct {P k : ℕ} (r : DivisorTuple P k) : ℕ := ∏ i, (r i).val

/-- The common truncated region R_k of (3.3). -/
def tupleRegion (P k : ℕ) (D : ℝ) : Finset (DivisorTuple P k) := by
  classical
  exact zc.filter fun r =>
    (∀ i j, i ≠ j → zw (r i).val (r j).val) ∧ (tupleProduct r : ℝ) ≤ D

/-- The diagonal mass attached to one tuple in (3.9). -/
def tupleMass {P k : ℕ} (r : DivisorTuple P k) : ℝ :=
  ∏ i, coefficient P (r i).val ^ 2 / ((r i).val.totient : ℝ)

/-- The diagonal mass of a divisor tuple is nonnegative. -/
lemma tupleMass_nonneg {P k : ℕ} (r : DivisorTuple P k) : 0 ≤ tupleMass r := by
  unfold tupleMass
  positivity

/-- Rewrite a sum over divisor indices as a sum over the divisor finset. -/
lemma sum_divisorIndex (P : ℕ) (f : ℕ → ℝ) :
    (∑ d : DivisorIndex P, f d.val) = ∑ d ∈ P.divisors, f d := by
  exact qi P.divisors f

/-- The total tuple mass is the `k`th power of the zero coefficient moment. -/
lemma sum_tupleMass (P k : ℕ) :
    (∑ r : DivisorTuple P k, tupleMass r) = coefficientMoment P 0 ^ k := by
  classical
  unfold tupleMass
  rw [← q4 (fun (_ : Fin k) (d : DivisorIndex P) =>
    coefficient P d.val ^ 2 / (d.val.totient : ℝ))]
  rw [sum_divisorIndex P (fun d => coefficient P d ^ 2 / (d.totient : ℝ)),
    ← coefficientMoment_zero]
  simp

/-- The tilted tuple mass factors as a power of the coefficient moment. -/
lemma sum_tupleMass_mul_rpow (P k : ℕ) (γ : ℝ) :
    (∑ r : DivisorTuple P k, tupleMass r * (tupleProduct r : ℝ) ^ γ) =
      coefficientMoment P γ ^ k := by
  classical
  unfold tupleMass tupleProduct
  simp_rw [xk,
    ← Real.finsetProd_rpow _ _ (fun _ _ => z3 _),
    ← zn, div_mul_eq_mul_div]
  rw [← q4 (fun (_ : Fin k) (d : DivisorIndex P) =>
    coefficient P d.val ^ 2 * (d.val : ℝ) ^ γ / (d.val.totient : ℝ))]
  rw [sum_divisorIndex P (fun d => coefficient P d ^ 2 * (d : ℝ) ^ γ / d.totient)]
  simp [coefficientMoment]

/-- The first inequality in (3.10), with no asymptotic assumptions. -/
theorem diagonal_tail_le (P k : ℕ) {D β : ℝ} (hD : 0 < D) (hβ : 0 ≤ β) :
    (∑ r ∈ (zc : Finset (DivisorTuple P k)).filter
        (fun r => D < (tupleProduct r : ℝ)), tupleMass r) ≤
      D ^ (-β) * coefficientMoment P β ^ k := by
  classical
  simpa only [sum_tupleMass_mul_rpow] using
    moment_tail_le zc tupleMass (fun r : DivisorTuple P k => (tupleProduct r : ℝ))
      D β hD hβ (fun r _ => tupleMass_nonneg r) (fun r _ => z3 _)

/-- Convert an additive bound into an exponential bound on powers. -/
lemma pow_le_mul_exp {A B t : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hBA : B ≤ A + t) (k : ℕ) :
    B ^ k ≤ A ^ k * z1 ((k : ℝ) * t) := by
  have hbase : B ≤ A * z1 t := by
    have he := zv t
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) ht,
      mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ A)]
  calc
    B ^ k ≤ (A * z1 t) ^ k := pow_le_pow_left₀ hB hbase k
    _ = A ^ k * z1 ((k : ℝ) * t) := by rw [mul_pow, xr]

/-- Bound powers of a tilted coefficient moment relative to the zero moment. -/
lemma coefficientMoment_pow_le {P : ℕ} (hP : 1 < P) {C γ : ℝ}
    (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hM : coefficientAbsMoment P γ ≤ C * normalizer P) (k : ℕ) :
    coefficientMoment P γ ^ k ≤
      coefficientMoment P 0 ^ k * z1 ((k : ℝ) * C * γ) := by
  have hP0 : P ≠ 0 := by omega
  have hB := normalizer_pos hP
  have hbound : coefficientMoment P γ - coefficientMoment P 0 ≤ C * γ := by
    calc
      _ ≤ γ / normalizer P * coefficientAbsMoment P γ := coefficientMoment_sub_le hP γ
      _ ≤ γ / normalizer P * (C * normalizer P) :=
        mul_le_mul_of_nonneg_left hM (div_nonneg hγ hB.le)
      _ = C * γ := by field_simp
  simpa [mul_assoc] using pow_le_mul_exp (coefficientMoment_ge_one hP0 0)
    (zero_le_one.trans (coefficientMoment_ge_one hP0 γ)) (mul_nonneg hC hγ)
    (by linarith : coefficientMoment P γ ≤ coefficientMoment P 0 + C * γ) k

/-- The elementary passage from a prime-free interval to consecutive primes.
Bertrand's postulate supplies the upper endpoint bound used in Section 2. -/
theorem consecutivePrimes_of_composite_interval {N H : ℕ} (hN : 2 ≤ N)
    (hcomposite : ∀ n : ℕ, N < n → n ≤ N + H → ¬n.Prime) :
    ∃ p q : ℕ, ConsecutivePrimes p q ∧ p ≤ N ∧ N + H < q ∧ q ≤ 2 * N ∧ H < q - p := by
  have hex := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  let q := Nat.find hex
  obtain ⟨hq, hNq, hqN⟩ : q.Prime ∧ N < q ∧ q ≤ 2 * N := Nat.find_spec hex
  let p := Nat.findGreatest j8 N
  have hp : p.Prime := Nat.findGreatest_spec hN Nat.prime_two
  have hpN : p ≤ N := Nat.findGreatest_le N
  have hNHq : N + H < q := by
    by_contra! h
    exact hcomposite q hNq h hq
  refine ⟨p, q, ⟨hp, hq, hpN.trans_lt hNq, ?_⟩, hpN, hNHq, hqN, by omega⟩
  intro r hpr hrq hr
  by_cases hrN : r ≤ N
  · exact Nat.findGreatest_is_greatest hpr hrN hr
  · exact Nat.find_min hex hrq ⟨hr, by omega, by omega⟩

/-- The initial zero-residue sieve leaves only primes and z-smooth integers. -/
theorem prime_or_smooth_of_survives {n H : ℕ} {x w z : ℝ}
    (hn : 1 ≤ n) (hnH : n ≤ H) (hx : 0 < x) (hsmall : 2 * (H : ℝ) < x * w)
    (hsurvives : ∀ p : ℕ, p.Prime → ((p : ℝ) ≤ w ∨ (z < p ∧ (p : ℝ) ≤ x / 2)) → ¬p ∣ n) :
    n.Prime ∨ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z := by
  by_cases hprime : n.Prime
  · exact Or.inl hprime
  right
  intro p hp hpn
  by_contra! hpz
  have hpbig : x / 2 < (p : ℝ) := by
    by_contra! hpx
    exact hsurvives p hp (Or.inr ⟨hpz, hpx⟩) hpn
  obtain ⟨k, rfl⟩ := hpn
  have hk1 : k ≠ 1 := by
    intro hk
    simp [hk, hp] at hprime
  obtain ⟨q, hq, hqk⟩ := jr hk1
  have hqn : q ∣ p * k := dvd_mul_of_dvd_right hqk p
  have hqbig : w < (q : ℝ) := by
    by_contra! hqw
    exact hsurvives q hq (Or.inl hqw) hqn
  have hkn : q ≤ k := xv (qc (by rintro rfl; simp at hn)) hqk
  have hpkH : (p : ℝ) * k ≤ H := by exact_mod_cast hnH
  have hqk' : (q : ℝ) ≤ k := by exact_mod_cast hkn
  have hp0 : 0 ≤ (p : ℝ) := z3 p
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  nlinarith [mul_le_mul_of_nonneg_left hqk' hp0,
    mul_lt_mul_of_pos_right hpbig hq0,
    mul_lt_mul_of_pos_left hqbig hx]

/-- Elements of `S` avoiding the selected residue classes. -/
def survivors (S ps : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  S.filter fun n => ∀ p ∈ ps, n % p ≠ a p

/-- The greedy product bound in (2.1), before applying Mertens' estimate. -/
theorem greedy_residue_classes (S ps : Finset ℕ) (hpos : ∀ p ∈ ps, 0 < p) :
    ∃ a : ℕ → ℕ, (∀ p ∈ ps, a p < p) ∧
      ((survivors S ps a).card : ℝ) ≤ (S.card : ℝ) * ∏ p ∈ ps, (1 - 1 / (p : ℝ)) := by
  classical
  induction ps using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => 0, by simp, by simp [survivors]⟩
  | @insert p ps hp ih =>
      have hp0 : 0 < p := hpos p (Finset.mem_insert_self p ps)
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
      obtain ⟨a, ha, hcard⟩ := ih (fun q hq => hpos q (Finset.mem_insert_of_mem hq))
      let T := survivors S ps a
      have hsum : (∑ r ∈ zl p,
          ((T.filter fun n => n % p = r).card : ℝ)) = T.card := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise
          (f := fun n => n % p) (s := T) (t := zl p)
          (by intro n _; exact xs.mpr (q9 n hp0))).symm
      obtain ⟨r, hr, hlarge⟩ : ∃ r ∈ zl p,
          (T.card : ℝ) / p ≤ ((T.filter fun n => n % p = r).card : ℝ) := by
        apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hp0.ne')
        rw [hsum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact le_of_eq (by field_simp)
      have hsplit : ((T.filter fun n => n % p = r).card : ℝ) +
          ((T.filter fun n => n % p ≠ r).card : ℝ) = T.card := by
        exact_mod_cast T.card_filter_add_card_filter_not (fun n => n % p = r)
      have hstep : ((T.filter fun n => n % p ≠ r).card : ℝ) ≤
          (T.card : ℝ) * (1 - 1 / (p : ℝ)) := by
        rw [div_eq_mul_inv] at hlarge
        simp only [one_div]
        nlinarith
      refine ⟨je a p r, ?_, ?_⟩
      · intro q hq
        rcases j7.mp hq with rfl | hq
        · simpa using xs.mp hr
        · simpa [k5 (ne_of_mem_of_not_mem hq hp)] using ha q hq
      · have hsurvivors : survivors S (insert p ps) (je a p r) =
            T.filter (fun n => n % p ≠ r) := by
          have hupdate : ∀ q ∈ ps, je a p r q = a q := by
            intro q hq
            exact k5 (ne_of_mem_of_not_mem hq hp) r a
          ext n
          simp (config := { contextual := true }) only [survivors, z2,
            j7, forall_eq_or_imp, Function.update_self, T, hupdate]
          tauto
        rw [hsurvivors, Finset.prod_insert hp]
        calc
          _ ≤ (T.card : ℝ) * (1 - 1 / (p : ℝ)) := hstep
          _ ≤ ((S.card : ℝ) * ∏ q ∈ ps, (1 - 1 / (q : ℝ))) *
              (1 - 1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by
              have : (1 : ℝ) ≤ p := by exact_mod_cast hp0
              exact sub_nonneg.mpr ((div_le_one hpR).mpr this))
          _ = _ := by ring

/-- A symmetric matrix is controlled by its absolute row sums. This is the
2|ab| ≤ a²+b² argument invoked in the proof of (3.9). -/
theorem abs_quadratic_form_le_rows {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (K : ι → ι → ℝ) (hK : ∀ i j, |K i j| = |K j i|) :
    |∑ i, ∑ j, c i * c j * K i j| ≤ ∑ i, c i ^ 2 * ∑ j, |K i j| := by
  calc
    |∑ i, ∑ j, c i * c j * K i j| ≤ ∑ i, ∑ j, |c i * c j * K i j| :=
      (x9 _ _).trans
        (z4 fun i _ => x9 _ _)
    _ ≤ ∑ i, ∑ j, (c i ^ 2 + c j ^ 2) / 2 * |K i j| := by
      apply z4
      intro i _
      apply z4
      intro j _
      rw [abs_mul, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      nlinarith [sq_nonneg (|c i| - |c j|), sq_abs (c i), sq_abs (c j)]
    _ = ∑ i, c i ^ 2 * ∑ j, |K i j| := by
      simp_rw [add_div, add_mul, zz]
      rw [x3 (f := fun i j => c j ^ 2 / 2 * |K i j|)]
      simp_rw [← hK, ← zj, ← zz, ← add_mul, add_halves]

/-- Row sums away from the diagonal bound the quadratic error from the identity. -/
lemma quadratic_form_near_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (K : ι → ι → ℝ) (ε : ℝ)
    (hsym : ∀ i j, K i j = K j i) (hdiag : ∀ i, K i i = 1)
    (hrow : ∀ i, (∑ j, if j = i then 0 else |K i j|) ≤ ε) :
    |(∑ i, ∑ j, c i * c j * K i j) - ∑ i, c i ^ 2| ≤ ε * ∑ i, c i ^ 2 := by
  let L : ι → ι → ℝ := fun i j => if j = i then 0 else K i j
  have hL (i j : ι) : c i * c j * L i j =
      c i * c j * K i j - if j = i then c i ^ 2 else 0 := by
    by_cases hij : j = i <;> simp [L, hij, hdiag, pow_two]
  calc
    _ = |∑ i, ∑ j, c i * c j * L i j| := by
      simp_rw [hL, zu]
      simp
    _ ≤ ∑ i, c i ^ 2 * ∑ j, |L i j| :=
      abs_quadratic_form_le_rows c L (by
        intro i j
        simp only [L, eq_comm, hsym i j])
    _ ≤ ∑ i, c i ^ 2 * ε := by
      apply z4
      intro i _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [L, apply_ite abs, abs_zero] using hrow i
    _ = _ := by rw [← qb, mul_comm]

/-- The product of selected local basis functions over all coordinates. -/
def productBasis {α : Type*} [Fintype α] {Ω J : α → Type*}
    (f : (p : α) → J p → Ω p → ℝ) (σ : (p : α) → J p) (t : (p : α) → Ω p) : ℝ :=
  ∏ p, f p (σ p) (t p)

/-- The residue factor has mean zero. -/
lemma average_residueFactor {p : ℕ} (hp : 1 < p) (a : Fin p) :
    zh zc (residueFactor a) = 0 := by
  simp [zh, sum_residueFactor hp]

/-- The residue factor has second moment `1 / (p - 1)`. -/
lemma average_residueFactor_sq {p : ℕ} (hp : 1 < p) (a : Fin p) :
    zh zc (fun t => residueFactor a t ^ 2) = 1 / ((p : ℝ) - 1) := by
  have hp0 : p ≠ 0 := by omega
  simp [xg, sum_residueFactor_sq hp, div_eq_mul_inv,
    mul_right_comm, hp0]

/-- Distinct residue factors have covariance `-1 / (p - 1)^2`. -/
lemma average_residueFactor_mul {p : ℕ} (hp : 1 < p) (a b : Fin p) (hab : a ≠ b) :
    zh zc (fun t => residueFactor a t * residueFactor b t) =
      -1 / ((p : ℝ) - 1) ^ 2 := by
  have hp0 : p ≠ 0 := by omega
  simp [xg, sum_residueFactor_mul hp a b hab,
    div_eq_mul_inv, mul_right_comm, hp0]

/-- The constant function and residue factors scaled to have variance one. -/
def localBasis {p k : ℕ} (root : Fin k → Fin p) (i : Option (Fin k)) (t : Fin p) : ℝ :=
  match i with
  | none => 1
  | some j => q8 ((p : ℝ) - 1) * residueFactor (root j) t

/-- The Gram kernel for the normalized local basis. -/
def localKernel (p : ℕ) {k : ℕ} (i j : Option (Fin k)) : ℝ :=
  match i, j with
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some a, some b => if a = b then 1 else -1 / ((p : ℝ) - 1)

/-- The local Gram matrix, with the nonconstant factors normalized to variance one. -/
theorem average_localBasis_mul {p k : ℕ} (hp : 1 < p) (root : Fin k → Fin p)
    (hroot : z6 root) (i j : Option (Fin k)) :
    zh zc (fun t => localBasis root i t * localBasis root j t) =
      localKernel p i j := by
  classical
  have hpR : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp)
  have : NeZero p := ⟨by omega⟩
  cases i with
  | none =>
      cases j <;>
        simp [localBasis, localKernel, ← qj, average_residueFactor hp,
          Finset.expect_const Finset.univ_nonempty]
  | some a =>
      cases j with
      | none =>
          simp [localBasis, localKernel, ← qj, average_residueFactor hp]
      | some b =>
          simp_rw [localBasis, mul_mul_mul_comm (q8 _) _ (q8 _) _]
          rw [← qj, ← pow_two, Real.sq_sqrt hpR.le]
          by_cases hab : a = b
          · subst b
            simp only [localKernel, ← pow_two, average_residueFactor_sq hp]
            exact mul_one_div_cancel (ne_of_gt hpR)
          · rw [average_residueFactor_mul hp _ _ (hroot.ne hab)]
            simp only [localKernel, if_neg hab]
            field_simp

/-- The absolute row sum of the local Gram kernel. -/
def localRow (p k : ℕ) (i : Option (Fin k)) : ℝ :=
  match i with
  | none => 1
  | some _ => 1 + ((k : ℝ) - 1) / ((p : ℝ) - 1)

/-- The local Gram kernel is symmetric. -/
lemma localKernel_symm (p : ℕ) {k : ℕ} (i j : Option (Fin k)) :
    localKernel p i j = localKernel p j i := by
  cases i <;> cases j <;> simp [localKernel, eq_comm]

/-- The local Gram kernel has diagonal entries equal to one. -/
lemma localKernel_diag (p : ℕ) {k : ℕ} (i : Option (Fin k)) :
    localKernel p i i = 1 := by cases i <;> simp [localKernel]

/-- Summing the absolute local kernel entries gives `localRow`. -/
lemma sum_abs_localKernel {p k : ℕ} (hp : 1 < p) (i : Option (Fin k)) :
    (∑ j, |localKernel p i j|) = localRow p k i := by
  have hpR : 0 ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp.le)
  cases i with
  | none => simp [localKernel, localRow, Fintype.sum_option]
  | some a =>
      simp only [Fintype.sum_option, localKernel, abs_zero, zero_add, apply_ite abs,
        abs_one, abs_div, abs_neg, abs_of_nonneg hpR]
      simpa [localRow, eq_comm, div_eq_mul_inv] using
        sum_one_exception a 1 (1 / ((p : ℝ) - 1))

/-- The product of local Gram kernels over all coordinates. -/
def productKernel {α : Type*} [Fintype α] (size : α → ℕ) {k : ℕ}
    (σ τ : α → Option (Fin k)) : ℝ := ∏ p, localKernel (size p) (σ p) (τ p)

/-- The product Gram kernel is symmetric. -/
lemma productKernel_symm {α : Type*} [Fintype α] (size : α → ℕ) {k : ℕ}
    (σ τ : α → Option (Fin k)) : productKernel size σ τ = productKernel size τ σ := by
  exact zo rfl fun p _ => localKernel_symm (size p) (σ p) (τ p)

/-- The product Gram kernel has diagonal entries equal to one. -/
lemma productKernel_diag {α : Type*} [Fintype α] (size : α → ℕ) {k : ℕ}
    (σ : α → Option (Fin k)) : productKernel size σ σ = 1 := by
  simp [productKernel, localKernel_diag]

/-- The product of local row sums from the proof of (3.9). -/
theorem sum_abs_productKernel {α : Type*} [Fintype α] [DecidableEq α]
    (size : α → ℕ) (hsize : ∀ p, 1 < size p) {k : ℕ} (σ : α → Option (Fin k)) :
    (∑ τ, |productKernel size σ τ|) = ∏ p, localRow (size p) k (σ p) := by
  simp only [productKernel, jf]
  rw [← q4 (fun p (j : Option (Fin k)) =>
    |localKernel (size p) (σ p) j|)]
  simp_rw [sum_abs_localKernel (hsize _)]

/-- Products of local basis functions have Gram kernel `productKernel`. -/
lemma average_productBasis_localBasis {α : Type*} [Fintype α] [DecidableEq α]
    (size : α → ℕ) (hsize : ∀ p, 1 < size p) {k : ℕ}
    (root : (p : α) → Fin k → Fin (size p)) (hroot : ∀ p, z6 (root p))
    (σ τ : α → Option (Fin k)) :
    zh zc (fun t => productBasis (fun p => localBasis (root p)) σ t *
      productBasis (fun p => localBasis (root p)) τ t) = productKernel size σ τ := by
  classical
  simp only [productBasis, ← zn]
  rw [xg, Finset.card_univ, Fintype.card_pi,
    xk, ← q4 (fun p t =>
      localBasis (root p) (σ p) t * localBasis (root p) (τ p) t),
    ← qm]
  exact zo rfl fun p _ =>
    (xg _ _).symm.trans
      (average_localBasis_mul (hsize p) (root p) (hroot p) (σ p) (τ p))

/-- Coordinates assigned to a nonconstant local basis function. -/
def assignmentSupport {α : Type*} [Fintype α] {k : ℕ}
    (σ : α → Option (Fin k)) : Finset α := zc.filter fun p => (σ p).isSome

/-- The product of coordinate sizes on an assignment's support. -/
def assignmentProduct {α : Type*} [Fintype α] (size : α → ℕ) {k : ℕ}
    (σ : α → Option (Fin k)) : ℕ := ∏ p ∈ assignmentSupport σ, size p

/-- The cutoff controls the row sums uniformly, independently of the
number of auxiliary primes in P. -/
theorem assignment_row_bound {α : Type*} [Fintype α]
    (size : α → ℕ) {k : ℕ} (hk : 1 ≤ k) (σ : α → Option (Fin k))
    {z D : ℝ} (hz : 1 < z) (hsize : ∀ p, z ≤ (size p : ℝ))
    (hcut : (assignmentProduct size σ : ℝ) ≤ D) :
    (∏ p, localRow (size p) k (σ p)) ≤
      z1 ((k : ℝ) * z0 D / ((z - 1) * z0 z)) := by
  classical
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  have hk1 : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hpos (p : α) : 0 < (size p : ℝ) := hz0.trans_le (hsize p)
  have hlog : ((assignmentSupport σ).card : ℝ) * z0 z ≤ z0 D := by
    calc
      _ = ∑ p ∈ assignmentSupport σ, z0 z := by simp
      _ ≤ ∑ p ∈ assignmentSupport σ, z0 (size p) :=
        z4 fun p _ => z7 hz0 (hsize p)
      _ = z0 (assignmentProduct size σ) := by
        rw [assignmentProduct, xk, qy (fun p _ => (hpos p).ne')]
      _ ≤ z0 D := z7 (by
        rw [assignmentProduct, xk]
        exact xw fun p _ => hpos p) hcut
  calc
    (∏ p, localRow (size p) k (σ p)) =
        ∏ p ∈ assignmentSupport σ, (1 + ((k : ℝ) - 1) / ((size p : ℝ) - 1)) := by
      simp only [assignmentSupport, j1]
      apply zo rfl
      intro p _
      cases σ p <;> simp [localRow]
    _ ≤ ∏ _ ∈ assignmentSupport σ, z1 ((k : ℝ) / (z - 1)) := by
      apply xu
      · intro p _
        exact add_nonneg zero_le_one
          (div_nonneg hk1 (hz1.le.trans (sub_le_sub_right (hsize p) 1)))
      · intro p _
        calc
          _ ≤ 1 + (k : ℝ) / (z - 1) := add_le_add (le_refl 1)
            (div_le_div₀ (z3 k) (sub_le_self _ zero_le_one) hz1
              (sub_le_sub_right (hsize p) 1))
          _ ≤ z1 ((k : ℝ) / (z - 1)) := by
            simpa [add_comm] using zv ((k : ℝ) / (z - 1))
    _ = z1 (((assignmentSupport σ).card : ℝ) * ((k : ℝ) / (z - 1))) := by
      simp [xr]
    _ ≤ _ := by
      apply zg.mpr
      have hcount := (le_div_iff₀ (zq hz)).mpr hlog
      have hbound := mul_le_mul_of_nonneg_right hcount
        (div_nonneg (z3 k) hz1.le)
      calc
        _ ≤ z0 D / z0 z * ((k : ℝ) / (z - 1)) := hbound
        _ = _ := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring

/-- The indicator of the residue class `a` modulo `m`. -/
def residueIndicator (m a n : ℕ) : ℝ := if n % m = a then 1 else 0

/-- The error of counting one congruence class is at most one. -/
theorem residue_count_error_le_one {m a : ℕ} (ha : a < m) (T : ℕ) :
    |(∑ n ∈ zl T, residueIndicator m a n) - (T : ℝ) / m| ≤ 1 := by
  have hlo : ((T / m : ℕ) : ℝ) ≤ (T : ℝ) / m := Nat.cast_div_le
  have hhi : (T : ℝ) / m < ((T / m : ℕ) : ℝ) + 1 := by
    simpa only [k3, qh] using x0 ((T : ℝ) / m)
  have hcount := congrArg (fun n : ℕ => (n : ℝ))
    (ka T (by omega : 0 < m) a)
  simp only [jc, jt, q3 ha,
    x6, Nat.cast_ite, zs, jq] at hcount
  simp only [residueIndicator, ja]
  rw [hcount]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- A residue class has frequency error at most `1 / T` on an interval of length `T`. -/
lemma residue_average_error {m a T : ℕ} (ha : a < m) (hT : 0 < T) :
    |(∑ n ∈ zl T, residueIndicator m a n) / (T : ℝ) - 1 / (m : ℝ)| ≤
      1 / (T : ℝ) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have he : (∑ n ∈ zl T, residueIndicator m a n) / (T : ℝ) - 1 / (m : ℝ) =
      ((∑ n ∈ zl T, residueIndicator m a n) - (T : ℝ) / m) / T := by
    field_simp [ne_of_gt hTr]
  rw [he, abs_div, abs_of_pos hTr]
  exact div_le_div_of_nonneg_right (residue_count_error_le_one ha T) hTr.le

/-- A weighted union bound, stated without a probability-space interface. -/
theorem weighted_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (event : ι → Ω → Prop) [∀ i, DecidablePred (event i)]
    (hw : ∀ t, 0 ≤ w t) :
    (∑ t, w t * if ∃ i, event i t then 1 else 0) ≤
      ∑ i, ∑ t, w t * if event i t then 1 else 0 := by
  classical
  rw [x3]
  apply z4
  intro t _
  by_cases h : ∃ i, event i t
  · obtain ⟨i, hi⟩ := h
    simpa [show ∃ j, event j t from ⟨i, hi⟩, hi] using
      (xo (s := zc)
        (f := fun j => w t * if event j t then 1 else 0)
        (fun j _ => by split_ifs <;> simp [hw]) (xj i))
  · simp [not_exists.mp h]

/-- Independence of two marked coordinates under a product of normalized masses. -/
theorem sum_pair_marked_product {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] (w : Ω → ℝ) (hw : ∑ d, w d = 1)
    (mark : Ω → Prop) [DecidablePred mark] (i j : ι) (hij : i ≠ j) :
    (∑ r : ι → Ω, (∏ ℓ, w (r ℓ)) * if mark (r i) ∧ mark (r j) then 1 else 0) =
      (∑ d, w d * if mark d then 1 else 0) ^ 2 := by
  classical
  calc
    _ = ∏ ℓ, ∑ d, w d * if (ℓ = i ∨ ℓ = j) → mark d then 1 else 0 := by
      rw [q4]
      apply zm rfl
      intro r _
      rw [zn, Finset.prod_boole]
      congr 1
      simp only [xj, forall_true_left, or_imp, forall_and, forall_eq]
    _ = ∏ ℓ ∈ ({i, j} : Finset ι), ∑ d, w d * if mark d then 1 else 0 := by
      rw [← Finset.prod_subset (j0 ({i, j} : Finset ι))]
      · simp [hij, Finset.prod_pair hij]
      · intro ℓ _ hℓ
        simp only [j7, Finset.mem_singleton, not_or] at hℓ
        simp [hℓ.1, hℓ.2, hw]
    _ = _ := by simp [Finset.prod_pair hij, pow_two]

/-- The collision estimate for independently chosen divisors: a common mark
in two coordinates costs at most the square of its one-coordinate mass. -/
theorem product_collision_bound {α Ω : Type*} [Fintype α] [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ d, 0 ≤ w d) (hsum : ∑ d, w d = 1)
    (mark : α → Ω → Prop) [∀ p, DecidablePred (mark p)] (k : ℕ) :
    (∑ r : Fin k → Ω, (∏ i, w (r i)) *
      if ∃ p i j, i ≠ j ∧ mark p (r i) ∧ mark p (r j) then 1 else 0) ≤
        (k : ℝ) ^ 2 * ∑ p, (∑ d, w d * if mark p d then 1 else 0) ^ 2 := by
  classical
  have h := weighted_union_bound
    (fun r : Fin k → Ω => ∏ i, w (r i))
    (fun (x : α × Fin k × Fin k) r =>
      x.2.1 ≠ x.2.2 ∧ mark x.1 (r x.2.1) ∧ mark x.1 (r x.2.2))
    (fun r => Finset.prod_nonneg fun i _ => hw (r i))
  calc
    _ ≤ ∑ p, ∑ i : Fin k, ∑ j : Fin k,
        ∑ r : Fin k → Ω, (∏ ℓ, w (r ℓ)) *
          if i ≠ j ∧ mark p (r i) ∧ mark p (r j) then 1 else 0 := by
      simpa only [Prod.exists, k6] using h
    _ ≤ ∑ p, ∑ _i : Fin k, ∑ _j : Fin k,
        (∑ d, w d * if mark p d then 1 else 0) ^ 2 := by
      apply z4
      intro p _
      apply z4
      intro i _
      apply z4
      intro j _
      by_cases hij : i = j
      · simp [hij, sq_nonneg]
      · simpa only [hij, ne_eq, not_false_eq_true, true_and] using
          (sum_pair_marked_product w hsum (mark p) i j hij).le
    _ = _ := by simp [zj, pow_two, mul_assoc]

/-- Divisors divisible by p are parametrized by the divisors of P/p. -/
theorem sum_divisors_dvd_eq {P p : ℕ} (hP : P ≠ 0) (hp : 0 < p) (hpP : p ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors.filter (fun d => p ∣ d), f d) =
      ∑ e ∈ (P / p).divisors, f (p * e) := by
  symm
  refine Finset.sum_bij (fun e _ => p * e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    exact z2.mpr
      ⟨xe.mpr
        ⟨(ju hpP).mp (zf he), hP⟩,
        dvd_mul_right p e⟩
  · intro e₁ _ e₂ _ h
    exact Nat.mul_left_cancel hp h
  · intro d hd
    obtain ⟨hd, hpd⟩ := z2.mp hd
    refine ⟨d / p, xe.mpr ⟨?_, ?_⟩, kc hpd⟩
    · exact Nat.div_dvd_div hpd (zf hd)
    · intro h
      apply hP
      rw [← kc hpP, h, mul_zero]

/-- Multiplying a nontrivial divisor by a prime decreases the absolute coefficient. -/
theorem abs_coefficient_mul_le {P p e : ℕ} (hP : 1 < P) (hp : 1 ≤ p) (he : 1 < e) :
    |coefficient P (p * e)| ≤ |coefficient P e| := by
  have hpe : e ≤ p * e := by simpa using k9 e hp
  have hpe1 : 1 < p * e := he.trans_le hpe
  rw [abs_of_neg (coefficient_neg hP hpe1), abs_of_neg (coefficient_neg hP he)]
  simp only [coefficient, if_neg (ne_of_gt hpe1), if_neg (ne_of_gt he),
    neg_div, neg_neg]
  apply one_div_le_one_div_of_le
  · exact mul_pos (normalizer_pos hP) (zq (by exact_mod_cast he))
  · exact mul_le_mul_of_nonneg_left
      (z7 (by exact_mod_cast (zero_lt_one.trans he))
        (by exact_mod_cast hpe)) (normalizer_pos hP).le

/-- The absolute coefficient moment at exponent zero equals one. -/
lemma coefficientAbsMoment_zero {P : ℕ} (hP : 1 < P) : coefficientAbsMoment P 0 = 1 := by
  have h := partial_cancellation hP {1}
    (by simpa using zx.mpr (by omega : P ≠ 0)) (by simp)
  simpa [coefficientAbsMoment, coefficient, Finset.sdiff_singleton_eq_erase] using h.symm

/-- The sum of absolute coefficients divided by totients equals two. -/
lemma sum_abs_coefficient_div_totient {P : ℕ} (hP : 1 < P) :
    (∑ d ∈ P.divisors, |coefficient P d| / d.totient) = 2 := by
  rw [← xn _ _ (zx.mpr (by omega : P ≠ 0))]
  have h := coefficientAbsMoment_zero hP
  simp only [coefficientAbsMoment, jj, mul_one] at h
  rw [h]
  norm_num [coefficient]

/-- The incidence bound (3.7), with an explicit constant once |a(p)| ≤ 1. -/
theorem coefficient_prime_incidence {P p : ℕ} (hP : 1 < P) (hsq : Squarefree P)
    (hp : p.Prime) (hpP : p ∣ P) (hcoeff : |coefficient P p| ≤ 1) :
    (∑ d ∈ P.divisors.filter (fun d => p ∣ d), |coefficient P d| / d.totient) ≤
      4 / (p : ℝ) := by
  have hP0 : P ≠ 0 := by omega
  have hpR : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [sum_divisors_dvd_eq hP0 hp.pos hpP]
  calc
    _ ≤ ∑ e ∈ (P / p).divisors,
        (|coefficient P e| / e.totient) / ((p : ℝ) - 1) := by
      apply z4
      intro e he
      have hcop : p.Coprime e := by
        apply hp.coprime_iff_not_dvd.mpr
        intro hpe
        have hpeP := (ju hpP).mp (zf he)
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p ((mul_dvd_mul_left p hpe).trans hpeP)))
      have hcoeff' : |coefficient P (p * e)| ≤ |coefficient P e| := by
        by_cases he1 : e = 1
        · simpa [he1, coefficient] using hcoeff
        · exact abs_coefficient_mul_le hP hp.one_le
            (by have := zr he; omega)
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, q7,
        j3 hp.one_le, zs]
      calc
        _ ≤ |coefficient P e| / (((p : ℝ) - 1) * e.totient) :=
          div_le_div_of_nonneg_right hcoeff' (mul_nonneg hpR.le (z3 _))
        _ = _ := by rw [mul_comm, div_mul_eq_div_div]
    _ = (∑ e ∈ (P / p).divisors, |coefficient P e| / e.totient) /
        ((p : ℝ) - 1) := by rw [xm]
    _ ≤ 2 / ((p : ℝ) - 1) := by
      apply div_le_div_of_nonneg_right _ hpR.le
      calc
        _ ≤ ∑ e ∈ P.divisors, |coefficient P e| / e.totient :=
          z9
            (jm hP0 (Nat.div_dvd_of_dvd hpP))
            (fun _ _ _ => by positivity)
        _ = 2 := sum_abs_coefficient_div_totient hP
    _ ≤ 4 / (p : ℝ) := by
      apply (div_le_div_iff₀ hpR (by exact_mod_cast hp.pos)).mpr
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith

/-- The logarithms of distinct prime divisors sum to at most `log n`. -/
lemma sum_log_prime_divisors_le_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ p ∈ N.primesLE, if p ∣ n then z0 p else 0) ≤ z0 n := by
  have hfilter : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [z2, zk, zd]
    exact ⟨fun h => ⟨h.1.2, h.2, hn.ne'⟩,
      fun h => ⟨⟨(xv hn h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
  rw [← xc, hfilter, ← qy (fun p hp =>
    Nat.cast_ne_zero.mpr (zd.mp hp).1.ne_zero)]
  apply z7
  · exact xw fun p hp =>
      jx.mpr (zd.mp hp).1.pos
  · rw [← xk]
    exact_mod_cast xv hn (jo n)

/-- An elementary upper bound for the logarithmically weighted prime harmonic sum. -/
theorem sum_prime_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, z0 p / p) ≤ z0 N + z0 4 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcount (p : ℕ) (_hp : p ∈ N.primesLE) :
      (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
    simpa only [k3, qh] using
      (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
  have hsum : (∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * z0 p) ≤
      (N : ℝ) * z0 N := by
    calc
      _ = ∑ p ∈ N.primesLE, ∑ n ∈ zl N,
          if p ∣ n + 1 then z0 p else 0 := by
        apply zm rfl
        intro p _
        rw [← Nat.card_multiples N p, ← ja]
        simp only [qb, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ zl N, ∑ p ∈ N.primesLE,
          if p ∣ n + 1 then z0 p else 0 := x3
      _ ≤ ∑ n ∈ zl N, z0 N := by
        apply z4
        intro n hn
        have hnN : n + 1 ≤ N := by simpa using xs.mp hn
        exact (sum_log_prime_divisors_le_log (by omega : 0 < n + 1) hnN).trans
          (z7 (by positivity) (by exact_mod_cast hnN))
      _ = (N : ℝ) * z0 N := by simp
  have hlower : (N : ℝ) * (∑ p ∈ N.primesLE, z0 p / p) -
      Chebyshev.theta N ≤ (N : ℝ) * z0 N := by
    apply le_trans _ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, zj, ← zu]
    apply z4
    intro p hp
    have h := mul_le_mul_of_nonneg_right (hcount p hp)
      (zk.mp hp).2.log_pos.le
    calc
      (N : ℝ) * (z0 p / p) - z0 p =
        ((N : ℝ) / p - 1) * z0 p := by ring
      _ ≤ _ := h
  have htheta := Chebyshev.theta_le_log4_mul_x hNr.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  nlinarith

/-- The finite Euler product over primes at most N. -/
def eulerProduct (N : ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹

/-- The multiplicative weight `n ↦ n ^ (-σ)`. -/
def natPowerHom (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' a b := by
    simp only [q7]
    exact Real.mul_rpow (z3 _) (z3 _)

/-- The weighted sum over smooth numbers is bounded by the finite Euler product. -/
lemma sum_smooth_le_eulerProduct {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (∑ n ∈ S, (n : ℝ) ^ (-σ)) ≤ eulerProduct N σ := by
  classical
  have hprime {p : ℕ} (hp : p.Prime) : ‖natPowerHom σ p‖ < 1 := by
    change ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (zi (z3 p) _)]
    exact za
      (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)
  have hsum :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := natPowerHom σ) hprime (N + 1)).2
  rw [← Finset.sum_subtype_of_mem _ hS]
  exact sum_le_hasSum _ (fun n _ => zi (z3 _) _) hsum

/-- The lower half of the weak Mertens product estimate. -/
theorem log_le_eulerProduct_one (N : ℕ) : z0 N ≤ eulerProduct N 1 := by
  have h := sum_smooth_le_eulerProduct (N := N) (by norm_num : (0 : ℝ) < 1)
    (x2 1 N) (fun n hn => jh
      (by have := xd.mp hn; omega)
      (by have := xd.mp hn; omega))
  have hlog := log_le_harmonic_floor (N : ℝ) (z3 _)
  rw [qh, harmonic_eq_sum_Icc] at hlog
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlog
  simp only [q0] at h
  exact hlog.trans h

/-- The elementary zeta-function bound obtained by integrating t^(-σ). -/
theorem tsum_succ_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hexp : -σ < -1 := neg_lt_neg hσ
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici 1) := by
    intro x hx y _ hxy
    exact jg (zero_lt_one.trans_le hx) hxy (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt hexp (by norm_num))
    (fun x hx => zi (le_of_lt (lt_trans (by norm_num) hx)) _)
  rw [integral_Ioi_rpow_of_lt hexp (by norm_num), zs, qx,
    show -σ + 1 = -(σ - 1) by ring, neg_div_neg_eq] at htail
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
    simpa only [x6, zs] using
      (summable_nat_add_iff 1).mpr (jz.mpr hexp)
  rw [hs.tsum_eq_zero_add]
  simp only [jq, zero_add, qx]
  apply add_le_add le_rfl
  simpa only [x6, zs] using htail

/-- For `σ > 1`, the finite Euler product is at most `1 + 1 / (σ - 1)`. -/
lemma eulerProduct_le_zeta_bound {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    eulerProduct N σ ≤ 1 + 1 / (σ - 1) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    jz.mpr (by linarith)
  have ht := Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-σ))
    ((N + 1).smoothNumbers) (fun n => zi (z3 _) _) hs
  have hseries := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := natPowerHom σ) (fun {p} hp => by
      change ‖(p : ℝ) ^ (-σ)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (zi (z3 _) _)]
      exact za (by exact_mod_cast hp.one_lt)
        (by linarith)) (N + 1)).2
  change HasSum (fun n : (N + 1).smoothNumbers => (n.val : ℝ) ^ (-σ))
    (eulerProduct N σ) at hseries
  rw [hseries.tsum_eq] at ht
  rw [hs.tsum_eq_zero_add, jq, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add] at ht
  simp only [x6, zs] at ht
  exact ht.trans (tsum_succ_rpow_le hσ)

/-- Compare an Euler factor at exponent one with its shift by `r`. -/
lemma euler_factor_comparison {p r : ℝ} (hp : 2 ≤ p) (hr : 0 ≤ r) :
    (1 - p ^ (-(1 : ℝ)))⁻¹ ≤
      (1 - p ^ (-(1 + r)))⁻¹ * z1 (2 * r * z0 p / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hden : 0 < 1 - p ^ (-(1 + r)) := sub_pos.mpr
    (za hp1 (by linarith))
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  have hlog : 0 ≤ r * z0 p := mul_nonneg hr (zq hp1).le
  have hpow : 1 - p ^ (-r) ≤ r * z0 p := by
    rw [zp hp0]
    have h := zv (z0 p * -r)
    nlinarith
  rw [q0, ← div_eq_inv_mul]
  apply (le_div_iff₀ hden).mpr
  rw [← div_eq_inv_mul]
  calc
    (1 - p ^ (-(1 + r))) / (1 - p⁻¹) =
        1 + (1 - p ^ (-r)) / (p - 1) := by
      rw [neg_add, qw hp0, q0]
      field_simp
      ring
    _ ≤ 1 + (r * z0 p) / (p - 1) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hpow hpm.le)
    _ ≤ 1 + 2 * r * z0 p / p := by
      apply add_le_add le_rfl
      apply (div_le_div_iff₀ hpm hp0).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) hlog]
    _ ≤ z1 (2 * r * z0 p / p) := by
      simpa [add_comm] using zv (2 * r * z0 p / p)

/-- Moving the Euler product to the right of its pole has bounded cost. -/
theorem eulerProduct_comparison (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    eulerProduct N 1 ≤ eulerProduct N (1 + r) *
      z1 (2 * r * ∑ p ∈ N.primesLE, z0 p / p) := by
  unfold eulerProduct
  calc
    _ ≤ ∏ p ∈ N.primesLE,
        (1 - (p : ℝ) ^ (-(1 + r)))⁻¹ * z1 (2 * r * z0 p / p) := by
      apply xu
      · intro p hp
        apply inv_nonneg.mpr
        apply sub_nonneg.mpr
        exact (za
          (by exact_mod_cast (zk.mp hp).2.one_lt)
          (by norm_num : -(1 : ℝ) < 0)).le
      · intro p hp
        exact euler_factor_comparison
          (by exact_mod_cast (zk.mp hp).2.two_le) hr
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [zn, ← Real.exp_sum, ← zj]

/-- An explicit weak Mertens upper bound, sufficient throughout the proof. -/
theorem eulerProduct_one_le {N : ℕ} (hN : 2 ≤ N) :
    eulerProduct N 1 ≤ z1 6 * (1 + z0 N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < z0 N := zq (by linarith)
  have hlog4 : z0 4 ≤ 2 * z0 N := by
    simpa only [j2, qa] using
      z7 (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith)
  have hsum : (∑ p ∈ N.primesLE, z0 p / p) ≤ 3 * z0 N := by
    linarith [sum_prime_log_div_le (by omega : 1 ≤ N)]
  have hcost : 2 * (z0 N)⁻¹ * (∑ p ∈ N.primesLE, z0 p / p) ≤ 6 := by
    calc
      _ ≤ 2 * (z0 N)⁻¹ * (3 * z0 N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 6 := by field_simp; norm_num
  have hzeta : eulerProduct N (1 + (z0 N)⁻¹) ≤ 1 + z0 N := by
    simpa using eulerProduct_le_zeta_bound
      (lt_add_of_pos_right 1 (inv_pos.mpr hlog)) N
  calc
    _ ≤ eulerProduct N (1 + (z0 N)⁻¹) *
        z1 (2 * (z0 N)⁻¹ * ∑ p ∈ N.primesLE, z0 p / p) :=
      eulerProduct_comparison N (inv_nonneg.mpr hlog.le)
    _ ≤ (1 + z0 N) * z1 6 :=
      mul_le_mul hzeta (zg.mpr hcost) (xa _) (by positivity)
    _ = _ := mul_comm _ _

/-- The power moment of divisors weighted by reciprocal totients. -/
def divisorEulerMoment (P : ℕ) (γ : ℝ) : ℝ :=
  ∑ d ∈ P.divisors, (d : ℝ) ^ γ / d.totient

/-- Factor the divisor Euler moment of a product of distinct primes. -/
lemma divisorEulerMoment_primeProduct (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) (γ : ℝ) :
    divisorEulerMoment (∏ p ∈ ps, p) γ =
      ∏ p ∈ ps, (1 + (p : ℝ) ^ γ / ((p : ℝ) - 1)) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n => (n : ℝ) ^ γ / n.totient, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · simp [f]
    · intro a b hab
      change ((a * b : ℕ) : ℝ) ^ γ / ((a * b).totient : ℝ) =
        ((a : ℝ) ^ γ / a.totient) * ((b : ℝ) ^ γ / b.totient)
      rw [Nat.totient_mul hab, q7, q7,
        Real.mul_rpow (z3 _) (z3 _)]
      exact (div_mul_div_comm _ _ _ _).symm
  have hsq : Squarefree (∏ p ∈ ps, p) :=
    qn
      (fun p hp q hq hpq => qe.mp
        ((qd (hps p hp) (hps q hq)).mpr hpq))
      (fun p hp => (hps p hp).squarefree)
  have h := hf.prodPrimeFactors_one_add_of_squarefree hsq
  rw [k2 hps] at h
  calc
    _ = ∏ p ∈ ps, (1 + f p) := h.symm
    _ = _ := by
      apply zo rfl
      intro p hp
      change 1 + (p : ℝ) ^ γ / p.totient = _
      rw [Nat.totient_prime (hps p hp), j3 (hps p hp).one_le, zs]

/-- The finite Euler product is positive at every positive exponent. -/
lemma eulerProduct_pos (N : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < eulerProduct N σ := by
  apply xw
  intro p hp
  exact inv_pos.mpr (sub_pos.mpr (za
    (by exact_mod_cast (zk.mp hp).2.one_lt) (by linarith)))

/-- The finite Euler product decreases as its positive exponent increases. -/
lemma eulerProduct_antitone (N : ℕ) {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) :
    eulerProduct N τ ≤ eulerProduct N σ := by
  apply xu
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (za
      (by exact_mod_cast (zk.mp hp).2.one_lt) (by linarith)).le)
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (zk.mp hp).2.one_lt
    have hden : 0 < 1 - (p : ℝ) ^ (-σ) :=
      sub_pos.mpr (za hp1 (by linarith))
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le hden
    have h := q2 hp1.le (show -τ ≤ -σ by linarith)
    linarith

/-- Primes in the interval `(Z, Y]`. -/
def auxiliaryPrimes (Z Y : ℕ) : Finset ℕ := Y.primesLE \ Z.primesLE

/-- The product of primes in the interval `(Z, Y]`. -/
def auxiliaryProduct (Z Y : ℕ) : ℕ := ∏ p ∈ auxiliaryPrimes Z Y, p

/-- Every auxiliary prime is prime. -/
lemma auxiliaryPrimes_prime {Z Y p : ℕ} (hp : p ∈ auxiliaryPrimes Z Y) : p.Prime :=
  (zk.mp (jb.mp hp).1).2

/-- Membership in the auxiliary primes means primality and `Z < p ≤ Y`. -/
lemma mem_auxiliaryPrimes {Z Y p : ℕ} :
    p ∈ auxiliaryPrimes Z Y ↔ p.Prime ∧ Z < p ∧ p ≤ Y := by
  simp only [auxiliaryPrimes, jb, zk, not_and_or, not_le]
  tauto

/-- The auxiliary prime product is squarefree. -/
lemma auxiliaryProduct_squarefree (Z Y : ℕ) : Squarefree (auxiliaryProduct Z Y) := by
  exact qn
    (fun p hp q hq hpq => qe.mp
      ((qd (auxiliaryPrimes_prime hp) (auxiliaryPrimes_prime hq)).mpr hpq))
    (fun p hp => (auxiliaryPrimes_prime hp).squarefree)

/-- The auxiliary prime product is positive. -/
lemma auxiliaryProduct_pos (Z Y : ℕ) : 0 < auxiliaryProduct Z Y :=
  xw (fun _ hp => (auxiliaryPrimes_prime hp).pos)

/-- Split the Euler product at the lower cutoff `Z`. -/
lemma auxiliary_euler_factorization {Z Y : ℕ} (hZY : Z ≤ Y) (σ : ℝ) :
    (∏ p ∈ auxiliaryPrimes Z Y, (1 - (p : ℝ) ^ (-σ))⁻¹) * eulerProduct Z σ =
      eulerProduct Y σ := Finset.prod_sdiff (Nat.primesLE_mono hZY)

/-- A squarefree Euler factor dominates the corresponding shifted geometric factor. -/
lemma squarefree_euler_factor_ge {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    (1 - p ^ (-(1 + t)))⁻¹ ≤ 1 + p ^ (-t) / (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow : p ^ (-t) < 1 :=
    za hp (neg_neg_of_pos ht)
  have hden : 0 < 1 - p ^ (-(1 + t)) := sub_pos.mpr
    (za hp (by linarith))
  rw [← one_div, div_le_iff₀ hden, neg_add, qw hp0, q0]
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  field_simp
  nlinarith [mul_nonneg (zi hp0.le (-t)) (sub_nonneg.mpr hpow.le)]

/-- A lower bound for the squarefree-divisor Euler product by a usual Euler product. -/
theorem divisorEulerMoment_ge_eulerProduct {Z Y : ℕ} (hZY : Z ≤ Y) {t : ℝ} (ht : 0 < t) :
    eulerProduct Y (1 + t) ≤
      divisorEulerMoment (auxiliaryProduct Z Y) (-t) * eulerProduct Z (1 + t) := by
  classical
  rw [← auxiliary_euler_factorization hZY (1 + t)]
  apply mul_le_mul_of_nonneg_right _ (eulerProduct_pos Z (by linarith)).le
  rw [auxiliaryProduct, divisorEulerMoment_primeProduct _
    (fun _ hp => auxiliaryPrimes_prime hp)]
  apply xu
  · intro p hp
    exact (inv_pos.mpr (sub_pos.mpr (za
      (by exact_mod_cast (auxiliaryPrimes_prime hp).one_lt) (by linarith)))).le
  · intro p hp
    exact squarefree_euler_factor_ge
      (by exact_mod_cast (auxiliaryPrimes_prime hp).one_lt) ht

/-- Bound the Euler product below by an integral of a negative power. -/
lemma eulerProduct_ge_power_integral (Y : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 - ((Y : ℝ) + 1) ^ (-t)) / t ≤ eulerProduct Y (1 + t) := by
  calc
    _ = ∫ x : ℝ in 1..(Y : ℝ) + 1, x ^ (-(1 + t)) := by
      rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
      · rw [show -(1 + t) + 1 = -t by ring, qx]
        ring
      · rw [Set.uIcc_of_le (le_add_of_nonneg_left (z3 Y))]
        norm_num
    _ ≤ ∑ n ∈ ke 1 (Y + 1), (n : ℝ) ^ (-(1 + t)) := by
      simpa only [x6, zs] using
        AntitoneOn.integral_le_sum_Ico (a := 1) (b := Y + 1)
          (f := fun x : ℝ => x ^ (-(1 + t))) (by omega) (by
            intro x hx y _ hxy
            exact jg
              (lt_of_lt_of_le (by norm_num) hx.1) hxy (by linarith))
    _ ≤ _ := sum_smooth_le_eulerProduct (by linarith)
      (ke 1 (Y + 1)) (fun n hn => jh
        (by have := Finset.mem_Ico.mp hn; omega) (Finset.mem_Ico.mp hn).2)

/-- The Euler product at `1 + t` is at least `1 / (2 * t)` when `t * log (Y + 1) ≥ 1`. -/
lemma eulerProduct_ge_one_div_two_mul (Y : ℕ) {t : ℝ} (ht : 0 < t)
    (hscale : 1 ≤ t * z0 ((Y : ℝ) + 1)) :
    1 / (2 * t) ≤ eulerProduct Y (1 + t) := by
  have hpow : ((Y : ℝ) + 1) ^ (-t) ≤ 1 / 2 := by
    rw [zp (by positivity),
      show z0 ((Y : ℝ) + 1) * -t = -(t * z0 ((Y : ℝ) + 1)) by ring,
      Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [zv (t * z0 ((Y : ℝ) + 1))])
  calc
    1 / (2 * t) = (1 / 2) / t := by ring
    _ ≤ (1 - ((Y : ℝ) + 1) ^ (-t)) / t :=
      div_le_div_of_nonneg_right (by linarith) ht.le
    _ ≤ eulerProduct Y (1 + t) := eulerProduct_ge_power_integral Y ht

/-- The divisor Euler moment is nonnegative. -/
lemma divisorEulerMoment_nonneg (P : ℕ) (γ : ℝ) : 0 ≤ divisorEulerMoment P γ :=
  j6 (fun _d _ => div_nonneg (zi (z3 _) _)
    (z3 _))

/-- The lower bound whose integral supplies a positive normalization B. -/
theorem divisorEulerMoment_lower {Z Y : ℕ} (hZY : Z ≤ Y) {t A : ℝ}
    (ht : 0 < t) (hA : 0 < A) (hZA : eulerProduct Z 1 ≤ A)
    (hscale : 1 ≤ t * z0 ((Y : ℝ) + 1)) :
    1 / (2 * t * A) ≤ divisorEulerMoment (auxiliaryProduct Z Y) (-t) := by
  have hZ := (eulerProduct_antitone Z (by norm_num : (0 : ℝ) < 1)
    (by linarith : 1 ≤ 1 + t)).trans hZA
  have h := (eulerProduct_ge_one_div_two_mul Y ht hscale).trans
    ((divisorEulerMoment_ge_eulerProduct hZY ht).trans
      (mul_le_mul_of_nonneg_left hZ (divisorEulerMoment_nonneg _ _)))
  calc
    1 / (2 * t * A) = (1 / (2 * t)) / A := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ divisorEulerMoment (auxiliaryProduct Z Y) (-t) := (div_le_iff₀ hA).mpr h

/-- The negatively tilted divisor Euler moment is continuous. -/
lemma continuous_divisorEulerMoment (P : ℕ) :
    Continuous (fun t : ℝ => divisorEulerMoment P (-t)) := by
  unfold divisorEulerMoment
  apply continuous_finsetSum
  intro d hd
  have hdpos : 0 < (d : ℝ) := jx.mpr (zr hd)
  simp only [zp hdpos]
  fun_prop

/-- An exponential decay integral starting at a nonnegative point is at most `1 / L`. -/
lemma integral_exp_decay_le {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (b : ℝ) :
    (∫ t : ℝ in a..b, z1 (-L * t)) ≤ 1 / L := by
  rw [intervalIntegral.integral_comp_mul_left z1 (neg_ne_zero.mpr hL.ne'),
    integral_exp, smul_eq_mul, inv_neg, neg_mul, ← mul_neg, neg_sub, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (xa _)).trans
      (Real.exp_le_one_iff.mpr (by nlinarith))) hL.le

/-- The normalizer dominates every positive-half-line integral of U_(-t)-1. -/
theorem normalizer_integral_le {P : ℕ} (hP : P ≠ 0) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (∫ t : ℝ in a..b, divisorEulerMoment P (-t) - 1) ≤ normalizer P := by
  have hsum (t : ℝ) : divisorEulerMoment P (-t) - 1 =
      ∑ d ∈ P.divisors.erase 1, (d : ℝ) ^ (-t) / d.totient := by
    rw [divisorEulerMoment,
      ← xn _ _ (zx.mpr hP)]
    simp
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum]
  · unfold normalizer
    apply z4
    intro d hd
    have hd1 : (1 : ℝ) < d := by
      exact_mod_cast one_lt_of_mem_divisors_erase_one hd
    have hlog : 0 < z0 d := zq hd1
    simp_rw [zp (zero_lt_one.trans hd1), mul_neg,
      ← neg_mul]
    rw [intervalIntegral.integral_div]
    calc
      (∫ t : ℝ in a..b, z1 (-z0 d * t)) / (d.totient : ℝ) ≤
          (1 / z0 d) / (d.totient : ℝ) :=
        div_le_div_of_nonneg_right (integral_exp_decay_le hlog ha b) (z3 _)
      _ = 1 / ((d.totient : ℝ) * z0 d) := by ring
  · intro d hd
    have hdpos : 0 < (d : ℝ) :=
      jx.mpr (zr (jv hd))
    apply Continuous.intervalIntegrable
    simp_rw [zp hdpos]
    fun_prop

/-- Integrating the lower Euler-product bound gives a completely finite
lower bound for B; no sieve asymptotic is assumed. -/
theorem normalizer_lower_integral {Z Y : ℕ} (hZY : Z ≤ Y) {A a b : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) (hZA : eulerProduct Z 1 ≤ A)
    (hscale : 1 ≤ a * z0 ((Y : ℝ) + 1)) :
    (z0 b - z0 a) / (2 * A) - (b - a) ≤ normalizer (auxiliaryProduct Z Y) := by
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => ha.trans_le ht.1
  have hinv : IntervalIntegrable (fun t : ℝ => 1 / t) MeasureTheory.volume a b :=
    (continuousOn_const.div continuousOn_id (fun t ht => (hpos t ht).ne')).intervalIntegrable
  calc
    _ = ∫ t : ℝ in a..b, (1 / t) / (2 * A) - 1 := by
      rw [intervalIntegral.integral_sub (hinv.div_const _) intervalIntegrable_const,
        intervalIntegral.integral_div, integral_one_div (by
          intro ht
          exact (hpos 0 ht).false),
        xy (ha.trans_le hab).ne' ha.ne']
      simp
    _ ≤ ∫ t : ℝ in a..b, divisorEulerMoment (auxiliaryProduct Z Y) (-t) - 1 := by
      apply intervalIntegral.integral_mono_on hab
        ((hinv.div_const _).sub intervalIntegrable_const)
        (((continuous_divisorEulerMoment _).sub continuous_const).intervalIntegrable a b)
      intro t ht
      have htpos := ha.trans_le ht.1
      have htscale : 1 ≤ t * z0 ((Y : ℝ) + 1) :=
        hscale.trans (mul_le_mul_of_nonneg_right ht.1
          (qr (le_add_of_nonneg_left (z3 Y))))
      calc
        (1 / t) / (2 * A) - 1 = 1 / (2 * t * A) - 1 := by ring
        _ ≤ _ := sub_le_sub_right (divisorEulerMoment_lower hZY htpos hA hZA htscale) 1
    _ ≤ normalizer (auxiliaryProduct Z Y) :=
      normalizer_integral_le (auxiliaryProduct_pos Z Y).ne' ha.le b

/-- A logarithmic lower bound for the auxiliary normalizer. -/
lemma normalizer_lower_bound {Z Y : ℕ} (hZY : Z ≤ Y) {A : ℝ}
    (hA : 0 < A) (hZA : eulerProduct Z 1 ≤ A)
    (hAY : A ≤ z0 ((Y : ℝ) + 1)) :
    z0 (z0 ((Y : ℝ) + 1)) - z0 A - 2 ≤
      2 * A * normalizer (auxiliaryProduct Z Y) := by
  have hlog : 0 < z0 ((Y : ℝ) + 1) := hA.trans_le hAY
  have h := normalizer_lower_integral hZY hA (one_div_pos.mpr hlog)
    (one_div_le_one_div_of_le hA hAY) hZA
    (by rw [one_div_mul_cancel hlog.ne'])
  simp only [one_div, Real.log_inv] at h
  have hmul := (div_le_iff₀ (show 0 < 2 * A by positivity)).mp
    (sub_le_iff_le_add.mp h)
  nlinarith [mul_inv_cancel₀ hA.ne',
    mul_nonneg hA.le (inv_nonneg.mpr hlog.le)]

/-- A nontrivial coefficient has absolute value `1 / (normalizer P * log d)`. -/
lemma abs_coefficient_eq {P d : ℕ} (hP : 1 < P) (hd : 1 < d) :
    |coefficient P d| = 1 / (normalizer P * z0 d) := by
  rw [abs_of_neg (coefficient_neg hP hd), coefficient, if_neg (ne_of_gt hd)]
  ring

/-- Splitting at Y gives the tilted absolute-moment bound in (3.6). -/
theorem coefficientAbsMoment_le {P Y : ℕ} (hP : 1 < P) (hY : 1 < Y)
    {γ E : ℝ} (hγ : 0 ≤ γ) (hYE : (Y : ℝ) ^ γ ≤ E) :
    coefficientAbsMoment P γ ≤ E + divisorEulerMoment P γ / (normalizer P * z0 Y) := by
  have hB : 0 < normalizer P := normalizer_pos hP
  have hlogY : 0 < z0 (Y : ℝ) := zq (by exact_mod_cast hY)
  have hden : 0 < normalizer P * z0 Y := mul_pos hB hlogY
  have hE : 0 ≤ E := (zi (z3 _) _).trans hYE
  have hpoint (d : ℕ) (hd : d ∈ P.divisors.erase 1) :
      |coefficient P d| * (d : ℝ) ^ γ / d.totient ≤
        E * (|coefficient P d| / d.totient) +
          (1 / (normalizer P * z0 Y)) * ((d : ℝ) ^ γ / d.totient) := by
    have hd1 := one_lt_of_mem_divisors_erase_one hd
    have hf : 0 ≤ |coefficient P d| / (d.totient : ℝ) :=
      div_nonneg (abs_nonneg _) (z3 _)
    have hg : 0 ≤ (d : ℝ) ^ γ / d.totient :=
      div_nonneg (zi (z3 _) _) (z3 _)
    by_cases hdY : d ≤ Y
    · have hpow : (d : ℝ) ^ γ ≤ E :=
        (j4 (z3 _) (by exact_mod_cast hdY) hγ).trans hYE
      calc
        _ = (|coefficient P d| / d.totient) * (d : ℝ) ^ γ := by ring
        _ ≤ (|coefficient P d| / d.totient) * E := mul_le_mul_of_nonneg_left hpow hf
        _ ≤ _ := by nlinarith [mul_nonneg (one_div_nonneg.mpr hden.le) hg]
    · have hac : |coefficient P d| ≤ 1 / (normalizer P * z0 Y) := by
        rw [abs_coefficient_eq hP hd1]
        apply one_div_le_one_div_of_le hden
        exact mul_le_mul_of_nonneg_left
          (z7 (by exact_mod_cast (by omega : 0 < Y))
            (by exact_mod_cast (by omega : Y ≤ d))) hB.le
      calc
        _ = |coefficient P d| * ((d : ℝ) ^ γ / d.totient) := by ring
        _ ≤ (1 / (normalizer P * z0 Y)) * ((d : ℝ) ^ γ / d.totient) :=
          mul_le_mul_of_nonneg_right hac hg
        _ ≤ _ := by nlinarith [mul_nonneg hE hf]
  have hsmall : (∑ d ∈ P.divisors.erase 1, |coefficient P d| / d.totient) = 1 := by
    simpa [coefficientAbsMoment] using coefficientAbsMoment_zero hP
  have hlarge : (∑ d ∈ P.divisors.erase 1, (d : ℝ) ^ γ / d.totient) ≤ divisorEulerMoment P γ :=
    z9 (Finset.erase_subset _ _)
      (fun d _ _ => div_nonneg (zi (z3 _) _) (z3 _))
  calc
    coefficientAbsMoment P γ ≤ ∑ d ∈ P.divisors.erase 1,
        (E * (|coefficient P d| / d.totient) +
          (1 / (normalizer P * z0 Y)) * ((d : ℝ) ^ γ / d.totient)) :=
      z4 hpoint
    _ = E + (1 / (normalizer P * z0 Y)) *
        ∑ d ∈ P.divisors.erase 1, (d : ℝ) ^ γ / d.totient := by
      rw [zz, ← zj, ← zj, hsmall, mul_one]
    _ ≤ E + (1 / (normalizer P * z0 Y)) * divisorEulerMoment P γ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hlarge (one_div_nonneg.mpr hden.le))
    _ = E + divisorEulerMoment P γ / (normalizer P * z0 Y) := by ring

/-- At exponent zero, the auxiliary divisor moment is an Euler-product ratio. -/
lemma divisorEulerMoment_zero_factorization {Z Y : ℕ} (hZY : Z ≤ Y) :
    divisorEulerMoment (auxiliaryProduct Z Y) 0 * eulerProduct Z 1 = eulerProduct Y 1 := by
  rw [auxiliaryProduct, divisorEulerMoment_primeProduct _
    (fun _ hp => auxiliaryPrimes_prime hp)]
  convert auxiliary_euler_factorization hZY (1 : ℝ) using 2
  apply zo rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by
    exact_mod_cast (auxiliaryPrimes_prime hp).ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (auxiliaryPrimes_prime hp).ne_one)
  simp only [jj, q0]
  field_simp
  ring

/-- Bound the auxiliary zero moment by a ratio of logarithms. -/
lemma divisorEulerMoment_zero_le {Z Y : ℕ} (hZY : Z ≤ Y) (hZ : 2 ≤ Z) :
    divisorEulerMoment (auxiliaryProduct Z Y) 0 ≤
      z1 6 * (1 + z0 Y) / z0 Z := by
  have hlog : 0 < z0 (Z : ℝ) := zq (by exact_mod_cast (by omega : 1 < Z))
  apply (le_div_iff₀ hlog).mpr
  calc
    _ ≤ divisorEulerMoment (auxiliaryProduct Z Y) 0 * eulerProduct Z 1 :=
      mul_le_mul_of_nonneg_left (log_le_eulerProduct_one Z) (divisorEulerMoment_nonneg _ _)
    _ = eulerProduct Y 1 := divisorEulerMoment_zero_factorization hZY
    _ ≤ z1 6 * (1 + z0 Y) := eulerProduct_one_le (hZ.trans hZY)

/-- An exponential bound for tilting a squarefree Euler factor. -/
lemma squarefree_euler_factor_tilt {p γ E : ℝ} (hp : 1 < p)
    (hγ : 0 ≤ γ) (hpE : p ^ γ ≤ E) :
    1 + p ^ γ / (p - 1) ≤
      (1 + 1 / (p - 1)) * z1 (E * γ * z0 p / p) := by
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - 1 := by linarith
  have hlog : 0 ≤ z0 p := (zq hp).le
  have hdiff : p ^ γ - 1 ≤ E * γ * z0 p := by
    have h := rpow_sub_one_le (γ := γ) hp0
    have hmul := mul_le_mul_of_nonneg_right hpE (mul_nonneg hγ hlog)
    nlinarith
  have hexp : 1 + (p ^ γ - 1) / p ≤ z1 (E * γ * z0 p / p) := by
    calc
      _ ≤ 1 + E * γ * z0 p / p :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hdiff hp0.le)
      _ ≤ _ := by simpa only [add_comm] using zv (E * γ * z0 p / p)
  have he : 1 + p ^ γ / (p - 1) = (1 + 1 / (p - 1)) * (1 + (p ^ γ - 1) / p) := by
    field_simp [ne_of_gt hp0, ne_of_gt hpm]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Tilting a squarefree divisor moment costs an exponential factor. -/
lemma divisorEulerMoment_tilt (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime)
    {γ E : ℝ} (hγ : 0 ≤ γ) (hE : ∀ p ∈ ps, (p : ℝ) ^ γ ≤ E) :
    divisorEulerMoment (∏ p ∈ ps, p) γ ≤
      divisorEulerMoment (∏ p ∈ ps, p) 0 *
        z1 (E * γ * ∑ p ∈ ps, z0 p / p) := by
  have h := xu (s := ps)
    (f := fun p : ℕ => 1 + (p : ℝ) ^ γ / ((p : ℝ) - 1))
    (g := fun p : ℕ => (1 + 1 / ((p : ℝ) - 1)) * z1 (E * γ * z0 p / p))
    (fun p hp => by
      have hpm : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (hps p hp).one_lt)
      positivity)
    (fun p hp => squarefree_euler_factor_tilt (by exact_mod_cast (hps p hp).one_lt) hγ (hE p hp))
  rw [zn, ← Real.exp_sum] at h
  have he : (∑ p ∈ ps, E * γ * z0 p / p) = E * γ * ∑ p ∈ ps, z0 p / p := by
    rw [zj]
    apply zm rfl
    intro p _
    ring
  simpa only [divisorEulerMoment_primeProduct ps hps, jj, he] using h

/-- Uniformly bound the cost of tilting the auxiliary divisor moment. -/
lemma auxiliary_divisorEulerMoment_tilt {Z Y : ℕ} (hY : 2 ≤ Y)
    {γ : ℝ} (hγ : 0 ≤ γ) (hscale : γ * z0 Y ≤ 2) :
    divisorEulerMoment (auxiliaryProduct Z Y) γ ≤
      divisorEulerMoment (auxiliaryProduct Z Y) 0 * z1 (6 * z1 2) := by
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hYE : (Y : ℝ) ^ γ ≤ z1 2 := by
    rw [zp (by linarith)]
    exact zg.mpr (by linarith [hscale])
  have hlog4 : z0 4 ≤ 2 * z0 Y := by
    simpa only [j2, qa] using
      z7 (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ (Y : ℝ) ^ 2 by nlinarith)
  have hsum : (∑ p ∈ auxiliaryPrimes Z Y, z0 p / p) ≤ 3 * z0 Y := by
    calc
      _ ≤ ∑ p ∈ Y.primesLE, z0 p / p :=
        z9 (Finset.sdiff_subset)
          (fun p hp _ => div_nonneg (zk.mp hp).2.log_pos.le
            (z3 p))
      _ ≤ 3 * z0 Y := by
        linarith [sum_prime_log_div_le (by omega : 1 ≤ Y)]
  have hcost : γ * (∑ p ∈ auxiliaryPrimes Z Y, z0 p / p) ≤ 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hsum hγ]
  calc
    _ ≤ divisorEulerMoment (auxiliaryProduct Z Y) 0 *
        z1 (z1 2 * γ * ∑ p ∈ auxiliaryPrimes Z Y, z0 p / p) :=
      divisorEulerMoment_tilt (auxiliaryPrimes Z Y) (fun _ hp => auxiliaryPrimes_prime hp)
        hγ (fun p hp => (j4 (z3 p)
          (by exact_mod_cast (mem_auxiliaryPrimes.mp hp).2.2) hγ).trans hYE)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (zg.mpr (by
        nlinarith [mul_le_mul_of_nonneg_left hcost (xa 2)]))
      (divisorEulerMoment_nonneg _ _)

/-- Every prime divisor of the auxiliary product is an auxiliary prime. -/
lemma prime_dvd_auxiliaryProduct {Z Y p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ auxiliaryProduct Z Y) : p ∈ auxiliaryPrimes Z Y := by
  obtain ⟨q, hq, hpq⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp hdvd
  exact ((Nat.prime_dvd_prime_iff_eq hp (auxiliaryPrimes_prime hq)).mp hpq).symm ▸ hq

/-- Every nontrivial auxiliary divisor exceeds the lower cutoff `Z`. -/
lemma auxiliary_divisor_gt {Z Y d : ℕ} (hd : d ∈ (auxiliaryProduct Z Y).divisors.erase 1) :
    Z < d := by
  obtain ⟨hd1, hd⟩ := ql.mp hd
  obtain ⟨p, hp, hpd⟩ := jr hd1
  have hpP := prime_dvd_auxiliaryProduct hp (hpd.trans (xe.mp hd).1)
  exact (mem_auxiliaryPrimes.mp hpP).2.1.trans_le
    (xv (zr hd) hpd)

/-- A normalizer lower bound makes every auxiliary coefficient at most one in magnitude. -/
lemma auxiliary_coefficient_le_one {Z Y : ℕ} (hP : 1 < auxiliaryProduct Z Y)
    (hZ : 1 < Z) (hB : 1 ≤ normalizer (auxiliaryProduct Z Y) * z0 Z)
    {d : ℕ} (hd : d ∈ (auxiliaryProduct Z Y).divisors) :
    |coefficient (auxiliaryProduct Z Y) d| ≤ 1 := by
  by_cases hd1 : d = 1
  · simp [hd1, coefficient]
  have hZd := auxiliary_divisor_gt (ql.mpr ⟨hd1, hd⟩)
  rw [abs_coefficient_eq hP (hZ.trans hZd)]
  have hden : 1 ≤ normalizer (auxiliaryProduct Z Y) * z0 d :=
    hB.trans (mul_le_mul_of_nonneg_left
      (z7 (by exact_mod_cast (zero_lt_one.trans hZ))
        (by exact_mod_cast hZd.le)) (normalizer_pos hP).le)
  simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hden

/-- An explicit absolute moment bound from a lower bound on the normalizer. -/
def absoluteMomentBound (b : ℝ) : ℝ :=
  z1 2 + 2 * z1 6 * z1 (6 * z1 2) / b

/-- The absolute moment bound divided by the normalizer lower bound. -/
def coefficientControl (b : ℝ) : ℝ := absoluteMomentBound b / b

/-- The absolute moment bound is positive for positive `b`. -/
lemma absoluteMomentBound_pos {b : ℝ} (hb : 0 < b) : 0 < absoluteMomentBound b := by
  unfold absoluteMomentBound
  positivity

/-- The coefficient control constant is positive for positive `b`. -/
lemma coefficientControl_pos {b : ℝ} (hb : 0 < b) : 0 < coefficientControl b :=
  div_pos (absoluteMomentBound_pos hb) hb

/-- Bound the auxiliary absolute moment by `absoluteMomentBound`. -/
lemma auxiliary_coefficientAbsMoment_le {Z Y : ℕ} (hZY : Z ≤ Y) (hZ : 2 ≤ Z)
    (hlogZ : 1 ≤ z0 Z) (hP : 1 < auxiliaryProduct Z Y)
    {b γ : ℝ} (hb : 0 < b) (hB : b ≤ normalizer (auxiliaryProduct Z Y))
    (hγ : 0 ≤ γ) (hscale : γ * z0 Y ≤ 2) :
    coefficientAbsMoment (auxiliaryProduct Z Y) γ ≤ absoluteMomentBound b := by
  have hY : 1 < Y := by omega
  have hlogY : 1 ≤ z0 (Y : ℝ) :=
    hlogZ.trans (z7 (by exact_mod_cast (by omega : 0 < Z))
      (by exact_mod_cast hZY))
  have hlogYpos : 0 < z0 (Y : ℝ) := zero_lt_one.trans_le hlogY
  have hYE : (Y : ℝ) ^ γ ≤ z1 2 := by
    rw [zp (by exact_mod_cast (by omega : 0 < Y))]
    exact zg.mpr (by simpa [mul_comm] using hscale)
  have hzero : divisorEulerMoment (auxiliaryProduct Z Y) 0 ≤
      2 * z1 6 * z0 Y := by
    calc
      _ ≤ z1 6 * (1 + z0 Y) / z0 Z :=
        divisorEulerMoment_zero_le hZY hZ
      _ ≤ z1 6 * (1 + z0 Y) := div_le_self (by positivity) hlogZ
      _ ≤ 2 * z1 6 * z0 Y := by nlinarith [x5 6]
  have hmoment : divisorEulerMoment (auxiliaryProduct Z Y) γ ≤
      (2 * z1 6 * z1 (6 * z1 2)) * z0 Y := by
    calc
      _ ≤ divisorEulerMoment (auxiliaryProduct Z Y) 0 * z1 (6 * z1 2) :=
        auxiliary_divisorEulerMoment_tilt (hZ.trans hZY) hγ hscale
      _ ≤ (2 * z1 6 * z0 Y) * z1 (6 * z1 2) :=
        mul_le_mul_of_nonneg_right hzero (xa _)
      _ = _ := by ring
  calc
    _ ≤ z1 2 + divisorEulerMoment (auxiliaryProduct Z Y) γ /
        (normalizer (auxiliaryProduct Z Y) * z0 Y) :=
      coefficientAbsMoment_le hP hY hγ hYE
    _ ≤ z1 2 +
        ((2 * z1 6 * z1 (6 * z1 2)) * z0 Y) /
          (b * z0 Y) := by
      gcongr
    _ = absoluteMomentBound b := by
      unfold absoluteMomentBound
      rw [mul_div_mul_right _ _ hlogYpos.ne']

/-- Bound the auxiliary absolute moment by a constant times the normalizer. -/
lemma auxiliary_coefficientAbsMoment_control {Z Y : ℕ} (hZY : Z ≤ Y) (hZ : 2 ≤ Z)
    (hlogZ : 1 ≤ z0 Z) (hP : 1 < auxiliaryProduct Z Y)
    {b γ : ℝ} (hb : 0 < b) (hB : b ≤ normalizer (auxiliaryProduct Z Y))
    (hγ : 0 ≤ γ) (hscale : γ * z0 Y ≤ 2) :
    coefficientAbsMoment (auxiliaryProduct Z Y) γ ≤
      coefficientControl b * normalizer (auxiliaryProduct Z Y) := by
  calc
    _ ≤ absoluteMomentBound b := auxiliary_coefficientAbsMoment_le hZY hZ hlogZ hP hb hB hγ hscale
    _ = coefficientControl b * b := by
      rw [coefficientControl, div_mul_cancel₀ _ (ne_of_gt hb)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (coefficientControl_pos hb).le

/-- The auxiliary prime ranges of Section 3.1, with integral endpoints. -/
def sieveZ (x : ℝ) : ℕ := ⌊x ^ 6⌋₊

/-- The logarithmic upper cutoff `x / (log x)^5` for the sieve primes. -/
def sieveUpperLog (x : ℝ) : ℝ := x / (z0 x) ^ 5

/-- The upper sieve cutoff, rounded down to an integer. -/
def sieveY (x : ℝ) : ℕ := ⌊z1 (sieveUpperLog x)⌋₊

/-- The product of primes between the two sieve cutoffs. -/
def sieveP (x : ℝ) : ℕ := auxiliaryProduct (sieveZ x) (sieveY x)

/-- A fixed positive lower bound used for the sieve normalizer. -/
def normalizerLower : ℝ := 1 / (100 * z1 6)

/-- The fixed normalizer lower bound is positive. -/
lemma normalizerLower_pos : 0 < normalizerLower := by
  unfold normalizerLower
  positivity

/-- Explicit size bounds ensure ordered cutoffs and a uniform normalizer lower bound. -/
lemma sieve_normalizer_lower_of_bounds {x : ℝ} (hx : 0 < x)
    (hlx : 1 ≤ z0 x) (hZ : 2 ≤ sieveZ x)
    (hlarge : 7 * z1 6 * (z0 x) ^ 6 ≤ x)
    (hsmall : 6 * z0 (z0 x) + z0 7 + 8 ≤ z0 x / 2) :
    sieveZ x ≤ sieveY x ∧ normalizerLower ≤ normalizer (sieveP x) := by
  have hlxpos : 0 < z0 x := zero_lt_one.trans_le hlx
  have hexp : 1 ≤ z1 6 := qq (by norm_num)
  have hscale : 7 * z1 6 * z0 x ≤ sieveUpperLog x := by
    apply (le_div_iff₀ (pow_pos hlxpos 5)).mpr
    nlinarith [hlarge]
  have hZY : sieveZ x ≤ sieveY x := by
    apply Nat.floor_le_floor
    calc
      x ^ 6 = z1 (6 * z0 x) := by
        simpa only [qa, xq hx] using
          (xr (z0 x) 6).symm
      _ ≤ z1 (sieveUpperLog x) := zg.mpr (by
        nlinarith [mul_le_mul_of_nonneg_right hexp hlxpos.le])
  refine ⟨hZY, ?_⟩
  have hlogZ : z0 (sieveZ x) ≤ 6 * z0 x := by
    calc
      _ ≤ z0 (x ^ 6) := z7
        (by exact_mod_cast (by omega : 0 < sieveZ x)) (xi (by positivity))
      _ = _ := by rw [j2]; norm_num
  have hZA : eulerProduct (sieveZ x) 1 ≤ 7 * z1 6 * z0 x := by
    calc
      _ ≤ z1 6 * (1 + z0 (sieveZ x)) := eulerProduct_one_le hZ
      _ ≤ z1 6 * (7 * z0 x) :=
        mul_le_mul_of_nonneg_left (by linarith) (xa 6)
      _ = _ := by ring
  have hYlog : sieveUpperLog x ≤ z0 ((sieveY x : ℝ) + 1) := by
    calc
      _ = z0 (z1 (sieveUpperLog x)) := (xb _).symm
      _ ≤ _ := z7 (x5 _) (x0 _).le
  have hApos : 0 < 7 * z1 6 * z0 x := by positivity
  have hbound := normalizer_lower_bound hZY hApos hZA (hscale.trans hYlog)
  have hloglog : z0 x - 5 * z0 (z0 x) ≤
      z0 (z0 ((sieveY x : ℝ) + 1)) := by
    calc
      _ = z0 (sieveUpperLog x) := by
        rw [sieveUpperLog, xy hx.ne' (pow_pos hlxpos 5).ne', j2]
        norm_num
      _ ≤ _ := z7 (hApos.trans_le hscale) hYlog
  have hlogA : z0 (7 * z1 6 * z0 x) =
      z0 7 + 6 + z0 (z0 x) := by
    rw [xh (by positivity : (7 * z1 6 : ℝ) ≠ 0) hlxpos.ne',
      xh (by norm_num : (7 : ℝ) ≠ 0) (Real.exp_ne_zero 6), xb]
  rw [hlogA] at hbound
  have hlower : z0 x / 2 ≤
      2 * (7 * z1 6 * z0 x) * normalizer (sieveP x) := by
    change _ ≤ 2 * (7 * z1 6 * z0 x) *
      normalizer (auxiliaryProduct (sieveZ x) (sieveY x))
    linarith
  unfold normalizerLower
  apply (div_le_iff₀ (by positivity : 0 < 100 * z1 6)).mpr
  nlinarith

/-- The lower sieve cutoff tends to infinity. -/
lemma tendsto_sieveZ : zy sieveZ zb zb :=
  tendsto_nat_floor_atTop.comp (Filter.tendsto_pow_atTop (by decide : (6 : ℕ) ≠ 0))

/-- The logarithm of the lower sieve cutoff tends to infinity. -/
lemma tendsto_log_sieveZ :
    zy (fun x : ℝ => z0 (sieveZ x)) zb zb :=
  zt.comp (tendsto_natCast_atTop_atTop.comp tendsto_sieveZ)

/-- The unconditional positive lower bound for B for the paper's parameters. -/
theorem eventually_sieve_normalizer_lower : ∀ᶠ x : ℝ in zb,
    sieveZ x ≤ sieveY x ∧ normalizerLower ≤ normalizer (sieveP x) := by
  have hpow : zy (fun x : ℝ => (z0 x) ^ 6 / x)
      zb (nhds 0) := by
    simpa using x1 1 0 6 one_ne_zero
  have hlog : zy (fun x : ℝ => z0 (z0 x) / z0 x)
      zb (nhds 0) := by
    simpa [Function.comp_def] using
      (x1 1 0 1 one_ne_zero).comp
      zt
  filter_upwards [jn (0 : ℝ),
    zt.eventually_ge_atTop 1,
    tendsto_sieveZ.eventually_ge_atTop 2,
    hpow.eventually_le_const (by positivity : (0 : ℝ) < 1 / (7 * z1 6)),
    hlog.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 24),
    zt.eventually_ge_atTop (4 * (z0 7 + 8))]
    with x hx hlx hZ hpow hlog hconst
  apply sieve_normalizer_lower_of_bounds hx hlx hZ
  · simpa [mul_comm] using
      (div_le_div_iff₀ hx (by positivity : 0 < 7 * z1 6)).mp hpow
  · have h := (div_le_iff₀ (zero_lt_one.trans_le hlx)).mp hlog
    linarith

/-- The tilt scale reciprocal to the logarithmic upper sieve cutoff. -/
def sieveBeta (x : ℝ) : ℝ := 1 / sieveUpperLog x

/-- A common constant controlling the coefficient moments. -/
def weightConstant : ℝ :=
  1 + absoluteMomentBound normalizerLower + coefficientControl normalizerLower

/-- The common coefficient constant exceeds one. -/
lemma weightConstant_gt_one : 1 < weightConstant := by
  unfold weightConstant
  linarith [absoluteMomentBound_pos normalizerLower_pos,
    coefficientControl_pos normalizerLower_pos]

/-- The coefficient estimates needed by the finite weighted sieve argument. -/
structure CoefficientEstimates (P : ℕ) (β C : ℝ) : Prop where
  /-- The sieve modulus exceeds one. -/
  one_lt : 1 < P
  /-- The sieve modulus is squarefree. -/
  squarefree : Squarefree P
  /-- Every divisor coefficient has absolute value at most one. -/
  abs_le_one : ∀ d ∈ P.divisors, |coefficient P d| ≤ 1
  /-- The absolute moment is uniformly bounded for tilts up to `2 * β`. -/
  absMoment_le : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 2 * β → coefficientAbsMoment P γ ≤ C
  /-- The absolute moment is also controlled relative to the normalizer. -/
  moment_control : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 2 * β →
    coefficientAbsMoment P γ ≤ C * normalizer P

/-- The sieve coefficients eventually satisfy all required uniform estimates. -/
lemma eventually_sieve_coefficient_estimates : ∀ᶠ x : ℝ in zb,
    0 < sieveBeta x ∧ CoefficientEstimates (sieveP x) (sieveBeta x) weightConstant := by
  have hunit := (zy.const_mul_atTop normalizerLower_pos tendsto_log_sieveZ).eventually
    (ze (1 : ℝ))
  filter_upwards [eventually_sieve_normalizer_lower,
    tendsto_sieveZ.eventually (ze 2),
    tendsto_log_sieveZ.eventually (ze (1 : ℝ)),
    ze (1 : ℝ),
    zt.eventually (ze (1 : ℝ)), hunit]
    with x hB hZ hlogZ hx hlx hunit'
  obtain ⟨hZY, hB⟩ := hB
  have hx0 : 0 < x := by linarith
  have hlx0 : 0 < z0 x := by linarith
  have hupper : 0 < sieveUpperLog x := div_pos hx0 (pow_pos hlx0 5)
  have hP : 1 < sieveP x := by
    have hp0 : 0 < sieveP x := auxiliaryProduct_pos _ _
    by_contra h
    have he : sieveP x = 1 := by omega
    have hb0 : normalizer (sieveP x) = 0 := by simp [he, normalizer]
    rw [hb0] at hB
    exact (not_le_of_gt normalizerLower_pos) hB
  have hY : 2 ≤ sieveY x := hZ.trans hZY
  have hY0 : (0 : ℝ) < sieveY x := by exact_mod_cast (by omega : 0 < sieveY x)
  have hYlog : z0 (sieveY x : ℝ) ≤ sieveUpperLog x := by
    have h := z7 hY0 (xi (x5 (sieveUpperLog x)).le)
    simpa only [xb] using h
  have hscale (γ : ℝ) (hγ : 0 ≤ γ) (hγβ : γ ≤ 2 * sieveBeta x) :
      γ * z0 (sieveY x : ℝ) ≤ 2 := by
    calc
      _ ≤ γ * sieveUpperLog x := mul_le_mul_of_nonneg_left hYlog hγ
      _ ≤ (2 * sieveBeta x) * sieveUpperLog x := mul_le_mul_of_nonneg_right hγβ hupper.le
      _ = 2 := by unfold sieveBeta; field_simp
  have hC1 : absoluteMomentBound normalizerLower ≤ weightConstant := by
    unfold weightConstant
    have h := coefficientControl_pos normalizerLower_pos
    linarith
  have hC2 : coefficientControl normalizerLower ≤ weightConstant := by
    unfold weightConstant
    have h := absoluteMomentBound_pos normalizerLower_pos
    linarith
  refine ⟨one_div_pos.mpr hupper, ⟨hP, auxiliaryProduct_squarefree _ _, ?_, ?_, ?_⟩⟩
  · intro d hd
    exact auxiliary_coefficient_le_one hP (by omega : 1 < sieveZ x)
      (hunit'.trans (mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ z0 (sieveZ x : ℝ)))) hd
  · intro γ hγ hγβ
    exact (auxiliary_coefficientAbsMoment_le hZY hZ hlogZ hP normalizerLower_pos hB hγ
      (hscale γ hγ hγβ)).trans hC1
  · intro γ hγ hγβ
    exact (auxiliary_coefficientAbsMoment_control hZY hZ hlogZ hP normalizerLower_pos hB hγ
      (hscale γ hγ hγβ)).trans (mul_le_mul_of_nonneg_right hC2 (normalizer_pos hP).le)

/-- Squared coefficient mass normalized to a probability on divisors. -/
def divisorProbability (P : ℕ) (d : DivisorIndex P) : ℝ :=
  (coefficient P d.val ^ 2 / d.val.totient) / coefficientMoment P 0

/-- The normalized divisor mass is nonnegative. -/
lemma divisorProbability_nonneg {P : ℕ} (hP : P ≠ 0) (d : DivisorIndex P) :
    0 ≤ divisorProbability P d := by
  exact div_nonneg (div_nonneg (sq_nonneg _) (z3 _))
    (zero_le_one.trans (coefficientMoment_ge_one hP 0))

/-- The normalized divisor masses sum to one. -/
lemma sum_divisorProbability {P : ℕ} (hP : P ≠ 0) :
    (∑ d : DivisorIndex P, divisorProbability P d) = 1 := by
  unfold divisorProbability
  rw [← xm,
    sum_divisorIndex P (fun d => coefficient P d ^ 2 / (d.totient : ℝ)),
    ← coefficientMoment_zero]
  exact div_self (ne_of_gt (zero_lt_one.trans_le (coefficientMoment_ge_one hP 0)))

/-- Tuple mass is a fixed scale times the product of the divisor probabilities. -/
lemma tupleMass_eq_probability {P k : ℕ} (hP : P ≠ 0) (r : DivisorTuple P k) :
    tupleMass r = coefficientMoment P 0 ^ k * ∏ i, divisorProbability P (r i) := by
  have hA : coefficientMoment P 0 ≠ 0 :=
    ne_of_gt (zero_lt_one.trans_le (coefficientMoment_ge_one hP 0))
  rw [mul_comm, ← div_eq_iff (pow_ne_zero k hA)]
  simp [tupleMass, divisorProbability, qm]

/-- A prime divides a random divisor with probability at most `4 / p`. -/
lemma divisorProbability_prime_incidence {P p : ℕ} {β C : ℝ}
    (h : CoefficientEstimates P β C) (hp : p.Prime) (hpP : p ∣ P) :
    (∑ d : DivisorIndex P, divisorProbability P d * if p ∣ d.val then 1 else 0) ≤ 4 / (p : ℝ) := by
  classical
  have hP : P ≠ 0 := h.squarefree.ne_zero
  have hA : 1 ≤ coefficientMoment P 0 := coefficientMoment_ge_one hP 0
  simp only [divisorProbability]
  rw [sum_divisorIndex P (fun d =>
    (coefficient P d ^ 2 / d.totient) / coefficientMoment P 0 *
      if p ∣ d then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero, ← xc]
  calc
    _ ≤ ∑ d ∈ P.divisors.filter (fun d => p ∣ d),
        |coefficient P d| / d.totient := by
      apply z4
      intro d hd
      have hc := h.abs_le_one d (z2.mp hd).1
      have hs : coefficient P d ^ 2 ≤ |coefficient P d| := by
        nlinarith [sq_abs (coefficient P d), abs_nonneg (coefficient P d)]
      exact (div_le_self
        (div_nonneg (sq_nonneg _) (z3 _)) hA).trans
        (div_le_div_of_nonneg_right hs (z3 _))
    _ ≤ 4 / (p : ℝ) := coefficient_prime_incidence h.one_lt h.squarefree hp hpP
      (h.abs_le_one p (xe.mpr ⟨hpP, hP⟩))

/-- Failure of pairwise coprimality is witnessed by a shared prime factor. -/
lemma noncoprime_pair_iff_common_prime {P k : ℕ} (hP : P ≠ 0) (r : DivisorTuple P k) :
    (¬∀ i j, i ≠ j → zw (r i).val (r j).val) ↔
      ∃ p : P.primeFactors, ∃ i j, i ≠ j ∧ p.val ∣ (r i).val ∧ p.val ∣ (r j).val := by
  classical
  simp only [not_forall, q5]
  constructor
  · rintro ⟨i, j, hij, p, hp, hpi, hpj⟩
    exact ⟨⟨p, hp.mem_primeFactors (hpi.trans (zf (r i).property)) hP⟩,
      i, j, hij, hpi, hpj⟩
  · rintro ⟨p, i, j, hij, hpi, hpj⟩
    exact ⟨i, j, hij, p, z5 p.property, hpi, hpj⟩

/-- The discarded mass from tuples sharing a prime, with an explicit constant. -/
theorem diagonal_collision_le {P M k : ℕ} {β C : ℝ}
    (h : CoefficientEstimates P β C) (hM : 0 < M)
    (hmin : ∀ p ∈ P.primeFactors, M < p) :
    (∑ r : DivisorTuple P k, tupleMass r *
      if ¬∀ i j, i ≠ j → zw (r i).val (r j).val then 1 else 0) ≤
        (16 * (k : ℝ) ^ 2 / M) * coefficientMoment P 0 ^ k := by
  classical
  have hP : P ≠ 0 := h.squarefree.ne_zero
  have hA : 0 ≤ coefficientMoment P 0 ^ k :=
    pow_nonneg (zero_le_one.trans (coefficientMoment_ge_one hP 0)) k
  have hcollision := product_collision_bound (divisorProbability P)
    (divisorProbability_nonneg hP) (sum_divisorProbability hP)
    (fun (p : P.primeFactors) (d : DivisorIndex P) => p.val ∣ d.val) k
  have hincidence :
      (∑ p : P.primeFactors,
        (∑ d : DivisorIndex P, divisorProbability P d *
          if p.val ∣ d.val then 1 else 0) ^ 2) ≤ 16 / (M : ℝ) := by
    calc
      _ ≤ ∑ p : P.primeFactors, (4 / (p.val : ℝ)) ^ 2 := by
        apply z4
        intro p _
        have hnonneg : 0 ≤ ∑ d : DivisorIndex P, divisorProbability P d *
            if p.val ∣ d.val then 1 else 0 := by
          apply j6
          intro d _
          exact mul_nonneg (divisorProbability_nonneg hP d) (by split_ifs <;> norm_num)
        exact pow_le_pow_left₀ hnonneg
          (divisorProbability_prime_incidence h
            (z5 p.property)
            (xl p.property)) 2
      _ = 16 * ∑ p ∈ P.primeFactors, 1 / (p : ℝ) ^ 2 := by
        rw [zj]
        change (∑ p ∈ P.primeFactors.attach, (4 / (p.val : ℝ)) ^ 2) = _
        rw [qi P.primeFactors (fun p : ℕ => (4 / (p : ℝ)) ^ 2)]
        apply zm rfl
        intro p _
        ring
      _ ≤ 16 * (1 / (M : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc
          _ ≤ ∑ p ∈ ji M (max M P), 1 / (p : ℝ) ^ 2 :=
            z9
              (fun p hp => jl.mpr ⟨hmin p hp,
                (xv (qc hP) (xl hp)).trans
                  (le_max_right _ _)⟩) (fun _ _ _ => by positivity)
          _ ≤ 1 / (M : ℝ) - 1 / ((max M P : ℕ) : ℝ) := by
            simpa only [one_div] using
              (sum_Ioc_inv_sq_le_sub (α := ℝ) hM.ne' (le_max_left M P))
          _ ≤ _ := sub_le_self _ (by positivity)
      _ = 16 / (M : ℝ) := by ring
  calc
    _ = coefficientMoment P 0 ^ k *
        ∑ r : DivisorTuple P k, (∏ i, divisorProbability P (r i)) *
          if ∃ p : P.primeFactors, ∃ i j,
            i ≠ j ∧ p.val ∣ (r i).val ∧ p.val ∣ (r j).val then 1 else 0 := by
      simp_rw [tupleMass_eq_probability hP, noncoprime_pair_iff_common_prime hP,
        mul_assoc]
      rw [zj]
    _ ≤ coefficientMoment P 0 ^ k * ((k : ℝ) ^ 2 * (16 / (M : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact hcollision.trans (mul_le_mul_of_nonneg_left hincidence (sq_nonneg _))
    _ = _ := by ring

/-- The total diagonal mass over the truncated tuple region. -/
def diagonalMass (P k : ℕ) (D : ℝ) : ℝ := ∑ r ∈ tupleRegion P k D, tupleMass r

/-- The total diagonal mass is nonnegative. -/
lemma diagonalMass_nonneg (P k : ℕ) (D : ℝ) : 0 ≤ diagonalMass P k D :=
  j6 (fun r _ => tupleMass_nonneg r)

/-- The only losses in the diagonal are the product cutoff and shared primes. -/
theorem diagonalMass_tail_collision {P M k : ℕ} {β C D : ℝ}
    (h : CoefficientEstimates P β C) (hM : 0 < M)
    (hmin : ∀ p ∈ P.primeFactors, M < p) (hD : 0 < D) (hβ : 0 ≤ β) :
    coefficientMoment P 0 ^ k - diagonalMass P k D ≤
      D ^ (-β) * coefficientMoment P β ^ k +
        (16 * (k : ℝ) ^ 2 / M) * coefficientMoment P 0 ^ k := by
  classical
  calc
    _ ≤ (∑ r ∈ (zc : Finset (DivisorTuple P k)).filter
          (fun r => D < (tupleProduct r : ℝ)), tupleMass r) +
        ∑ r : DivisorTuple P k, tupleMass r *
          if ¬∀ i j, i ≠ j → zw (r i).val (r j).val then 1 else 0 := by
      rw [← sum_tupleMass, diagonalMass, tupleRegion]
      simp only [xc]
      rw [← zu, ← zz]
      apply z4
      intro r _
      have hmass := tupleMass_nonneg r
      split_ifs <;> grind
    _ ≤ _ := add_le_add (diagonal_tail_le P k hD hβ) (diagonal_collision_le h hM hmin)

/-- Injective indexing bounds the row sum away from the diagonal by the full sum minus one. -/
lemma indexed_offdiag_sum_le {ι Λ : Type*} [Fintype ι] [Fintype Λ]
    [DecidableEq ι] (σ : ι → Λ) (hσ : z6 σ)
    (K : Λ → Λ → ℝ) (hdiag : ∀ j, K j j = 1) (i : ι) :
    (∑ j : ι, if j = i then 0 else |K (σ i) (σ j)|) ≤
      (∑ τ : Λ, |K (σ i) τ|) - 1 := by
  classical
  rw [le_sub_iff_add_le]
  calc
    _ = ∑ j : ι, |K (σ i) (σ j)| := by
      rw [← xn _ _ (xj i)]
      simp [hdiag, Finset.sum_ite, Finset.filter_ne']
    _ = ∑ τ ∈ zc.image σ, |K (σ i) τ| := by
      rw [Finset.sum_image hσ.injOn]
    _ ≤ _ := z9 (j0 _)
      (fun τ _ _ => abs_nonneg (K (σ i) τ))

/-- Row bounds control the second moment of an indexed sum of product basis functions. -/
lemma indexed_product_second_moment {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (size : α → ℕ) (hsize : ∀ p, 1 < size p) {k : ℕ}
    (root : (p : α) → Fin k → Fin (size p)) (hroot : ∀ p, z6 (root p))
    (σ : ι → α → Option (Fin k)) (hσ : z6 σ) (c : ι → ℝ) (ε : ℝ)
    (hbound : ∀ i, (∏ p, localRow (size p) k (σ i p)) - 1 ≤ ε) :
    |zh zc (fun t =>
        (∑ i, c i * productBasis (fun p => localBasis (root p)) (σ i) t) ^ 2) -
      ∑ i, c i ^ 2| ≤ ε * ∑ i, c i ^ 2 := by
  classical
  have hmoment : zh zc (fun t =>
      (∑ i, c i * productBasis (fun p => localBasis (root p)) (σ i) t) ^ 2) =
      ∑ i, ∑ j, c i * c j * productKernel size (σ i) (σ j) := by
    simp_rw [pow_two, Finset.sum_mul_sum]
    simp_rw [Finset.expect_sum_comm]
    simp_rw [mul_mul_mul_comm (c _) _ (c _) _, ← qj,
      average_productBasis_localBasis size hsize root hroot]
  rw [hmoment]
  apply quadratic_form_near_diagonal c (fun i j => productKernel size (σ i) (σ j)) ε
    (fun i j => productKernel_symm size (σ i) (σ j))
    (fun i => productKernel_diag size (σ i))
  intro i
  exact (indexed_offdiag_sum_le σ hσ (productKernel size)
    (productKernel_diag size) i).trans (by simpa [sum_abs_productKernel size hsize] using hbound i)

/-- Prime divisors of `P` regarded as a finite index type. -/
abbrev PrimeIndex (P : ℕ) := {p : ℕ // p ∈ P.primeFactors}

/-- Assign each used prime to a tuple coordinate containing it. -/
def tupleAssignment {P k : ℕ} (r : DivisorTuple P k) : PrimeIndex P → Option (Fin k) := by
  classical
  exact fun p => if h : ∃ i, p.val ∣ (r i).val then some (Classical.choose h) else none

/-- A prime divides at most one coordinate of a pairwise coprime tuple. -/
lemma prime_coordinate_unique {P k p : ℕ} (hp : p.Prime) (r : DivisorTuple P k)
    (hpair : ∀ i j, i ≠ j → zw (r i).val (r j).val)
    {i j : Fin k} (hi : p ∣ (r i).val) (hj : p ∣ (r j).val) : i = j := by
  by_contra hij
  exact (q5.mpr ⟨p, hp, hi, hj⟩) (hpair i j hij)

/-- In a pairwise coprime tuple, a prime is assigned exactly to the coordinate it divides. -/
lemma tupleAssignment_eq_some {P k : ℕ} (r : DivisorTuple P k)
    (hpair : ∀ i j, i ≠ j → zw (r i).val (r j).val)
    (p : PrimeIndex P) (i : Fin k) : tupleAssignment r p = some i ↔ p.val ∣ (r i).val := by
  classical
  unfold tupleAssignment
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · exact prime_coordinate_unique (z5 p.property) r hpair
        (Classical.choose_spec h)
  · simp only [false_iff]
    exact fun hi => h ⟨i, hi⟩

/-- A truncated tuple is determined by its prime assignment when `P` is squarefree. -/
lemma tupleAssignment_injective {P k : ℕ} (hP : Squarefree P) (D : ℝ) :
    z6 (fun r : tupleRegion P k D => tupleAssignment r.val) := by
  classical
  intro r s hrs
  dsimp only at hrs
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply (Nat.Squarefree.ext_iff
    (hP.squarefree_of_dvd (zf (r.val i).property))
    (hP.squarefree_of_dvd (zf (s.val i).property))).mpr
  intro p hp
  by_cases hpP : p ∣ P
  · let p' : PrimeIndex P := ⟨p, hp.mem_primeFactors hpP hP.ne_zero⟩
    rw [← tupleAssignment_eq_some r.val (z2.mp r.property).2.1 p' i,
      ← tupleAssignment_eq_some s.val (z2.mp s.property).2.1 p' i, hrs]
  · constructor <;> intro h
    · exact (hpP (h.trans (zf (r.val i).property))).elim
    · exact (hpP (h.trans (zf (s.val i).property))).elim

/-- Regroup a product over assigned primes by tuple coordinates. -/
lemma tupleAssignment_prod {P k : ℕ} {M : Type*} [CommMonoid M]
    (r : DivisorTuple P k) (hpair : ∀ i j, i ≠ j → zw (r i).val (r j).val)
    (f : PrimeIndex P → Fin k → M) :
    (∏ p : PrimeIndex P, match tupleAssignment r p with | none => 1 | some i => f p i) =
      ∏ i, ∏ p : PrimeIndex P, if p.val ∣ (r i).val then f p i else 1 := by
  classical
  rw [Finset.prod_comm]
  apply zo rfl
  intro p _
  simp_rw [← tupleAssignment_eq_some r hpair p]
  cases tupleAssignment r p <;> simp

/-- Restrict a product over primes dividing `P` to those dividing `d`. -/
lemma prod_primeIndex_dvd {P d : ℕ} (hP : P ≠ 0) (hd : d ∣ P)
    {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (∏ p : PrimeIndex P, if p.val ∣ d then f p.val else 1) = ∏ p ∈ d.primeFactors, f p := by
  classical
  have h := Finset.prod_attach P.primeFactors (fun p => if p ∣ d then f p else 1)
  simp only [Finset.attach_eq_univ] at h
  rw [h, ← j1, Nat.primeFactors_filter_dvd_of_dvd hP hd]

/-- The product of pairwise coprime divisors of `P` divides `P`. -/
lemma tupleProduct_dvd {P k : ℕ} (r : DivisorTuple P k)
    (hpair : ∀ i j, i ≠ j → zw (r i).val (r j).val) : tupleProduct r ∣ P := by
  exact Fintype.prod_dvd_of_isRelPrime
    (fun i j hij => qe.mp (hpair i j hij))
    (fun i => zf (r i).property)

/-- A prime is assigned precisely when it divides the tuple product. -/
lemma tupleAssignment_isSome {P k : ℕ} (r : DivisorTuple P k) (p : PrimeIndex P) :
    (tupleAssignment r p).isSome ↔ p.val ∣ tupleProduct r := by
  classical
  simp [tupleAssignment, tupleProduct,
    (z5 p.property).prime.dvd_finsetProd_iff]

/-- The product of assigned primes equals the tuple product for squarefree `P`. -/
lemma assignmentProduct_tupleAssignment {P k : ℕ} (hP : Squarefree P) (r : DivisorTuple P k)
    (hpair : ∀ i j, i ≠ j → zw (r i).val (r j).val) :
    assignmentProduct (fun p : PrimeIndex P => p.val) (tupleAssignment r) = tupleProduct r := by
  classical
  unfold assignmentProduct assignmentSupport
  simp_rw [j1, tupleAssignment_isSome]
  rw [prod_primeIndex_dvd hP.ne_zero (tupleProduct_dvd r hpair) (fun p => p),
    x7
      (hP.squarefree_of_dvd (tupleProduct_dvd r hpair))]

/-- The constant function and unnormalized residue factors. -/
def rawLocalBasis {p k : ℕ} (root : Fin k → Fin p) (i : Option (Fin k)) (t : Fin p) : ℝ :=
  match i with
  | none => 1
  | some j => residueFactor (root j) t

/-- The factor converting normalized product basis functions to unnormalized ones. -/
def assignmentNormalizer {α : Type*} [Fintype α] (size : α → ℕ) {k : ℕ}
    (σ : α → Option (Fin k)) : ℝ :=
  ∏ p, match σ p with | none => 1 | some _ => (q8 ((size p : ℝ) - 1))⁻¹

/-- The product of local variances on an assignment's support. -/
def assignmentVariance {α : Type*} [Fintype α] (size : α → ℕ) {k : ℕ}
    (σ : α → Option (Fin k)) : ℝ :=
  ∏ p, match σ p with | none => 1 | some _ => 1 / ((size p : ℝ) - 1)

/-- The square of the assignment normalizer equals the assignment variance. -/
lemma assignmentNormalizer_sq {α : Type*} [Fintype α] (size : α → ℕ)
    (hsize : ∀ p, 1 < size p) {k : ℕ} (σ : α → Option (Fin k)) :
    assignmentNormalizer size σ ^ 2 = assignmentVariance size σ := by
  unfold assignmentNormalizer assignmentVariance
  rw [← Finset.prod_pow]
  apply zo rfl
  intro p _
  have hp : (1 : ℝ) ≤ size p := by exact_mod_cast (hsize p).le
  cases σ p <;> simp [inv_pow, Real.sq_sqrt (sub_nonneg.mpr hp), one_div]

/-- Multiplying by the assignment normalizer removes the local basis normalization. -/
lemma assignmentNormalizer_mul_basis {α : Type*} [Fintype α] (size : α → ℕ)
    (hsize : ∀ p, 1 < size p) {k : ℕ} (root : (p : α) → Fin k → Fin (size p))
    (σ : α → Option (Fin k)) (t : (p : α) → Fin (size p)) :
    assignmentNormalizer size σ * productBasis (fun p => localBasis (root p)) σ t =
      productBasis (fun p => rawLocalBasis (root p)) σ t := by
  unfold assignmentNormalizer productBasis
  rw [← zn]
  apply zo rfl
  intro p _
  have hp : q8 ((size p : ℝ) - 1) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (by exact_mod_cast hsize p)))
  cases σ p <;> simp [localBasis, rawLocalBasis, hp]

/-- For squarefree `d`, the product of `1 / (p - 1)` equals `1 / φ(d)`. -/
lemma prod_primeFactors_inv_sub_one {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 1)) = 1 / (d.totient : ℝ) := by
  rw [qm, Finset.prod_const_one,
    totient_eq_prod_sub_one_of_squarefree hd, xk]
  congr 1
  apply zo rfl
  intro p hp
  rw [j3 (z5 hp).one_lt.le, zs]

/-- A tuple's assignment variance is the product of its reciprocal totients. -/
lemma assignmentVariance_tuple {P k : ℕ} (hP : Squarefree P) (r : DivisorTuple P k)
    (hpair : ∀ i j, i ≠ j → zw (r i).val (r j).val) :
    assignmentVariance (fun p : PrimeIndex P => p.val) (tupleAssignment r) =
      ∏ i, 1 / ((r i).val.totient : ℝ) := by
  rw [assignmentVariance, tupleAssignment_prod r hpair (fun p _ => 1 / ((p.val : ℝ) - 1))]
  apply zo rfl
  intro i _
  have hd := (xe.mp (r i).property).1
  have hsq : Squarefree (r i).val := fun q hq => hP q (hq.trans hd)
  rw [prod_primeIndex_dvd hP.ne_zero hd (fun p : ℕ => 1 / ((p : ℝ) - 1)),
    prod_primeFactors_inv_sub_one hsq]

/-- The product of coefficients attached to a divisor tuple. -/
def tupleAmplitude {P k : ℕ} (r : DivisorTuple P k) : ℝ := ∏ i, coefficient P (r i).val

/-- The tuple amplitude rescaled for expansion in the normalized basis. -/
def tupleNormalizedCoefficient {P k : ℕ} (r : DivisorTuple P k) : ℝ :=
  tupleAmplitude r * assignmentNormalizer (fun p : PrimeIndex P => p.val) (tupleAssignment r)

/-- A normalized tuple coefficient has square equal to its diagonal mass. -/
lemma tupleNormalizedCoefficient_sq {P k : ℕ} (hP : Squarefree P) (r : DivisorTuple P k)
    (hpair : ∀ i j, i ≠ j → zw (r i).val (r j).val) :
    tupleNormalizedCoefficient r ^ 2 = tupleMass r := by
  rw [tupleNormalizedCoefficient, mul_pow,
    assignmentNormalizer_sq _ (fun p => (z5 p.property).one_lt),
    assignmentVariance_tuple hP r hpair]
  simp only [tupleAmplitude, tupleMass, ← Finset.prod_pow,
    ← zn, mul_one_div]

/-- The truncated divisor sum weighted by coefficients and local residue factors. -/
def residueWeight (P k : ℕ) (D : ℝ) (root : (p : PrimeIndex P) → Fin k → Fin p.val)
    (t : (p : PrimeIndex P) → Fin p.val) : ℝ :=
  ∑ r : tupleRegion P k D,
    tupleAmplitude r.val * productBasis (fun p => rawLocalBasis (root p)) (tupleAssignment r.val) t

/-- The tuple weight has the diagonal second moment claimed in (3.9). -/
theorem residueWeight_second_moment {P k : ℕ} (hP : Squarefree P) (D : ℝ)
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (hroot : ∀ p, z6 (root p))
    (ε : ℝ) (hbound : ∀ r : tupleRegion P k D,
      (∏ p : PrimeIndex P, localRow p.val k (tupleAssignment r.val p)) - 1 ≤ ε) :
    |zh zc (fun t => residueWeight P k D root t ^ 2) - diagonalMass P k D| ≤
      ε * diagonalMass P k D := by
  classical
  have hsize (p : PrimeIndex P) : 1 < p.val :=
    (z5 p.property).one_lt
  have hmass : (∑ r : tupleRegion P k D, tupleNormalizedCoefficient r.val ^ 2) =
      diagonalMass P k D := by
    rw [diagonalMass, ← qi (tupleRegion P k D) tupleMass]
    apply zm rfl
    intro r _
    exact tupleNormalizedCoefficient_sq hP r.val (z2.mp r.property).2.1
  have hweight (t : (p : PrimeIndex P) → Fin p.val) :
      (∑ r : tupleRegion P k D, tupleNormalizedCoefficient r.val *
        productBasis (fun p => localBasis (root p)) (tupleAssignment r.val) t) =
      residueWeight P k D root t := by
    simp only [tupleNormalizedCoefficient, mul_assoc,
      assignmentNormalizer_mul_basis _ hsize, residueWeight]
  simpa only [hweight, hmass] using
    indexed_product_second_moment (fun p : PrimeIndex P => p.val) hsize root hroot
      (fun r : tupleRegion P k D => tupleAssignment r.val) (tupleAssignment_injective hP D)
      (fun r => tupleNormalizedCoefficient r.val) ε hbound

/-- An explicit exponential bound for the second moment's deviation from the diagonal mass. -/
lemma residueWeight_second_moment_bound {P k : ℕ} (hP : Squarefree P) (hk : 1 ≤ k)
    {M D : ℝ} (hM : 1 < M) (hmin : ∀ p ∈ P.primeFactors, M ≤ (p : ℝ))
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (hroot : ∀ p, z6 (root p)) :
    |zh zc (fun t => residueWeight P k D root t ^ 2) - diagonalMass P k D| ≤
      (z1 ((k : ℝ) * z0 D / ((M - 1) * z0 M)) - 1) * diagonalMass P k D := by
  apply residueWeight_second_moment hP D root hroot
  intro r
  apply sub_le_sub_right _ 1
  apply assignment_row_bound (fun p : PrimeIndex P => p.val) hk (tupleAssignment r.val) hM
    (fun p => hmin p.val p.property)
  rw [assignmentProduct_tupleAssignment hP r.val (z2.mp r.property).2.1]
  exact (z2.mp r.property).2.2

/-- The average of `f` over the integers in `[0, T)`. -/
def integerAverage (T : ℕ) (f : ℕ → ℝ) : ℝ := (∑ n ∈ zl T, f n) / T

/-- Expand a function of residues as a sum of residue indicators. -/
lemma residue_expansion {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) (n : ℕ) :
    g ⟨n % m, q9 n hm⟩ = ∑ a : Fin m, g a * residueIndicator m a.val n := by
  simpa [residueIndicator, Fin.ext_iff, mul_ite] using
    (Fintype.sum_ite_eq (⟨n % m, q9 n hm⟩ : Fin m) g).symm

/-- Express a periodic average using the frequencies of its residue classes. -/
lemma integerAverage_residue_expansion {m : ℕ} (hm : 0 < m) (g : Fin m → ℝ) (T : ℕ) :
    integerAverage T (fun n => g ⟨n % m, q9 n hm⟩) =
      ∑ a : Fin m, g a * ((∑ n ∈ zl T, residueIndicator m a.val n) / T) := by
  classical
  unfold integerAverage
  simp_rw [residue_expansion hm g]
  rw [x3, xm]
  simp_rw [← zj, mul_div_assoc]

/-- A bounded function of one residue class has interval-average error at most m/T. -/
theorem residue_average_bounded_error {m T : ℕ} (hm : 0 < m) (hT : 0 < T)
    (g : Fin m → ℝ) (hg : ∀ a, |g a| ≤ 1) :
    |integerAverage T (fun n => g ⟨n % m, q9 n hm⟩) - zh zc g| ≤
      (m : ℝ) / T := by
  rw [integerAverage_residue_expansion hm, xf,
    qk, div_eq_mul_one_div, qb, ← zu]
  calc
    _ ≤ ∑ a : Fin m, |g a * ((∑ n ∈ zl T, residueIndicator m a.val n) / T) -
        g a * (1 / (m : ℝ))| := x9 _ _
    _ ≤ ∑ _a : Fin m, 1 / (T : ℝ) := by
      apply z4
      intro a _
      rw [← mul_sub, abs_mul]
      have h := mul_le_mul (hg a) (residue_average_error a.isLt hT)
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      simpa only [one_mul] using h
    _ = (m : ℝ) / T := by simp; ring

/-- Averaging over complete periods equals the uniform average over residues. -/
lemma integerAverage_complete_residues {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hmq : m ∣ q) (g : Fin m → ℝ) :
    integerAverage q (fun n => g ⟨n % m, q9 n hm⟩) = zh zc g := by
  rw [integerAverage_residue_expansion hm, xf,
    qk, xm]
  apply zm rfl
  intro a _
  have hcount : ((zl q).filter fun n => n % m = a.val).card = q / m := by
    simpa [jc, jt, q3 a.isLt,
      Nat.mod_eq_zero_of_dvd hmq] using ka q hm a.val
  simp only [residueIndicator, ja, hcount,
    Nat.cast_div hmq (by positivity : (m : ℝ) ≠ 0)]
  field_simp

/-- The interval average of a bounded periodic function has error at most `m / T`. -/
lemma integerAverage_period_error {m q T : ℕ} (hm : 0 < m) (hq : 0 < q) (hT : 0 < T)
    (hmq : m ∣ q) (f : ℕ → ℝ) (hperiod : ∀ n, f (n % m) = f n) (hf : ∀ n, |f n| ≤ 1) :
    |integerAverage T f - integerAverage q f| ≤ (m : ℝ) / T := by
  simpa only [← integerAverage_complete_residues hm hq hmq, hperiod] using
    residue_average_bounded_error hm hT (fun a => f a) (fun a => hf a)

/-- Expand the average of a squared weighted sum into pairwise averages. -/
lemma integerAverage_weight_sq {ι : Type*} [Fintype ι] (T : ℕ) (c : ι → ℝ) (f : ι → ℕ → ℝ) :
    integerAverage T (fun n => (∑ i, c i * f i n) ^ 2) =
      ∑ i, ∑ j, c i * c j * integerAverage T (fun n => f i n * f j n) := by
  simp only [integerAverage, pow_two, Finset.sum_mul_sum, mul_mul_mul_comm]
  rw [x3]
  simp_rw [x3 (s := zl T), ← zj]
  simp only [xm, mul_div_assoc]

/-- Pairwise average errors give a quadratic error bound for a squared weighted sum. -/
lemma integerAverage_weight_error {ι : Type*} [Fintype ι] (q T : ℕ)
    (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) (f : ι → ℕ → ℝ) (E : ℝ)
    (hpair : ∀ i j, |integerAverage T (fun n => f i n * f j n) -
      integerAverage q (fun n => f i n * f j n)| ≤ E) :
    |integerAverage T (fun n => (∑ i, c i * f i n) ^ 2) -
      integerAverage q (fun n => (∑ i, c i * f i n) ^ 2)| ≤ (xz ι : ℝ) ^ 2 * E := by
  simp only [integerAverage_weight_sq, ← zu, ← mul_sub]
  calc
    _ ≤ ∑ i, ∑ j, E := by
      refine (x9 _ _).trans ?_
      apply z4
      intro i _
      refine (x9 _ _).trans ?_
      apply z4
      intro j _
      rw [abs_mul, abs_mul]
      calc
        _ ≤ 1 * 1 * |integerAverage T (fun n => f i n * f j n) -
            integerAverage q (fun n => f i n * f j n)| := by
          gcongr <;> apply hc
        _ ≤ E := by simpa using hpair i j
    _ = _ := by simp [pow_two, mul_assoc]

/-- The primes in the support of an assignment. -/
def assignmentPrimes {P k : ℕ} (σ : PrimeIndex P → Option (Fin k)) : Finset ℕ :=
  (assignmentSupport σ).image Subtype.val

/-- Every assigned prime divides `P`. -/
lemma assignmentPrimes_subset {P k : ℕ} (σ : PrimeIndex P → Option (Fin k)) :
    assignmentPrimes σ ⊆ P.primeFactors := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact q.property

/-- A prime belongs to the assigned set exactly when its assignment is nonempty. -/
lemma mem_assignmentPrimes {P k : ℕ} (σ : PrimeIndex P → Option (Fin k)) (p : PrimeIndex P) :
    p.val ∈ assignmentPrimes σ ↔ (σ p).isSome := by
  classical
  simp [assignmentPrimes, assignmentSupport]

/-- Every element of the assigned prime set is prime. -/
lemma assignmentPrimes_prime {P k : ℕ} (σ : PrimeIndex P → Option (Fin k))
    {p : ℕ} (hp : p ∈ assignmentPrimes σ) : p.Prime :=
  (zd.mp (assignmentPrimes_subset σ hp)).1

/-- The product of the assigned primes equals the assignment product. -/
lemma assignmentPrimes_product {P k : ℕ} (σ : PrimeIndex P → Option (Fin k)) :
    (∏ p ∈ assignmentPrimes σ, p) = assignmentProduct (fun p : PrimeIndex P => p.val) σ := by
  classical
  exact Finset.prod_image Subtype.val_injective.injOn

/-- The product of the assigned primes is positive. -/
lemma assignmentProduct_pos {P k : ℕ} (σ : PrimeIndex P → Option (Fin k)) :
    0 < assignmentProduct (fun p : PrimeIndex P => p.val) σ := by
  exact xw fun p _ => (z5 p.property).pos

/-- The product of the assigned primes divides `P`. -/
lemma assignmentProduct_dvd {P k : ℕ} (σ : PrimeIndex P → Option (Fin k)) :
    assignmentProduct (fun p : PrimeIndex P => p.val) σ ∣ P := by
  rw [← assignmentPrimes_product]
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (assignmentPrimes_subset σ)).trans
    (jo P)

/-- The prime factors of the assignment product are exactly the assigned primes. -/
lemma assignmentProduct_primeFactors {P k : ℕ} (σ : PrimeIndex P → Option (Fin k)) :
    (assignmentProduct (fun p : PrimeIndex P => p.val) σ).primeFactors = assignmentPrimes σ := by
  rw [← assignmentPrimes_product]
  exact k2 (fun p hp => assignmentPrimes_prime σ hp)

/-- The root selected by an assignment, with zero at unused primes. -/
def assignedRoot {P k : ℕ} (root : (p : PrimeIndex P) → Fin k → Fin p.val)
    (σ : PrimeIndex P → Option (Fin k)) (p : PrimeIndex P) : Fin p.val :=
  match σ p with
  | none => ⟨0, (zd.mp p.property).1.pos⟩
  | some i => root p i

/-- The Chinese remainder theorem realizes all assigned roots in one residue. -/
lemma exists_assignment_residue {P k : ℕ} (root : (p : PrimeIndex P) → Fin k → Fin p.val)
    (σ : PrimeIndex P → Option (Fin k)) :
    ∃ a : ℕ, a < assignmentProduct (fun p : PrimeIndex P => p.val) σ ∧
      ∀ p : PrimeIndex P, (σ p).isSome → a % p.val = (assignedRoot root σ p).val := by
  classical
  have hcop : (↑(assignmentSupport σ) : Set (PrimeIndex P)).Pairwise
      (fun p q => zw p.val q.val) := by
    intro p _ q _ hpq
    exact (qd (zd.mp p.property).1
      (zd.mp q.property).1).mpr (fun h => hpq (Subtype.ext h))
  let a := Nat.chineseRemainderOfFinset (fun p => (assignedRoot root σ p).val)
    (fun p : PrimeIndex P => p.val) (assignmentSupport σ)
    (fun p _ => (zd.mp p.property).1.ne_zero) hcop
  refine ⟨a.val, Nat.chineseRemainderOfFinset_lt_prod _ _ _ _, ?_⟩
  intro p hp
  have h := a.property p (z2.mpr ⟨xj _, hp⟩)
  simpa only [jt, q3 (assignedRoot root σ p).isLt] using h

/-- A residue encoding the roots selected by an assignment. -/
def assignmentCode {P k : ℕ} (root : (p : PrimeIndex P) → Fin k → Fin p.val)
    (σ : PrimeIndex P → Option (Fin k)) : ℕ := Classical.choose (exists_assignment_residue root σ)

/-- The assignment code is smaller than its modulus. -/
lemma assignmentCode_lt {P k : ℕ} (root : (p : PrimeIndex P) → Fin k → Fin p.val)
    (σ : PrimeIndex P → Option (Fin k)) :
    assignmentCode root σ < assignmentProduct (fun p : PrimeIndex P => p.val) σ :=
  (Classical.choose_spec (exists_assignment_residue root σ)).1

/-- The assignment code has the prescribed residue at each assigned prime. -/
lemma assignmentCode_mod {P k : ℕ} (root : (p : PrimeIndex P) → Fin k → Fin p.val)
    (σ : PrimeIndex P → Option (Fin k)) (p : PrimeIndex P) (hp : (σ p).isSome) :
    assignmentCode root σ % p.val = (assignedRoot root σ p).val :=
  (Classical.choose_spec (exists_assignment_residue root σ)).2 p hp

/-- Distinct local roots make the modulus and residue code determine the assignment. -/
lemma assignmentCode_determines {P k : ℕ} (root : (p : PrimeIndex P) → Fin k → Fin p.val)
    (hroot : ∀ p, z6 (root p)) (σ τ : PrimeIndex P → Option (Fin k))
    (hn : assignmentProduct (fun p : PrimeIndex P => p.val) σ =
      assignmentProduct (fun p : PrimeIndex P => p.val) τ)
    (ha : assignmentCode root σ = assignmentCode root τ) : σ = τ := by
  funext p
  have hsupp : assignmentPrimes σ = assignmentPrimes τ := by
    rw [← assignmentProduct_primeFactors σ, hn, assignmentProduct_primeFactors]
  have hp : (σ p).isSome ↔ (τ p).isSome := by
    rw [← mem_assignmentPrimes, ← mem_assignmentPrimes, hsupp]
  cases hσ : σ p <;> cases hτ : τ p
  · rfl
  · simp [hσ, hτ] at hp
  · simp [hσ, hτ] at hp
  · congr 1
    apply hroot p
    apply Fin.ext
    have hs := assignmentCode_mod root σ p (by simp [hσ])
    have ht := assignmentCode_mod root τ p (by simp [hτ])
    simpa [assignedRoot, hσ, hτ] using
      hs.symm.trans ((congrArg (· % p.val) ha).trans ht)

/-- Encoding an assignment by its modulus and one CRT residue bounds its count. -/
theorem card_assignment_family_le {P k : ℕ} {ι : Type*} [Fintype ι]
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (hroot : ∀ p, z6 (root p))
    (σ : ι → PrimeIndex P → Option (Fin k)) (hσ : z6 σ)
    {D : ℝ} (hD : 1 ≤ D)
    (hcut : ∀ i, (assignmentProduct (fun p : PrimeIndex P => p.val) (σ i) : ℝ) ≤ D) :
    (xz ι : ℝ) ≤ 4 * D ^ 2 := by
  let f (i : ι) : Fin (⌊D⌋₊ + 1) × Fin (⌊D⌋₊ + 1) :=
    (⟨assignmentProduct (fun p : PrimeIndex P => p.val) (σ i),
      j5 (jw (hcut i))⟩,
     ⟨assignmentCode root (σ i), (assignmentCode_lt root (σ i)).trans
      (j5 (jw (hcut i)))⟩)
  have hf : z6 f := by
    intro i j hij
    apply hσ
    exact assignmentCode_determines root hroot (σ i) (σ j)
      (congrArg (fun x => x.1.val) hij) (congrArg (fun x => x.2.val) hij)
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, qk, ← pow_two] at hcard
  calc
    (xz ι : ℝ) ≤ ((⌊D⌋₊ : ℝ) + 1) ^ 2 := by
      exact_mod_cast hcard
    _ ≤ (2 * D) ^ 2 := by
      gcongr
      linarith [xi (show 0 ≤ D by linarith)]
    _ = 4 * D ^ 2 := by ring

/-- The truncated tuple region has at most `4 * D ^ 2` elements. -/
lemma tupleRegion_card_le {P k : ℕ} (hP : Squarefree P) {D : ℝ} (hD : 1 ≤ D)
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (hroot : ∀ p, z6 (root p)) :
    (xz (tupleRegion P k D) : ℝ) ≤ 4 * D ^ 2 := by
  apply card_assignment_family_le root hroot
    (fun r : tupleRegion P k D => tupleAssignment r.val) (tupleAssignment_injective hP D) hD
  intro r
  rw [assignmentProduct_tupleAssignment hP r.val (z2.mp r.property).2.1]
  exact (z2.mp r.property).2.2

/-- Invariance modulo `m` implies invariance modulo every multiple of `m`. -/
lemma mod_invariant_of_dvd {m n : ℕ} (hmn : m ∣ n) (f : ℕ → ℝ)
    (hf : ∀ a, f (a % m) = f a) : ∀ a, f (a % n) = f a := by
  intro a
  rw [← hf (a % n), kg a hmn, hf]

/-- Bound the second-moment averaging error using the periods and number of summands. -/
lemma integerAverage_bounded_periodic_weight {ι : Type*} [Fintype ι]
    {q T : ℕ} (hq : 0 < q) (hT : 0 < T) {D : ℝ} (hD : 0 ≤ D)
    (period : ι → ℕ) (hperiod_pos : ∀ i, 0 < period i) (hperiod_q : ∀ i, period i ∣ q)
    (hperiod_D : ∀ i, (period i : ℝ) ≤ D)
    (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) (f : ι → ℕ → ℝ)
    (hf : ∀ i n, |f i n| ≤ 1) (hmod : ∀ i n, f i (n % period i) = f i n) :
    |integerAverage T (fun n => (∑ i, c i * f i n) ^ 2) -
      integerAverage q (fun n => (∑ i, c i * f i n) ^ 2)| ≤
        (xz ι : ℝ) ^ 2 * (D ^ 2 / T) := by
  apply integerAverage_weight_error q T c hc
  intro i j
  have hbound : (Nat.lcm (period i) (period j) : ℝ) ≤ D ^ 2 := by
    calc
      _ ≤ (period i : ℝ) * period j := by
        exact_mod_cast Nat.lcm_le_mul (hperiod_pos i) (hperiod_pos j)
      _ ≤ D * D := mul_le_mul (hperiod_D i) (hperiod_D j) (z3 _) hD
      _ = D ^ 2 := (pow_two D).symm
  refine (integerAverage_period_error
    (Nat.lcm_pos (hperiod_pos i) (hperiod_pos j)) hq hT
    (Nat.lcm_dvd (hperiod_q i) (hperiod_q j))
    (fun n => f i n * f j n) ?_ ?_).trans
      (div_le_div_of_nonneg_right hbound (z3 T))
  · intro n
    rw [mod_invariant_of_dvd (Nat.dvd_lcm_left _ _) (f i) (hmod i),
      mod_invariant_of_dvd (Nat.dvd_lcm_right _ _) (f j) (hmod j)]
  · intro n
    rw [abs_mul]
    exact mul_le_one₀ (hf i n) (abs_nonneg _) (hf j n)

/-- The residues of `n` modulo the prime divisors of `P`. -/
def residueVector (P n : ℕ) : (p : PrimeIndex P) → Fin p.val :=
  fun p => ⟨n % p.val, q9 n (zd.mp p.property).1.pos⟩

open scoped Fin.CommRing in
/-- The Chinese remainder theorem identifies a full-period average with a product average. -/
lemma integerAverage_residues {P : ℕ} (hP : Squarefree P)
    (f : ((p : PrimeIndex P) → Fin p.val) → ℝ) :
    integerAverage P (fun n => f (residueVector P n)) = zh zc f := by
  classical
  let : NeZero P := ⟨hP.ne_zero⟩
  let (p : PrimeIndex P) : NeZero p.val := ⟨(z5 p.property).ne_zero⟩
  have hcop : Pairwise (fun p q : PrimeIndex P => zw p.val q.val) := by
    intro p q hpq
    exact (qd (z5 p.property)
      (z5 q.property)).mpr (fun h => hpq (Subtype.ext h))
  have hprod : (∏ p : PrimeIndex P, p.val) = P :=
    (Finset.prod_subtype (F := inferInstanceAs (Fintype (PrimeIndex P)))
      P.primeFactors (fun _ => Iff.rfl) id).symm.trans (x7 hP)
  let e : Fin P ≃+* ((p : PrimeIndex P) → Fin p.val) :=
    (ZMod.finEquiv P).trans <| (ZMod.ringEquivCongr hprod.symm).trans <|
      (ZMod.prodEquivPi (fun p : PrimeIndex P => p.val) hcop).trans <|
        RingEquiv.piCongrRight (fun p => (ZMod.finEquiv p.val).symm)
  have he (n : Fin P) : e n = residueVector P n.val := by
    calc
      e n = e (Nat.cast n.val : Fin P) := congrArg e (Fin.cast_val_eq_self n).symm
      _ = (Nat.cast n.val : (p : PrimeIndex P) → Fin p.val) := map_natCast e n.val
      _ = residueVector P n.val := rfl
  have h := Fintype.expect_equiv e.toEquiv
    (fun n : Fin P => f (residueVector P n.val)) f (fun n => congrArg f (he n).symm)
  simp only [xf, qk] at h
  rw [Fin.sum_univ_eq_sum_range (fun n => f (residueVector P n)) P] at h
  simpa only [integerAverage, xf] using h

/-- Every residue factor has absolute value at most one. -/
lemma abs_residueFactor_le_one {p : ℕ} (hp : 1 < p) (a t : Fin p) :
    |residueFactor a t| ≤ 1 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast qg hp
  unfold residueFactor
  split_ifs
  · norm_num
  · rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)

/-- Every unnormalized local basis value has absolute value at most one. -/
lemma abs_rawLocalBasis_le_one {p k : ℕ} (hp : 1 < p) (root : Fin k → Fin p)
    (i : Option (Fin k)) (t : Fin p) : |rawLocalBasis root i t| ≤ 1 := by
  cases i with
  | none => simp [rawLocalBasis]
  | some j => exact abs_residueFactor_le_one hp _ _

/-- A product of local basis values bounded by one is bounded by one. -/
lemma abs_productBasis_le_one {α : Type*} [Fintype α] {Ω J : α → Type*}
    (f : (p : α) → J p → Ω p → ℝ) (hf : ∀ p i t, |f p i t| ≤ 1)
    (σ : (p : α) → J p) (t : (p : α) → Ω p) : |productBasis f σ t| ≤ 1 := by
  rw [productBasis, jf]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun p _ => hf p _ _)

/-- Coefficients bounded by one give tuple amplitudes bounded by one. -/
lemma tupleAmplitude_abs_le {P k : ℕ}
    (h : ∀ d ∈ P.divisors, |coefficient P d| ≤ 1) (r : DivisorTuple P k) :
    |tupleAmplitude r| ≤ 1 := by
  rw [tupleAmplitude, jf]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
    (fun i _ => h _ (r i).property)

/-- Every assigned prime divides the assignment product. -/
lemma prime_dvd_assignmentProduct {P k : ℕ} (σ : PrimeIndex P → Option (Fin k))
    (p : PrimeIndex P) (hp : (σ p).isSome) :
    p.val ∣ assignmentProduct (fun p : PrimeIndex P => p.val) σ := by
  exact Finset.dvd_prod_of_mem _ (z2.mpr ⟨xj _, hp⟩)

/-- A product basis function depends only on the residue modulo its assignment product. -/
lemma basisProduct_mod_invariant {P k : ℕ}
    (f : (p : PrimeIndex P) → Option (Fin k) → Fin p.val → ℝ)
    (hf : ∀ p t, f p none t = 1) (σ : PrimeIndex P → Option (Fin k)) (n : ℕ) :
    productBasis f σ (residueVector P (n % assignmentProduct (fun p : PrimeIndex P => p.val) σ)) =
      productBasis f σ (residueVector P n) := by
  unfold productBasis
  apply zo rfl
  intro p _
  cases hσ : σ p with
  | none => simp only [hf]
  | some i =>
      congr 1
      exact Fin.ext (kg n
        (prime_dvd_assignmentProduct σ p (by simp [hσ])))

/-- The truncated tuple sum formed from an arbitrary family of local basis functions. -/
def basisWeight (P k : ℕ) (D : ℝ)
    (f : (p : PrimeIndex P) → Option (Fin k) → Fin p.val → ℝ)
    (t : (p : PrimeIndex P) → Fin p.val) : ℝ :=
  ∑ r : tupleRegion P k D, tupleAmplitude r.val * productBasis f (tupleAssignment r.val) t

/-- A D^6/T error is sufficient after taking κ = 1/8 in the final parameter choice. -/
theorem basisWeight_interval_error {P k T : ℕ} (hP : Squarefree P) (hT : 0 < T)
    {D : ℝ} (hD : 1 ≤ D)
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (hroot : ∀ p, z6 (root p))
    (hcoeff : ∀ d ∈ P.divisors, |coefficient P d| ≤ 1)
    (f : (p : PrimeIndex P) → Option (Fin k) → Fin p.val → ℝ)
    (hfnone : ∀ p t, f p none t = 1) (hf : ∀ p i t, |f p i t| ≤ 1) :
    |integerAverage T (fun n => basisWeight P k D f (residueVector P n) ^ 2) -
      zh zc (fun t => basisWeight P k D f t ^ 2)| ≤ 16 * D ^ 6 / T := by
  rw [← integerAverage_residues hP (fun t => basisWeight P k D f t ^ 2)]
  have hcut (r : tupleRegion P k D) :
      (assignmentProduct (fun p : PrimeIndex P => p.val) (tupleAssignment r.val) : ℝ) ≤ D := by
    rw [assignmentProduct_tupleAssignment hP r.val (z2.mp r.property).2.1]
    exact (z2.mp r.property).2.2
  calc
    _ ≤ (xz (tupleRegion P k D) : ℝ) ^ 2 * (D ^ 2 / T) :=
      integerAverage_bounded_periodic_weight (qc hP.ne_zero) hT
        (zero_le_one.trans hD)
        (fun r : tupleRegion P k D =>
          assignmentProduct (fun p : PrimeIndex P => p.val) (tupleAssignment r.val))
        (fun r => assignmentProduct_pos _) (fun r => assignmentProduct_dvd _) hcut
        (fun r => tupleAmplitude r.val) (fun r => tupleAmplitude_abs_le hcoeff r.val)
        (fun r n => productBasis f (tupleAssignment r.val) (residueVector P n))
        (fun r n => abs_productBasis_le_one f hf _ _)
        (fun r n => basisProduct_mod_invariant f hfnone _ _)
    _ ≤ (4 * D ^ 2) ^ 2 * (D ^ 2 / T) := by
      gcongr
      exact tupleRegion_card_le hP hD root hroot
    _ = 16 * D ^ 6 / T := by ring

/-- The residue weight's second-moment averaging error is at most `16 * D ^ 6 / T`. -/
lemma residueWeight_interval_error {P k T : ℕ} (hP : Squarefree P) (hT : 0 < T)
    {D : ℝ} (hD : 1 ≤ D)
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (hroot : ∀ p, z6 (root p))
    (hcoeff : ∀ d ∈ P.divisors, |coefficient P d| ≤ 1) :
    |integerAverage T (fun n => residueWeight P k D root (residueVector P n) ^ 2) -
      zh zc (fun t => residueWeight P k D root t ^ 2)| ≤ 16 * D ^ 6 / T :=
  basisWeight_interval_error hP hT hD root hroot hcoeff (fun p => rawLocalBasis (root p))
    (fun _ _ => rfl) (fun p i t =>
      abs_rawLocalBasis_le_one (zd.mp p.property).1.one_lt _ i t)


/-- Every divisor tuple has positive product. -/
lemma tupleProduct_pos {P k : ℕ} (r : DivisorTuple P k) : 0 < tupleProduct r := by
  exact xw fun i _ => zr (r i).property

/-- Inserting a divisor multiplies the tuple product by that divisor. -/
lemma tupleProduct_insertNth {P k : ℕ} (i : Fin (k + 1)) (d : DivisorIndex P)
    (r : DivisorTuple P k) : tupleProduct (i.insertNth d r) = d.val * tupleProduct r := by
  unfold tupleProduct
  rw [Fin.prod_univ_succAbove _ i]
  simp

/-- Insertion preserves pairwise coprimality iff the new divisor is coprime to the rest. -/
lemma tuplePairwise_insertNth {P k : ℕ} (i : Fin (k + 1)) (d : DivisorIndex P)
    (r : DivisorTuple P k) :
    (∀ j l, j ≠ l →
      zw (i.insertNth (α := fun _ => DivisorIndex P) d r j).val
        (i.insertNth (α := fun _ => DivisorIndex P) d r l).val) ↔
      (∀ j l, j ≠ l → zw (r j).val (r l).val) ∧ d.val.Coprime (tupleProduct r) := by
  simp [Fin.forall_iff_succAbove i, tupleProduct, Nat.coprime_prod_right_iff,
    Nat.coprime_comm, forall_and, and_comm]

/-- Characterize truncated-region membership after inserting one divisor. -/
lemma tupleRegion_insertNth {P k : ℕ} (i : Fin (k + 1)) (d : DivisorIndex P)
    (r : DivisorTuple P k) (D : ℝ) :
    i.insertNth d r ∈ tupleRegion P (k + 1) D ↔
      r ∈ tupleRegion P k D ∧ (d.val : ℝ) ≤ D / tupleProduct r ∧
        d.val.Coprime (tupleProduct r) := by
  classical
  have hr : 0 < (tupleProduct r : ℝ) := by exact_mod_cast tupleProduct_pos r
  have hd : (1 : ℝ) ≤ d.val := by exact_mod_cast zr d.property
  simp only [tupleRegion, z2, xj, true_and,
    tuplePairwise_insertNth, tupleProduct_insertNth, q7, le_div_iff₀ hr]
  constructor
  · rintro ⟨⟨hpair, hcop⟩, hD⟩
    exact ⟨⟨hpair, (le_mul_of_one_le_left hr.le hd).trans hD⟩, hD, hcop⟩
  · rintro ⟨⟨hpair, _⟩, hD, hcop⟩
    exact ⟨⟨hpair, hcop⟩, hD⟩

/-- Split a truncated tuple sum by one coordinate. -/
lemma tupleSum_split {P k : ℕ} (i : Fin (k + 1)) (D : ℝ)
    (G : Fin (k + 1) → DivisorIndex P → ℝ) :
    (∑ r ∈ tupleRegion P (k + 1) D, ∏ j, G j (r j)) =
      ∑ r ∈ tupleRegion P k D,
        (∑ d : DivisorIndex P,
          if (d.val : ℝ) ≤ D / tupleProduct r ∧ d.val.Coprime (tupleProduct r) then G i d else 0) *
          ∏ j, G (i.succAbove j) (r j) := by
  classical
  let f (r : DivisorTuple P (k + 1)) : ℝ :=
    if r ∈ tupleRegion P (k + 1) D then ∏ j, G j (r j) else 0
  have h := Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => DivisorIndex P) i)
    (fun dr => f (i.insertNth dr.1 dr.2)) f (fun _ => rfl)
  rw [k6, x3] at h
  simpa [f, tupleRegion_insertNth, Fin.prod_univ_succAbove _ i,
    ite_and, qb, ite_mul] using h.symm

/-- The partial coefficient sum over small divisors coprime to `m`. -/
def coefficientRemainder (P m : ℕ) (D : ℝ) : ℝ :=
  ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ D / m ∧ d.Coprime m), coefficient P d / d.totient

/-- Express the coefficient remainder as a sum over divisor indices. -/
lemma coefficientRemainder_eq_sum (P m : ℕ) (D : ℝ) :
    coefficientRemainder P m D =
      ∑ d : DivisorIndex P,
        if (d.val : ℝ) ≤ D / m ∧ d.val.Coprime m then
          coefficient P d.val / d.val.totient else 0 := by
  rw [coefficientRemainder, xc]
  exact (sum_divisorIndex P _).symm

/-- The local basis product for one divisor and tuple coordinate. -/
def coordinateBasis {P k : ℕ}
    (f : (p : PrimeIndex P) → Option (Fin k) → Fin p.val → ℝ)
    (d : DivisorIndex P) (i : Fin k) (t : (p : PrimeIndex P) → Fin p.val) : ℝ :=
  ∏ p : PrimeIndex P, if p.val ∣ d.val then f p (some i) (t p) else 1

/-- Factor a tuple's product basis function over its coordinates. -/
lemma productBasis_tupleAssignment {P k : ℕ}
    (f : (p : PrimeIndex P) → Option (Fin k) → Fin p.val → ℝ)
    (hf : ∀ p t, f p none t = 1) (r : DivisorTuple P k)
    (hr : ∀ i j, i ≠ j → zw (r i).val (r j).val)
    (t : (p : PrimeIndex P) → Fin p.val) :
    productBasis f (tupleAssignment r) t = ∏ i, coordinateBasis f (r i) i t := by
  classical
  unfold productBasis coordinateBasis
  rw [← tupleAssignment_prod r hr]
  apply zo rfl
  intro p _
  cases tupleAssignment r p <;> simp [hf]

/-- Expand a basis weight as a sum of products over tuple coordinates. -/
lemma basisWeight_eq_tupleSum {P k : ℕ} (D : ℝ)
    (f : (p : PrimeIndex P) → Option (Fin k) → Fin p.val → ℝ)
    (hf : ∀ p t, f p none t = 1) (t : (p : PrimeIndex P) → Fin p.val) :
    basisWeight P k D f t =
      ∑ r ∈ tupleRegion P k D, ∏ i, coefficient P (r i).val * coordinateBasis f (r i) i t := by
  rw [basisWeight, kd (tupleRegion P k D)
    (fun r => tupleAmplitude r * productBasis f (tupleAssignment r) t)]
  apply zm rfl
  intro r hr
  rw [productBasis_tupleAssignment f hf r (z2.mp hr).2.1 t,
    tupleAmplitude, zn]

/-- The local basis with coordinate `i` replaced by the constant `1 / (p - 1)`. -/
def replacedLocalBasis {p k : ℕ} (root : Fin k → Fin p) (i : Fin k)
    (j : Option (Fin k)) (t : Fin p) : ℝ :=
  match j with
  | none => 1
  | some j => if j = i then 1 / ((p : ℝ) - 1) else residueFactor (root j) t

/-- Replacing a coordinate reduces its divisor basis factor to the reciprocal totient. -/
lemma coordinateBasis_replaced {P k : ℕ} (hP : Squarefree P)
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (i j : Fin k)
    (d : DivisorIndex P) (t : (p : PrimeIndex P) → Fin p.val) :
    coordinateBasis (fun p => replacedLocalBasis (root p) i) d j t =
      if j = i then 1 / (d.val.totient : ℝ) else
        coordinateBasis (fun p => rawLocalBasis (root p)) d j t := by
  classical
  by_cases h : j = i
  · simp only [coordinateBasis, replacedLocalBasis, if_pos h]
    rw [prod_primeIndex_dvd hP.ne_zero (zf d.property)
        (fun p : ℕ => 1 / ((p : ℝ) - 1)),
      prod_primeFactors_inv_sub_one
        (hP.squarefree_of_dvd (zf d.property))]
  · simp [coordinateBasis, replacedLocalBasis, rawLocalBasis, h]

/-- The residue weight with one marked coordinate replaced by constants. -/
def replacedResidueWeight (P k : ℕ) (D : ℝ)
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (i : Fin k)
    (t : (p : PrimeIndex P) → Fin p.val) : ℝ :=
  basisWeight P k D (fun p => replacedLocalBasis (root p) i) t

/-- Split the replaced weight into smaller tuples and coefficient remainders. -/
lemma replacedResidueWeight_split {P k : ℕ} (hP : Squarefree P) (D : ℝ)
    (root : (p : PrimeIndex P) → Fin (k + 1) → Fin p.val) (i : Fin (k + 1))
    (t : (p : PrimeIndex P) → Fin p.val) :
    replacedResidueWeight P (k + 1) D root i t =
      ∑ r ∈ tupleRegion P k D, coefficientRemainder P (tupleProduct r) D *
        ∏ j, coefficient P (r j).val *
          coordinateBasis (fun p => rawLocalBasis (fun j => root p (i.succAbove j))) (r j) j t := by
  classical
  rw [replacedResidueWeight, basisWeight_eq_tupleSum D _ (fun _ _ => rfl),
    tupleSum_split i D (fun j d => coefficient P d.val *
      coordinateBasis (fun p => replacedLocalBasis (root p) i) d j t)]
  simp_rw [coordinateBasis_replaced hP]
  simp [coefficientRemainder_eq_sum, coordinateBasis, rawLocalBasis, div_eq_mul_inv]

/-- Bound the coefficient mass of divisors sharing a prime with `m` by a prime sum. -/
lemma coefficient_noncoprime_le {P m : ℕ} (hP : 1 < P) (hsq : Squarefree P)
    (hm : m ∣ P) (hcoeff : ∀ d ∈ P.divisors, |coefficient P d| ≤ 1) :
    (∑ d ∈ P.divisors.filter (fun d => ¬d.Coprime m), |coefficient P d| / d.totient) ≤
      ∑ p ∈ m.primeFactors, 4 / (p : ℝ) := by
  classical
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hsq.ne_zero (by simpa using hm)
  calc
    _ ≤ ∑ d ∈ P.divisors, ∑ p ∈ m.primeFactors,
        if p ∣ d then |coefficient P d| / d.totient else 0 := by
      rw [xc]
      apply z4
      intro d _
      by_cases hdm : ¬d.Coprime m
      · rw [if_pos hdm]
        obtain ⟨p, hp, hpd, hpm⟩ := q5.mp hdm
        have h := xo
          (f := fun p => if p ∣ d then |coefficient P d| / d.totient else 0)
          (fun p _ => by split_ifs <;> positivity) (hp.mem_primeFactors hpm hm0)
        simpa only [if_pos hpd] using h
      · rw [if_neg hdm]
        positivity
    _ = ∑ p ∈ m.primeFactors,
        ∑ d ∈ P.divisors.filter (fun d => p ∣ d), |coefficient P d| / d.totient := by
      rw [x3]
      simp only [xc]
    _ ≤ _ := by
      apply z4
      intro p hp
      have hpP := (xl hp).trans hm
      exact coefficient_prime_incidence hP hsq (z5 hp) hpP
        (hcoeff p (xe.mpr ⟨hpP, hsq.ne_zero⟩))

/-- A lower bound on prime factors controls their reciprocal sum using `log m`. -/
lemma sum_primeFactors_inv_le {P m : ℕ} (hP : Squarefree P) (hm : m ∣ P)
    {M : ℝ} (hM : 0 < M) (hmin : ∀ p ∈ P.primeFactors, M ≤ (p : ℝ)) :
    (∑ p ∈ m.primeFactors, 4 / (p : ℝ)) ≤ 4 * z0 m / (M * z0 2) := by
  have hlog2 : 0 < z0 2 := zq (by norm_num)
  have hcard : (m.primeFactors.card : ℝ) * z0 2 ≤ z0 m := by
    calc
      _ = ∑ p ∈ m.primeFactors, z0 2 := by simp
      _ ≤ ∑ p ∈ m.primeFactors, z0 p := by
        apply z4
        intro p hp
        exact z7 (by norm_num)
          (by exact_mod_cast (z5 hp).two_le)
      _ = z0 m := by
        rw [← qy (fun p hp =>
          Nat.cast_ne_zero.mpr (z5 hp).ne_zero),
          ← xk, x7 (hP.squarefree_of_dvd hm)]
  calc
    _ ≤ ∑ p ∈ m.primeFactors, 4 / M := by
      apply z4
      intro p hp
      apply div_le_div_of_nonneg_left (by norm_num) hM
      exact hmin p ((z5 hp).mem_primeFactors
        ((xl hp).trans hm) hP.ne_zero)
    _ = (4 / M) * (m.primeFactors.card : ℝ) := by simp [mul_comm]
    _ ≤ (4 / M) * (z0 m / z0 2) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog2).mpr hcard) (by positivity)
    _ = _ := by ring

/-- The coefficient remainder is nonnegative when its cutoff includes one. -/
lemma coefficientRemainder_nonneg {P m : ℕ} (hP : 1 < P) (hm : 0 < m)
    {D : ℝ} (hcut : (m : ℝ) ≤ D) : 0 ≤ coefficientRemainder P m D := by
  apply partial_cancellation_nonneg hP _ (xp _ _)
  refine z2.mpr ⟨zx.mpr (by omega), ?_, by simp⟩
  exact (le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr (by simpa using hcut)

/-- Rankin's bound for the absolute coefficient tail. -/
lemma coefficient_tail_le {P : ℕ} {v β : ℝ} (hv : 1 ≤ v) (hβ : 0 ≤ β) :
    (∑ d ∈ P.divisors.filter (fun d : ℕ => v < (d : ℝ)), |coefficient P d| / d.totient) ≤
      v ^ (-β) * coefficientAbsMoment P β := by
  classical
  have h1 : (1 : ℕ) ∉ P.divisors.filter (fun d : ℕ => v < (d : ℝ)) := by
    simp only [z2, zs, not_and]
    exact fun _ => not_lt_of_ge hv
  simpa only [Finset.filter_erase, Finset.erase_eq_of_notMem h1,
    coefficientAbsMoment, div_mul_eq_mul_div] using
    moment_tail_le (P.divisors.erase 1) (fun d => |coefficient P d| / d.totient)
      (fun d => (d : ℝ)) v β (zero_lt_one.trans_le hv) hβ
      (fun d _ => div_nonneg (abs_nonneg _) (z3 _))
      (fun d _ => z3 _)

/-- Bound the coefficient remainder by the discarded tail and noncoprime mass. -/
lemma coefficientRemainder_le_tail_add_overlap {P m : ℕ} (hP : 1 < P)
    (hm : 0 < m) {D : ℝ} (hcut : (m : ℝ) ≤ D) :
    coefficientRemainder P m D ≤
      (∑ d ∈ P.divisors.filter (fun d : ℕ => D / m < (d : ℝ)), |coefficient P d| / d.totient) +
      ∑ d ∈ P.divisors.filter (fun d => ¬d.Coprime m), |coefficient P d| / d.totient := by
  classical
  have h1 : (1 : ℕ) ∈ P.divisors.filter
      (fun d : ℕ => (d : ℝ) ≤ D / m ∧ d.Coprime m) := by
    refine z2.mpr ⟨zx.mpr (by omega), ?_, by simp⟩
    exact (le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr (by simpa using hcut)
  rw [coefficientRemainder, partial_cancellation hP _ (xp _ _) h1,
    ← Finset.filter_not]
  simp only [xc]
  rw [← zz]
  apply z4
  intro d _
  have hnonneg : 0 ≤ |coefficient P d| / (d.totient : ℝ) := by positivity
  by_cases hd : (d : ℝ) ≤ D / m <;> by_cases hdm : d.Coprime m <;>
    simp [← not_le, hd, hdm, hnonneg]

/-- Bound the coefficient remainder by a power tail and an error from shared primes. -/
lemma coefficientRemainder_le {P m : ℕ} {β C D M : ℝ}
    (h : CoefficientEstimates P β C) (hβ : 0 ≤ β) (hm : m ∣ P)
    (hcut : (m : ℝ) ≤ D) (hM : 0 < M)
    (hmin : ∀ p ∈ P.primeFactors, M ≤ (p : ℝ)) :
    coefficientRemainder P m D ≤ C * ((m : ℝ) / D) ^ β +
      4 * z0 D / (M * z0 2) := by
  have hm0 : 0 < m := zr
    (xe.mpr ⟨hm, h.squarefree.ne_zero⟩)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hv : 1 ≤ D / m := (le_div_iff₀ hmR).mpr (by simpa using hcut)
  apply (coefficientRemainder_le_tail_add_overlap h.one_lt hm0 hcut).trans
  apply add_le_add
  · calc
      _ ≤ (D / m) ^ (-β) * coefficientAbsMoment P β := coefficient_tail_le hv hβ
      _ ≤ (D / m) ^ (-β) * C := mul_le_mul_of_nonneg_left
        (h.absMoment_le β hβ (by linarith)) (zi (by positivity) _)
      _ = C * ((m : ℝ) / D) ^ β := by
        rw [jp (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        exact mul_comm _ _
  · apply (coefficient_noncoprime_le h.one_lt h.squarefree hm h.abs_le_one).trans
    apply (sum_primeFactors_inv_le h.squarefree hm hM hmin).trans
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (z7 hmR hcut) (by norm_num)) (by positivity)

/-- An exponential assignment row bound valid for every tuple length. -/
lemma assignment_row_bound_all {α : Type*} [Fintype α]
    (size : α → ℕ) {k : ℕ} (σ : α → Option (Fin k))
    {M D : ℝ} (hM : 1 < M) (hsize : ∀ p, M ≤ (size p : ℝ))
    (hcut : (assignmentProduct size σ : ℝ) ≤ D) :
    (∏ p, localRow (size p) k (σ p)) ≤
      z1 ((k : ℝ) * z0 D / ((M - 1) * z0 M)) := by
  cases k with
  | zero =>
      have hσ (p : α) : σ p = none := Subsingleton.elim _ _
      simp [hσ, localRow]
  | succ k =>
      exact assignment_row_bound size (Nat.succ_pos k) σ hM hsize hcut

/-- The residue weight with an additional weight on each divisor tuple. -/
def weightedResidueWeight (P k : ℕ) (D : ℝ)
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (b : DivisorTuple P k → ℝ)
    (t : (p : PrimeIndex P) → Fin p.val) : ℝ :=
  ∑ r : tupleRegion P k D, b r.val * tupleAmplitude r.val *
    productBasis (fun p => rawLocalBasis (root p)) (tupleAssignment r.val) t

/-- Expand the weighted residue sum as a product over tuple coordinates. -/
lemma weightedResidueWeight_eq_sum {P k : ℕ} (D : ℝ)
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (b : DivisorTuple P k → ℝ)
    (t : (p : PrimeIndex P) → Fin p.val) :
    weightedResidueWeight P k D root b t =
      ∑ r ∈ tupleRegion P k D, b r *
        ∏ i, coefficient P (r i).val *
          coordinateBasis (fun p => rawLocalBasis (root p)) (r i) i t := by
  rw [weightedResidueWeight, kd (tupleRegion P k D)
    (fun r => b r * tupleAmplitude r *
      productBasis (fun p => rawLocalBasis (root p)) (tupleAssignment r) t)]
  apply zm rfl
  intro r hr
  rw [productBasis_tupleAssignment _ (fun _ _ => rfl) r (z2.mp hr).2.1 t,
    tupleAmplitude, zn, mul_assoc]

/-- Bound the weighted second moment by the Gram factor times its diagonal mass. -/
lemma weightedResidueWeight_second_moment_le {P k : ℕ} (hP : Squarefree P)
    {D M : ℝ} (hM : 1 < M) (hmin : ∀ p ∈ P.primeFactors, M ≤ (p : ℝ))
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (hroot : ∀ p, z6 (root p))
    (b : DivisorTuple P k → ℝ) :
    zh zc (fun t => weightedResidueWeight P k D root b t ^ 2) ≤
      z1 ((k : ℝ) * z0 D / ((M - 1) * z0 M)) *
        ∑ r ∈ tupleRegion P k D, tupleMass r * b r ^ 2 := by
  classical
  have hsize (p : PrimeIndex P) : 1 < p.val :=
    (z5 p.property).one_lt
  have hmass :
      (∑ r : tupleRegion P k D, (b r.val * tupleNormalizedCoefficient r.val) ^ 2) =
        ∑ r ∈ tupleRegion P k D, tupleMass r * b r ^ 2 := by
    rw [← qi (tupleRegion P k D) (fun r => tupleMass r * b r ^ 2)]
    apply zm rfl
    intro r _
    rw [mul_pow, tupleNormalizedCoefficient_sq hP r.val
      (z2.mp r.property).2.1, mul_comm]
  have hweight (t : (p : PrimeIndex P) → Fin p.val) :
      (∑ r : tupleRegion P k D, (b r.val * tupleNormalizedCoefficient r.val) *
        productBasis (fun p => localBasis (root p)) (tupleAssignment r.val) t) =
      weightedResidueWeight P k D root b t := by
    simp only [tupleNormalizedCoefficient, mul_assoc,
      assignmentNormalizer_mul_basis _ hsize, weightedResidueWeight]
  have hbound (r : tupleRegion P k D) :
      (∏ p : PrimeIndex P, localRow p.val k (tupleAssignment r.val p)) - 1 ≤
        z1 ((k : ℝ) * z0 D / ((M - 1) * z0 M)) - 1 := by
    apply sub_le_sub_right _ 1
    apply assignment_row_bound_all (fun p : PrimeIndex P => p.val)
      (tupleAssignment r.val) hM (fun p => hmin p.val p.property)
    rw [assignmentProduct_tupleAssignment hP r.val (z2.mp r.property).2.1]
    exact (z2.mp r.property).2.2
  have h := indexed_product_second_moment (fun p : PrimeIndex P => p.val) hsize root hroot
    (fun r : tupleRegion P k D => tupleAssignment r.val) (tupleAssignment_injective hP D)
    (fun r => b r.val * tupleNormalizedCoefficient r.val) _ hbound
  simp only [hweight, hmass] at h
  linarith [(abs_le.mp h).2]

/-- A replaced weight is a weight on smaller tuples with coefficient-remainder factors. -/
lemma replacedResidueWeight_eq_weighted {P k : ℕ} (hP : Squarefree P) (D : ℝ)
    (root : (p : PrimeIndex P) → Fin (k + 1) → Fin p.val) (i : Fin (k + 1))
    (t : (p : PrimeIndex P) → Fin p.val) :
    replacedResidueWeight P (k + 1) D root i t =
      weightedResidueWeight P k D (fun p j => root p (i.succAbove j))
        (fun r => coefficientRemainder P (tupleProduct r) D) t := by
  rw [replacedResidueWeight_split hP, weightedResidueWeight_eq_sum]

/-- Control weighted diagonal mass by tilted and zero coefficient moments. -/
lemma weighted_diagonal_le {P k : ℕ} {D a b γ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (v : DivisorTuple P k → ℝ)
    (hv : ∀ r ∈ tupleRegion P k D, v r ^ 2 ≤ a * (tupleProduct r : ℝ) ^ γ + b) :
    (∑ r ∈ tupleRegion P k D, tupleMass r * v r ^ 2) ≤
      a * coefficientMoment P γ ^ k + b * coefficientMoment P 0 ^ k := by
  classical
  calc
    _ ≤ ∑ r ∈ tupleRegion P k D,
        tupleMass r * (a * (tupleProduct r : ℝ) ^ γ + b) := by
      exact z4 fun r hr =>
        mul_le_mul_of_nonneg_left (hv r hr) (tupleMass_nonneg r)
    _ ≤ ∑ r : DivisorTuple P k,
        tupleMass r * (a * (tupleProduct r : ℝ) ^ γ + b) := by
      apply z9 (j0 _)
      intro r _ _
      exact mul_nonneg (tupleMass_nonneg r)
        (add_nonneg (mul_nonneg ha (zi (z3 _) _)) hb)
    _ = a * (∑ r : DivisorTuple P k, tupleMass r * (tupleProduct r : ℝ) ^ γ) +
        b * (∑ r : DivisorTuple P k, tupleMass r) := by
      rw [zj, zj, ← zz]
      apply zm rfl
      intro r _
      ring
    _ = _ := by rw [sum_tupleMass_mul_rpow, sum_tupleMass]

/-- Bound the squared coefficient remainder by its tail and overlap contributions. -/
lemma coefficientRemainder_square_le {P m : ℕ} {β C D M : ℝ}
    (h : CoefficientEstimates P β C) (hβ : 0 ≤ β) (hm : m ∣ P)
    (hcut : (m : ℝ) ≤ D) (hM : 0 < M)
    (hmin : ∀ p ∈ P.primeFactors, M ≤ (p : ℝ)) :
    coefficientRemainder P m D ^ 2 ≤
      (2 * C ^ 2 * D ^ (-(2 * β))) * (m : ℝ) ^ (2 * β) +
        2 * (4 * z0 D / (M * z0 2)) ^ 2 := by
  have hm0 : 0 < m := qc (ne_zero_of_dvd_ne_zero h.squarefree.ne_zero hm)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hD : 0 < D := hm'.trans_le hcut
  have hs := pow_le_pow_left₀ (coefficientRemainder_nonneg h.one_lt hm0 hcut)
    (coefficientRemainder_le h hβ hm hcut hM hmin) 2
  have hp : (((m : ℝ) / D) ^ β) ^ 2 = D ^ (-(2 * β)) * (m : ℝ) ^ (2 * β) := by
    rw [← Real.rpow_mul_natCast (div_nonneg hm'.le hD.le), jp hD.le,
      Real.div_rpow hm'.le hD.le]
    norm_num
    rw [mul_comm β 2]
    ring
  have hsq := sq_nonneg (C * ((m : ℝ) / D) ^ β - 4 * z0 D / (M * z0 2))
  nlinarith [hp]

/-- Bound a replaced weight's second moment using tilted and zero coefficient moments. -/
lemma replacedResidueWeight_second_moment_le {P k : ℕ} {β C D M : ℝ}
    (h : CoefficientEstimates P β C) (hβ : 0 ≤ β) (hD : 0 < D)
    (hM : 1 < M) (hmin : ∀ p ∈ P.primeFactors, M ≤ (p : ℝ))
    (root : (p : PrimeIndex P) → Fin (k + 1) → Fin p.val) (hroot : ∀ p, z6 (root p))
    (i : Fin (k + 1)) :
    zh zc (fun t => replacedResidueWeight P (k + 1) D root i t ^ 2) ≤
      z1 ((k : ℝ) * z0 D / ((M - 1) * z0 M)) *
        ((2 * C ^ 2 * D ^ (-(2 * β))) * coefficientMoment P (2 * β) ^ k +
          2 * (4 * z0 D / (M * z0 2)) ^ 2 * coefficientMoment P 0 ^ k) := by
  classical
  simp_rw [replacedResidueWeight_eq_weighted h.squarefree]
  apply (weightedResidueWeight_second_moment_le h.squarefree hM hmin
    (fun p j => root p (i.succAbove j))
    (fun p a b hab => by simpa using hroot p hab)
    (fun r => coefficientRemainder P (tupleProduct r) D)).trans
  apply mul_le_mul_of_nonneg_left _ (xa _)
  apply weighted_diagonal_le (by positivity) (by positivity)
  intro r hr
  obtain ⟨hpair, hcut⟩ := (z2.mp hr).2
  exact coefficientRemainder_square_le h hβ (tupleProduct_dvd r hpair) hcut
    (zero_lt_one.trans hM) hmin

/-- Avoiding one coordinate's roots makes the original and replaced weights equal. -/
lemma residueWeight_eq_replaced_of_uncovered {P k : ℕ} (D : ℝ)
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (i : Fin k)
    (t : (p : PrimeIndex P) → Fin p.val) (hi : ∀ p, t p ≠ root p i) :
    residueWeight P k D root t = replacedResidueWeight P k D root i t := by
  have hlocal (p : PrimeIndex P) (j : Option (Fin k)) :
      rawLocalBasis (root p) j (t p) = replacedLocalBasis (root p) i j (t p) := by
    cases j with
    | none => rfl
    | some j =>
        by_cases h : j = i <;>
          simp [rawLocalBasis, replacedLocalBasis, h, residueFactor, hi]
  simp only [residueWeight, replacedResidueWeight, basisWeight, productBasis, hlocal]

/-- Every replaced local basis value has absolute value at most one. -/
lemma abs_replacedLocalBasis_le_one {p k : ℕ} (hp : 1 < p)
    (root : Fin k → Fin p) (i : Fin k) (j : Option (Fin k)) (t : Fin p) :
    |replacedLocalBasis root i j t| ≤ 1 := by
  cases j with
  | none => simp [replacedLocalBasis]
  | some j =>
      simp only [replacedLocalBasis]
      split_ifs
      · have hp' : (2 : ℝ) ≤ p := by exact_mod_cast qg hp
        rw [abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
        exact (div_le_one (by linarith)).mpr (by linarith)
      · exact abs_residueFactor_le_one hp _ _

/-- The replaced weight's second-moment averaging error is at most `16 * D ^ 6 / T`. -/
lemma replacedResidueWeight_interval_error {P k T : ℕ} (hP : Squarefree P) (hT : 0 < T)
    {D : ℝ} (hD : 1 ≤ D)
    (root : (p : PrimeIndex P) → Fin k → Fin p.val) (hroot : ∀ p, z6 (root p))
    (hcoeff : ∀ d ∈ P.divisors, |coefficient P d| ≤ 1) (i : Fin k) :
    |integerAverage T (fun n => replacedResidueWeight P k D root i (residueVector P n) ^ 2) -
      zh zc (fun t => replacedResidueWeight P k D root i t ^ 2)| ≤
        16 * D ^ 6 / T :=
  basisWeight_interval_error hP hT hD root hroot hcoeff (fun p => replacedLocalBasis (root p) i)
    (fun _ _ => rfl)
    (fun p j t => abs_replacedLocalBasis_le_one
      (zd.mp p.property).1.one_lt _ i j t)

/-- A second-moment gap yields an integer meeting a root in every coordinate. -/
lemma exists_simultaneous_root_of_moments {P k T : ℕ} {D L U : ℝ}
    (root : (p : PrimeIndex P) → Fin k → Fin p.val)
    (hlower : L ≤ integerAverage T (fun n => residueWeight P k D root (residueVector P n) ^ 2))
    (hupper : ∀ i,
      integerAverage T (fun n => replacedResidueWeight P k D root i (residueVector P n) ^ 2) ≤ U)
    (hgap : (k : ℝ) * U < L) :
    ∃ n < T, ∀ i : Fin k, ∃ p : PrimeIndex P, residueVector P n p = root p i := by
  classical
  by_contra! h
  have hpointwise (n : ℕ) (hn : n ∈ zl T) :
      residueWeight P k D root (residueVector P n) ^ 2 ≤
        ∑ i, replacedResidueWeight P k D root i (residueVector P n) ^ 2 := by
    obtain ⟨i, hi⟩ := h n (xs.mp hn)
    rw [residueWeight_eq_replaced_of_uncovered D root i (residueVector P n) hi]
    apply xo ?_ (xj i)
    intro j _
    exact sq_nonneg _
  apply (not_le_of_gt hgap)
  calc
    L ≤ integerAverage T (fun n => residueWeight P k D root (residueVector P n) ^ 2) := hlower
    _ ≤ ∑ i, integerAverage T
        (fun n => replacedResidueWeight P k D root i (residueVector P n) ^ 2) := by
      unfold integerAverage
      rw [← xm, x3]
      exact div_le_div_of_nonneg_right (z4 hpointwise) (z3 T)
    _ ≤ ∑ _i : Fin k, U := z4 (fun i _ => hupper i)
    _ = (k : ℝ) * U := by simp

/-- Any coefficient-estimate constant is at least one. -/
lemma CoefficientEstimates.one_le_constant {P : ℕ} {β C : ℝ}
    (h : CoefficientEstimates P β C) (hβ : 0 ≤ β) : 1 ≤ C := by
  simpa [coefficientAbsMoment_zero h.one_lt] using h.absMoment_le 0 le_rfl (by positivity)

/-- The exponential factor controlling Gram matrix row sums. -/
def gramBound (k : ℕ) (M D : ℝ) : ℝ :=
  z1 ((k : ℝ) * z0 D / ((M - 1) * z0 M))

/-- A normalized second-moment bound for a replaced residue weight. -/
def uncoveredBound (k : ℕ) (β C M D : ℝ) : ℝ :=
  gramBound k M D * (2 * C ^ 2 * D ^ (-(2 * β)) * z1 ((k : ℝ) * C * (2 * β)) +
    2 * (4 * z0 D / (M * z0 2)) ^ 2)

/-- The normalized uncovered bound is nonnegative. -/
lemma uncoveredBound_nonneg (k : ℕ) (β C M : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ uncoveredBound k β C M D := by unfold uncoveredBound gramBound; positivity

/-- Bound a replaced weight's second moment by `uncoveredBound` times the zero moment. -/
lemma replacedResidueWeight_normalized_bound {P k : ℕ} {β C D M : ℝ}
    (h : CoefficientEstimates P β C) (hβ : 0 ≤ β) (hD : 0 < D)
    (hM : 1 < M) (hmin : ∀ p ∈ P.primeFactors, M ≤ (p : ℝ))
    (root : (p : PrimeIndex P) → Fin (k + 1) → Fin p.val) (hroot : ∀ p, z6 (root p))
    (i : Fin (k + 1)) :
    zh zc (fun t => replacedResidueWeight P (k + 1) D root i t ^ 2) ≤
      uncoveredBound k β C M D * coefficientMoment P 0 ^ k := by
  have hγ : 0 ≤ 2 * β := mul_nonneg (by norm_num) hβ
  have hmoment := coefficientMoment_pow_le h.one_lt
    (zero_le_one.trans (h.one_le_constant hβ)) hγ
    (h.moment_control (2 * β) hγ le_rfl) k
  apply (replacedResidueWeight_second_moment_le h hβ hD hM hmin root hroot i).trans
  unfold uncoveredBound gramBound
  calc
    _ ≤ z1 ((k : ℝ) * z0 D / ((M - 1) * z0 M)) *
        ((2 * C ^ 2 * D ^ (-(2 * β))) *
            (coefficientMoment P 0 ^ k * z1 ((k : ℝ) * C * (2 * β))) +
          2 * (4 * z0 D / (M * z0 2)) ^ 2 * coefficientMoment P 0 ^ k) := by
      gcongr
    _ = _ := by ring

/-- The normalized diagonal mass loses only a power tail and prime collisions. -/
lemma diagonalMass_normalized_lower {P M k : ℕ} {β C D : ℝ}
    (h : CoefficientEstimates P β C) (hβ : 0 ≤ β) (hD : 0 < D)
    (hM : 0 < M) (hmin : ∀ p ∈ P.primeFactors, M < p) :
    (1 - (D ^ (-β) * z1 ((k : ℝ) * C * β) + 16 * (k : ℝ) ^ 2 / M)) *
      coefficientMoment P 0 ^ k ≤ diagonalMass P k D := by
  have hmoment := coefficientMoment_pow_le h.one_lt
    (zero_le_one.trans (h.one_le_constant hβ)) hβ
    (h.moment_control β hβ (by linarith)) k
  have hloss := diagonalMass_tail_collision (k := k) h hM hmin hD hβ
  have htail := mul_le_mul_of_nonneg_left hmoment (zi hD.le (-β))
  nlinarith

/-- The finite weighted sieve, with every numerical loss displayed explicitly. -/
theorem finite_simultaneous_roots {P M k T : ℕ} {β C D : ℝ}
    (h : CoefficientEstimates P β C) (hβ : 0 ≤ β) (hD : 1 ≤ D)
    (hM : 1 < M) (hT : 0 < T) (hmin : ∀ p ∈ P.primeFactors, M < p)
    (root : (p : PrimeIndex P) → Fin (k + 1) → Fin p.val) (hroot : ∀ p, z6 (root p))
    (htail : D ^ (-β) * z1 (((k + 1 : ℕ) : ℝ) * C * β) +
      16 * (((k + 1 : ℕ) : ℝ)) ^ 2 / M ≤ 1 / 2)
    (hgram : gramBound (k + 1) M D ≤ 5 / 4)
    (herr : 16 * D ^ 6 / T ≤ 1 / 8)
    (hbad : (((k + 1 : ℕ) : ℝ)) * (uncoveredBound k β C M D + 16 * D ^ 6 / T) < 1 / 4) :
    ∃ n < T, ∀ i : Fin (k + 1), ∃ p : PrimeIndex P, residueVector P n p = root p i := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hM' : (1 : ℝ) < M := by exact_mod_cast hM
  have hmin' : ∀ p ∈ P.primeFactors, (M : ℝ) ≤ p := by
    intro p hp
    exact_mod_cast (hmin p hp).le
  let A := coefficientMoment P 0 ^ (k + 1)
  have hbase := coefficientMoment_ge_one h.squarefree.ne_zero 0
  have hA : 1 ≤ A := one_le_pow₀ hbase
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hdiag : A / 2 ≤ diagonalMass P (k + 1) D := by
    have hlower := diagonalMass_normalized_lower (k := k + 1) h hβ hD0 (by omega) hmin
    change (1 - _) * A ≤ _ at hlower
    nlinarith only [hlower, mul_le_mul_of_nonneg_right htail hA0.le]
  apply exists_simultaneous_root_of_moments (D := D) root
    (L := A / 4) (U := (uncoveredBound k β C M D + 16 * D ^ 6 / T) * A)
  · have hmoment := (abs_le.mp (residueWeight_second_moment_bound (D := D) h.squarefree
      (Nat.succ_pos k) hM' hmin' root hroot)).1
    have herror := (abs_le.mp
      (residueWeight_interval_error h.squarefree hT hD root hroot h.abs_le_one)).1
    have hgram' := mul_le_mul_of_nonneg_right hgram (diagonalMass_nonneg P (k + 1) D)
    unfold gramBound at hgram'
    nlinarith only [hmoment, herror, hgram', hdiag, herr, hA]
  · intro i
    have hscale : coefficientMoment P 0 ^ k ≤ A := by
      simpa only [A, pow_succ] using
        le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hbase) k) hbase
    have hmoment := (replacedResidueWeight_normalized_bound h hβ hD0 hM' hmin' root hroot i).trans
      (mul_le_mul_of_nonneg_left hscale (uncoveredBound_nonneg k β C M hD0.le))
    have herror := (abs_le.mp
      (replacedResidueWeight_interval_error h.squarefree hT hD root hroot h.abs_le_one i)).2
    have he0 : 0 ≤ 16 * D ^ 6 / (T : ℝ) := by positivity
    nlinarith only [hmoment, herror, mul_le_mul_of_nonneg_left hA he0]
  · nlinarith only [mul_lt_mul_of_pos_right hbad hA0]

/-- The divisor-product cutoff `exp (x / 8)`. -/
def sieveD (x : ℝ) : ℝ := z1 (x / 8)

/-- The averaging interval length, given by the integer part of `exp x`. -/
def sieveT (x : ℝ) : ℕ := ⌊z1 x⌋₊

/-- Rewrite `exp (-n * log x)` as `1 / x ^ n`. -/
lemma exp_neg_nat_mul_log {x : ℝ} (hx : 0 < x) (n : ℕ) :
    z1 (-(n : ℝ) * z0 x) = 1 / x ^ n := by
  rw [neg_mul, Real.exp_neg, xr, xq hx, one_div]

/-- The truncation tail is at most `1 / x ^ 3` under the sieve size bounds. -/
lemma truncated_exponential_le {n : ℕ} {x β C : ℝ} (hx : 0 < x) (hβ : 0 ≤ β)
    (hsize : (n : ℝ) * C ≤ x / 16) (hlog : 48 * z0 x ≤ x * β) :
    sieveD x ^ (-β) * z1 ((n : ℝ) * C * β) ≤ 1 / x ^ 3 := by
  rw [sieveD, zp (x5 _), xb, ← qo,
    ← exp_neg_nat_mul_log hx 3]
  apply zg.mpr
  nlinarith [mul_le_mul_of_nonneg_right hsize hβ]

/-- The truncation tail with doubled exponent is at most `1 / x ^ 6`. -/
lemma truncated_double_exponential_le {n : ℕ} {x β C : ℝ} (hx : 0 < x) (hβ : 0 ≤ β)
    (hsize : (n : ℝ) * C ≤ x / 16) (hlog : 48 * z0 x ≤ x * β) :
    sieveD x ^ (-(2 * β)) * z1 ((n : ℝ) * C * (2 * β)) ≤ 1 / x ^ 6 := by
  rw [sieveD, zp (x5 _), xb, ← qo,
    ← exp_neg_nat_mul_log hx 6]
  apply zg.mpr
  nlinarith [mul_le_mul_of_nonneg_right hsize hβ]

/-- Bound the Gram factor by `exp (1 / x ^ 2)`. -/
lemma gramBound_le_simple {n : ℕ} {M x : ℝ} (hx : 1 ≤ x) (hn : (n : ℝ) ≤ x)
    (hM : x ^ 4 ≤ M - 1) (hlog : 1 ≤ z0 M) :
    gramBound n M (sieveD x) ≤ z1 (1 / x ^ 2) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hM0 : 0 < M - 1 := (pow_pos hx0 4).trans_le hM
  unfold gramBound sieveD
  rw [xb]
  apply zg.mpr
  calc
    (n : ℝ) * (x / 8) / ((M - 1) * z0 M) ≤ x * x / (x ^ 4 * 1) := by
      gcongr
      linarith
    _ = 1 / x ^ 2 := by field_simp

/-- The collision contribution is at most `16 / x ^ 2`. -/
lemma collisionBound_le_simple {n : ℕ} {M x : ℝ} (hx : 0 < x)
    (hn : (n : ℝ) ≤ x) (hM : x ^ 4 ≤ M) :
    16 * (n : ℝ) ^ 2 / M ≤ 16 / x ^ 2 := by
  calc
    16 * (n : ℝ) ^ 2 / M ≤ 16 * x ^ 2 / x ^ 4 := by gcongr
    _ = 16 / x ^ 2 := by field_simp

/-- The overlap contribution is at most `1 / (log 2 * x ^ 3)`. -/
lemma overlapBound_le_simple {M x : ℝ} (hx : 0 < x) (hM : x ^ 4 ≤ M) :
    4 * z0 (sieveD x) / (M * z0 2) ≤ 1 / (z0 2 * x ^ 3) := by
  rw [sieveD, xb]
  calc
    4 * (x / 8) / (M * z0 2) ≤ x / (x ^ 4 * z0 2) := by
      gcongr
      linarith
    _ = 1 / (z0 2 * x ^ 3) := by field_simp

/-- Bound the normalized uncovered contribution by an explicit multiple of `1 / x ^ 6`. -/
lemma uncoveredBound_le_simple {n : ℕ} {M x β C : ℝ} (hx : 1 ≤ x)
    (hβ : 0 ≤ β) (hn : (n : ℝ) ≤ x) (hsize : (n : ℝ) * C ≤ x / 16)
    (hlog : 48 * z0 x ≤ x * β) (hM : x ^ 4 ≤ M - 1) (hlogM : 1 ≤ z0 M)
    (hgram : z1 (1 / x ^ 2) ≤ 5 / 4) :
    uncoveredBound n β C M (sieveD x) ≤ (5 / 4) * (2 * C ^ 2 + 2 / (z0 2) ^ 2) / x ^ 6 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hM' : x ^ 4 ≤ M := hM.trans (sub_le_self _ zero_le_one)
  have hM0 : 0 < M := (pow_pos hx0 4).trans_le hM'
  have hgram' := (gramBound_le_simple hx hn hM hlogM).trans hgram
  have hexp := truncated_double_exponential_le hx0 hβ hsize hlog
  have hover := overlapBound_le_simple hx0 hM'
  have hover0 : 0 ≤ 4 * z0 (sieveD x) / (M * z0 2) := by
    rw [sieveD, xb]
    positivity
  calc
    uncoveredBound n β C M (sieveD x) ≤
        (5 / 4) * (2 * C ^ 2 * (1 / x ^ 6) +
          2 * (1 / (z0 2 * x ^ 3)) ^ 2) := by
      unfold uncoveredBound
      rw [mul_assoc (2 * C ^ 2)]
      gcongr
      unfold sieveD
      positivity
    _ = _ := by ring

/-- For `x ≥ 2`, the lower sieve cutoff exceeds `x ^ 4` by at least one. -/
lemma sieveZ_lower {x : ℝ} (hx : 2 ≤ x) : x ^ 4 ≤ (sieveZ x : ℝ) - 1 := by
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  have hx4 : 16 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 4)]
  have hx6 : 4 * x ^ 4 ≤ x ^ 6 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (sq_nonneg (x ^ 2))]
  unfold sieveZ
  nlinarith [x0 (x ^ 6)]

/-- The integer averaging length is at least half of `exp x`. -/
lemma sieveT_lower {x : ℝ} (hx : 2 ≤ x) : z1 x / 2 ≤ (sieveT x : ℝ) := by
  unfold sieveT
  linarith [zv x, x0 (z1 x)]

/-- The interval averaging error is at most `32 / x ^ 3`. -/
lemma intervalError_le_simple {x : ℝ} (hx : 2 ≤ x) (hlog : 12 * z0 x ≤ x) :
    16 * sieveD x ^ 6 / sieveT x ≤ 32 / x ^ 3 := by
  have hx0 : 0 < x := by linarith
  calc
    16 * sieveD x ^ 6 / sieveT x ≤ 16 * sieveD x ^ 6 / (z1 x / 2) := by
      gcongr
      exact sieveT_lower hx
    _ = 32 * z1 (-x / 4) := by
      rw [sieveD, ← xr]
      norm_num only [qa]
      calc
        _ = 32 * (z1 (6 * (x / 8)) / z1 x) := by ring
        _ = _ := by rw [← Real.exp_sub]; congr 1; congr 1; ring
    _ ≤ 32 * z1 (-(3 : ℝ) * z0 x) := by
      gcongr
      linarith
    _ = 32 / x ^ 3 := by
      have he : z1 (-(3 : ℝ) * z0 x) = 1 / x ^ 3 := by
        simpa only [qa] using exp_neg_nat_mul_log hx0 3
      rw [he]
      ring

/-- The sieve tilt eventually satisfies `48 * log x ≤ x * sieveBeta x`. -/
lemma eventually_sieve_beta_scale : ∀ᶠ x : ℝ in zb,
    48 * z0 x ≤ x * sieveBeta x := by
  filter_upwards [jn (0 : ℝ),
    zt.eventually_ge_atTop 3] with x hx hlog
  have hpow : (48 : ℝ) ≤ (z0 x) ^ 4 := by
    calc
      (48 : ℝ) ≤ 3 ^ 4 := by norm_num
      _ ≤ (z0 x) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog 4
  calc
    48 * z0 x ≤ (z0 x) ^ 4 * z0 x :=
      mul_le_mul_of_nonneg_right hpow (by linarith)
    _ = x * sieveBeta x := by
      unfold sieveBeta sieveUpperLog
      field_simp

/-- The numerical sieve error bounds hold for all sufficiently large `x`. -/
lemma eventually_simple_sieve_bounds (C : ℝ) : ∀ᶠ x : ℝ in zb,
    z1 (1 / x ^ 2) ≤ 5 / 4 ∧
    1 / x ^ 3 + 16 / x ^ 2 ≤ 1 / 2 ∧
    32 / x ^ 3 ≤ 1 / 8 ∧
    ((5 / 4) * (2 * C ^ 2 + 2 / (z0 2) ^ 2)) / x ^ 5 + 32 / x ^ 2 < 1 / 4 := by
  have h (n : ℕ) (hn : n ≠ 0) :
      zy (fun x : ℝ => 1 / x ^ n) zb (nhds 0) := by
    simpa [one_div, hn] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow n
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₅ := h 5 (by decide)
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp h₂
  have htail := h₃.add (h₂.const_mul 16)
  have herr := h₃.const_mul 32
  have hbad := (h₅.const_mul ((5 / 4) * (2 * C ^ 2 + 2 / (z0 2) ^ 2))).add
    (h₂.const_mul 32)
  filter_upwards [hexp.eventually (gt_mem_nhds (by norm_num : z1 0 < 5 / 4)),
    htail.eventually (gt_mem_nhds (by norm_num : 0 + 16 * 0 < (1 : ℝ) / 2)),
    herr.eventually (gt_mem_nhds (by norm_num : 32 * 0 < (1 : ℝ) / 8)),
    hbad.eventually (gt_mem_nhds (by simp :
      ((5 / 4) * (2 * C ^ 2 + 2 / (z0 2) ^ 2)) * 0 + 32 * 0 < (1 : ℝ) / 4))]
    with x hexp htail herr hbad
  exact ⟨hexp.le, by simpa only [mul_one_div] using htail.le,
    by simpa only [mul_one_div] using herr.le,
    by simpa only [mul_one_div] using hbad⟩

/-- The density threshold for simultaneously hitting all root families. -/
def sieveDelta : ℝ := 1 / (64 * weightConstant)

/-- The simultaneous-root density threshold is positive. -/
lemma sieveDelta_pos : 0 < sieveDelta := by
  exact one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans weightConstant_gt_one))

/-- The simultaneous-root density threshold is less than one half. -/
lemma sieveDelta_lt_half : sieveDelta < 1 / 2 := by
  unfold sieveDelta
  apply one_div_lt_one_div_of_lt (by norm_num)
  linarith [weightConstant_gt_one]

/-- For large `x`, sufficiently small families of distinct roots can be hit simultaneously. -/
lemma eventually_simultaneous_roots : ∀ᶠ x : ℝ in zb,
    ∀ k : ℕ, (((k + 1 : ℕ) : ℝ)) ≤ sieveDelta * x →
    ∀ root : (p : PrimeIndex (sieveP x)) → Fin (k + 1) → Fin p.val,
    (∀ p, z6 (root p)) →
    ∃ n < sieveT x, ∀ i : Fin (k + 1), ∃ p : PrimeIndex (sieveP x),
      residueVector (sieveP x) n p = root p i := by
  have hlog : zy (fun x : ℝ => z0 x / x)
      zb (nhds 0) := by
    simpa using x1 1 0 1 one_ne_zero
  filter_upwards [eventually_sieve_coefficient_estimates, eventually_sieve_beta_scale,
    eventually_simple_sieve_bounds weightConstant, ze (2 : ℝ),
    tendsto_sieveZ.eventually_ge_atTop 2, tendsto_log_sieveZ.eventually_ge_atTop 1,
    hlog.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 12)]
    with x hcoeff hbeta ⟨hgram, htail, herr, hbad⟩ hx hZ hlogZ hlog
  intro k hk root hroot
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hC : 0 < weightConstant := zero_lt_one.trans weightConstant_gt_one
  have hn : ((k + 1 : ℕ) : ℝ) ≤ x := by
    have := mul_le_mul_of_nonneg_right sieveDelta_lt_half.le hx0.le
    linarith
  have hsize : ((k + 1 : ℕ) : ℝ) * weightConstant ≤ x / 16 := by
    calc
      _ ≤ (sieveDelta * x) * weightConstant := mul_le_mul_of_nonneg_right hk hC.le
      _ = x / 64 := by unfold sieveDelta; field_simp
      _ ≤ x / 16 := by linarith
  have hkn : (k : ℝ) ≤ x := by
    norm_num only [x6, zs] at hn
    linarith
  have hksize : (k : ℝ) * weightConstant ≤ x / 16 := by
    have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    exact (mul_le_mul_of_nonneg_right this hC.le).trans hsize
  have hM := sieveZ_lower hx
  have hM' : x ^ 4 ≤ (sieveZ x : ℝ) := hM.trans (sub_le_self _ zero_le_one)
  have hmin : ∀ p ∈ (sieveP x).primeFactors, sieveZ x < p := by
    intro p hp
    obtain ⟨hp, hdvd, _⟩ := zd.mp hp
    exact (mem_auxiliaryPrimes.mp (prime_dvd_auxiliaryProduct hp hdvd)).2.1
  have hT : 0 < sieveT x := by
    exact_mod_cast (half_pos (x5 x)).trans_le (sieveT_lower hx)
  have herror := intervalError_le_simple hx (by
    have := (div_le_iff₀ hx0).mp hlog
    linarith)
  apply finite_simultaneous_roots hcoeff.2 hcoeff.1.le
    (show 1 ≤ sieveD x by unfold sieveD; exact qq (by linarith))
    (by omega : 1 < sieveZ x) hT hmin root hroot
  · exact (add_le_add (truncated_exponential_le hx0 hcoeff.1.le hsize hbeta)
      (collisionBound_le_simple hx0 hn hM')).trans htail
  · exact (gramBound_le_simple hx1 hn hM hlogZ).trans hgram
  · exact herror.trans herr
  · have huncovered := uncoveredBound_le_simple hx1 hcoeff.1.le hkn hksize hbeta
      hM hlogZ hgram
    calc
      _ ≤ x * (((5 / 4) * (2 * weightConstant ^ 2 + 2 / (z0 2) ^ 2)) / x ^ 6 +
          32 / x ^ 3) := by
        gcongr
        exact add_nonneg
          (uncoveredBound_nonneg k (sieveBeta x) weightConstant (sieveZ x) (xa _))
          (by positivity)
      _ = ((5 / 4) * (2 * weightConstant ^ 2 + 2 / (z0 2) ^ 2)) / x ^ 5 +
          32 / x ^ 2 := by field_simp
      _ < 1 / 4 := hbad

/-- The upper sieve cutoff is eventually below the primorial up to `x`. -/
lemma eventually_sieveY_lt_primorial : ∀ᶠ x : ℝ in zb,
    sieveY x < primorial ⌊x⌋₊ := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hpower : zy (fun x : ℝ => 1 / (z0 x) ^ 5)
      zb (nhds 0) := by
    simpa [one_div] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp zt).pow 5
  have hconstant : zy (fun x : ℝ => z0 2 / x)
      zb (nhds 0) := tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hlog : zy (fun x : ℝ => z0 (x + 2) / x)
      zb (nhds 0) := by
    simpa [Function.comp_def] using
      (x1 1 (-2) 1 one_ne_zero).comp
        (Filter.tendsto_atTop_add_const_right zb 2 Filter.tendsto_id)
  have hsqrt : zy (fun x : ℝ => C / q8 x)
      zb (nhds 0) := tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hsmall := ((hpower.add hconstant).add hlog).add hsqrt
  filter_upwards [ze (1 : ℝ),
    hsmall.eventually_lt_const (by simpa using zq (by norm_num : (1 : ℝ) < 2))]
    with x hx hsmall
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hpower_eq : 1 / (z0 x) ^ 5 = sieveUpperLog x / x := by
    rw [sieveUpperLog, div_right_comm, div_self hx0.ne']
  have hsqrt_eq : C / q8 x = C * q8 x / x := by
    apply (div_eq_div_iff (Real.sqrt_pos.mpr hx0).ne' hx0.ne').mpr
    rw [mul_assoc, Real.mul_self_sqrt hx0.le]
  rw [hpower_eq, hsqrt_eq, ← add_div, ← add_div, ← add_div] at hsmall
  have htheta : sieveUpperLog x < Chebyshev.theta x := by
    have hbound := (div_lt_iff₀ hx0).mp hsmall
    linarith [Chebyshev.psi_ge' hx0.le, hC x]
  unfold sieveY
  apply (Nat.floor_lt (x5 _).le).mpr
  calc
    z1 (sieveUpperLog x) < z1 (Chebyshev.theta x) :=
      Real.exp_lt_exp.mpr htheta
    _ = (primorial ⌊x⌋₊ : ℝ) := by
      rw [Chebyshev.theta_eq_log_primorial, xq (by
        exact_mod_cast primorial_pos ⌊x⌋₊)]

/-- Construct distinct modular roots forcing divisibility of the translated linear forms. -/
lemma exists_linear_roots {p k Q b : ℕ} (hp : p.Prime) (hQ : Q.Coprime p)
    (s : Fin k → ℕ) (hs : z6 s) (hsmall : ∀ i, s i < p) :
    ∃ root : Fin k → Fin p, z6 root ∧
      ∀ n i, n % p = (root i).val → p ∣ b + Q * (n + 1) + s i := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hQ' : (Q : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime Q p).mpr hQ).ne_zero
  let root (i : Fin k) : Fin p :=
    ⟨(-(b + Q + s i : ZMod p) / Q).val, ZMod.val_lt _⟩
  refine ⟨root, ?_, ?_⟩
  · intro i j hij
    have h := congrArg (fun a : Fin p => (a.val : ZMod p) * Q) hij
    simp only [root, k1, div_mul_cancel₀ _ hQ', neg_inj,
      add_right_inj] at h
    apply hs
    simpa only [jt, q3 (hsmall i), q3 (hsmall j)]
      using (ZMod.natCast_eq_natCast_iff (s i) (s j) p).mp h
  · intro n i hn
    have hn' : (n : ZMod p) = -(b + Q + s i : ZMod p) / Q := by
      have h := congrArg (fun a : ℕ => (a : ZMod p)) hn
      simpa only [root, ZMod.natCast_mod, k1] using h
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    rw [hn']
    field_simp
    ring


end
end LongGapsBetweenPrimes



/- A finite averaging bound for failures of divisibility by a fixed modulus. -/

namespace SeedAverage

/-- Sum over the half-open interval starting at `a` with length `n`. -/
def intervalSum (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => intervalSum f a n + f (a+n)

theorem intervalSum_add (f : Nat → Nat) (a m n : Nat) :
    intervalSum f a (m+n) = intervalSum f a m + intervalSum f (a+m) n := by
  induction n with
  | zero => simp [intervalSum]
  | succ n ih => simp [intervalSum, ih, Nat.add_assoc]

theorem intervalSum_mono_length (f : Nat → Nat) {a m n : Nat} (h : m ≤ n) :
    intervalSum f a m ≤ intervalSum f a n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [intervalSum_add]
  omega

theorem shifted_sum_le (f : Nat → Nat) (a d n : Nat) :
    intervalSum f (a+d) n ≤ intervalSum f a (d+n) := by
  rw [intervalSum_add]
  omega

theorem intervalSum_pointwise_add (f g : Nat → Nat) (a n : Nat) :
    intervalSum (fun i => f i + g i) a n = intervalSum f a n + intervalSum g a n := by
  induction n with
  | zero => simp [intervalSum]
  | succ n ih => simp only [intervalSum, ih]; omega

theorem intervalSum_shift (f : Nat → Nat) (a d n : Nat) :
    intervalSum (fun i => f (i+d)) a n = intervalSum f (a+d) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [intervalSum, ih, xx a n d]

theorem sum_of_windows_le (f : Nat → Nat) (a n h : Nat) :
    intervalSum (fun t => intervalSum f t h) a n ≤ h * intervalSum f a (n+h) := by
  induction h with
  | zero =>
    simp only [intervalSum, Nat.zero_mul]
    induction n with
    | zero => simp [intervalSum]
    | succ n ih => simpa [intervalSum] using ih
  | succ h ih =>
    change intervalSum (fun t => intervalSum f t h + f (t+h)) a n ≤ _
    rw [intervalSum_pointwise_add, intervalSum_shift]
    have tail := shifted_sum_le f a h n
    have mono := intervalSum_mono_length f (a := a) (m := n+h) (n := n+(h+1)) (by omega)
    have first := xt h mono
    rw [Nat.succ_mul]
    exact qu (q6 ih first) (q6 (by simpa [jy h n] using tail) mono)

theorem constant_lower (f : Nat → Nat) (a n b : Nat)
    (hs : ∀ j, j < n → b ≤ f (a+j)) : n*b ≤ intervalSum f a n := by
  induction n with
  | zero => simp [intervalSum]
  | succ n ih =>
    simp only [intervalSum, Nat.succ_mul]
    exact qu (ih (fun j hj => hs j (by omega))) (hs n (by omega))

/-- Some seed in a prescribed block has at most the specified budget
of failures, whenever the total mass across the longer interval satisfies the bound. -/
theorem exists_seed_le (f : Nat → Nat) (a n h r : Nat) (hn : 0 < n)
    (hbudget : h * intervalSum f a (n+h) ≤ n*r) :
    ∃ j < n, intervalSum f (a+j) h ≤ r := by
  apply Classical.byContradiction
  intro hnseed
  have all_bad : ∀ j, j < n → r+1 ≤ intervalSum f (a+j) h := by
    intro j hj
    apply j9
    exact fun hf => hnseed ⟨j,hj,hf⟩
  have lower := constant_lower (fun t => intervalSum f t h) a n (r+1) all_bad
  have total := q6 (sum_of_windows_le f a n h) hbudget
  rw [Nat.mul_succ] at lower
  omega

/-- For shifts A in [w,2w], the tested offsets are A+1 through A+h. -/
theorem exists_divisibility_seed (M w h r : Nat)
    (budget : h * intervalSum (fun m => if m ∣ M then 0 else 1)
      (w+1) (w+1+h) ≤ (w+1)*r) :
    ∃ A, w ≤ A ∧ A ≤ 2*w ∧
      intervalSum (fun m => if m ∣ M then 0 else 1) (A+1) h ≤ r := by
  obtain ⟨j,hj,hit⟩ := exists_seed_le _ (w+1) (w+1) h r (by omega) budget
  refine ⟨w+j, by omega, by omega, ?_⟩
  simpa only [xx w 1 j] using hit

/-- Number of listed moduli that divide m, with repetitions allowed. -/
def hits (qs : List Nat) (m : Nat) : Nat :=
  (qs.map (fun q => if q ∣ m then 1 else 0)).sum

theorem hits_pos_of_mem {qs : List Nat} {q m : Nat}
    (hq : q ∈ qs) (hd : q ∣ m) : 1 ≤ hits qs m := by
  induction qs with
  | nil => simp at hq
  | cons p qs ih =>
    rcases List.mem_cons.mp hq with rfl | h
    · simp [hits, hd]
    · have := ih h
      change 1 ≤ (if p ∣ m then 1 else 0) + hits qs m
      omega

theorem sum_multiples (q z : Nat) :
    intervalSum (fun m => if q ∣ m then 1 else 0) 1 z = z/q := by
  induction z with
  | zero => simp [intervalSum]
  | succ z ih =>
    rw [Nat.succ_div]
    simp only [intervalSum, ih, jy 1 z]

theorem sum_hits (qs : List Nat) (z : Nat) :
    intervalSum (hits qs) 1 z = (qs.map (fun q => z/q)).sum := by
  induction qs with
  | nil =>
    induction z with
    | zero => rfl
    | succ z ih => simpa [intervalSum, hits] using ih
  | cons q qs ih =>
    change intervalSum (fun m => (if q ∣ m then 1 else 0) + hits qs m) 1 z =
      z/q + (qs.map (fun p => z/p)).sum
    rw [intervalSum_pointwise_add, sum_multiples, ih]

theorem sum_mono (f g : Nat → Nat) (a n : Nat)
    (hfg : ∀ j, j < n → f (a+j) ≤ g (a+j)) :
    intervalSum f a n ≤ intervalSum g a n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact qu (ih (fun j hj => hfg j (by omega))) (hfg n (by omega))

/-- A finite union bound and averaging over seeds. Supply a list qs of
obstructions to m dividing M. The resulting budget uses the exact number
of positive multiples of each q up to the endpoint. -/
theorem exists_seed_of_obstructions (M w h r : Nat) (qs : List Nat)
    (hcovers : ∀ m, 0 < m → m ≤ 2*w+h+1 → ¬ m ∣ M → ∃ q ∈ qs, q ∣ m)
    (hbudget : h * (qs.map (fun q => (2*w+h+1)/q)).sum ≤ (w+1)*r) :
    ∃ A, w ≤ A ∧ A ≤ 2*w ∧
      intervalSum (fun m => if m ∣ M then 0 else 1) (A+1) h ≤ r := by
  apply exists_divisibility_seed
  apply q6 _ hbudget
  apply xt
  have hbound := sum_mono (fun m => if m ∣ M then 0 else 1) (hits qs) (w+1) (w+1+h) (by
    intro j hj
    by_cases hd : w+1+j ∣ M
    · simp [hd]
    · simp only [hd, if_false]
      obtain ⟨q, hq, hm⟩ := hcovers _ (by omega) (by omega) hd
      exact hits_pos_of_mem hq hm)
  have shifted := shifted_sum_le (hits qs) 1 w (w+1+h)
  rw [jy 1 w, show w+(w+1+h)=2*w+h+1 by omega, sum_hits] at shifted
  exact q6 hbound shifted

end SeedAverage


/-
# Divisor certificates on a translated arithmetic progression

This finite lemma assembles the two kinds of divisor certificate used in
the factorial-window argument. The first hypothesis on root families is
the interface of the simultaneous-residue theorem. The second is the
interface of the linear-root lemma applied separately to each modulus.
No primality assumption is necessary for the assembly step itself.

The root supplied by the linear-root lemma corresponds to the point
`b + M * (t + 1)`. The progression can therefore start one step before
the first candidate. All interval offsets are ordinary natural numbers.
-/

namespace TranslatedDivisorCover

/-- If every exceptional offset has a simultaneous modular hit and all
remaining offsets have a suitable divisor of both the initial translate
and the progression modulus, a single progression point has a divisor
certificate at every offset. -/
theorem of_simultaneous_roots
    {A : Type} {k H b M T W U : Nat}
    (P : A → Nat) (s : Fin k → Nat)
    (hsim : ∀ root : (p : A) → Fin k → Fin (P p),
      (∀ p i j, root p i = root p j → i = j) →
      ∃ t < T, ∀ i, ∃ p : A, t % P p = (root p i).val)
    (hlinear : ∀ p : A, ∃ root : Fin k → Fin (P p),
      (∀ i j, root i = root j → i = j) ∧
      ∀ t i, t % P p = (root i).val → P p ∣ b + M * (t + 1) + s i)
    (hbound : ∀ p : A, W < P p ∧ P p < U)
    (hgood : ∀ i, 1 ≤ i → i ≤ H →
      (∀ j, s j ≠ i) → ∃ d, W < d ∧ d < U ∧ d ∣ b + i ∧ d ∣ M) :
    ∃ t < T, ∀ i, 1 ≤ i → i ≤ H →
      ∃ d, W < d ∧ d < U ∧ d ∣ b + M * (t + 1) + i := by
  classical
  let root (p : A) := Classical.choose (hlinear p)
  have hr (p : A) := Classical.choose_spec (hlinear p)
  obtain ⟨t, ht, hhit⟩ := hsim root (fun p => (hr p).1)
  refine ⟨t, ht, ?_⟩
  intro i hi hiH
  by_cases he : ∃ j, s j = i
  · obtain ⟨j, rfl⟩ := he
    obtain ⟨p, hp⟩ := hhit j
    exact ⟨P p, (hbound p).1, (hbound p).2, (hr p).2 t j hp⟩
  · have hne (j) : s j ≠ i := fun hj => he ⟨j, hj⟩
    obtain ⟨d, hdW, hdU, hd, hdM⟩ := hgood i hi hiH hne
    refine ⟨d, hdW, hdU, ?_⟩
    have h : d ∣ (b + i) + M * (t + 1) :=
      k7 hd (js hdM _)
    simpa only [xx b i] using h

/-- If a divisor of `p * s` lies strictly between `W` and its square
root, the cofactor `s` must exceed `W` whenever `p` is prime. We use
only the characterization of primality by divisors, so the proof remains
independent of any number-theory library. -/
theorem cofactor_gt_of_divisor
    {W d p s : Nat} (hWd : W < d) (hsq : d * d < p * s)
    (hd : d ∣ p * s) (hprime : ∀ k, k ∣ p → k = 1 ∨ k = p) :
    W < s := by
  by_cases hs : d ≤ s
  · exact Nat.lt_of_lt_of_le hWd hs
  have hp : d < p := by
    apply j9
    intro hpd
    have hsd : s ≤ d := Nat.le_of_not_le hs
    exact (Nat.not_le_of_gt hsq) (Nat.mul_le_mul hpd hsd)
  have hcop : d.Coprime p := by
    change d.gcd p = 1
    rcases hprime _ (Nat.gcd_dvd_right d p) with h | h
    · exact h
    · have hle := Nat.gcd_le_left p (Nat.lt_of_le_of_lt (Nat.zero_le W) hWd)
      rw [h] at hle
      exact False.elim ((Nat.not_le_of_gt hp) hle)
  have hspos : 0 < s := by
    cases s with
    | zero => simp at hsq
    | succ s => exact Nat.zero_lt_succ s
  exact Nat.lt_of_lt_of_le hWd (xv hspos (hcop.dvd_of_dvd_mul_left hd))

end TranslatedDivisorCover


/- A finite seed for short windows using the prime powers above the LCM cutoff. -/

namespace SeedAverage

/-- Every failure to divide the LCM is witnessed by a prime power above its cutoff. -/
theorem large_prime_power_of_not_dvd {m x : ℕ} (hm : 0 < m) (hbad : ¬ m ∣ z8 x) :
    ∃ q, x < q ∧ q ≤ m ∧ IsPrimePow q ∧ q ∣ m := by
  by_contra hn
  apply hbad
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hpk
  by_cases hk : k = 0
  · simp [hk]
  by_cases hx : p^k ≤ x
  · have hp0 : 0 < p := hp.pos
    change p^k ∣ (x2 1 x).lcm id
    exact Finset.dvd_lcm (f := id) (xd.mpr ⟨pow_pos hp0 k, hx⟩)
  · exact False.elim (hn ⟨p^k, by omega, xv hm hpk,
      (isPrimePow_nat_iff _).mpr ⟨p,k,hp,by omega,rfl⟩, hpk⟩)

/-- The exact finite obstruction budget from the seed argument. The list
contains each relevant prime power once. -/
noncomputable def primePowerObstructions (x z : ℕ) : List ℕ := by
  classical
  exact ((ji x z).filter IsPrimePow).toList

theorem exists_lcm_seed (x w h r : ℕ)
    (hbudget : h * ((primePowerObstructions x (2*w+h+1)).map
      (fun q => (2*w+h+1)/q)).sum ≤ (w+1)*r) :
    ∃ A, w ≤ A ∧ A ≤ 2*w ∧
      intervalSum (fun m => if m ∣ z8 x then 0 else 1) (A+1) h ≤ r := by
  classical
  refine exists_seed_of_obstructions _ _ _ _ _ ?_ hbudget
  intro m hm hmZ hbad
  obtain ⟨q,hxq,hqm,hq,hd⟩ := large_prime_power_of_not_dvd hm hbad
  refine ⟨q, ?_, hd⟩
  simpa [primePowerObstructions] using And.intro (And.intro hxq (hqm.trans hmZ)) hq

/-- The interval sum counts precisely the exceptional offsets used in the sieve. -/
theorem window_sum_eq_card (A h M : ℕ) :
    intervalSum (fun m => if m ∣ M then 0 else 1) (A+1) h =
      ((x2 1 h).filter (fun i => ¬ A+i ∣ M)).card := by
  classical
  induction h with
  | zero => simp [intervalSum]
  | succ h ih =>
    have hu : x2 1 (h+1) = insert (h+1) (x2 1 h) := by
      ext i
      simp
      omega
    have hout : h+1 ∉ (x2 1 h).filter (fun i => ¬ A+i ∣ M) := by simp
    by_cases hd : A+(h+1) ∣ M
    · simp [intervalSum, ih, hu, kb, hd, show A+1+h=A+(h+1) by omega]
    · simp [intervalSum, ih, hu, kb, hd, hout, show A+1+h=A+(h+1) by omega]

theorem exists_lcm_seed_card (x w h r : ℕ)
    (hbudget : h * ((primePowerObstructions x (2*w+h+1)).map
      (fun q => (2*w+h+1)/q)).sum ≤ (w+1)*r) :
    ∃ A, w ≤ A ∧ A ≤ 2*w ∧
      ((x2 1 h).filter (fun i => ¬ A+i ∣ z8 x)).card ≤ r := by
  obtain ⟨A, hlo, hhi, hcount⟩ := exists_lcm_seed x w h r hbudget
  exact ⟨A,hlo,hhi, (window_sum_eq_card A h _) ▸ hcount⟩

end SeedAverage


/- The change in the logarithm of the divisor count on multiplying by b. -/

namespace FactorialGain

open Finset Real
open scoped BigOperators

private theorem log_count (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hs : n.primeFactors ⊆ S) :
    log (n.divisors.card : ℝ) = ∑ p ∈ S, log ((n.factorization p : ℝ) + 1) := by
  rw [Nat.card_divisors hn, xk]
  simp only [x6, zs]
  rw [qy (by intros; positivity)]
  apply Finset.sum_subset hs
  intro p _ hp
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
  simp [hz]

theorem log_count_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    log ((a*b).divisors.card : ℝ) - log (a.divisors.card : ℝ) =
    ∑ p ∈ b.primeFactors, log (1 + (b.factorization p : ℝ) / ((a.factorization p : ℝ)+1)) := by
  classical
  let S := a.primeFactors ∪ b.primeFactors
  have hab : (a*b).primeFactors ⊆ S := by simp [S, Nat.primeFactors_mul ha hb]
  rw [log_count _ (Nat.mul_ne_zero ha hb) S hab, log_count _ ha S Finset.subset_union_left, ← zu]
  calc
    _ = ∑ p ∈ S, log (1 + (b.factorization p : ℝ) / ((a.factorization p : ℝ)+1)) := by
      apply zm rfl
      intro p _
      rw [k4 ha hb, Finsupp.add_apply, x6, ← xy (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.subset_union_right (s₁ := a.primeFactors))
      intro p _ hp
      have hz : b.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
      simp [hz]

theorem factorial_step_le (n : ℕ) :
    log ((n+1).factorial.divisors.card : ℝ) - log (n.factorial.divisors.card : ℝ) ≤
    ∑ p ∈ (n+1).primeFactors, ((n+1).factorization p : ℝ) / ((n.factorial.factorization p : ℝ)+1) := by
  rw [Nat.factorial_succ, Nat.mul_comm (n+1), log_count_mul _ _ (qt _) (by omega)]
  apply z4
  intro p _
  have h := x8 (show 0 < 1 + ((n+1).factorization p : ℝ) /
    ((n.factorial.factorization p : ℝ)+1) by positivity)
  linarith

/-- The first term in Legendre's sum suffices to bound the step. -/
theorem factorial_step_prime_mass (n : ℕ) :
    log ((n+1).factorial.divisors.card : ℝ) - log (n.factorial.divisors.card : ℝ) ≤
    ∑ p ∈ (n+1).primeFactors, (p:ℝ) * ((n+1).factorization p : ℝ) / (n+1 : ℝ) := by
  apply (factorial_step_le n).trans (z4 ?_)
  intro p hp
  have hpr := z5 hp
  have hleg : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hpr (show Nat.log p n < Nat.log p n + 2 by omega)]
    have ht : 1 ∈ ke 1 (Nat.log p n + 2) := by simp
    simpa using (xo (f := fun i : ℕ => n / p^i) (fun _ _ => Nat.zero_le _) ht)
  have hn : n+1 ≤ p*(n.factorial.factorization p+1) := q6 (Nat.lt_mul_div_succ n hpr.pos)
    (xt p (Nat.succ_le_succ hleg))
  have hreal : (n:ℝ)+1 ≤ (p:ℝ)*((n.factorial.factorization p : ℝ)+1) := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hreal (show (0:ℝ) ≤ ((n+1).factorization p : ℝ) by positivity)]

/-- The sum of prime factors with multiplicity. -/
def primeMass (m : ℕ) : ℕ := m.factorization.sum (fun p e => e*p)

theorem primeMass_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeMass (a*b) = primeMass a + primeMass b := by
  rw [primeMass, k4 ha hb]
  exact Finsupp.sum_add_index' (fun _ => Nat.zero_mul _) (fun _ _ _ => Nat.add_mul _ _ _)

theorem primeMass_le (m : ℕ) : primeMass m ≤ m := by
  induction m using Nat.recOnMul with
  | zero => simp [primeMass]
  | one => simp [primeMass]
  | prime p hp => simp [primeMass, hp.factorization]
  | mul a b ia ib =>
    by_cases ha : a ≤ 1
    · interval_cases a <;> simp_all [primeMass]
    by_cases hb : b ≤ 1
    · interval_cases b <;> simp_all [primeMass]
    rw [primeMass_mul (by omega) (by omega)]
    have hprod : a+b ≤ a*b := by
      by_cases hab : a ≤ b
      · have := k9 b (show 2 ≤ a by omega)
        omega
      · have := xt a (show 2 ≤ b by omega)
        omega
    omega

/-- For any factorization into two positive factors, the mass divided by
the product is bounded by the sum of the reciprocal factors. -/
theorem primeMass_div_le_reciprocals {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (primeMass (a*b) : ℝ) / ((a:ℝ)*b) ≤ 1/(a:ℝ) + 1/(b:ℝ) := by
  rw [primeMass_mul (by omega) (by omega), x6]
  have h : (primeMass a : ℝ) + primeMass b ≤ (a:ℝ)+b := by exact_mod_cast qu (primeMass_le a) (primeMass_le b)
  have h1 : (0:ℝ) < a := by exact_mod_cast ha
  have h2 : (0:ℝ) < b := by exact_mod_cast hb
  calc
    _ ≤ ((a:ℝ)+b)/(a*b) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp; ring

theorem factorial_step_from_factors {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : n+1 = a*b) :
    log ((n+1).factorial.divisors.card : ℝ) - log (n.factorial.divisors.card : ℝ) ≤
      1/(a:ℝ) + 1/(b:ℝ) := by
  apply (factorial_step_prime_mass n).trans
  have hn : (n:ℝ)+1 = (a:ℝ)*b := by exact_mod_cast he
  rw [← xm]
  have hm : (∑ p ∈ (n+1).primeFactors, (p:ℝ) * ((n+1).factorization p : ℝ)) =
      (primeMass (n+1) : ℝ) := by
    simp [primeMass, Finsupp.sum, Nat.support_factorization, mul_comm]
  rw [hm, he, hn]
  exact primeMass_div_le_reciprocals ha hb

/-- If each step has a divisor between W and its square root, the gain
over the whole factorial window is at most 2h/W. -/
theorem window_log_gain_le (n h W : ℕ) (hW : 0 < W)
    (hcert : ∀ i, 1 ≤ i → i ≤ h → ∃ d, W < d ∧ d*d < n+i ∧ d ∣ n+i) :
    log ((n+h).factorial.divisors.card : ℝ) - log (n.factorial.divisors.card : ℝ) ≤
      2*(h:ℝ)/W := by
  induction h with
  | zero => simp
  | succ h ih =>
    have prev := ih (fun i hi hh => hcert i hi (by omega))
    obtain ⟨d, hWd, hds, e, he⟩ := hcert (h+1) (by omega) (by omega)
    have hde : d < e := by
      rw [he] at hds
      exact Nat.lt_of_mul_lt_mul_left hds
    have hd : 0 < d := Nat.lt_trans hW hWd
    have hepos : 0 < e := Nat.lt_trans hd hde
    have step := factorial_step_from_factors hd hepos (n := n+h) (by omega)
    have hW' : (0:ℝ) < W := by exact_mod_cast hW
    have h1 : 1/(d:ℝ) ≤ 1/(W:ℝ) := one_div_le_one_div_of_le hW' (by exact_mod_cast hWd.le)
    have h2 : 1/(e:ℝ) ≤ 1/(W:ℝ) := one_div_le_one_div_of_le hW' (by exact_mod_cast (hWd.trans hde).le)
    push_cast
    rw [show (n+(h+1)) = (n+h)+1 by omega]
    rw [mul_add, add_div, show (2:ℝ)*1/W = 1/W + 1/W by ring]
    linarith only [prev, step.trans (add_le_add h1 h2)]

end FactorialGain

/-
Jordan Pollard. Developed and checked with OpenAI Codex, November 2026.
The imported simultaneous-residue and linear-root lemmas are due to OpenAI,
"Improved Long Gaps Between Primes", commit 03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b.
-/

/-
# Applying the simultaneous-residue theorem to factorial-window divisors

This adapter imports the original proof of the simultaneous-residue theorem
and the finite divisor-cover lemma. Its hypotheses on the ordinary offsets
are precisely the input supplied by the least-common-multiple construction.
-/

namespace TranslatedDivisorCover

open LongGapsBetweenPrimes

/-- For all sufficiently large sieve parameters, any small set of exceptional
offsets can be filled into a translated family of bounded divisor certificates.
The progression coefficient may be any integer whose prime factors lie below
the lower sieve cutoff. -/
theorem eventually_fill_exceptional_offsets : ∀ᶠ x : ℝ in zb,
    ∀ (H b M W U : ℕ) (S : Finset ℕ),
      H ≤ sieveZ x → W ≤ sieveZ x → sieveY x < U →
      (∀ q : ℕ, q.Prime → q ∣ M → q ≤ sieveZ x) →
      S ⊆ x2 1 H → (S.card : ℝ) ≤ sieveDelta * x →
      (∀ i, 1 ≤ i → i ≤ H → i ∉ S →
        ∃ d, W < d ∧ d < U ∧ d ∣ b + i ∧ d ∣ M) →
      ∃ t < sieveT x, ∀ i, 1 ≤ i → i ≤ H →
        ∃ d, W < d ∧ d < U ∧ d ∣ b + M * (t + 1) + i := by
  classical
  filter_upwards [eventually_simultaneous_roots, ze (2 : ℝ)]
    with x hroots hx
  intro H b M W U S hHZ hWZ hYU hM hSH hcard hgood
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have hT : 0 < sieveT x := by
      exact_mod_cast (half_pos (x5 x)).trans_le (sieveT_lower hx)
    refine ⟨0, hT, ?_⟩
    intro i hi hiH
    obtain ⟨d, hdW, hdU, hdb, hdM⟩ := hgood i hi hiH (by simp)
    refine ⟨d, hdW, hdU, ?_⟩
    have h := k7 hdb hdM
    simpa only [Nat.zero_add, Nat.mul_one, xx b i] using h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  let e : Fin (k + 1) ≃ S :=
    (Fintype.equivFinOfCardEq (by simpa using hk : xz S = k + 1)).symm
  let s : Fin (k + 1) → ℕ := fun i => (e i).val
  have hpr (p : PrimeIndex (sieveP x)) :
      p.val.Prime ∧ sieveZ x < p.val ∧ p.val ≤ sieveY x := by
    obtain ⟨hp, hdvd, _⟩ := zd.mp p.property
    exact mem_auxiliaryPrimes.mp (prime_dvd_auxiliaryProduct hp hdvd)
  apply of_simultaneous_roots (fun p : PrimeIndex (sieveP x) => p.val) s
  · intro root hinj
    obtain ⟨t, ht, hh⟩ := hroots k (by simpa [hk] using hcard) root
      (fun p _ _ hij => hinj p _ _ hij)
    refine ⟨t, ht, fun i => ?_⟩
    obtain ⟨p, hp⟩ := hh i
    exact ⟨p, congrArg Fin.val hp⟩
  · intro p
    obtain ⟨hp, hZp, _⟩ := hpr p
    have hcop : M.Coprime p.val :=
      (hp.coprime_iff_not_dvd.mpr (fun hdvd => hZp.not_ge (hM _ hp hdvd))).symm
    obtain ⟨r, hr, hd⟩ := exists_linear_roots (b := b) hp hcop s
      (Subtype.val_injective.comp e.injective)
      (fun i => ((xd.mp (hSH (e i).property)).2.trans hHZ).trans_lt hZp)
    exact ⟨r, fun _ _ h => hr h, hd⟩
  · intro p
    exact ⟨hWZ.trans_lt (hpr p).2.1, (hpr p).2.2.trans_lt hYU⟩
  · intro i hi hiH hne
    apply hgood i hi hiH
    intro hmem
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hmem⟩
    exact hne j (congrArg Subtype.val hj)

/-- Specialization to the actual least-common-multiple seed. The only
remaining arithmetic input is the cardinality bound for offsets whose
shift fails to divide the least common multiple. The arbitrary `r`
allows the interval to be translated before applying the sieve. -/
theorem eventually_fill_lcm_window : ∀ᶠ x : ℝ in zb,
    ∀ N H A U r : ℕ, N ≤ sieveZ x → H ≤ sieveZ x → A ≤ sieveZ x →
      A + H < U → sieveY x < U →
      (((x2 1 H).filter (fun i => ¬ A + i ∣ z8 N)).card : ℝ)
        ≤ sieveDelta * x →
      ∃ t < sieveT x, ∀ i, 1 ≤ i → i ≤ H →
        ∃ d, A < d ∧ d < U ∧
          d ∣ (A + z8 N * r) + z8 N * (t + 1) + i := by
  classical
  filter_upwards [eventually_fill_exceptional_offsets] with x hfill
  intro N H A U r hNZ hHZ hAZ hAH hYU hcard
  let S := (x2 1 H).filter (fun i => ¬ A + i ∣ z8 N)
  apply hfill H (A + z8 N * r) (z8 N) A U S hHZ hAZ hYU
  · intro q hq hd
    have hm := hq.mem_primeFactors hd (Nat.lcmUpto_ne_zero N)
    rw [Nat.primeFactors_lcmUpto] at hm
    exact (qp hm).trans hNZ
  · exact xp _ _
  · exact hcard
  · intro i hi hiH hnot
    have hd : A + i ∣ z8 N := by
      by_contra h
      exact hnot (z2.mpr ⟨xd.mpr ⟨hi, hiH⟩, h⟩)
    refine ⟨A + i, by omega, by omega, ?_, hd⟩
    have h := k7 (Nat.dvd_refl (A + i)) (js hd r)
    simpa only [xx A i] using h

/-- A seeded window sufficiently far out on the progression contains no
prime times a cofactor of size at most `A`, under the same exceptional-set
cardinality bound. -/
theorem eventually_exclude_small_cofactors : ∀ᶠ x : ℝ in zb,
    ∀ N H A U r : ℕ, N ≤ sieveZ x → H ≤ sieveZ x → A ≤ sieveZ x →
      A + H < U → sieveY x < U → U * U ≤ A + z8 N * r →
      (((x2 1 H).filter (fun i => ¬ A + i ∣ z8 N)).card : ℝ)
        ≤ sieveDelta * x →
      ∃ t < sieveT x, ∀ i, 1 ≤ i → i ≤ H → ∀ p s : ℕ, p.Prime →
        (A + z8 N * r) + z8 N * (t + 1) + i = p * s →
        A < s := by
  filter_upwards [eventually_fill_lcm_window] with x hfill
  intro N H A U r hNZ hHZ hAZ hAH hYU hbase hcard
  obtain ⟨t, ht, hdiv⟩ := hfill N H A U r hNZ hHZ hAZ hAH hYU hcard
  refine ⟨t, ht, ?_⟩
  intro i hi hiH p s hp heq
  obtain ⟨d, hAd, hdU, hd⟩ := hdiv i hi hiH
  have hsq : d * d < p * s := by
    have h := Nat.mul_self_lt_mul_self hdU
    omega
  rw [heq] at hd
  exact cofactor_gt_of_divisor hAd hsq hd hp.eq_one_or_self_of_dvd

end TranslatedDivisorCover


/- The simultaneous-residue theorem and the explicit prime-power budget
give an actual upper bound on the factorial divisor ratio in a translated window. -/

namespace CertifiedFactorialWindow

open LongGapsBetweenPrimes SeedAverage TranslatedDivisorCover Real

/-- The only seed hypothesis is the numerical count of positive multiples
of the obstructing prime powers. The translation parameter j is arbitrary
subject to the displayed lower bound on the start. -/
theorem eventually_window_of_budget : ∀ᶠ x : ℝ in zb,
    ∀ N w h r U j : ℕ, 0 < w → N ≤ sieveZ x → h ≤ sieveZ x →
      2*w ≤ sieveZ x → 2*w+h < U → sieveY x < U →
      U*U ≤ z8 N*j → (r:ℝ) ≤ sieveDelta*x →
      h*((primePowerObstructions N (2*w+h+1)).map (fun q => (2*w+h+1)/q)).sum ≤ (w+1)*r →
      ∃ A, w ≤ A ∧ A ≤ 2*w ∧ ∃ t < sieveT x,
        let n := A + z8 N*j + z8 N*(t+1)
        log ((n+h).factorial.divisors.card : ℝ) - log (n.factorial.divisors.card : ℝ) ≤
          2*(h:ℝ)/w := by
  filter_upwards [eventually_fill_lcm_window] with x cover
  intro N w h r U j hw hN hh hW hU hY hbase hr hbudget
  obtain ⟨A,hlo,hhi,hseed⟩ := exists_lcm_seed_card N w h r hbudget
  obtain ⟨t,ht,hc⟩ := cover N h A U j hN hh (hhi.trans hW) (by omega) hY
    ((by exact_mod_cast hseed : (((x2 1 h).filter (fun i => ¬ A+i ∣ z8 N)).card : ℝ) ≤ r).trans hr)
  refine ⟨A,hlo,hhi,t,ht,FactorialGain.window_log_gain_le _ _ _ hw ?_⟩
  intro i hi hi'
  obtain ⟨d,hAd,hdU,hdvd⟩ := hc i hi hi'
  refine ⟨d,hlo.trans_lt hAd,?_,hdvd⟩
  have hsq : d*d ≤ U*U := Nat.mul_le_mul hdU.le hdU.le
  omega

end CertifiedFactorialWindow

open Filter Finset
open scoped ArithmeticFunction.sigma

namespace OMA

noncomputable section

private noncomputable def rankinCutoff (n : ℕ) : ℝ :=
  z0 n * z0 (z0 n) *
    z0 (z0 (z0 (z0 n))) /
    (9 * z0 (z0 (z0 n)) ^ 3)

private def primeBand (N U : ℕ) : Finset ℕ := (Nat.primesLE U).filter fun p => N < p

private def primeBandMass (N U : ℕ) : ℝ := ∑ p ∈ primeBand N U, (p : ℝ)⁻¹

private lemma primeBandMass_split {N M U : ℕ} (hNM : N ≤ M) (hMU : M ≤ U) :
    primeBandMass N U = primeBandMass N M + primeBandMass M U := by
  have hdisj : Disjoint (primeBand N M) (primeBand M U) := by
    apply Finset.disjoint_left.mpr
    intro p hp₁ hp₂
    have hle := qp (z2.mp hp₁).1
    exact (z2.mp hp₂).2.not_ge hle
  have hunion : primeBand N M ∪ primeBand M U = primeBand N U := by
    ext p
    simp only [primeBand, Finset.mem_union, z2, zk]
    constructor
    · rintro (⟨⟨h₁, h₂⟩, h₃⟩ | ⟨⟨h₁, h₂⟩, h₃⟩)
      · exact ⟨⟨h₁.trans hMU, h₂⟩, h₃⟩
      · exact ⟨⟨h₁, h₂⟩, hNM.trans_lt h₃⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      by_cases h : p ≤ M
      · exact Or.inl ⟨⟨h, h₂⟩, h₃⟩
      · exact Or.inr ⟨⟨h₁, h₂⟩, j9 h⟩
  unfold primeBandMass
  rw [← hunion, Finset.sum_union hdisj]

private lemma primeBandMass_one_band (N : ℕ) (hN : 0 < N) :
    primeBandMass N (2 * N) ≤ (q1 (2 * N) : ℝ) / N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (primeBand N (2 * N)).card ≤ q1 (2 * N) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact qv (xp _ _)
  unfold primeBandMass
  calc
    _ ≤ ∑ _ ∈ primeBand N (2 * N), (N : ℝ)⁻¹ := by
      apply z4
      intro p hp
      exact inv_anti₀ hNR (by exact_mod_cast (z2.mp hp).2.le)
    _ = ((primeBand N (2 * N)).card : ℝ) / N := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc) hNR.le

private lemma primeBandMass_dyadic (N k : ℕ) (hN : 2 ≤ N)
    (cheb : ∀ m : ℕ, N ≤ m → (q1 m : ℝ) ≤ 3 * m / z0 m) :
    primeBandMass N (N * 2 ^ k) ≤ 6 * k / z0 N := by
  have hlog : 0 < z0 N := zq (by exact_mod_cast (show 1 < N by omega))
  induction k with
  | zero =>
    have hempty : primeBand N N = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact (z2.mp hp).2.not_ge
        (qp (z2.mp hp).1)
    simp [primeBandMass, hempty]
  | succ k ih =>
    let M := N * 2 ^ k
    have hNM : N ≤ M := by
      have hp : 1 ≤ (2 : ℕ) ^ k := qg (by positivity)
      simpa [M] using xt N hp
    have hM : 0 < M := (by omega : 0 < N).trans_le hNM
    have hMU : M ≤ 2 * M := by omega
    have heq : N * 2 ^ (k + 1) = 2 * M := by rw [pow_succ]; dsimp [M]; ring
    rw [heq, primeBandMass_split hNM hMU]
    have hlogM : z0 N ≤ z0 ((2 * M : ℕ) : ℝ) :=
      z7 (by positivity) (by exact_mod_cast hNM.trans hMU)
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hband : primeBandMass M (2 * M) ≤ 6 / z0 N := by
      apply (primeBandMass_one_band M hM).trans
      apply ((div_le_div_of_nonneg_right (cheb _ (hNM.trans hMU)) hMR.le)).trans
      push_cast
      calc
        (3 * (2 * (M : ℝ)) / z0 (2 * (M : ℝ))) / M =
            6 / z0 (2 * (M : ℝ)) := by field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hlog (by exact_mod_cast hlogM)
    calc
      _ ≤ 6 * (k : ℝ) / z0 N + 6 / z0 N := add_le_add ih hband
      _ = _ := by push_cast; rw [← add_div]; ring

private def higherPowerBand (N U : ℕ) : Finset ℕ := by
  classical
  exact (x2 (N + 1) U).filter fun q => ∃ p ≤ U, ∃ a ≤ Nat.log 2 U, p.Prime ∧ 2 ≤ a ∧ p ^ a = q

private lemma higherPowerBand_card (N U : ℕ) :
    (higherPowerBand N U).card ≤ (U.sqrt + 1) * (Nat.log 2 U + 1) := by
  classical
  let pairs := (zl (U.sqrt + 1)) ×ˢ (zl (Nat.log 2 U + 1))
  have hsub : higherPowerBand N U ⊆ pairs.image (fun z => z.1 ^ z.2) := by
    intro q hq
    obtain ⟨hqU, p, hpU, a, haU, hp, ha, rfl⟩ := z2.mp hq
    have hs : p ≤ U.sqrt := Nat.le_sqrt'.mpr
      ((k8 hp.pos ha).trans (xd.mp hqU).2)
    exact Finset.mem_image.mpr ⟨(p, a), Finset.mem_product.mpr
      ⟨xs.mpr (by omega), xs.mpr (by omega)⟩, rfl⟩
  exact (qv hsub).trans (Finset.card_image_le.trans (by simp [pairs]))

private lemma higherPowerBand_mass (N U : ℕ) (hN : 0 < N) :
    (∑ q ∈ higherPowerBand N U, (q : ℝ)⁻¹) ≤
      ((U.sqrt + 1) * (Nat.log 2 U + 1) : ℕ) / (N : ℝ) := by
  classical
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  calc
    _ ≤ ∑ _ ∈ higherPowerBand N U, (N : ℝ)⁻¹ := by
      apply z4
      intro q hq
      apply inv_anti₀ hn
      have hq' := (xd.mp (z2.mp hq).1).1
      exact_mod_cast (show N ≤ q by omega)
    _ = ((higherPowerBand N U).card : ℝ) / N := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast higherPowerBand_card N U) hn.le

private lemma all_prime_powers_covered {N U : ℕ} :
    ((ji N U).filter IsPrimePow) ⊆ primeBand N U ∪ higherPowerBand N U := by
  classical
  intro q hq
  obtain ⟨hqI, hpow⟩ := z2.mp hq
  obtain ⟨hN, hU⟩ := jl.mp hqI
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff q).mp hpow
  by_cases ha' : a = 1
  · subst a
    rw [pow_one] at hN hU ⊢
    exact Finset.mem_union_left _ (z2.mpr ⟨zk.mpr ⟨hU, hp⟩, hN⟩)
  · have hpU : p ≤ U := by
      have hle : p ^ 1 ≤ p ^ a := k8 hp.pos (by omega)
      simpa using hle.trans hU
    have haU : a ≤ Nat.log 2 U := Nat.le_log_of_pow_le (by norm_num)
      ((Nat.pow_le_pow_left hp.two_le _).trans hU)
    exact Finset.mem_union_right _ <| z2.mpr
      ⟨xd.mpr ⟨by omega, hU⟩, p, hpU, a, haU, hp, by omega, rfl⟩

private lemma obstruction_budget_bound (N U : ℕ) :
    ((((SeedAverage.primePowerObstructions N U).map (fun q => U / q)).sum : ℕ) : ℝ) ≤
      U * (primeBandMass N U + ∑ q ∈ higherPowerBand N U, (q : ℝ)⁻¹) := by
  classical
  let Q := (ji N U).filter IsPrimePow
  have hfin : ((SeedAverage.primePowerObstructions N U).map (fun q => U / q)).sum =
      ∑ q ∈ Q, U / q := by simp [SeedAverage.primePowerObstructions, Q]
  rw [hfin, Nat.cast_sum, mul_add]
  calc
    _ ≤ ∑ q ∈ Q, (U : ℝ) / q := by
      apply z4
      intro q hq
      have hq0 : 0 < q := (jl.mp (z2.mp hq).1).1.pos
      exact Nat.cast_div_le
    _ ≤ ∑ q ∈ primeBand N U ∪ higherPowerBand N U, (U : ℝ) / q :=
      z9 all_prime_powers_covered (fun _ _ _ => by positivity)
    _ ≤ (∑ p ∈ primeBand N U, (U : ℝ) / p) + ∑ q ∈ higherPowerBand N U, (U : ℝ) / q :=
      by
        have hi : 0 ≤ ∑ q ∈ primeBand N U ∩ higherPowerBand N U, (U : ℝ) / q := by
          positivity
        linarith [Finset.sum_union_inter (s₁ := primeBand N U) (s₂ := higherPowerBand N U)
          (f := fun q : ℕ => (U : ℝ) / q)]
    _ = _ := by simp [primeBandMass, zj, div_eq_mul_inv]

private lemma log_gain_to_target (n h : ℕ) (hh : ⌊rankinCutoff n⌋₊ ≤ h)
    (hg : z0 ((n + h).factorial.divisors.card : ℝ) -
      z0 (n.factorial.divisors.card : ℝ) ≤ 1 / 2) :
    Erdos420.F rankinCutoff n < 2 := by
  have hdvd : (n + ⌊rankinCutoff n⌋₊).factorial ∣ (n + h).factorial :=
    Nat.factorial_dvd_factorial (Nat.add_le_add_left hh n)
  have hc : ((n + ⌊rankinCutoff n⌋₊).factorial.divisors.card : ℝ) ≤
      ((n + h).factorial.divisors.card : ℝ) := by
    exact_mod_cast qv (jm (qt _) hdvd)
  have hpos (m : ℕ) : (0 : ℝ) < m.factorial.divisors.card := by
    rw [← qz]
    exact_mod_cast ArithmeticFunction.sigma_pos 0 _ (qt _)
  have hratio : ((n + h).factorial.divisors.card : ℝ) / n.factorial.divisors.card ≤
      z1 (1 / 2) := by
    rw [← xq (div_pos (hpos _) (hpos _))]
    apply zg.mpr
    rwa [xy (hpos _).ne' (hpos _).ne']
  have hexp : z1 (1 / 2 : ℝ) < 2 := by
    rw [Real.exp_half]
    exact (Real.sqrt_lt' (by norm_num)).2 (Real.exp_one_lt_three.trans (by norm_num))
  simp only [Erdos420.F, qz]
  exact ((div_le_div_of_nonneg_right hc (hpos _).le).trans hratio).trans_lt hexp

private lemma rankin_scale_comparison (n : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (hL : 0 ≤ z0 x) (hLL : 0 < z0 (z0 x))
    (h₁ : 0 ≤ z0 n) (h₁' : z0 n ≤ 9 * x)
    (h₂ : 0 ≤ z0 (z0 n)) (h₂' : z0 (z0 n) ≤ 2 * z0 x)
    (h₃ : z0 (z0 x) / 2 ≤ z0 (z0 (z0 n)))
    (h₄ : z0 (z0 (z0 (z0 n))) ≤ z0 (z0 x) / 32) :
    rankinCutoff n ≤ x * z0 x / (z0 (z0 x)) ^ 2 := by
  let A := z0 x
  let B := z0 (z0 x)
  have hd : 0 < z0 (z0 (z0 n)) := by linarith
  rw [rankinCutoff]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hn12 : z0 n * z0 (z0 n) ≤ (9 * x) * (2 * A) := by
    exact mul_le_mul h₁' h₂' h₂ (by positivity)
  have hnum : z0 n * z0 (z0 n) *
      z0 (z0 (z0 (z0 n))) ≤ (9 * x) * (2 * A) * (B / 32) := by
    calc
      _ ≤ (z0 n * z0 (z0 n)) * (B / 32) :=
        mul_le_mul_of_nonneg_left h₄ (mul_nonneg h₁ h₂)
      _ ≤ _ := mul_le_mul_of_nonneg_right hn12 (by positivity)
  have hcubed : (B / 2) ^ (3 : ℕ) ≤ z0 (z0 (z0 n)) ^ (3 : ℕ) := by
    exact pow_le_pow_left₀ (by positivity) h₃ _
  calc
    _ ≤ ((9 * x) * (2 * A) * (B / 32)) * B ^ 2 :=
      mul_le_mul_of_nonneg_right hnum (sq_nonneg B)
    _ ≤ (x * A) * (9 * (B / 2) ^ 3) := by
      have hnonneg : 0 ≤ x * A * B ^ 3 := by positivity
      nlinarith only [hnonneg]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcubed (by norm_num)) (by positivity)

private lemma rankin_scale_from_log {n : ℕ} {x : ℝ} (hx : 0 < x)
    (hl : 2 * z0 4 ≤ z0 x) (hL9 : z0 9 ≤ z0 x)
    (hLL : 2 * z0 2 ≤ z0 (z0 x))
    (hlll : z0 (2 * z0 (z0 x)) ≤ z0 (z0 x) / 32)
    (hnlo : x / 4 ≤ z0 n) (hnhi : z0 n ≤ 9 * x) :
    rankinCutoff n ≤ x * z0 x / z0 (z0 x) ^ 2 := by
  have hl2 : 0 < z0 2 := zq (by norm_num)
  have hL : 0 < z0 x := by linarith [zq (show (1 : ℝ) < 4 by norm_num)]
  have hB : 0 < z0 (z0 x) := by linarith
  have hn1 : 0 < z0 n := (by positivity : 0 < x / 4).trans_le hnlo
  have hblo : z0 x / 2 ≤ z0 (z0 n) := by
    have h := z7 (by positivity : 0 < x / 4) hnlo
    rw [xy hx.ne' (by norm_num)] at h
    linarith
  have hbhi : z0 (z0 n) ≤ 2 * z0 x := by
    have h := z7 hn1 hnhi
    rw [xh (by norm_num) hx.ne'] at h
    linarith
  have hn2 : 0 < z0 (z0 n) := (by positivity : 0 < z0 x / 2).trans_le hblo
  have hclo : z0 (z0 x) / 2 ≤ z0 (z0 (z0 n)) := by
    have h := z7 (by positivity : 0 < z0 x / 2) hblo
    rw [xy hL.ne' (by norm_num)] at h
    linarith
  have hchi : z0 (z0 (z0 n)) ≤ 2 * z0 (z0 x) := by
    have h := z7 hn2 hbhi
    rw [xh (by norm_num) hL.ne'] at h
    linarith
  have hdhi := (z7 ((by positivity : 0 < z0 (z0 x) / 2).trans_le hclo)
    hchi).trans hlll
  exact rankin_scale_comparison n x hx.le hL.le hB hn1.le hnhi hn2.le hbhi hclo hdhi

private lemma seed_budget_arithmetic {x : ℝ} {N w h r : ℕ} (hx : 0 < x)
    (hL : 0 < z0 x) (hB : 0 < z0 (z0 x))
    (hh : (h : ℝ) ≤ x * z0 x / z0 (z0 x) ^ 2)
    (hz : 2 * w + h + 1 ≤ 3 * (w + 1))
    (hM : primeBandMass N (2 * w + h + 1) +
      ∑ q ∈ higherPowerBand N (2 * w + h + 1), (q : ℝ)⁻¹ ≤
        25 * z0 (z0 x) / z0 x)
    (hr : 75 * x / z0 (z0 x) ≤ (r : ℝ)) :
    h * ((SeedAverage.primePowerObstructions N (2*w+h+1)).map
      (fun q => (2*w+h+1)/q)).sum ≤ (w+1)*r := by
  let z : ℕ := 2 * w + h + 1
  let M : ℝ := primeBandMass N z + ∑ q ∈ higherPowerBand N z, (q : ℝ)⁻¹
  have hM0 : 0 ≤ M := by dsimp [M, primeBandMass]; positivity
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [q7, x6, zs]
  have hhz : (h : ℝ) * M ≤ 25 * x / z0 (z0 x) := by
    calc
      _ ≤ (x * z0 x / z0 (z0 x) ^ 2) * M :=
          mul_le_mul_of_nonneg_right hh hM0
      _ ≤ (x * z0 x / z0 (z0 x) ^ 2) *
          (25 * z0 (z0 x) / z0 x) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by field_simp
  have ob := obstruction_budget_bound N z
  have hz' : (z : ℝ) ≤ 3 * ((w : ℝ) + 1) := by exact_mod_cast hz
  change (h : ℝ) * (((SeedAverage.primePowerObstructions N z).map (fun q => z / q)).sum : ℕ) ≤ _
  calc
    _ ≤ (h : ℝ) * ((z : ℝ) * M) := mul_le_mul_of_nonneg_left ob (by positivity)
    _ = (z : ℝ) * ((h : ℝ) * M) := by ring
    _ ≤ (3 * ((w : ℝ) + 1)) * (25 * x / z0 (z0 x)) := by
      gcongr
    _ = ((w : ℝ) + 1) * (75 * x / z0 (z0 x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

private lemma lcm_log_window_range {N : ℕ} {x : ℝ} (hx : 16 ≤ x)
    (hN : x - 1 ≤ N ∧ (N : ℝ) ≤ x) (hl : z0 ((N : ℝ) + 2) ≤ x / 8) :
    x / 4 ≤ z0 (z8 N) ∧ z0 (z8 N) ≤ 6 * x := by
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hlo := Chebyshev.psi_ge' hN0
  have hhi := Chebyshev.psi_le_const_mul_self hN0
  rw [Chebyshev.psi_eq_log_lcmUpto] at hlo hhi
  have hl2 : (1 / 2 : ℝ) ≤ z0 2 := by linarith [kf]
  have hl4 : z0 4 ≤ 2 := by
    rw [Real.log_four_eq]
    have h := x8 (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hcoef := mul_le_mul_of_nonneg_left hl2 (by linarith [hN.1] : 0 ≤ (N : ℝ) - 1)
  have hcoef' := mul_le_mul_of_nonneg_right (show z0 4 + 4 ≤ 6 by linarith) hN0
  exact ⟨by linarith [hN.1], by linarith [hN.2]⟩

private lemma lcm_auxiliary_square {x : ℝ} {N U : ℕ}
    (hM : x / 4 ≤ z0 (z8 N)) (hU : 0 < U)
    (hu : z0 U ≤ x / 8) : U * U ≤ z8 N := by
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  have hM' : (0 : ℝ) < z8 N := by exact_mod_cast jd N
  have hlog : z0 ((U : ℝ) * U) ≤ z0 (z8 N) := by
    rw [xh hU'.ne' hU'.ne']
    linarith
  exact_mod_cast (Real.log_le_log_iff (mul_pos hU' hU') hM').mp hlog

private lemma log_translated_start {x : ℝ} {A N t : ℕ}
    (hx : 2 ≤ x) (hA : (A : ℝ) ≤ z1 x)
    (ht : t < LongGapsBetweenPrimes.sieveT x)
    (hM : x / 4 ≤ z0 (z8 N) ∧ z0 (z8 N) ≤ 6 * x) :
    let n := A + z8 N * 1 + z8 N * (t + 1)
    x / 4 ≤ z0 n ∧ z0 n ≤ 9 * x := by
  dsimp
  let m := z8 N
  have hm0 : (0 : ℝ) < m := by exact_mod_cast jd N
  have hm : (m : ℝ) ≤ z1 (6 * x) := by
    rw [← xq hm0]
    exact zg.mpr hM.2
  have he : 1 ≤ z1 x := qq (by linarith)
  have ht' : (t : ℝ) + 1 ≤ z1 x := by
    have hfloor : (LongGapsBetweenPrimes.sieveT x : ℝ) ≤ z1 x :=
      xi (x5 x).le
    exact (by exact_mod_cast ht : (t : ℝ) + 1 ≤ LongGapsBetweenPrimes.sieveT x).trans hfloor
  have hA' : (A : ℝ) ≤ z1 (7 * x) := hA.trans (zg.mpr (by linarith))
  have hm' : (m : ℝ) ≤ z1 (7 * x) := hm.trans (zg.mpr (by linarith))
  have hmul : (m : ℝ) * ((t : ℝ) + 1) ≤ z1 (7 * x) := by
    rw [show 7 * x = 6 * x + x by ring, qo]
    exact mul_le_mul hm ht' (by positivity) (by positivity)
  have hsum : ((A + m * 1 + m * (t + 1) : ℕ) : ℝ) ≤ 3 * z1 (7 * x) := by
    push_cast
    linarith
  have h3 : (3 : ℝ) ≤ z1 (2 * x) := by
    have h := zv (2 * x)
    linarith
  have hE : 3 * z1 (7 * x) ≤ z1 (9 * x) := by
    rw [show 9 * x = 2 * x + 7 * x by ring, qo]
    exact mul_le_mul_of_nonneg_right h3 (x5 _).le
  have hn : (m : ℝ) ≤ ((A + m * 1 + m * (t + 1) : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ A + m * 1 + m * (t + 1) by simp only [Nat.mul_one]; omega)
  exact ⟨hM.1.trans (z7 hm0 hn), by
    simpa only [xb] using z7 (hm0.trans_le hn) (hsum.trans hE)⟩

private lemma primeBandMass_mono {N U V : ℕ} (h : U ≤ V) :
    primeBandMass N U ≤ primeBandMass N V := by
  unfold primeBandMass
  apply z9
  · intro q hq
    obtain ⟨hq', hn⟩ := z2.mp hq
    obtain ⟨hqU, hp⟩ := zk.mp hq'
    exact z2.mpr ⟨zk.mpr ⟨hqU.trans h, hp⟩, hn⟩
  · intros; positivity

private lemma mass_at_rankin_scale {x : ℝ} {N z : ℕ}
    (hx : 2 ≤ x) (hN : 2 ≤ N) (hNx : x / 2 ≤ (N : ℝ))
    (hL : 1 ≤ z0 x) (hB : 1 ≤ z0 (z0 x))
    (hlogN : 3 * z0 x / 4 ≤ z0 N)
    (hz : (z : ℝ) ≤ (N : ℝ) * z0 x) (hz0 : 0 < z)
    (hz' : (z : ℝ) ≤ x ^ (3 / 2 : ℝ))
    (hpow : 100 * z0 x ^ 2 ≤ x ^ (1 / 4 : ℝ))
    (hcheb : ∀ m : ℕ, N ≤ m → (q1 m : ℝ) ≤ 3 * m / z0 m) :
    primeBandMass N z + ∑ q ∈ higherPowerBand N z, (q : ℝ)⁻¹ ≤
      25 * z0 (z0 x) / z0 x := by
  let L := z0 x
  let B := z0 L
  let k := ⌈2 * B⌉₊
  have hl2 : (1 / 2 : ℝ) ≤ z0 2 := by linarith [kf]
  have hklo : 2 * B ≤ (k : ℝ) := Nat.le_ceil _
  have hkhi : (k : ℝ) ≤ 3 * B := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * B by positivity)
    linarith
  have hkp : L ≤ (2 : ℝ) ^ k := by
    calc
      L = z1 B := (xq (by positivity)).symm
      _ ≤ z1 ((k : ℝ) * z0 2) := by
        apply zg.mpr
        calc
          B = (2 * B) * (1 / 2) := by ring
          _ ≤ (k : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_right hklo (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = _ := by rw [xr, xq (by norm_num : (0 : ℝ) < 2)]
  have hzy : z ≤ N * 2 ^ k := by
    exact_mod_cast hz.trans (mul_le_mul_of_nonneg_left hkp (by positivity : (0 : ℝ) ≤ N))
  have hprime : primeBandMass N z ≤ 24 * B / L := by
    apply ((primeBandMass_mono hzy).trans (primeBandMass_dyadic N k hN hcheb)).trans
    have hlogN' : 0 < z0 N := zq (by exact_mod_cast (show 1 < N by omega))
    have hL' : 0 < L := by linarith
    apply (div_le_div_iff₀ hlogN' hL').2
    have h₁ := mul_le_mul_of_nonneg_right hkhi (show 0 ≤ 6 * L by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hlogN (show 0 ≤ 24 * B by positivity)
    nlinarith only [h₁, h₂]
  have hzlog : z0 z ≤ (3 / 2 : ℝ) * L := by
    have h := z7 (by exact_mod_cast hz0) hz'
    rwa [Real.log_rpow (by linarith : 0 < x)] at h
  have hzlog2 : (Nat.log 2 z : ℝ) ≤ 3 * L := by
    have hzlog0 : 0 ≤ z0 z := qr (by exact_mod_cast hz0)
    have hl2' : 0 < z0 2 := by linarith
    have hfl := xi (div_nonneg hzlog0 hl2'.le)
    rw [Real.log_div_log] at hfl
    have hfloor : ⌊Real.logb 2 (z : ℝ)⌋₊ = Nat.log 2 z := by
      simpa using Real.natFloor_logb_natCast 2 z
    rw [hfloor, ← Real.log_div_log] at hfl
    apply hfl.trans
    apply (div_le_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ 3 * L by positivity)
    linarith
  have hzsqrt : (z.sqrt : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
    have hsq : (z.sqrt : ℝ) ^ 2 ≤ (z : ℝ) := by
      exact_mod_cast (Nat.le_sqrt'.mp (le_rfl : z.sqrt ≤ z.sqrt))
    have hpow' : (x ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = x ^ (3 / 2 : ℝ) := by
      rw [← qf, ← Real.rpow_mul (by linarith : 0 ≤ x)]
      norm_num
    nlinarith only [hsq.trans hz', hpow', show (0 : ℝ) ≤ z.sqrt by positivity,
      show 0 ≤ x ^ (3 / 4 : ℝ) by positivity]
  have hxpow : 1 ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have htail : (∑ q ∈ higherPowerBand N z, (q : ℝ)⁻¹) ≤ B / L := by
    apply (higherPowerBand_mass N z (by omega)).trans
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hprod : ((z.sqrt : ℝ) + 1) * ((Nat.log 2 z : ℝ) + 1) ≤
        (2 * x ^ (3 / 4 : ℝ)) * (4 * L) := by gcongr <;> linarith
    have hmul := mul_le_mul_of_nonneg_right hprod (show L ≥ 0 by positivity)
    have hrpow : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
      rw [← qw (by linarith : 0 < x)]
      norm_num
    have hsmall := mul_le_mul_of_nonneg_left hpow (show 0 ≤ x ^ (3 / 4 : ℝ) by positivity)
    have hBN : (N : ℝ) ≤ B * (N : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hB (show (0 : ℝ) ≤ N by positivity)
    nlinarith only [hmul, hrpow, hsmall, hNx, hBN]
  change primeBandMass N z + _ ≤ 25 * B / L
  calc
    _ ≤ 24 * B / L + B / L := add_le_add hprime htail
    _ = _ := by rw [← add_div]; ring

open LongGapsBetweenPrimes in
private lemma eventual_rankin_inputs : ∀ᶠ x : ℝ in atTop,
    let N := ⌊x⌋₊
    let h := ⌊x * z0 x / z0 (z0 x) ^ 2⌋₊
    let w := 4 * h
    let r := ⌊sieveDelta * x⌋₊
    let U := ⌊z1 (x / 10)⌋₊ + 1
    2 ≤ x ∧ 0 < w ∧ N ≤ sieveZ x ∧ h ≤ sieveZ x ∧ 2 * w ≤ sieveZ x ∧
      2 * w + h < U ∧ sieveY x < U ∧ U * U ≤ z8 N ∧
      (r : ℝ) ≤ sieveDelta * x ∧
      h * ((SeedAverage.primePowerObstructions N (2*w+h+1)).map
        (fun q => (2*w+h+1)/q)).sum ≤ (w+1)*r ∧
      (2 * w : ℝ) ≤ z1 x ∧
      x / 4 ≤ z0 (z8 N) ∧ z0 (z8 N) ≤ 6 * x ∧
      2 * z0 4 ≤ z0 x ∧ z0 9 ≤ z0 x ∧
      2 * z0 2 ≤ z0 (z0 x) ∧
      z0 (2 * z0 (z0 x)) ≤ z0 (z0 x) / 32 := by
  have hloglim := zt
  have hlogloglim := hloglim.comp hloglim
  have hd := sieveDelta_pos
  have hl2hi : z0 2 ≤ 1 := by linarith [x8 (by norm_num : (0 : ℝ) < 2)]
  have hl4hi : z0 4 ≤ 2 := by
    rw [Real.log_four_eq]
    linarith
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hLogSmall := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 100 by norm_num)
  have hBSquare := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 by norm_num)
  have hBLog := hlogloglim.eventually hLogSmall
  have hLLog := hloglim.eventually hBSquare
  have hPow := (isLittleO_log_rpow_rpow_atTop 2 (s := 1/4) (by norm_num)).bound
    (show (0 : ℝ) < 1/100 by norm_num)
  filter_upwards [ze (max 100 (max (P + 1) (2 / sieveDelta))),
    hloglim.eventually_ge_atTop (max 4 (z0 9)),
    hlogloglim.eventually_ge_atTop (max 100 (150 / sieveDelta)),
    hLogSmall, hBLog, hLLog, hPow] with x hx hL hB hLo hBlo hBsq hPow'
  let L := z0 x
  let B := z0 L
  let H := x * L / B ^ 2
  let N : ℕ := ⌊x⌋₊
  let h : ℕ := ⌊H⌋₊
  let w := 4 * h
  let r : ℕ := ⌊sieveDelta * x⌋₊
  let U : ℕ := ⌊z1 (x / 10)⌋₊ + 1
  let z := 2 * w + h + 1
  have hx100 : 100 ≤ x := (le_max_left (100 : ℝ) _).trans hx
  have hx0 : 0 < x := by linarith
  change max 4 (z0 9) ≤ L at hL
  change max 100 (150 / sieveDelta) ≤ B at hB
  have hL4 : 4 ≤ L := (le_max_left (4 : ℝ) _).trans hL
  have hB100 : 100 ≤ B := (le_max_left (100 : ℝ) _).trans hB
  have hL0 : 0 < L := by linarith
  have hB0 : 0 < B := by linarith
  have hSmall : L ≤ x / 100 := by
    simpa [L, x4 hx0.le, x4 hL0.le, div_eq_inv_mul] using hLo
  have hBSq : B ^ 2 ≤ L := by simpa [L, B, x4 hL0.le] using hBsq
  have hBLog' : z0 B ≤ B / 100 := by
    have hb := qr (show 1 ≤ B by linarith)
    change ‖z0 B‖ ≤ 1 / 100 * ‖B‖ at hBlo
    rw [x4 hb, x4 hB0.le] at hBlo
    linarith
  have hPow'' : 100 * L ^ 2 ≤ x ^ (1 / 4 : ℝ) := by
    have hR : 0 ≤ x ^ (1 / 4 : ℝ) := by positivity
    have hrs : 0 ≤ z0 x ^ (2 : ℝ) := by positivity
    rw [x4 hR, x4 hrs, show (2 : ℝ) = (2 : ℕ) by norm_num,
      qf] at hPow'
    dsimp [L]
    linarith
  have hN : x - 1 ≤ (N : ℝ) ∧ (N : ℝ) ≤ x :=
    ⟨by have ht := x0 x; change x - 1 ≤ (⌊x⌋₊ : ℝ); linarith,
      xi hx0.le⟩
  have hNx : x / 2 ≤ (N : ℝ) := by linarith [hN.1]
  have hN2 : 2 ≤ N := by exact_mod_cast (show (2 : ℝ) ≤ N by linarith)
  have hlogN : 3 * L / 4 ≤ z0 N := by
    have hq := z7 (by positivity : 0 < x / 2) hNx
    rw [xy hx0.ne' (by norm_num)] at hq
    linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hhlo : N ≤ h := by
    apply jk
    dsimp [H]
    apply (le_div_iff₀ (sq_pos_of_pos hB0)).2
    exact mul_le_mul_of_nonneg_left hBSq hx0.le
  have hh : (h : ℝ) ≤ H := xi hH
  have hh0 : 0 < h := (by omega : 0 < N).trans_le hhlo
  have hz0 : 0 < z := by dsimp [z]; omega
  have hzh : z ≤ 10 * h := by dsimp [z, w]; omega
  have hz : (z : ℝ) ≤ (N : ℝ) * L := by
    calc
      _ ≤ 10 * (h : ℝ) := by exact_mod_cast hzh
      _ ≤ 10 * H := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ ≤ (x / 2) * L := by
        dsimp [H]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (sq_pos_of_pos hB0)).2
        have hB2 : (20 : ℝ) ≤ B ^ 2 := by
          have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hB100 2
          norm_num at ht
          linarith
        have hp := mul_le_mul_of_nonneg_right hB2 (by positivity : 0 ≤ x / 2 * L)
        nlinarith only [hp]
      _ ≤ _ := mul_le_mul_of_nonneg_right hNx hL0.le
  have hLsqrt : L ≤ x ^ (1 / 2 : ℝ) := by
    have hxp : x ^ (1 / 4 : ℝ) ≤ x := by
      calc
        _ ≤ x ^ (1 : ℝ) := q2 (by linarith) (by norm_num)
        _ = _ := Real.rpow_one x
    have hsq : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
      rw [← qf, ← Real.rpow_mul hx0.le]; norm_num
    nlinarith only [hPow'', hxp, hsq, hL0.le, show 0 ≤ x ^ (1 / 2 : ℝ) by positivity]
  have hzPow : (z : ℝ) ≤ x ^ (3 / 2 : ℝ) := by
    calc
      (z : ℝ) ≤ x * L := hz.trans (mul_le_mul_of_nonneg_right hN.2 hL0.le)
      _ ≤ x * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hLsqrt hx0.le
      _ = _ := by
        conv_lhs => lhs; rw [← Real.rpow_one x]
        rw [← qw hx0]
        norm_num
  have hzZ : z ≤ sieveZ x := by
    apply jw (hzPow.trans ?_)
    rw [← qf x 6]
    exact q2 (by linarith) (by norm_num)
  have hhz : h ≤ z := by dsimp [z]; omega
  have hwz : 2 * w ≤ z := by dsimp [z]; omega
  have hNZ : N ≤ sieveZ x := hhlo.trans (hhz.trans hzZ)
  have hPE : ∀ m : ℕ, N ≤ m → (q1 m : ℝ) ≤ 3 * m / z0 m := by
    intro m hm
    have hmR : (N : ℝ) ≤ m := by exact_mod_cast hm
    have hPx : P + 1 ≤ x := ((le_max_left (P + 1) _).trans (le_max_right (100 : ℝ) _)).trans hx
    have hmP : P ≤ (m : ℝ) := by linarith [hN.1]
    have hb := hP _ hmP
    simp only [qh] at hb
    refine hb.trans ?_
    have hm1 : 1 ≤ m := by omega
    apply div_le_div_of_nonneg_right _ (qr (by exact_mod_cast hm1))
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hmass := mass_at_rankin_scale (by linarith) hN2 hNx
    (show 1 ≤ L by linarith) (show 1 ≤ B by linarith) hlogN hz hz0 hzPow hPow'' hPE
  have hrlo : 75 * x / B ≤ (r : ℝ) := by
    have hdx : 2 / sieveDelta ≤ x :=
      ((le_max_right (P + 1) _).trans (le_max_right (100 : ℝ) _)).trans hx
    have hd2 : 2 ≤ sieveDelta * x := by simpa [mul_comm] using (div_le_iff₀ hd).1 hdx
    have hr' := x0 (sieveDelta * x)
    have hhalf : sieveDelta * x / 2 ≤ (r : ℝ) := by dsimp [r]; linarith
    have hBd : 150 ≤ B * sieveDelta := (div_le_iff₀ hd).1 ((le_max_right (100 : ℝ) _).trans hB)
    apply le_trans _ hhalf
    apply (div_le_iff₀ hB0).2
    have hm := mul_le_mul_of_nonneg_right hBd hx0.le
    linarith
  have hbudget := seed_budget_arithmetic hx0 hL0 hB0 hh (by dsimp [w]; omega) hmass hrlo
  have hLg : z0 ((N : ℝ) + 2) ≤ x / 8 := by
    have hh' := z7 (by positivity : 0 < (N : ℝ) + 2)
      (show (N : ℝ) + 2 ≤ 2 * x by linarith [hN.2])
    rw [xh (by norm_num) hx0.ne'] at hh'
    linarith
  have hLCM := lcm_log_window_range (by linarith) hN hLg
  have hUlo : z1 (x / 10) < (U : ℝ) := by simpa [U] using x0 (z1 (x / 10))
  have hU0 : 0 < U := by dsimp [U]; omega
  have hUhi : (U : ℝ) ≤ 2 * z1 (x / 10) := by
    have hf := xi (x5 (x / 10)).le
    have he := qq (show 0 ≤ x / 10 by positivity)
    simp only [U, x6, zs]
    linarith
  have hUlog : z0 U ≤ x / 8 := by
    have hj := z7 (by exact_mod_cast hU0) hUhi
    rw [xh (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _), xb] at hj
    linarith
  have hzExp : (z : ℝ) ≤ z1 (x / 10) := by
    have hlog : z0 (x * L) ≤ x / 10 := by
      rw [xh hx0.ne' hL0.ne']
      have hh' := x8 hL0
      linarith
    calc
      _ ≤ x * L := hz.trans (mul_le_mul_of_nonneg_right hN.2 hL0.le)
      _ = z1 (z0 (x * L)) := (xq (by positivity)).symm
      _ ≤ _ := zg.mpr hlog
  have hY : sieveY x < U := by
    have hL5 : (10 : ℝ) ≤ L ^ 5 := by
      have ht := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hL4 5
      norm_num at ht
      linarith
    have hh' : sieveUpperLog x ≤ x / 10 := by
      unfold sieveUpperLog
      exact div_le_div_of_nonneg_left hx0.le (by norm_num) hL5
    exact j5 (jk (zg.mpr hh'))
  have hloglast : z0 (2 * B) ≤ B / 32 := by
    rw [xh (by norm_num) hB0.ne']
    linarith
  have hw0 : 0 < w := Nat.mul_pos (by decide : 0 < 4) hh0
  have hzU : z < U := by exact_mod_cast hzExp.trans_lt hUlo
  have hwU : 2 * w + h < U := (Nat.le_succ (2 * w + h)).trans_lt hzU
  exact ⟨by linarith, hw0, hNZ, hhz.trans hzZ, hwz.trans hzZ, hwU, hY, lcm_auxiliary_square hLCM.1 hU0 hUlog, xi (by positivity), hbudget,
    (show (2 * w : ℝ) ≤ (z : ℝ) by exact_mod_cast hwz).trans
      (hzExp.trans (zg.mpr (by linarith))), hLCM.1, hLCM.2,
    by linarith, (le_max_right _ _).trans hL, by linarith, hloglast⟩

open LongGapsBetweenPrimes in
private lemma rankin_from_seed : ∃ᶠ n : ℕ in atTop, Erdos420.F rankinCutoff n < 2 := by
  apply Filter.frequently_atTop.2
  intro n₀
  have hx := (eventual_rankin_inputs.and CertifiedFactorialWindow.eventually_window_of_budget).and
    (ze (4 * ((n₀ : ℝ) + 1)))
  obtain ⟨x, ⟨hparams, hwindow⟩, hxlarge⟩ := hx.exists
  let N := ⌊x⌋₊
  let h := ⌊x * z0 x / z0 (z0 x) ^ 2⌋₊
  let w := 4 * h
  let r := ⌊sieveDelta * x⌋₊
  let U := ⌊z1 (x / 10)⌋₊ + 1
  obtain ⟨hx2, hw, hN, hh, hwZ, hU, hY, hsquare, hr, hbudget, hwExp, hlocm, hicm,
    hL4, hL9, hB2, hBlog⟩ := hparams
  obtain ⟨A, hAlo, hAhi, t, ht, hGain⟩ := hwindow N w h r U 1 hw hN hh hwZ hU hY
    (by simpa using hsquare) hr hbudget
  let n := A + z8 N * 1 + z8 N * (t + 1)
  have hapos : (A : ℝ) ≤ z1 x := (by exact_mod_cast hAhi : (A : ℝ) ≤ 2 * w).trans hwExp
  have hlog : x / 4 ≤ z0 n ∧ z0 n ≤ 9 * x :=
    log_translated_start hx2 hapos ht ⟨hlocm, hicm⟩
  have hn0 : 0 < n := by dsimp [n]; have := jd N; omega
  have hn : n₀ ≤ n := by
    have hlogle := x8 (by exact_mod_cast hn0 : (0 : ℝ) < n)
    exact_mod_cast (show (n₀ : ℝ) ≤ n by linarith [hlog.1])
  have hscale := rankin_scale_from_log (by linarith : 0 < x) hL4 hL9 hB2 hBlog hlog.1 hlog.2
  have hh' : ⌊rankinCutoff n⌋₊ ≤ h := jk hscale
  have hg : 2 * (h : ℝ) / w ≤ 1 / 2 := by
    apply (div_le_iff₀ (by exact_mod_cast hw : (0 : ℝ) < w)).2
    push_cast [w]
    nlinarith
  exact ⟨n, hn, log_gain_to_target n h hh' (hGain.trans hg)⟩

end
end OMA

theorem OMA.solution : OMA.R_Erdos420_erdos_420_variants_log_frequently_lt_two_R1.H1 :=
  OMA.rankin_from_seed
