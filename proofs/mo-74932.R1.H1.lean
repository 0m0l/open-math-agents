import OMAReductions.R_mo_74932_R1
import Mathlib

/-!
# Proof of `mo-74932.R1.H1`: Rational Hasse principle for Jagy's 16-variable diagonal quartic

We prove that for every positive integer `n` satisfying local solvability modulo every prime power
(given as an explicit hypothesis in `H1`), the equation
`n = ∑ i : Fin 4, w i ^ 4 + 5 * ∑ i, x i ^ 4 + 25 * ∑ i, y i ^ 4 + 125 * ∑ i, z i ^ 4`
admits a rational solution `w, x, y, z : Fin 4 → ℚ`.

Method: Hardy–Littlewood circle method for the 17-variable homogeneous diagonal quartic
`G(x) = ∑ j : Fin 17, c_j x_j ^ 4 = 0` (`17 > 2^4 = 16`), using:
1. Elementary divisor bounds `d(m) ≪_ε m^ε`.
2. Three-step Weyl differencing & Weyl's inequality for degree 4.
3. Three-step Hua's lemma `∫_0^1 |f(α)|^{16} dα ≪_ε P^{12 + ε}`.
4. Minor arcs via Dirichlet approximation, Weyl's inequality on `c_0 = 1`, and Hölder + Hua.
5. Major arcs on shifted fundamental domain `[Q/P^4, 1 + Q/P^4]` with `Q = ⌊P^{1/10}⌋`.
6. Positivity of singular integral `J > 0` via Gaussian smoothing (`integral_gaussian_complex`)
   and an explicit interior real solution in `(0, 1)^{17}`.
7. Absolute convergence and positivity of singular series `𝔖 > 0` via Weyl complete-sum bounds
   and finite modular Hensel lifting from `Loc n p e`.
-/

open scoped BigOperators
open Finset MeasureTheory Complex Real

namespace MO74932H1

/-! ### Section 1: Exponential character `e`, coefficients, orthogonality, and dehomogenization -/

noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * (e y)⁻¹ := by
  unfold e
  rw [← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

lemma e_periodic : Function.Periodic e 1 := by
  intro x
  simpa using e_add_int x 1

lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

lemma integral_e_int_mul (m : ℤ) :
    (∫ α in (0 : ℝ)..1, e ((m : ℝ) * α)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [e_zero]
  · simp only [hm, ↓reduceIte]
    have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hm
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * t) /
          (2 * Real.pi * Complex.I * (m : ℂ))) (e ((m : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (m : ℂ)) * (t : ℂ))
          (2 * Real.pi * Complex.I * (m : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * Complex.I * (m : ℂ))
      have h2 := (h1.cexp).div_const (2 * Real.pi * Complex.I * (m : ℂ))
      have heq : e ((m : ℝ) * x) =
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) *
            (2 * Real.pi * Complex.I * (m : ℂ)) / (2 * Real.pi * Complex.I * (m : ℂ)) := by
        unfold e
        rw [mul_div_cancel_right₀ _ hc]
        congr 1; push_cast; ring
      rw [heq]
      exact h2
    have hint : IntervalIntegrable (fun x : ℝ => e ((m : ℝ) * x)) volume 0 1 :=
      (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (1 : ℝ)) = 1 := by
      have : (2 * Real.pi * Complex.I * (m : ℂ) * ((1 : ℝ) : ℂ)) =
          (m : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have h0 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (0 : ℝ)) = 1 := by simp
    rw [h1, h0, sub_self]

def coeff (n : ℕ) (j : Fin 17) : ℤ :=
  if j.val < 4 then 1
  else if j.val < 8 then 5
  else if j.val < 12 then 25
  else if j.val < 16 then 125
  else -(n : ℤ)

lemma coeff_ne_zero {n : ℕ} (hn : 0 < n) (j : Fin 17) : coeff n j ≠ 0 := by
  unfold coeff
  split_ifs <;> omega

lemma coeff_zero (n : ℕ) : coeff n 0 = 1 := rfl

lemma coeff_last (n : ℕ) : coeff n ⟨16, by omega⟩ = -(n : ℤ) := rfl

noncomputable def weylSum (P : ℕ) (α : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 P, e (α * (x : ℝ) ^ 4)

lemma continuous_weylSum (P : ℕ) : Continuous (weylSum P) := by
  unfold weylSum
  refine continuous_finsetSum _ fun x _ => ?_
  exact continuous_e.comp (continuous_id.mul continuous_const)

lemma weylSum_periodic (P : ℕ) : Function.Periodic (weylSum P) 1 := by
  intro α
  unfold weylSum
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (α + 1) * (x : ℝ) ^ 4 = α * (x : ℝ) ^ 4 + ((x ^ 4 : ℕ) : ℤ) := by
    push_cast; ring
  rw [h, e_add_int]

lemma norm_weylSum_le (P : ℕ) (α : ℝ) : ‖weylSum P α‖ ≤ P := by
  unfold weylSum
  calc ‖∑ x ∈ Finset.Icc 1 P, e (α * (x : ℝ) ^ 4)‖
      ≤ ∑ x ∈ Finset.Icc 1 P, ‖e (α * (x : ℝ) ^ 4)‖ := norm_sum_le _ _
    _ = ∑ _x ∈ Finset.Icc 1 P, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_e _
    _ = (Finset.Icc 1 P).card := by simp
    _ = P := by simp

noncomputable def prodWeyl (n P : ℕ) (α : ℝ) : ℂ :=
  ∏ j : Fin 17, weylSum P ((coeff n j : ℝ) * α)

lemma continuous_prodWeyl (n P : ℕ) : Continuous (prodWeyl n P) := by
  unfold prodWeyl
  refine continuous_finsetProd _ fun j _ => ?_
  exact (continuous_weylSum P).comp (continuous_const.mul continuous_id)

lemma prodWeyl_periodic (n P : ℕ) : Function.Periodic (prodWeyl n P) 1 := by
  intro α
  unfold prodWeyl
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : (coeff n j : ℝ) * (α + 1) = (coeff n j : ℝ) * α + (coeff n j : ℤ) := by
    ring
  rw [h]
  unfold weylSum
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : ((coeff n j : ℝ) * α + (coeff n j : ℤ)) * (x : ℝ) ^ 4 =
      (coeff n j : ℝ) * α * (x : ℝ) ^ 4 + ((coeff n j * (x : ℤ) ^ 4 : ℤ) : ℝ) := by
    push_cast; ring
  rw [h2, e_add_int]

/-- Box of 17-tuples in `{1, ..., P}^{17}` solving `∑ c_j x_j^4 = 0`. -/
def solFinset (n P : ℕ) : Finset (Fin 17 → ℕ) :=
  (Fintype.piFinset (fun _ : Fin 17 => Finset.Icc 1 P)).filter
    fun x => ∑ j : Fin 17, coeff n j * (x j : ℤ) ^ 4 = 0

/-- Orthogonality: `∫_0^1 ∏_{j<17} f(c_j α) dα = #(solFinset n P)`. -/
lemma integral_prodWeyl_eq_card (n P : ℕ) :
    (∫ α in (0 : ℝ)..1, prodWeyl n P α) = ((solFinset n P).card : ℂ) := by
  have hexp : ∀ α : ℝ, prodWeyl n P α =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 17 => Finset.Icc 1 P),
        e (((∑ j : Fin 17, coeff n j * (x j : ℤ) ^ 4 : ℤ) : ℝ) * α) := by
    intro α
    unfold prodWeyl weylSum
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hprod : ∀ (s : Finset (Fin 17)),
        (∏ j ∈ s, e ((coeff n j : ℝ) * α * (x j : ℝ) ^ 4)) =
          e ((∑ j ∈ s, (coeff n j : ℝ) * (x j : ℝ) ^ 4) * α) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [e_zero]
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, ← e_add]
        congr 1; ring
    rw [hprod Finset.univ]
    congr 1
    push_cast
    rfl
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [integral_e_int_mul]
    unfold solFinset
    rw [Finset.sum_boole]
  · intro x _
    exact (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1

/-- Split a `Fin 17` sum into four blocks of 4 plus the last entry. -/
lemma sum_fin17 {M : Type*} [AddCommMonoid M] (g : Fin 17 → M) :
    (∑ j : Fin 17, g j) =
      (∑ i : Fin 4, g ⟨i.val, by omega⟩) +
      (∑ i : Fin 4, g ⟨i.val + 4, by omega⟩) +
      (∑ i : Fin 4, g ⟨i.val + 8, by omega⟩) +
      (∑ i : Fin 4, g ⟨i.val + 12, by omega⟩) +
      g ⟨16, by omega⟩ := by
  rw [Fin.sum_univ_def]
  simp only [Fin.sum_univ_four, List.finRange, List.ofFn, Fin.foldr_succ, Fin.foldr_zero,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 : (Fin.succ (0 : Fin 16) : Fin 17) = ⟨1, by omega⟩ := rfl
  have h2 : (Fin.succ (1 : Fin 16) : Fin 17) = ⟨2, by omega⟩ := rfl
  have h3 : (Fin.succ (2 : Fin 16) : Fin 17) = ⟨3, by omega⟩ := rfl
  have h4 : (Fin.succ (3 : Fin 16) : Fin 17) = ⟨4, by omega⟩ := rfl
  have h5 : (Fin.succ (4 : Fin 16) : Fin 17) = ⟨5, by omega⟩ := rfl
  have h6 : (Fin.succ (5 : Fin 16) : Fin 17) = ⟨6, by omega⟩ := rfl
  have h7 : (Fin.succ (6 : Fin 16) : Fin 17) = ⟨7, by omega⟩ := rfl
  have h8 : (Fin.succ (7 : Fin 16) : Fin 17) = ⟨8, by omega⟩ := rfl
  have h9 : (Fin.succ (8 : Fin 16) : Fin 17) = ⟨9, by omega⟩ := rfl
  have h10 : (Fin.succ (9 : Fin 16) : Fin 17) = ⟨10, by omega⟩ := rfl
  have h11 : (Fin.succ (10 : Fin 16) : Fin 17) = ⟨11, by omega⟩ := rfl
  have h12 : (Fin.succ (11 : Fin 16) : Fin 17) = ⟨12, by omega⟩ := rfl
  have h13 : (Fin.succ (12 : Fin 16) : Fin 17) = ⟨13, by omega⟩ := rfl
  have h14 : (Fin.succ (13 : Fin 16) : Fin 17) = ⟨14, by omega⟩ := rfl
  have h15 : (Fin.succ (14 : Fin 16) : Fin 17) = ⟨15, by omega⟩ := rfl
  have h16 : (Fin.succ (15 : Fin 16) : Fin 17) = ⟨16, by omega⟩ := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  have hf : ∀ (a b : Fin 17), a.val = b.val → g a = g b := fun a b h => congrArg g (Fin.ext h)
  -- Directly equate via add_assoc
  simp only [add_assoc]
  rfl

/-- Any element of `solFinset n P` yields a rational solution to Jagy's quartic equation. -/
lemma rational_sol_of_mem_solFinset {n P : ℕ} {x : Fin 17 → ℕ} (hx : x ∈ solFinset n P) :
    ∃ w u y z : Fin 4 → ℚ,
      (n : ℚ) = (∑ i, w i ^ 4) + 5 * (∑ i, u i ^ 4) +
        25 * (∑ i, y i ^ 4) + 125 * (∑ i, z i ^ 4) := by
  unfold solFinset at hx
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
  obtain ⟨hbox, heq⟩ := hx
  have ht_pos : 0 < x ⟨16, by omega⟩ := (Finset.mem_Icc.mp (hbox ⟨16, by omega⟩)).1
  have ht_ne : (x ⟨16, by omega⟩ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ht_pos)
  let t : ℚ := (x ⟨16, by omega⟩ : ℚ)
  refine ⟨fun i => (x ⟨i.val, by omega⟩ : ℚ) / t,
          fun i => (x ⟨i.val + 4, by omega⟩ : ℚ) / t,
          fun i => (x ⟨i.val + 8, by omega⟩ : ℚ) / t,
          fun i => (x ⟨i.val + 12, by omega⟩ : ℚ) / t, ?_⟩
  have heqQ : (∑ j : Fin 17, (coeff n j : ℚ) * (x j : ℚ) ^ 4) = 0 := by
    exact_mod_cast heq
  rw [sum_fin17] at heqQ
  have hc0 : ∀ i : Fin 4, (coeff n ⟨i.val, by omega⟩ : ℚ) = 1 := fun i => by
    fin_cases i <;> rfl
  have hc1 : ∀ i : Fin 4, (coeff n ⟨i.val + 4, by omega⟩ : ℚ) = 5 := fun i => by
    fin_cases i <;> rfl
  have hc2 : ∀ i : Fin 4, (coeff n ⟨i.val + 8, by omega⟩ : ℚ) = 25 := fun i => by
    fin_cases i <;> rfl
  have hc3 : ∀ i : Fin 4, (coeff n ⟨i.val + 12, by omega⟩ : ℚ) = 125 := fun i => by
    fin_cases i <;> rfl
  have hc4 : (coeff n ⟨16, by omega⟩ : ℚ) = -(n : ℚ) := by
    unfold coeff; norm_num
  simp_rw [hc0, hc1, hc2, hc3, hc4, one_mul, ← Finset.mul_sum] at heqQ
  have hsum : (∑ i : Fin 4, (x ⟨i.val, by omega⟩ : ℚ) ^ 4) +
      5 * (∑ i : Fin 4, (x ⟨i.val + 4, by omega⟩ : ℚ) ^ 4) +
      25 * (∑ i : Fin 4, (x ⟨i.val + 8, by omega⟩ : ℚ) ^ 4) +
      125 * (∑ i : Fin 4, (x ⟨i.val + 12, by omega⟩ : ℚ) ^ 4) = (n : ℚ) * t ^ 4 := by
    dsimp only [t]; linarith
  simp_rw [div_pow, ← Finset.sum_div]
  have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht_ne
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← add_div, ← add_div,
      hsum, mul_div_cancel_right₀ _ ht4]

/-- If `0 < Re (∫_0^1 prodWeyl n P α dα)`, then `n` has a rational representation. -/
lemma rational_sol_of_re_integral_pos {n P : ℕ}
    (hpos : 0 < (∫ α in (0 : ℝ)..1, prodWeyl n P α).re) :
    ∃ w u y z : Fin 4 → ℚ,
      (n : ℚ) = (∑ i, w i ^ 4) + 5 * (∑ i, u i ^ 4) +
        25 * (∑ i, y i ^ 4) + 125 * (∑ i, z i ^ 4) := by
  rw [integral_prodWeyl_eq_card] at hpos
  simp only [Complex.natCast_re] at hpos
  have hcard : 0 < (solFinset n P).card := by exact_mod_cast hpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  exact rational_sol_of_mem_solFinset hx

/-! ### Section 2: Elementary divisor bounds `d(m) ≤ C_ε m^ε` and `d_3(m) ≤ C_ε m^ε` -/

lemma divisor_prime_pow_bound (ε : ℝ) (hε : 0 < ε) (p a : ℕ) (hp : p.Prime) :
    ((a + 1 : ℕ) : ℝ) / ((p ^ a : ℕ) : ℝ) ^ ε ≤
      if (p : ℝ) ^ ε < 2 then 2 / (ε * Real.log 2) else 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow : ((p ^ a : ℕ) : ℝ) ^ ε = ((p : ℝ) ^ ε) ^ a := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
        mul_comm, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  rw [hpow]
  split_ifs with hlt
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hr_ge : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    have hexp_ge : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.add_one_le_exp (Real.log 2 * ε)]
    have hr_pos : 0 < (p : ℝ) ^ ε := Real.rpow_pos_of_pos hp_pos ε
    have hden_pos : 0 < ((p : ℝ) ^ ε) ^ a := pow_pos hr_pos a
    have hlog_pos : 0 < ε * Real.log 2 := mul_pos hε hlog2
    rw [div_le_div_iff₀ hden_pos hlog_pos]
    have hpow_ge : 1 + (a : ℝ) * (ε * Real.log 2) ≤ ((p : ℝ) ^ ε) ^ a := by
      have h1 : 1 + ε * Real.log 2 ≤ (p : ℝ) ^ ε := hexp_ge.trans hr_ge
      calc 1 + (a : ℝ) * (ε * Real.log 2)
          ≤ (1 + ε * Real.log 2) ^ a := by
            have := one_add_mul_le_pow (a := ε * Real.log 2) (by linarith) a
            linarith
        _ ≤ ((p : ℝ) ^ ε) ^ a := pow_le_pow_left₀ (by linarith) h1 a
    have h2 : ε * Real.log 2 ≤ 1 := by
      have h3 : 1 + ε * Real.log 2 < 2 := lt_of_le_of_lt (hexp_ge.trans hr_ge) hlt
      linarith
    push_cast
    nlinarith
  · push Not at hlt
    have hr_pos : 0 < (p : ℝ) ^ ε := by linarith
    rw [div_le_one (pow_pos hr_pos a)]
    have h2a : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := a))
    exact h2a.trans (pow_le_pow_left₀ (by norm_num) hlt a)

lemma card_divisors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  let B : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ + 1
  let K : ℝ := max 1 (2 / (ε * Real.log 2))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K ^ B, pow_pos hK_pos B, fun m hm => ?_⟩
  have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hm_pos ε)]
  have hcard : (m.divisors.card : ℝ) =
      ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hm_ne]
    simp [Nat.cast_prod]
  have hpow : (m : ℝ) ^ ε =
      ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) ^ ε := by
    have hfac := Nat.prod_factorization_pow_eq_self hm_ne
    conv_lhs => rw [← hfac]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod,
        Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  rw [hcard, hpow, ← Finset.prod_div_distrib]
  have hterm : ∀ p ∈ m.primeFactors,
      ((m.factorization p + 1 : ℕ) : ℝ) / ((p ^ m.factorization p : ℕ) : ℝ) ^ ε ≤
        if p < B then K else 1 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hb := divisor_prime_pow_bound ε hε p (m.factorization p) hprime
    split_ifs at hb with hlt
    · have hp_lt : p < B := by
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hprime.pos
        have h1 : (p : ℝ) < (2 : ℝ) ^ (1 / ε) := by
          have := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le ε) hlt (one_div_pos.mpr hε)
          rwa [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hε.ne', Real.rpow_one] at this
        have h2 : (p : ℝ) < (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) + 1 :=
          lt_of_lt_of_le h1 (le_trans (Nat.le_ceil _) (by linarith))
        have : p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ + 1 := by exact_mod_cast h2
        exact this
      simp only [hp_lt, ↓reduceIte]
      exact hb.trans (le_max_right _ _)
    · split_ifs
      · exact hb.trans (le_max_left _ _)
      · exact hb
  have hprod_le : ∏ p ∈ m.primeFactors,
        ((m.factorization p + 1 : ℕ) : ℝ) / ((p ^ m.factorization p : ℕ) : ℝ) ^ ε ≤
      ∏ p ∈ m.primeFactors, (if p < B then K else 1) := by
    refine Finset.prod_le_prod (fun p _ => div_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hterm
  refine hprod_le.trans ?_
  rw [← Finset.prod_filter]
  have hsub : (m.primeFactors.filter (· < B)) ⊆ Finset.range B := by
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  have hcard_le : (m.primeFactors.filter (· < B)).card ≤ B := by
    simpa using Finset.card_le_card hsub
  simp only [Finset.prod_const]
  exact pow_le_pow_right₀ (le_max_left _ _) hcard_le

/-- Number of ordered divisor triples `(d_1, d_2, d_3)` with `d_1 * d_2 * d_3 = m` is `≤ d(m)^2`. -/
lemma card_triple_factorizations_le (m : ℕ) (hm : 0 < m) :
    ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
      fun t => t.1 * t.2.1 * t.2.2 = m).card ≤ m.divisors.card ^ 2 := by
  let S := (Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter
      fun t => t.1 * t.2.1 * t.2.2 = m
  let f : ℕ × ℕ × ℕ → ℕ × ℕ := fun t => (t.1, t.2.1)
  have hmaps : Set.MapsTo f (S : Set (ℕ × ℕ × ℕ)) ((m.divisors ×ˢ m.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    simp only [f, Finset.mem_coe, Finset.mem_product, Nat.mem_divisors]
    have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
    refine ⟨⟨⟨t.2.1 * t.2.2, by linarith [ht.2]⟩, hm_ne⟩,
            ⟨⟨t.1 * t.2.2, by linarith [ht.2]⟩, hm_ne⟩⟩
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ × ℕ)) := by
    intro t1 ht1 t2 ht2 hfeq
    rw [Finset.mem_coe, Finset.mem_filter] at ht1 ht2
    dsimp only [f] at hfeq
    have ⟨h1, h2⟩ := Prod.mk.inj hfeq
    have hpos1 : 0 < t1.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp ht1.1).1).1
    have hpos2 : 0 < t1.2.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp ht1.1).2).1).1
    have hmul : t1.1 * t1.2.1 * t1.2.2 = t1.1 * t1.2.1 * t2.2.2 := by
      rw [ht1.2, ← ht2.2, h1, h2]
    have h3 : t1.2.2 = t2.2.2 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hpos1 hpos2) hmul
    exact Prod.ext h1 (Prod.ext h2 h3)
  calc S.card ≤ (m.divisors ×ˢ m.divisors).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = m.divisors.card ^ 2 := by rw [Finset.card_product, sq]

/-! ### Section 3: Weyl differencing, complete exponential sum bound, and Weyl's inequality -/

/-- Exact `ℕ`-interval Weyl differencing identity with strictly positive shifts `h ∈ Icc 1 N`. -/
lemma norm_sum_Icc_sq (N : ℕ) (g : ℕ → ℝ) :
    ‖∑ x ∈ Finset.Icc 1 N, e (g x)‖ ^ 2 =
      (N : ℝ) + 2 * (∑ h ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 (N - h), e (g (x + h) - g x)).re := by
  have hmul : ((‖∑ x ∈ Finset.Icc 1 N, e (g x)‖ ^ 2 : ℝ) : ℂ) =
      (∑ x ∈ Finset.Icc 1 N, e (g x)) * starRingEnd ℂ (∑ y ∈ Finset.Icc 1 N, e (g y)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : ‖∑ x ∈ Finset.Icc 1 N, e (g x)‖ ^ 2 =
      ((∑ x ∈ Finset.Icc 1 N, e (g x)) * starRingEnd ℂ (∑ y ∈ Finset.Icc 1 N, e (g y))).re := by
    rw [← hmul, Complex.ofReal_re]
  rw [hre, map_sum, Finset.sum_mul_sum]
  have hterm : ∀ x y : ℕ, e (g x) * starRingEnd ℂ (e (g y)) = e (g x - g y) := fun x y => by
    rw [← e_neg, ← e_add, sub_eq_add_neg]
  simp_rw [hterm]
  rw [← Finset.sum_product']
  let S := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  have hsplit : (∑ p ∈ S, e (g p.1 - g p.2)) =
      (∑ p ∈ S.filter (fun p => p.1 = p.2), e (g p.1 - g p.2)) +
      (∑ p ∈ S.filter (fun p => p.2 < p.1), e (g p.1 - g p.2)) +
      (∑ p ∈ S.filter (fun p => p.1 < p.2), e (g p.1 - g p.2)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun p => p.1 = p.2)
      (fun p => e (g p.1 - g p.2))).symm
    rw [h1]
    have h2 := (Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ p.1 = p.2))
      (fun p => p.2 < p.1) (fun p => e (g p.1 - g p.2))).symm
    rw [h2, ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hS, hne⟩, hlt⟩; exact ⟨hS, hlt⟩
      · rintro ⟨hS, hlt⟩; exact ⟨⟨hS, by omega⟩, hlt⟩
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨hS, hne⟩, hnot⟩; exact ⟨hS, by omega⟩
      · rintro ⟨hS, hlt⟩; exact ⟨⟨hS, by omega⟩, by omega⟩
  rw [hsplit]
  have hdiag : (∑ p ∈ S.filter (fun p => p.1 = p.2), e (g p.1 - g p.2)) = (N : ℂ) := by
    have hbij : (∑ p ∈ S.filter (fun p => p.1 = p.2), e (g p.1 - g p.2)) =
        ∑ x ∈ Finset.Icc 1 N, (1 : ℂ) := by
      refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
      · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p1 hp1 p2 hp2 h
        have e1 := (Finset.mem_filter.mp hp1).2
        have e2 := (Finset.mem_filter.mp hp2).2
        exact Prod.ext h (e1.symm.trans (h.trans e2))
      · intro x hx
        exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
      · intro p hp
        have heq := (Finset.mem_filter.mp hp).2
        rw [heq, sub_self, e_zero]
    rw [hbij, Finset.sum_const, Nat.card_Icc]
    simp
  have hpos_sum : (∑ p ∈ S.filter (fun p => p.2 < p.1), e (g p.1 - g p.2)) =
      ∑ h ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 (N - h), e (g (x + h) - g x) := by
    have hsig : (∑ s ∈ (Finset.Icc 1 N).sigma (fun h => Finset.Icc 1 (N - h)),
        e (g (s.2 + s.1) - g s.2)) =
        ∑ h ∈ Finset.Icc 1 N, ∑ x ∈ Finset.Icc 1 (N - h), e (g (x + h) - g x) :=
      Finset.sum_sigma (Finset.Icc 1 N) (fun h => Finset.Icc 1 (N - h))
        (fun s => e (g (s.2 + s.1) - g s.2))
    rw [← hsig]
    refine Finset.sum_nbij (fun p => (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      omega
    · intro p1 hp1 p2 hp2 h
      rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hfst : p1.1 - p1.2 = p2.1 - p2.2 := congrArg Sigma.fst h
      have hsnd : p1.2 = p2.2 := by simpa using congrArg Sigma.snd h
      exact Prod.ext (by omega) hsnd
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hs
      refine ⟨(s.2 + s.1, s.2), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        omega
      · ext <;> simp
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
      dsimp only
      rw [hadd]
  have hneg_sum : (∑ p ∈ S.filter (fun p => p.1 < p.2), e (g p.1 - g p.2)) =
      starRingEnd ℂ (∑ p ∈ S.filter (fun p => p.2 < p.1), e (g p.1 - g p.2)) := by
    rw [map_sum]
    refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h
      have ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext h2 h1
    · intro q hq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩), rfl⟩
    · intro p _
      rw [← e_neg, neg_sub]
  rw [hdiag, hneg_sum, hpos_sum]
  simp only [Complex.add_re, Complex.natCast_re, Complex.conj_re]
  ring

def Δ₁ (h1 x : ℕ) : ℕ := (x + h1) ^ 4 - x ^ 4
def Δ₂ (h1 h2 x : ℕ) : ℕ := Δ₁ h1 (x + h2) - Δ₁ h1 x
def Δ₃ (h1 h2 h3 x : ℕ) : ℕ := Δ₂ h1 h2 (x + h3) - Δ₂ h1 h2 x

lemma Δ₁_cast (h1 x : ℕ) : (Δ₁ h1 x : ℤ) = ((x + h1 : ℕ) : ℤ) ^ 4 - (x : ℤ) ^ 4 := by
  unfold Δ₁
  rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_add_right x h1) 4)]
  push_cast; rfl

lemma Δ₁_mul (h1 x : ℕ) :
    Δ₁ h1 x = h1 * (4 * x ^ 3 + 6 * x ^ 2 * h1 + 4 * x * h1 ^ 2 + h1 ^ 3) := by
  zify
  rw [Δ₁_cast]
  push_cast
  ring

lemma Δ₁_strictMono {h1 : ℕ} (hh : 0 < h1) : StrictMono (Δ₁ h1) := by
  intro a b hab
  rw [Δ₁_mul, Δ₁_mul]
  refine Nat.mul_lt_mul_of_pos_left ?_ hh
  have hcub : a ^ 3 < b ^ 3 := Nat.pow_lt_pow_left hab (by decide)
  have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab.le 2
  have h3 : 6 * a ^ 2 * h1 ≤ 6 * b ^ 2 * h1 := Nat.mul_le_mul_right h1 (Nat.mul_le_mul_left 6 hsq)
  have h4 : 4 * a * h1 ^ 2 ≤ 4 * b * h1 ^ 2 := Nat.mul_le_mul_right (h1 ^ 2) (Nat.mul_le_mul_left 4 hab.le)
  omega

lemma Δ₁_pos {h1 : ℕ} (hh : 0 < h1) (x : ℕ) : 0 < Δ₁ h1 x := by
  rw [Δ₁_mul]
  exact Nat.mul_pos hh (by positivity)

lemma Δ₂_cast (h1 h2 x : ℕ) : (Δ₂ h1 h2 x : ℤ) = (Δ₁ h1 (x + h2) : ℤ) - (Δ₁ h1 x : ℤ) := by
  unfold Δ₂
  have hle : Δ₁ h1 x ≤ Δ₁ h1 (x + h2) := by
    by_cases h1z : h1 = 0
    · subst h1z; simp [Δ₁]
    · by_cases h2z : h2 = 0
      · subst h2z; simp
      · exact (Δ₁_strictMono (Nat.pos_of_ne_zero h1z) (by omega)).le
  exact Nat.cast_sub hle

lemma Δ₂_mul (h1 h2 x : ℕ) :
    Δ₂ h1 h2 x =
      h1 * h2 * (12 * x ^ 2 + 12 * x * (h1 + h2) + 4 * h1 ^ 2 + 6 * h1 * h2 + 4 * h2 ^ 2) := by
  zify
  rw [Δ₂_cast, Δ₁_cast, Δ₁_cast]
  push_cast
  ring

lemma Δ₂_strictMono {h1 h2 : ℕ} (h1p : 0 < h1) (h2p : 0 < h2) : StrictMono (Δ₂ h1 h2) := by
  intro a b hab
  rw [Δ₂_mul, Δ₂_mul]
  refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.mul_pos h1p h2p)
  have hsq : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab (by decide)
  have hlin : 12 * a * (h1 + h2) ≤ 12 * b * (h1 + h2) :=
    Nat.mul_le_mul_right (h1 + h2) (Nat.mul_le_mul_left 12 hab.le)
  omega

lemma Δ₂_pos {h1 h2 : ℕ} (h1p : 0 < h1) (h2p : 0 < h2) (x : ℕ) : 0 < Δ₂ h1 h2 x := by
  rw [Δ₂_mul]
  exact Nat.mul_pos (Nat.mul_pos h1p h2p) (by positivity)

lemma Δ₃_cast (h1 h2 h3 x : ℕ) :
    (Δ₃ h1 h2 h3 x : ℤ) = (Δ₂ h1 h2 (x + h3) : ℤ) - (Δ₂ h1 h2 x : ℤ) := by
  unfold Δ₃
  have hle : Δ₂ h1 h2 x ≤ Δ₂ h1 h2 (x + h3) := by
    by_cases h1z : h1 = 0
    · subst h1z; simp [Δ₂, Δ₁]
    · by_cases h2z : h2 = 0
      · subst h2z; simp [Δ₂]
      · by_cases h3z : h3 = 0
        · subst h3z; simp
        · exact (Δ₂_strictMono (Nat.pos_of_ne_zero h1z) (Nat.pos_of_ne_zero h2z) (by omega)).le
  exact Nat.cast_sub hle

lemma Δ₃_mul (h1 h2 h3 x : ℕ) :
    Δ₃ h1 h2 h3 x = 12 * h1 * h2 * h3 * (2 * x + h1 + h2 + h3) := by
  zify
  rw [Δ₃_cast, Δ₂_cast, Δ₂_cast, Δ₁_cast, Δ₁_cast, Δ₁_cast, Δ₁_cast]
  push_cast
  ring

lemma Δ₃_strictMono {h1 h2 h3 : ℕ} (h1p : 0 < h1) (h2p : 0 < h2) (h3p : 0 < h3) :
    StrictMono (Δ₃ h1 h2 h3) := by
  intro a b hab
  rw [Δ₃_mul, Δ₃_mul]
  have hprod : 0 < 12 * h1 * h2 * h3 := by positivity
  nlinarith

lemma Δ₃_pos {h1 h2 h3 : ℕ} (h1p : 0 < h1) (h2p : 0 < h2) (h3p : 0 < h3) (x : ℕ) :
    0 < Δ₃ h1 h2 h3 x := by
  rw [Δ₃_mul]
  have hprod : 0 < 12 * h1 * h2 * h3 := by positivity
  nlinarith

lemma weyl_diff1 (P : ℕ) (α : ℝ) :
    ‖weylSum P α‖ ^ 2 =
      (P : ℝ) + 2 * (∑ h1 ∈ Finset.Icc 1 P, ∑ x ∈ Finset.Icc 1 (P - h1),
        e (α * (Δ₁ h1 x : ℝ))).re := by
  unfold weylSum
  rw [norm_sum_Icc_sq P (fun x => α * (x : ℝ) ^ 4)]
  have hsum : (∑ h1 ∈ Finset.Icc 1 P, ∑ x ∈ Finset.Icc 1 (P - h1),
      e (α * ((x + h1 : ℕ) : ℝ) ^ 4 - α * (x : ℝ) ^ 4)) =
      ∑ h1 ∈ Finset.Icc 1 P, ∑ x ∈ Finset.Icc 1 (P - h1), e (α * (Δ₁ h1 x : ℝ)) := by
    refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun x _ => ?_
    congr 1
    have hcast : (Δ₁ h1 x : ℝ) = ((x + h1 : ℕ) : ℝ) ^ 4 - (x : ℝ) ^ 4 := by
      exact_mod_cast Δ₁_cast h1 x
    rw [hcast]; ring
  rw [hsum]

lemma weyl_diff2 (P : ℕ) (hP : 1 ≤ P) (α : ℝ) :
    ‖weylSum P α‖ ^ 4 ≤
      10 * (P : ℝ) ^ 3 + 16 * (P : ℝ) *
        (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
          ∑ x ∈ Finset.Icc 1 (P - h1 - h2), e (α * (Δ₂ h1 h2 x : ℝ))).re := by
  have hd1 := weyl_diff1 P α
  set S1 : ℕ → ℂ := fun h1 => ∑ x ∈ Finset.Icc 1 (P - h1), e (α * (Δ₁ h1 x : ℝ))
  have hsq : ‖weylSum P α‖ ^ 4 ≤ 2 * (P : ℝ) ^ 2 + 8 * (∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖) ^ 2 := by
    have hle : ‖weylSum P α‖ ^ 2 ≤ (P : ℝ) + 2 * ∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖ := by
      rw [hd1]
      have hre : (∑ h1 ∈ Finset.Icc 1 P, S1 h1).re ≤ ∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖ :=
        (Complex.re_le_norm _).trans (norm_sum_le _ _)
      linarith
    have hnonneg : 0 ≤ ‖weylSum P α‖ ^ 2 := sq_nonneg _
    have hpow4 : ‖weylSum P α‖ ^ 4 = (‖weylSum P α‖ ^ 2) ^ 2 := by ring
    rw [hpow4]
    calc (‖weylSum P α‖ ^ 2) ^ 2
        ≤ ((P : ℝ) + 2 * ∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖) ^ 2 :=
          pow_le_pow_left₀ hnonneg hle 2
      _ ≤ 2 * (P : ℝ) ^ 2 + 2 * (2 * ∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖) ^ 2 := by
          nlinarith [sq_nonneg ((P : ℝ) - 2 * ∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖)]
      _ = 2 * (P : ℝ) ^ 2 + 8 * (∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖) ^ 2 := by ring
  have hcs : (∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖) ^ 2 ≤ (P : ℝ) * ∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 P) (f := fun h1 => ‖S1 h1‖)
    simpa [Nat.card_Icc] using h
  have hexp : ∀ h1 : ℕ, ‖S1 h1‖ ^ 2 = ((P - h1 : ℕ) : ℝ) +
      2 * (∑ h2 ∈ Finset.Icc 1 (P - h1), ∑ x ∈ Finset.Icc 1 (P - h1 - h2),
        e (α * (Δ₂ h1 h2 x : ℝ))).re := fun h1 => by
    dsimp only [S1]
    rw [norm_sum_Icc_sq (P - h1) (fun x => α * (Δ₁ h1 x : ℝ))]
    have hsum : (∑ h2 ∈ Finset.Icc 1 (P - h1), ∑ x ∈ Finset.Icc 1 (P - h1 - h2),
        e (α * (Δ₁ h1 (x + h2) : ℝ) - α * (Δ₁ h1 x : ℝ))) =
        ∑ h2 ∈ Finset.Icc 1 (P - h1), ∑ x ∈ Finset.Icc 1 (P - h1 - h2),
          e (α * (Δ₂ h1 h2 x : ℝ)) := by
      refine Finset.sum_congr rfl fun h2 _ => Finset.sum_congr rfl fun x _ => ?_
      congr 1
      have hcast : (Δ₂ h1 h2 x : ℝ) = (Δ₁ h1 (x + h2) : ℝ) - (Δ₁ h1 x : ℝ) := by
        exact_mod_cast Δ₂_cast h1 h2 x
      rw [hcast]; ring
    rw [hsum]
  have hsum_P : (∑ h1 ∈ Finset.Icc 1 P, ((P - h1 : ℕ) : ℝ)) ≤ (P : ℝ) ^ 2 := by
    calc (∑ h1 ∈ Finset.Icc 1 P, ((P - h1 : ℕ) : ℝ))
        ≤ ∑ _h1 ∈ Finset.Icc 1 P, (P : ℝ) :=
          Finset.sum_le_sum fun h1 _ => by exact_mod_cast Nat.sub_le P h1
      _ = (P : ℝ) ^ 2 := by simp [sq]
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hP23 : (P : ℝ) ^ 2 ≤ (P : ℝ) ^ 3 := by nlinarith
  have hsum_eq : (∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖ ^ 2) =
      (∑ h1 ∈ Finset.Icc 1 P, ((P - h1 : ℕ) : ℝ)) +
      2 * (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
        ∑ x ∈ Finset.Icc 1 (P - h1 - h2), e (α * (Δ₂ h1 h2 x : ℝ))).re := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.re_sum]
  calc ‖weylSum P α‖ ^ 4
      ≤ 2 * (P : ℝ) ^ 2 + 8 * ((P : ℝ) * ∑ h1 ∈ Finset.Icc 1 P, ‖S1 h1‖ ^ 2) := by
        linarith
    _ = 2 * (P : ℝ) ^ 2 + 8 * (P : ℝ) * (∑ h1 ∈ Finset.Icc 1 P, ((P - h1 : ℕ) : ℝ)) +
        16 * (P : ℝ) * (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
          ∑ x ∈ Finset.Icc 1 (P - h1 - h2), e (α * (Δ₂ h1 h2 x : ℝ))).re := by
        rw [hsum_eq]; ring
    _ ≤ 2 * (P : ℝ) ^ 3 + 8 * (P : ℝ) * (P : ℝ) ^ 2 +
        16 * (P : ℝ) * (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
          ∑ x ∈ Finset.Icc 1 (P - h1 - h2), e (α * (Δ₂ h1 h2 x : ℝ))).re := by
        nlinarith
    _ = 10 * (P : ℝ) ^ 3 + 16 * (P : ℝ) * (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
          ∑ x ∈ Finset.Icc 1 (P - h1 - h2), e (α * (Δ₂ h1 h2 x : ℝ))).re := by ring

lemma weyl_diff3 (P : ℕ) (hP : 1 ≤ P) (α : ℝ) :
    ‖weylSum P α‖ ^ 8 ≤
      712 * (P : ℝ) ^ 7 + 1024 * (P : ℝ) ^ 4 *
        (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
          ∑ h3 ∈ Finset.Icc 1 (P - h1 - h2),
          ∑ x ∈ Finset.Icc 1 (P - h1 - h2 - h3), e (α * (Δ₃ h1 h2 h3 x : ℝ))).re := by
  have hd2 := weyl_diff2 P hP α
  let T : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 P).sigma (fun h1 => Finset.Icc 1 (P - h1))
  let S2 : (Σ _ : ℕ, ℕ) → ℂ := fun t =>
    ∑ x ∈ Finset.Icc 1 (P - t.1 - t.2), e (α * (Δ₂ t.1 t.2 x : ℝ))
  have hTcard : (T.card : ℝ) ≤ (P : ℝ) ^ 2 := by
    have hc : T.card ≤ P * P := by
      rw [Finset.card_sigma]
      calc ∑ h1 ∈ Finset.Icc 1 P, (Finset.Icc 1 (P - h1)).card
          ≤ ∑ _h1 ∈ Finset.Icc 1 P, P := Finset.sum_le_sum fun h1 _ => by
            rw [Nat.card_Icc]; omega
        _ = P * P := by simp
    exact_mod_cast (show T.card ≤ P ^ 2 by simpa [sq] using hc)
  have hsum_sigma : (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
      ∑ x ∈ Finset.Icc 1 (P - h1 - h2), e (α * (Δ₂ h1 h2 x : ℝ))) = ∑ t ∈ T, S2 t := by
    rw [Finset.sum_sigma']
  have hle : ‖weylSum P α‖ ^ 4 ≤ 10 * (P : ℝ) ^ 3 + 16 * (P : ℝ) * ∑ t ∈ T, ‖S2 t‖ := by
    rw [hsum_sigma] at hd2
    have hre : (∑ t ∈ T, S2 t).re ≤ ∑ t ∈ T, ‖S2 t‖ :=
      (Complex.re_le_norm _).trans (norm_sum_le _ _)
    nlinarith
  have hcs : (∑ t ∈ T, ‖S2 t‖) ^ 2 ≤ (P : ℝ) ^ 2 * ∑ t ∈ T, ‖S2 t‖ ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := T) (f := fun t => ‖S2 t‖)
    exact h.trans (mul_le_mul_of_nonneg_right hTcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsq : ‖weylSum P α‖ ^ 8 ≤ 200 * (P : ℝ) ^ 6 + 512 * (P : ℝ) ^ 4 * ∑ t ∈ T, ‖S2 t‖ ^ 2 := by
    have hpow8 : ‖weylSum P α‖ ^ 8 = (‖weylSum P α‖ ^ 4) ^ 2 := by ring
    rw [hpow8]
    calc (‖weylSum P α‖ ^ 4) ^ 2
        ≤ (10 * (P : ℝ) ^ 3 + 16 * (P : ℝ) * ∑ t ∈ T, ‖S2 t‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
      _ ≤ 2 * (10 * (P : ℝ) ^ 3) ^ 2 + 2 * (16 * (P : ℝ) * ∑ t ∈ T, ‖S2 t‖) ^ 2 := by
          nlinarith [sq_nonneg (10 * (P : ℝ) ^ 3 - 16 * (P : ℝ) * ∑ t ∈ T, ‖S2 t‖)]
      _ = 200 * (P : ℝ) ^ 6 + 512 * (P : ℝ) ^ 2 * (∑ t ∈ T, ‖S2 t‖) ^ 2 := by ring
      _ ≤ 200 * (P : ℝ) ^ 6 + 512 * (P : ℝ) ^ 2 * ((P : ℝ) ^ 2 * ∑ t ∈ T, ‖S2 t‖ ^ 2) := by
          nlinarith [sq_nonneg (P : ℝ)]
      _ = 200 * (P : ℝ) ^ 6 + 512 * (P : ℝ) ^ 4 * ∑ t ∈ T, ‖S2 t‖ ^ 2 := by ring
  have hexp : ∀ t : Σ _ : ℕ, ℕ, ‖S2 t‖ ^ 2 = ((P - t.1 - t.2 : ℕ) : ℝ) +
      2 * (∑ h3 ∈ Finset.Icc 1 (P - t.1 - t.2),
        ∑ x ∈ Finset.Icc 1 (P - t.1 - t.2 - h3), e (α * (Δ₃ t.1 t.2 h3 x : ℝ))).re := fun t => by
    dsimp only [S2]
    rw [norm_sum_Icc_sq (P - t.1 - t.2) (fun x => α * (Δ₂ t.1 t.2 x : ℝ))]
    have hsum : (∑ h3 ∈ Finset.Icc 1 (P - t.1 - t.2), ∑ x ∈ Finset.Icc 1 (P - t.1 - t.2 - h3),
        e (α * (Δ₂ t.1 t.2 (x + h3) : ℝ) - α * (Δ₂ t.1 t.2 x : ℝ))) =
        ∑ h3 ∈ Finset.Icc 1 (P - t.1 - t.2), ∑ x ∈ Finset.Icc 1 (P - t.1 - t.2 - h3),
          e (α * (Δ₃ t.1 t.2 h3 x : ℝ)) := by
      refine Finset.sum_congr rfl fun h3 _ => Finset.sum_congr rfl fun x _ => ?_
      congr 1
      have hcast : (Δ₃ t.1 t.2 h3 x : ℝ) = (Δ₂ t.1 t.2 (x + h3) : ℝ) - (Δ₂ t.1 t.2 x : ℝ) := by
        exact_mod_cast Δ₃_cast t.1 t.2 h3 x
      rw [hcast]; ring
    rw [hsum]
  have hsum_P : (∑ t ∈ T, ((P - t.1 - t.2 : ℕ) : ℝ)) ≤ (P : ℝ) ^ 3 := by
    calc (∑ t ∈ T, ((P - t.1 - t.2 : ℕ) : ℝ))
        ≤ ∑ _t ∈ T, (P : ℝ) := Finset.sum_le_sum fun t _ => by
          exact_mod_cast (Nat.sub_le (P - t.1) t.2).trans (Nat.sub_le P t.1)
      _ = (T.card : ℝ) * (P : ℝ) := by simp
      _ ≤ (P : ℝ) ^ 2 * (P : ℝ) := mul_le_mul_of_nonneg_right hTcard (Nat.cast_nonneg _)
      _ = (P : ℝ) ^ 3 := by ring
  have hsum_re : (∑ t ∈ T, (∑ h3 ∈ Finset.Icc 1 (P - t.1 - t.2),
      ∑ x ∈ Finset.Icc 1 (P - t.1 - t.2 - h3), e (α * (Δ₃ t.1 t.2 h3 x : ℝ))).re) =
      (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
        ∑ h3 ∈ Finset.Icc 1 (P - h1 - h2),
        ∑ x ∈ Finset.Icc 1 (P - h1 - h2 - h3), e (α * (Δ₃ h1 h2 h3 x : ℝ))).re := by
    rw [← Complex.re_sum, Finset.sum_sigma]
  have hsum_eq : (∑ t ∈ T, ‖S2 t‖ ^ 2) =
      (∑ t ∈ T, ((P - t.1 - t.2 : ℕ) : ℝ)) +
      2 * (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
        ∑ h3 ∈ Finset.Icc 1 (P - h1 - h2),
        ∑ x ∈ Finset.Icc 1 (P - h1 - h2 - h3), e (α * (Δ₃ h1 h2 h3 x : ℝ))).re := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_re]
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hP67 : (P : ℝ) ^ 6 ≤ (P : ℝ) ^ 7 := by
    have : (P : ℝ) ^ 6 * 1 ≤ (P : ℝ) ^ 6 * (P : ℝ) :=
      mul_le_mul_of_nonneg_left hP1 (by positivity)
    linarith
  rw [hsum_eq] at hsq
  nlinarith [pow_nonneg (Nat.cast_nonneg P : (0 : ℝ) ≤ P) 4]

/-! ### Section 3b: Geometric sum bound, Dirichlet window sum, Weyl's inequality, and complete sum bound -/

noncomputable def distInt (θ : ℝ) : ℝ := |θ - round θ|

lemma distInt_nonneg (θ : ℝ) : 0 ≤ distInt θ := abs_nonneg _

lemma distInt_le_half (θ : ℝ) : distInt θ ≤ 1 / 2 := abs_sub_round θ

lemma distInt_le_abs_sub_int (θ : ℝ) (k : ℤ) : distInt θ ≤ |θ - k| := by
  unfold distInt
  by_cases h : k = round θ
  · rw [h]
  · have h1 : (1 : ℝ) ≤ |(round θ : ℝ) - (k : ℝ)| := by
      have hz : (1 : ℤ) ≤ |round θ - k| := by
        rcases lt_or_gt_of_ne h with hlt | hgt
        · rw [abs_of_pos (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
      exact_mod_cast hz
    have h2 : |θ - round θ| ≤ 1 / 2 := abs_sub_round θ
    have htri : |(round θ : ℝ) - (k : ℝ)| ≤ |θ - round θ| + |θ - k| := by
      have : (round θ : ℝ) - (k : ℝ) = (θ - k) - (θ - round θ) := by ring
      rw [this]
      linarith [abs_sub (θ - k) (θ - round θ)]
    linarith

lemma distInt_add_int (θ : ℝ) (k : ℤ) : distInt (θ + k) = distInt θ := by
  unfold distInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma distInt_triangle_sub (x y : ℝ) : distInt x - |x - y| ≤ distInt y := by
  have h1 : distInt x ≤ |x - round y| := distInt_le_abs_sub_int x (round y)
  have h2 : |x - round y| ≤ |x - y| + |y - round y| := by
    simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - round y)
  unfold distInt at *
  linarith

lemma norm_one_sub_e_ge (θ : ℝ) : 4 * distInt θ ≤ ‖1 - e θ‖ := by
  have he : e θ = e (θ - round θ) := by
    conv_lhs => rw [show θ = (θ - round θ) + round θ by ring]
    rw [e_add_int]
  rw [he]
  set δ := θ - round θ
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round θ
  have hnorm : ‖1 - e δ‖ = 2 * |Real.sin (Real.pi * δ)| := by
    have hfactor : 1 - e δ = -2 * Complex.I * Complex.exp (Real.pi * Complex.I * δ) *
        Real.sin (Real.pi * δ) := by
      unfold e
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : Complex.exp (2 * Real.pi * Complex.I * δ) =
          Complex.exp (Real.pi * Complex.I * δ) * Complex.exp (Real.pi * Complex.I * δ) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (Real.pi * Complex.I * δ) * Complex.exp (-(Real.pi * Complex.I * δ)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have h3 : ((Real.pi * δ : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I * (δ : ℂ) := by
        push_cast; ring
      have h4 : -((Real.pi * δ : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I * (δ : ℂ)) := by
        push_cast; ring
      rw [h1, h3, h4]
      ring_nf
      rw [Complex.I_sq]
      linear_combination -h2
    rw [hfactor]
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    have hexp1 : ‖Complex.exp (Real.pi * Complex.I * δ)‖ = 1 := by
      have : (Real.pi * Complex.I * (δ : ℂ)) = ((Real.pi * δ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
  rw [hnorm]
  have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
    have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
    rcases le_or_gt 0 δ with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi_nn h)
        (by nlinarith [Real.pi_pos, abs_of_nonneg h])
    · rw [abs_of_neg h]
      have h1 : Real.pi * δ = -(Real.pi * (-δ)) := by ring
      rw [h1, Real.sin_neg, abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi_nn (by linarith))
        (by nlinarith [Real.pi_pos, abs_of_neg h])
  rw [hsin_abs]
  have hle_half_pi : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hmul_sin := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |δ|) hle_half_pi
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have : 2 * |δ| ≤ Real.sin (Real.pi * |δ|) := by
    calc 2 * |δ| = (2 / Real.pi) * (Real.pi * |δ|) := by field_simp [hpi_ne]
      _ ≤ Real.sin (Real.pi * |δ|) := hmul_sin
  unfold distInt
  linarith

lemma norm_sum_e_linear_le_card (N : ℕ) (θ : ℝ) :
    ‖∑ x ∈ Finset.Icc 1 N, e (θ * (x : ℝ))‖ ≤ N := by
  calc ‖∑ x ∈ Finset.Icc 1 N, e (θ * (x : ℝ))‖
      ≤ ∑ x ∈ Finset.Icc 1 N, ‖e (θ * (x : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _x ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_e _
    _ = N := by simp

lemma norm_sum_e_linear_le_inv (N : ℕ) (θ : ℝ) (hθ : 0 < distInt θ) :
    ‖∑ x ∈ Finset.Icc 1 N, e (θ * (x : ℝ))‖ ≤ 1 / (2 * distInt θ) := by
  have htel : (1 - e θ) * (∑ x ∈ Finset.Icc 1 N, e (θ * (x : ℝ))) =
      e θ - e (θ * ((N + 1 : ℕ) : ℝ)) := by
    induction N with
    | zero => simp
    | succ k ih =>
      have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsub, Finset.sum_insert hnot, mul_add, ih]
      have hmul : e θ * e (θ * ((k + 1 : ℕ) : ℝ)) = e (θ * ((k + 2 : ℕ) : ℝ)) := by
        rw [← e_add]; congr 1; push_cast; ring
      linear_combination -hmul
  have hnorm_tel : ‖1 - e θ‖ * ‖∑ x ∈ Finset.Icc 1 N, e (θ * (x : ℝ))‖ ≤ 2 := by
    rw [← norm_mul, htel]
    calc ‖e θ - e (θ * ((N + 1 : ℕ) : ℝ))‖
        ≤ ‖e θ‖ + ‖e (θ * ((N + 1 : ℕ) : ℝ))‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_e, norm_e]
      _ = 2 := by norm_num
  have hge := norm_one_sub_e_ge θ
  have hpos : 0 < 2 * distInt θ := by linarith
  rw [le_div_iff₀ hpos]
  nlinarith [norm_nonneg (∑ x ∈ Finset.Icc 1 N, e (θ * (x : ℝ)))]

noncomputable def truncInv (P : ℕ) (θ : ℝ) : ℝ :=
  if distInt θ = 0 then (P : ℝ) else min (P : ℝ) (1 / (2 * distInt θ))

lemma truncInv_nonneg (P : ℕ) (θ : ℝ) : 0 ≤ truncInv P θ := by
  unfold truncInv
  split_ifs
  · exact Nat.cast_nonneg P
  · exact le_min (Nat.cast_nonneg P) (div_nonneg zero_le_one (mul_nonneg zero_le_two (distInt_nonneg θ)))

lemma truncInv_le_P (P : ℕ) (θ : ℝ) : truncInv P θ ≤ P := by
  unfold truncInv
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma norm_sum_e_linear_le_truncInv {N P : ℕ} (hNP : N ≤ P) (θ : ℝ) :
    ‖∑ x ∈ Finset.Icc 1 N, e (θ * (x : ℝ))‖ ≤ truncInv P θ := by
  have h1 : ‖∑ x ∈ Finset.Icc 1 N, e (θ * (x : ℝ))‖ ≤ P :=
    (norm_sum_e_linear_le_card N θ).trans (by exact_mod_cast hNP)
  unfold truncInv
  split_ifs with hz
  · exact h1
  · have hpos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm hz)
    exact le_min h1 (norm_sum_e_linear_le_inv N θ hpos)

lemma harmonic_sum_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsub, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk1pos.ne' hkpos.ne']
        have h1 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          have := Real.one_sub_inv_le_log_of_pos (div_pos hk1pos hkpos)
          simpa [inv_div] using this
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1pos.ne']; ring
        linarith
      linarith [ih hk1]

/-- Dirichlet window bound: summing `truncInv P ((M + r) * α)` over any `q`-block when
`|α - a/q| ≤ 1/q^2` and `gcd(a, q) = 1`. -/
lemma sum_truncInv_window {q P : ℕ} {a : ℤ} {α : ℝ}
    (hq : 1 ≤ q) (hcop : Int.gcd a q = 1)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) (M : ℕ) :
    (∑ r ∈ Finset.range q, truncInv P (((M + r : ℕ) : ℝ) * α)) ≤
      5 * (P : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let c0 : ℤ := round ((M : ℝ) * α * (q : ℝ))
  let δ0 : ℝ := (M : ℝ) * α - (c0 : ℝ) / (q : ℝ)
  have hδ0 : |δ0| ≤ 1 / (2 * (q : ℝ)) := by
    have hr := abs_sub_round ((M : ℝ) * α * (q : ℝ))
    have heq : δ0 = ((M : ℝ) * α * (q : ℝ) - (c0 : ℝ)) / (q : ℝ) := by
      dsimp only [δ0]; field_simp [hq_pos.ne']
    rw [heq, abs_div, abs_of_pos hq_pos, div_le_iff₀ hq_pos]
    calc |(M : ℝ) * α * (q : ℝ) - (c0 : ℝ)| ≤ 1 / 2 := hr
      _ = 1 / (2 * (q : ℝ)) * (q : ℝ) := by field_simp [hq_pos.ne']
  -- Bijection r ↦ ((c0 + r * a) % q).toNat on Finset.range q
  let φ : ℕ → ℕ := fun r => ((c0 + (r : ℤ) * a) % (q : ℤ)).toNat
  have hφ_lt : ∀ r, φ r < q := fun r => by
    have hmod_nonneg : 0 ≤ (c0 + (r : ℤ) * a) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hq))
    have hmod_lt : (c0 + (r : ℤ) * a) % (q : ℤ) < (q : ℤ) :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hq)
    dsimp only [φ]
    omega
  have hφ_inj : Set.InjOn φ (Finset.range q : Set ℕ) := by
    intro r1 hr1 r2 hr2 hEq
    rw [Finset.mem_coe, Finset.mem_range] at hr1 hr2
    have hmod1 : 0 ≤ (c0 + (r1 : ℤ) * a) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hq))
    have hmod2 : 0 ≤ (c0 + (r2 : ℤ) * a) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hq))
    have hEqZ : (c0 + (r1 : ℤ) * a) % (q : ℤ) = (c0 + (r2 : ℤ) * a) % (q : ℤ) := by
      have : ((φ r1 : ℕ) : ℤ) = ((φ r2 : ℕ) : ℤ) := congrArg Nat.cast hEq
      rwa [Int.toNat_of_nonneg hmod1, Int.toNat_of_nonneg hmod2] at this
    have hdvd : (q : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) * a := by
      have h1 : (q : ℤ) ∣ (c0 + (r1 : ℤ) * a) - (c0 + (r2 : ℤ) * a) :=
        Int.ModEq.dvd hEqZ.symm
      convert h1 using 1; ring
    have hcop' : IsCoprime (q : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact hcop
    have hdvd2 : (q : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) := hcop'.dvd_of_dvd_mul_right hdvd
    have hlt : |(r1 : ℤ) - (r2 : ℤ)| < (q : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have hzero : (r1 : ℤ) - (r2 : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hdvd2 hlt
    omega
  -- Bound each term by g (φ r) where g u = P if min u (q - u) ≤ 2 else q / (2 * (min u (q - u) - 2))
  let g : ℕ → ℝ := fun u =>
    if min u (q - u) ≤ 2 then (P : ℝ) else (q : ℝ) / (2 * ((min u (q - u) - 2 : ℕ) : ℝ))
  have hterm : ∀ r ∈ Finset.range q, truncInv P (((M + r : ℕ) : ℝ) * α) ≤ g (φ r) := by
    intro r hr
    rw [Finset.mem_range] at hr
    dsimp only [g]
    split_ifs with hsmall
    · exact truncInv_le_P P _
    · push Not at hsmall
      have hu_lt : φ r < q := hφ_lt r
      have hdu : 3 ≤ min (φ r) (q - φ r) := hsmall
      -- Show distInt ((M+r)*α) ≥ (min (φ r) (q - φ r) - 2) / q
      let k : ℤ := (c0 + (r : ℤ) * a) / (q : ℤ)
      have hdiv_mod : (c0 + (r : ℤ) * a : ℤ) = (q : ℤ) * k + (φ r : ℤ) := by
        have hmod_nn : 0 ≤ (c0 + (r : ℤ) * a) % (q : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hq))
        dsimp only [φ, k]
        rw [Int.toNat_of_nonneg hmod_nn]
        linarith [Int.emod_add_mul_ediv (c0 + (r : ℤ) * a) (q : ℤ)]
      let β := α - (a : ℝ) / (q : ℝ)
      have hsplit : ((M + r : ℕ) : ℝ) * α =
          (φ r : ℝ) / (q : ℝ) + (k : ℝ) + (δ0 + (r : ℝ) * β) := by
        have h1 : ((c0 + (r : ℤ) * a : ℤ) : ℝ) / (q : ℝ) = (k : ℝ) + (φ r : ℝ) / (q : ℝ) := by
          rw [hdiv_mod]; push_cast; field_simp [hq_pos.ne']
        have h2 : ((M + r : ℕ) : ℝ) * α = (M : ℝ) * α + (r : ℝ) * ((a : ℝ) / (q : ℝ) + β) := by
          dsimp only [β]; push_cast; ring
        have h3 : (M : ℝ) * α = (c0 : ℝ) / (q : ℝ) + δ0 := by dsimp only [δ0]; ring
        rw [h2, h3]
        have h4 : (c0 : ℝ) / (q : ℝ) + (r : ℝ) * ((a : ℝ) / (q : ℝ)) =
            ((c0 + (r : ℤ) * a : ℤ) : ℝ) / (q : ℝ) := by
          push_cast; field_simp [hq_pos.ne']
        linarith
      have herr : |δ0 + (r : ℝ) * β| ≤ 3 / (2 * (q : ℝ)) := by
        have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.le
        have hrb : |(r : ℝ) * β| ≤ 1 / (q : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
          calc (r : ℝ) * |β| ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) :=
                mul_le_mul hr_le happrox (abs_nonneg _) hq_pos.le
            _ = 1 / (q : ℝ) := by field_simp [hq_pos.ne']
        calc |δ0 + (r : ℝ) * β| ≤ |δ0| + |(r : ℝ) * β| := abs_add_le _ _
          _ ≤ 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) := add_le_add hδ0 hrb
          _ = 3 / (2 * (q : ℝ)) := by field_simp [hq_pos.ne']; ring
      have hdist_u : ((min (φ r) (q - φ r) : ℕ) : ℝ) / (q : ℝ) ≤ distInt ((φ r : ℝ) / (q : ℝ)) := by
        unfold distInt
        have hround : round ((φ r : ℝ) / (q : ℝ)) = 0 ∨ round ((φ r : ℝ) / (q : ℝ)) = 1 := by
          have h0 : (0 : ℝ) ≤ (φ r : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hq_pos.le
          have h1 : (φ r : ℝ) / (q : ℝ) ≤ 1 := by
            rw [div_le_one hq_pos]; exact_mod_cast hu_lt.le
          have habs := abs_le.mp (abs_sub_round ((φ r : ℝ) / (q : ℝ)))
          have r0 : -(1 : ℝ) < (round ((φ r : ℝ) / (q : ℝ)) : ℝ) := by linarith
          have r1 : (round ((φ r : ℝ) / (q : ℝ)) : ℝ) < 2 := by linarith
          have rz0 : (-1 : ℤ) < round ((φ r : ℝ) / (q : ℝ)) := by exact_mod_cast r0
          have rz1 : round ((φ r : ℝ) / (q : ℝ)) < 2 := by exact_mod_cast r1
          omega
        rcases hround with hr0 | hr1
        · rw [hr0, Int.cast_zero, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hq_pos.le)]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left _ _) hq_pos.le
        · rw [hr1, Int.cast_one]
          have hle1 : (φ r : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast hu_lt.le)
          rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
          have heq : 1 - (φ r : ℝ) / (q : ℝ) = ((q - φ r : ℕ) : ℝ) / (q : ℝ) := by
            rw [Nat.cast_sub hu_lt.le]; field_simp [hq_pos.ne']
          rw [heq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right _ _) hq_pos.le
      have hdist_ge : ((min (φ r) (q - φ r) - 2 : ℕ) : ℝ) / (q : ℝ) ≤
          distInt (((M + r : ℕ) : ℝ) * α) := by
        have htri := distInt_triangle_sub ((φ r : ℝ) / (q : ℝ)) (((M + r : ℕ) : ℝ) * α - (k : ℝ))
        have hdiff : ((φ r : ℝ) / (q : ℝ)) - (((M + r : ℕ) : ℝ) * α - (k : ℝ)) =
            -(δ0 + (r : ℝ) * β) := by linarith [hsplit]
        rw [hdiff, abs_neg] at htri
        have hper : distInt (((M + r : ℕ) : ℝ) * α - (k : ℝ)) =
            distInt (((M + r : ℕ) : ℝ) * α) := by
          simpa [sub_eq_add_neg] using distInt_add_int (((M + r : ℕ) : ℝ) * α) (-k)
        rw [hper] at htri
        have hsub_cast : ((min (φ r) (q - φ r) - 2 : ℕ) : ℝ) =
            ((min (φ r) (q - φ r) : ℕ) : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub_cast]
        have h2 : (((min (φ r) (q - φ r) : ℕ) : ℝ) - 2) / (q : ℝ) ≤
            ((min (φ r) (q - φ r) : ℕ) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
          have : 3 / (2 * (q : ℝ)) ≤ 2 / (q : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hq_pos]; linarith
          linarith [sub_div ((min (φ r) (q - φ r) : ℕ) : ℝ) 2 (q : ℝ)]
        linarith
      have hnum_pos : (0 : ℝ) < ((min (φ r) (q - φ r) - 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < min (φ r) (q - φ r) - 2 by omega)
      have hdist_pos : 0 < distInt (((M + r : ℕ) : ℝ) * α) :=
        lt_of_lt_of_le (div_pos hnum_pos hq_pos) hdist_ge
      unfold truncInv
      rw [if_neg hdist_pos.ne']
      refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hdist_ge (by norm_num : (0 : ℝ) ≤ 2)
      have hmul2 := mul_le_mul_of_nonneg_right hmul hq_pos.le
      have hsimp : 2 * (((min (φ r) (q - φ r) - 2 : ℕ) : ℝ) / (q : ℝ)) * (q : ℝ) =
          2 * ((min (φ r) (q - φ r) - 2 : ℕ) : ℝ) := by
        field_simp [hq_pos.ne']
      linarith
  have hsum_le : (∑ r ∈ Finset.range q, truncInv P (((M + r : ℕ) : ℝ) * α)) ≤
      ∑ u ∈ Finset.range q, g u := by
    calc (∑ r ∈ Finset.range q, truncInv P (((M + r : ℕ) : ℝ) * α))
        ≤ ∑ r ∈ Finset.range q, g (φ r) := Finset.sum_le_sum hterm
      _ = ∑ u ∈ (Finset.range q).image φ, g u := by
          rw [Finset.sum_image (fun x hx y hy h => hφ_inj hx hy h)]
      _ ≤ ∑ u ∈ Finset.range q, g u := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => ?_)
          · intro u hu
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
            exact Finset.mem_range.mpr (hφ_lt r)
          · dsimp only [g]; split_ifs <;> positivity
  refine hsum_le.trans ?_
  -- Split ∑ u ∈ range q, g u into small (≤ 5 terms) and large (bounded by q * H_q)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q) (fun u => min u (q - u) ≤ 2)]
  have hpart1 : (∑ u ∈ (Finset.range q).filter (fun u => min u (q - u) ≤ 2), g u) ≤ 5 * (P : ℝ) := by
    have heq : (∑ u ∈ (Finset.range q).filter (fun u => min u (q - u) ≤ 2), g u) =
        ∑ _u ∈ (Finset.range q).filter (fun u => min u (q - u) ≤ 2), (P : ℝ) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      dsimp only [g]; rw [if_pos (Finset.mem_filter.mp hu).2]
    rw [heq, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range q).filter (fun u => min u (q - u) ≤ 2)).card ≤ 5 := by
      have hsub : (Finset.range q).filter (fun u => min u (q - u) ≤ 2) ⊆
          ({0, 1, 2, q - 1, q - 2} : Finset ℕ) := by
        intro u hu
        rw [Finset.mem_filter, Finset.mem_range] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      refine (Finset.card_le_card hsub).trans ?_
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg P)
  have hpart2 : (∑ u ∈ (Finset.range q).filter (fun u => ¬ min u (q - u) ≤ 2), g u) ≤
      (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    let T := (Finset.range q).filter (fun u => ¬ min u (q - u) ≤ 2)
    have hsplit_half : (∑ u ∈ T, g u) =
        (∑ u ∈ T.filter (fun u => 2 * u ≤ q), g u) +
        (∑ u ∈ T.filter (fun u => ¬ 2 * u ≤ q), g u) :=
      (Finset.sum_filter_add_sum_filter_not T (fun u => 2 * u ≤ q) g).symm
    rw [hsplit_half]
    have hlow : (∑ u ∈ T.filter (fun u => 2 * u ≤ q), g u) ≤
        ((q : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      have hle_img : (∑ u ∈ T.filter (fun u => 2 * u ≤ q), g u) ≤
          ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (2 * (j : ℝ)) := by
        have heq1 : (∑ u ∈ T.filter (fun u => 2 * u ≤ q), g u) =
            ∑ u ∈ T.filter (fun u => 2 * u ≤ q), (q : ℝ) / (2 * ((u - 2 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hT := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
          have h2u := (Finset.mem_filter.mp hu).2
          dsimp only [g]
          rw [if_neg hT.2, min_eq_left (by omega)]
        rw [heq1]
        have hinj : Set.InjOn (fun u => u - 2) (T.filter (fun u => 2 * u ≤ q) : Set ℕ) := by
          intro u1 hu1 u2 hu2 h
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).2
          dsimp only at h; omega
        have hsum_img : (∑ j ∈ (T.filter (fun u => 2 * u ≤ q)).image (fun u : ℕ => u - 2),
            (q : ℝ) / (2 * (j : ℝ))) =
            ∑ u ∈ T.filter (fun u => 2 * u ≤ q), (q : ℝ) / (2 * ((u - 2 : ℕ) : ℝ)) :=
          Finset.sum_image (f := fun j : ℕ => (q : ℝ) / (2 * (j : ℝ))) (fun x hx y hy h => hinj hx hy h)
        rw [← hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        have hT := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
        have hr := Finset.mem_range.mp hT.1
        rw [Finset.mem_Icc]; omega
      refine hle_img.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hhigh : (∑ u ∈ T.filter (fun u => ¬ 2 * u ≤ q), g u) ≤
        ((q : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) := by
      have hle_img : (∑ u ∈ T.filter (fun u => ¬ 2 * u ≤ q), g u) ≤
          ∑ j ∈ Finset.Icc 1 q, (q : ℝ) / (2 * (j : ℝ)) := by
        have heq1 : (∑ u ∈ T.filter (fun u => ¬ 2 * u ≤ q), g u) =
            ∑ u ∈ T.filter (fun u => ¬ 2 * u ≤ q), (q : ℝ) / (2 * ((q - u - 2 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hT := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
          have h2u := (Finset.mem_filter.mp hu).2
          dsimp only [g]
          rw [if_neg hT.2, min_eq_right (by omega)]
        rw [heq1]
        have hinj : Set.InjOn (fun u => q - u - 2) (T.filter (fun u => ¬ 2 * u ≤ q) : Set ℕ) := by
          intro u1 hu1 u2 hu2 h
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).2
          have hr1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).1
          have hr2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).1
          dsimp only at h; omega
        have hsum_img : (∑ j ∈ (T.filter (fun u => ¬ 2 * u ≤ q)).image (fun u : ℕ => q - u - 2),
            (q : ℝ) / (2 * (j : ℝ))) =
            ∑ u ∈ T.filter (fun u => ¬ 2 * u ≤ q), (q : ℝ) / (2 * ((q - u - 2 : ℕ) : ℝ)) :=
          Finset.sum_image (f := fun j : ℕ => (q : ℝ) / (2 * (j : ℝ))) (fun x hx y hy h => hinj hx hy h)
        rw [← hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        have hT := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
        have hr := Finset.mem_range.mp hT.1
        rw [Finset.mem_Icc]; omega
      refine hle_img.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hharm := harmonic_sum_le_log_add_one q hq
    nlinarith
  linarith

/-- Sum of `truncInv P (m * α)` over `m ∈ Icc 1 L` for `|α - a/q| ≤ 1/q^2`, `gcd(a, q) = 1`. -/
lemma sum_truncInv_Icc {q P L : ℕ} {a : ℤ} {α : ℝ}
    (hq : 1 ≤ q) (hcop : Int.gcd a q = 1)
    (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    (∑ m ∈ Finset.Icc 1 L, truncInv P ((m : ℝ) * α)) ≤
      ((L / q + 1 : ℕ) : ℝ) * (5 * (P : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
  let K := L / q + 1
  have hsub : Finset.Icc 1 L ⊆ (Finset.range K ×ˢ Finset.range q).image (fun p => 1 + p.1 * q + p.2) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_image]
    refine ⟨((m - 1) / q, (m - 1) % q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩, ?_⟩
    · have : (m - 1) / q ≤ L / q := Nat.div_le_div_right (by omega)
      omega
    · dsimp only
      have hdm := Nat.div_add_mod (m - 1) q
      rw [Nat.mul_comm] at hdm
      omega
  have hle1 : (∑ m ∈ Finset.Icc 1 L, truncInv P ((m : ℝ) * α)) ≤
      ∑ p ∈ Finset.range K ×ˢ Finset.range q, truncInv P (((1 + p.1 * q + p.2 : ℕ) : ℝ) * α) := by
    have h1 : (∑ m ∈ Finset.Icc 1 L, truncInv P ((m : ℝ) * α)) ≤
        ∑ m ∈ Finset.image (fun p : ℕ × ℕ => 1 + p.1 * q + p.2) (Finset.range K ×ˢ Finset.range q),
          truncInv P ((m : ℝ) * α) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => truncInv_nonneg P _)
    exact h1.trans (Finset.sum_image_le_of_nonneg fun _ _ => truncInv_nonneg P _)
  refine hle1.trans ?_
  rw [Finset.sum_product]
  calc (∑ b ∈ Finset.range K, ∑ r ∈ Finset.range q, truncInv P (((1 + b * q + r : ℕ) : ℝ) * α))
      ≤ ∑ _b ∈ Finset.range K, (5 * (P : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) :=
        Finset.sum_le_sum fun b _ => sum_truncInv_window hq hcop happrox (1 + b * q)
    _ = (K : ℝ) * (5 * (P : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Weyl's inequality for degree 4: if `|α - a/q| ≤ 1/q^2` with `gcd(a, q) = 1` and `q ≤ P^4`,
then `‖weylSum P α‖^8 ≤ C * P^(8 + ε) * (q⁻¹ + P⁻¹ + q / P^4)`. -/
lemma weyl_inequality_4 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P q : ℕ) (a : ℤ) (α : ℝ),
      1 ≤ P → 1 ≤ q → q ≤ P ^ 4 → Int.gcd a q = 1 →
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) →
      ‖weylSum P α‖ ^ 8 ≤
        C * (P : ℝ) ^ (8 + ε) * (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ 4) := by
  obtain ⟨Cd, hCd_pos, hCd⟩ := card_divisors_le_rpow (ε / 12) (by linarith)
  -- Also bound log q + 1 ≤ Clog * P^(ε/2) since q ≤ P^4
  have hlog_bound : ∃ Cl : ℝ, 0 < Cl ∧ ∀ (P : ℕ), 1 ≤ P →
      Real.log ((P : ℝ) ^ 4) + 1 ≤ Cl * (P : ℝ) ^ (ε / 2) := by
    let Cl := max 1 (8 / ε + 1)
    refine ⟨Cl, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun P hP => ?_⟩
    have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
    have hlog : Real.log ((P : ℝ) ^ 4) = 4 * Real.log (P : ℝ) := by
      rw [Real.log_pow]; norm_num
    have hlog_le : Real.log (P : ℝ) ≤ (2 / ε) * (P : ℝ) ^ (ε / 2) := by
      have h1 : (ε / 2) * Real.log (P : ℝ) ≤ Real.exp ((ε / 2) * Real.log (P : ℝ)) :=
        (Real.add_one_le_exp _).trans' (by linarith)
      rw [mul_comm (ε / 2), ← Real.rpow_def_of_pos hP_pos] at h1
      have h2 : Real.log (P : ℝ) ≤ (2 / ε) * (P : ℝ) ^ (ε / 2) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / ε)
        have hl : (2 / ε) * (ε / 2 * Real.log (P : ℝ)) = Real.log (P : ℝ) := by field_simp [hε.ne']
        linarith
      exact h2
    have hrpow1 : (1 : ℝ) ≤ (P : ℝ) ^ (ε / 2) := Real.one_le_rpow hP1 (by linarith)
    rw [hlog]
    have hCl : 8 / ε + 1 ≤ Cl := le_max_right _ _
    calc 4 * Real.log (P : ℝ) + 1
        ≤ 4 * ((2 / ε) * (P : ℝ) ^ (ε / 2)) + 1 * (P : ℝ) ^ (ε / 2) := by linarith
      _ = (8 / ε + 1) * (P : ℝ) ^ (ε / 2) := by ring
      _ ≤ Cl * (P : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_right hCl (by positivity)
  obtain ⟨Cl, hCl_pos, hCl⟩ := hlog_bound
  let C0 : ℝ := 712 + 1024 * (Cd ^ 2 * (24 : ℝ) ^ (ε / 6)) * (5 * 24 + 5 + 24 * Cl + Cl)
  refine ⟨C0, by positivity, fun P q a α hP hq hqP4 hcop happrox => ?_⟩
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hd3 := weyl_diff3 P hP α
  -- Bound the inner triple sum over h1, h2, h3
  have hinner :
      (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
        ∑ h3 ∈ Finset.Icc 1 (P - h1 - h2),
        ∑ x ∈ Finset.Icc 1 (P - h1 - h2 - h3), e (α * (Δ₃ h1 h2 h3 x : ℝ))).re ≤
      ∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 P, ∑ h3 ∈ Finset.Icc 1 P,
        truncInv P ((24 * h1 * h2 * h3 : ℕ) * α) := by
    have hre : ∀ (z : ℂ), z.re ≤ ‖z‖ := Complex.re_le_norm
    refine (hre _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun h1 _ => (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.sub_le P h1)) (fun _ _ _ => norm_nonneg _)).trans ?_
    refine Finset.sum_le_sum fun h2 _ => (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right ((Nat.sub_le (P - h1) h2).trans (Nat.sub_le P h1)))
      (fun _ _ _ => norm_nonneg _)).trans ?_
    refine Finset.sum_le_sum fun h3 _ => ?_
    -- Factor out the constant phase e(α * 12*h1*h2*h3*(h1+h2+h3))
    let N := P - h1 - h2 - h3
    have hphase : (∑ x ∈ Finset.Icc 1 N, e (α * (Δ₃ h1 h2 h3 x : ℝ))) =
        e (α * ((12 * h1 * h2 * h3 * (h1 + h2 + h3) : ℕ) : ℝ)) *
          ∑ x ∈ Finset.Icc 1 N, e (((24 * h1 * h2 * h3 : ℕ) : ℝ) * α * (x : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← e_add]
      congr 1
      rw [Δ₃_mul]
      push_cast; ring
    rw [hphase, norm_mul, norm_e, one_mul]
    have hNP : N ≤ P := by omega
    exact norm_sum_e_linear_le_truncInv hNP (((24 * h1 * h2 * h3 : ℕ) : ℝ) * α)
  -- Group (h1, h2, h3) by m = h1 * h2 * h3 ∈ Icc 1 (P^3), at most d(m)^2 triples per m
  have hgroup :
      (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 P, ∑ h3 ∈ Finset.Icc 1 P,
        truncInv P ((24 * h1 * h2 * h3 : ℕ) * α)) ≤
      (Cd ^ 2 * (24 : ℝ) ^ (ε / 6) * (P : ℝ) ^ (ε / 2)) *
        ∑ m ∈ Finset.Icc (1 : ℕ) (24 * P ^ 3), truncInv P ((m : ℝ) * α) := by
    let Box := Finset.Icc 1 P ×ˢ Finset.Icc 1 P ×ˢ Finset.Icc 1 P
    have hbox_eq : (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 P, ∑ h3 ∈ Finset.Icc 1 P,
        truncInv P ((24 * h1 * h2 * h3 : ℕ) * α)) =
        ∑ t ∈ Box, truncInv P (((24 * t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * α) := by
      simp only [Box, Finset.sum_product]
    rw [hbox_eq]
    have hmaps : ∀ t ∈ Box, 24 * t.1 * t.2.1 * t.2.2 ∈ Finset.Icc (1 : ℕ) (24 * P ^ 3) := by
      intro t ht
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at ht
      rw [Finset.mem_Icc]
      have hpos : 0 < 24 * t.1 * t.2.1 * t.2.2 := by
        have ht1 : 0 < t.1 := ht.1.1
        have ht2 : 0 < t.2.1 := ht.2.1.1
        have ht3 : 0 < t.2.2 := ht.2.2.1
        positivity
      refine ⟨hpos, ?_⟩
      have h1 : t.1 * t.2.1 ≤ P * P := Nat.mul_le_mul ht.1.2 ht.2.1.2
      have h2 : t.1 * t.2.1 * t.2.2 ≤ P * P * P := Nat.mul_le_mul h1 ht.2.2.2
      have h3 : P * P * P = P ^ 3 := by ring
      nlinarith
    have hfib_sum := Finset.sum_fiberwise_of_maps_to (s := Box) (t := Finset.Icc (1 : ℕ) (24 * P ^ 3))
      (g := fun t => 24 * t.1 * t.2.1 * t.2.2) hmaps
      (fun t => truncInv P (((24 * t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * α))
    rw [← hfib_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hconst : (∑ t ∈ Box.filter (fun t => 24 * t.1 * t.2.1 * t.2.2 = m),
        truncInv P (((24 * t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * α)) =
        ((Box.filter (fun t => 24 * t.1 * t.2.1 * t.2.2 = m)).card : ℝ) *
          truncInv P ((m : ℝ) * α) := by
      have heq : ∀ t ∈ Box.filter (fun t => 24 * t.1 * t.2.1 * t.2.2 = m),
          truncInv P (((24 * t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) * α) = truncInv P ((m : ℝ) * α) := by
        intro t ht; rw [(Finset.mem_filter.mp ht).2]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (truncInv_nonneg P _)
    -- Fiber cardinality ≤ d(m)^2 ≤ (Cd * m^(ε/12))^2 ≤ Cd^2 * 24^(ε/6) * P^(ε/2)
    have hfib : (Box.filter (fun t => 24 * t.1 * t.2.1 * t.2.2 = m)).card ≤ m.divisors.card ^ 2 := by
      by_cases h24 : 24 ∣ m
      · obtain ⟨k, rfl⟩ := h24
        have hk_pos : 0 < k := by omega
        have hsub : Box.filter (fun t => 24 * t.1 * t.2.1 * t.2.2 = 24 * k) ⊆
            (Finset.Icc 1 k ×ˢ Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun t => t.1 * t.2.1 * t.2.2 = k) := by
          intro t ht
          rw [Finset.mem_filter] at ht ⊢
          have htprod : t.1 * t.2.1 * t.2.2 = k := by linarith [ht.2]
          have htbox := ht.1
          rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at htbox ⊢
          refine ⟨⟨⟨htbox.1.1, ?_⟩, ⟨htbox.2.1.1, ?_⟩, ⟨htbox.2.2.1, ?_⟩⟩, htprod⟩
          · exact Nat.le_of_dvd hk_pos ⟨t.2.1 * t.2.2, by linarith⟩
          · exact Nat.le_of_dvd hk_pos ⟨t.1 * t.2.2, by linarith⟩
          · exact Nat.le_of_dvd hk_pos ⟨t.1 * t.2.1, by linarith⟩
        refine (Finset.card_le_card hsub).trans ((card_triple_factorizations_le k hk_pos).trans ?_)
        exact Nat.pow_le_pow_left (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) ⟨24, by ring⟩)) 2
      · have hemp : Box.filter (fun t => 24 * t.1 * t.2.1 * t.2.2 = m) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t _ hEq
          exact h24 ⟨t.1 * t.2.1 * t.2.2, by linarith⟩
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
    have hm_pos : 0 < m := hm.1
    have hdiv := hCd m hm_pos
    have hm_le : (m : ℝ) ≤ 24 * (P : ℝ) ^ 3 := by exact_mod_cast hm.2
    have hrpow_m : (m : ℝ) ^ (ε / 12) ≤ (24 : ℝ) ^ (ε / 12) * (P : ℝ) ^ (ε / 4) := by
      calc (m : ℝ) ^ (ε / 12)
          ≤ (24 * (P : ℝ) ^ 3) ^ (ε / 12) := Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by linarith)
        _ = (24 : ℝ) ^ (ε / 12) * ((P : ℝ) ^ (3 : ℕ)) ^ (ε / 12) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (24 : ℝ) ^ (ε / 12) * (P : ℝ) ^ (ε / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]
            congr 2; ring
    have hsq_cast : ((m.divisors.card ^ 2 : ℕ) : ℝ) = (m.divisors.card : ℝ) ^ 2 := by push_cast; rfl
    calc ((Box.filter (fun t => 24 * t.1 * t.2.1 * t.2.2 = m)).card : ℝ)
        ≤ (m.divisors.card : ℝ) ^ 2 := by rw [← hsq_cast]; exact_mod_cast hfib
      _ ≤ (Cd * (m : ℝ) ^ (ε / 12)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
      _ ≤ (Cd * ((24 : ℝ) ^ (ε / 12) * (P : ℝ) ^ (ε / 4))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hrpow_m hCd_pos.le) 2
      _ = Cd ^ 2 * ((24 : ℝ) ^ (ε / 12)) ^ 2 * ((P : ℝ) ^ (ε / 4)) ^ 2 := by ring
      _ = Cd ^ 2 * (24 : ℝ) ^ (ε / 6) * (P : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_natCast ((24 : ℝ) ^ (ε / 12)) 2, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((P : ℝ) ^ (ε / 4)) 2, ← Real.rpow_mul hP_pos.le]
          congr 2 <;> ring
  -- Combine with sum_truncInv_Icc
  have hwin := sum_truncInv_Icc (P := P) (L := 24 * P ^ 3) hq hcop happrox
  have hdiv_le : ((24 * P ^ 3 / q + 1 : ℕ) : ℝ) ≤ 24 * (P : ℝ) ^ 3 / (q : ℝ) + 1 := by
    push_cast
    have : ((24 * P ^ 3 / q : ℕ) : ℝ) ≤ (24 * P ^ 3 : ℕ) / (q : ℝ) := Nat.cast_div_le
    push_cast at this
    linarith
  have hlog_q : Real.log (q : ℝ) + 1 ≤ Cl * (P : ℝ) ^ (ε / 2) := by
    have h1 : Real.log (q : ℝ) ≤ Real.log ((P : ℝ) ^ 4) :=
      Real.log_le_log hq_pos (by exact_mod_cast hqP4)
    linarith [hCl P hP]
  have hwin2 :
      (∑ m ∈ Finset.Icc (1 : ℕ) (24 * P ^ 3), truncInv P ((m : ℝ) * α)) ≤
      (24 * (P : ℝ) ^ 3 / (q : ℝ) + 1) * (5 * (P : ℝ) + (q : ℝ) * (Cl * (P : ℝ) ^ (ε / 2))) := by
    refine hwin.trans ?_
    have hlog_nn : 0 ≤ 5 * (P : ℝ) + (q : ℝ) * (Real.log (q : ℝ) + 1) := by
      have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      positivity
    refine mul_le_mul hdiv_le ?_ hlog_nn (by positivity)
    linarith [mul_le_mul_of_nonneg_left hlog_q hq_pos.le]
  have hP_e2 : (1 : ℝ) ≤ (P : ℝ) ^ (ε / 2) := Real.one_le_rpow hP1 (by linarith)
  have hP_e : (1 : ℝ) ≤ (P : ℝ) ^ ε := Real.one_le_rpow hP1 hε.le
  have hP_split : (P : ℝ) ^ (8 + ε) = (P : ℝ) ^ 8 * (P : ℝ) ^ ε := by
    rw [Real.rpow_add hP_pos, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hP_ee : (P : ℝ) ^ (ε / 2) * (P : ℝ) ^ (ε / 2) = (P : ℝ) ^ ε := by
    rw [← Real.rpow_add hP_pos]; congr 1; ring
  -- Expand (24 P^3 / q + 1) * (5 P + q * Cl * P^(ε/2))
  have hexp_win :
      (24 * (P : ℝ) ^ 3 / (q : ℝ) + 1) * (5 * (P : ℝ) + (q : ℝ) * (Cl * (P : ℝ) ^ (ε / 2))) ≤
      (5 * 24 + 5 + 24 * Cl + Cl) * (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) *
        (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ 4) := by
    have h1 : (24 * (P : ℝ) ^ 3 / (q : ℝ)) * (5 * (P : ℝ)) =
        (5 * 24) * (P : ℝ) ^ 4 * (1 / (q : ℝ)) := by field_simp [hq_pos.ne']
    have h2 : (24 * (P : ℝ) ^ 3 / (q : ℝ)) * ((q : ℝ) * (Cl * (P : ℝ) ^ (ε / 2))) =
        (24 * Cl) * (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) * (1 / (P : ℝ)) := by
      field_simp [hq_pos.ne', hP_pos.ne']
    have h3 : 1 * (5 * (P : ℝ)) = 5 * (P : ℝ) ^ 4 * (1 / (P : ℝ) ^ 3) := by
      field_simp [hP_pos.ne']
    have h3' : 1 / (P : ℝ) ^ 3 ≤ 1 / (P : ℝ) := by
      have hP2 : (1 : ℝ) ≤ (P : ℝ) ^ 2 := one_le_pow₀ hP1
      have hP3 : (P : ℝ) ≤ (P : ℝ) ^ 3 := by
        calc (P : ℝ) = (P : ℝ) * 1 := (mul_one _).symm
          _ ≤ (P : ℝ) * (P : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hP2 hP_pos.le
          _ = (P : ℝ) ^ 3 := by ring
      exact one_div_le_one_div_of_le hP_pos hP3
    have h4 : 1 * ((q : ℝ) * (Cl * (P : ℝ) ^ (ε / 2))) =
        Cl * (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) * ((q : ℝ) / (P : ℝ) ^ 4) := by
      field_simp [hP_pos.ne']
    have ht1 : (5 * 24) * (P : ℝ) ^ 4 * (1 / (q : ℝ)) ≤
        (5 * 24) * (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) * (1 / (q : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hP_e2 (by positivity : 0 ≤ (5 * 24) * (P : ℝ) ^ 4)
      have := mul_le_mul_of_nonneg_right this (div_nonneg zero_le_one hq_pos.le)
      linarith
    have ht3 : 5 * (P : ℝ) ^ 4 * (1 / (P : ℝ) ^ 3) ≤
        5 * (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) * (1 / (P : ℝ)) := by
      calc 5 * (P : ℝ) ^ 4 * (1 / (P : ℝ) ^ 3)
          ≤ 5 * (P : ℝ) ^ 4 * (1 / (P : ℝ)) := by gcongr
        _ ≤ 5 * (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) * (1 / (P : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hP_e2 (by positivity : 0 ≤ 5 * (P : ℝ) ^ 4)
            have := mul_le_mul_of_nonneg_right this (div_nonneg zero_le_one hP_pos.le)
            linarith
    have hsum_add : (24 * (P : ℝ) ^ 3 / (q : ℝ) + 1) * (5 * (P : ℝ) + (q : ℝ) * (Cl * (P : ℝ) ^ (ε / 2))) =
        (24 * (P : ℝ) ^ 3 / (q : ℝ)) * (5 * (P : ℝ)) +
        (24 * (P : ℝ) ^ 3 / (q : ℝ)) * ((q : ℝ) * (Cl * (P : ℝ) ^ (ε / 2))) +
        1 * (5 * (P : ℝ)) + 1 * ((q : ℝ) * (Cl * (P : ℝ) ^ (ε / 2))) := by ring
    rw [hsum_add, h1, h2, h3, h4]
    set A := (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) * (1 / (q : ℝ))
    set B := (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) * (1 / (P : ℝ))
    set D := (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) * ((q : ℝ) / (P : ℝ) ^ 4)
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hD : 0 ≤ D := by positivity
    have hRHS : (5 * 24 + 5 + 24 * Cl + Cl) * (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) *
        (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ 4) =
        (5 * 24 + 5 + 24 * Cl + Cl) * A + (5 * 24 + 5 + 24 * Cl + Cl) * B +
        (5 * 24 + 5 + 24 * Cl + Cl) * D := by dsimp only [A, B, D]; ring
    rw [hRHS]
    have h1' : (5 * 24) * (P : ℝ) ^ 4 * (1 / (q : ℝ)) ≤ (5 * 24) * A := by
      dsimp only [A]; linarith [ht1]
    have h2' : (24 * Cl) * (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) * (1 / (P : ℝ)) = (24 * Cl) * B := by
      dsimp only [B]; ring
    have h3'' : 5 * (P : ℝ) ^ 4 * (1 / (P : ℝ) ^ 3) ≤ 5 * B := by
      dsimp only [B]; linarith [ht3]
    have h4' : Cl * (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) * ((q : ℝ) / (P : ℝ) ^ 4) = Cl * D := by
      dsimp only [D]; ring
    rw [h2', h4']
    have hCl_nn : 0 ≤ Cl := hCl_pos.le
    have hA_le : (5 * 24) * A ≤ (5 * 24 + 5 + 24 * Cl + Cl) * A := by
      exact mul_le_mul_of_nonneg_right (by linarith) hA
    have hB_le : (24 * Cl + 5) * B ≤ (5 * 24 + 5 + 24 * Cl + Cl) * B := by
      exact mul_le_mul_of_nonneg_right (by linarith) hB
    have hD_le : Cl * D ≤ (5 * 24 + 5 + 24 * Cl + Cl) * D := by
      exact mul_le_mul_of_nonneg_right (by linarith) hD
    linarith
  have h712 : 712 * (P : ℝ) ^ 7 ≤ 712 * (P : ℝ) ^ (8 + ε) *
      (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ 4) := by
    rw [hP_split]
    have h7 : (P : ℝ) ^ 7 = (P : ℝ) ^ 8 * (1 / (P : ℝ)) := by field_simp [hP_pos.ne']
    have hle1 : (P : ℝ) ^ 8 * (1 / (P : ℝ)) ≤ (P : ℝ) ^ 8 * (P : ℝ) ^ ε * (1 / (P : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hP_e (by positivity : 0 ≤ (P : ℝ) ^ 8)
      have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg zero_le_one hP_pos.le)
      simpa [mul_one] using h2
    have hle2 : 1 / (P : ℝ) ≤ 1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ 4 := by
      have hq0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
      have hqp0 : (0 : ℝ) ≤ (q : ℝ) / (P : ℝ) ^ 4 := by positivity
      linarith
    calc 712 * (P : ℝ) ^ 7
        = 712 * ((P : ℝ) ^ 8 * (1 / (P : ℝ))) := by rw [h7]
      _ ≤ 712 * ((P : ℝ) ^ 8 * (P : ℝ) ^ ε * (1 / (P : ℝ))) :=
          mul_le_mul_of_nonneg_left hle1 (by norm_num)
      _ = 712 * ((P : ℝ) ^ 8 * (P : ℝ) ^ ε) * (1 / (P : ℝ)) := by ring
      _ ≤ 712 * ((P : ℝ) ^ 8 * (P : ℝ) ^ ε) *
          (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hle2 (by positivity)
  have hmain_inner :
      1024 * (P : ℝ) ^ 4 * (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
        ∑ h3 ∈ Finset.Icc 1 (P - h1 - h2),
        ∑ x ∈ Finset.Icc 1 (P - h1 - h2 - h3), e (α * (Δ₃ h1 h2 h3 x : ℝ))).re ≤
      (1024 * (Cd ^ 2 * (24 : ℝ) ^ (ε / 6)) * (5 * 24 + 5 + 24 * Cl + Cl)) *
        (P : ℝ) ^ (8 + ε) * (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ 4) := by
    have hcomb :
        (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
          ∑ h3 ∈ Finset.Icc 1 (P - h1 - h2),
          ∑ x ∈ Finset.Icc 1 (P - h1 - h2 - h3), e (α * (Δ₃ h1 h2 h3 x : ℝ))).re ≤
        (Cd ^ 2 * (24 : ℝ) ^ (ε / 6) * (P : ℝ) ^ (ε / 2)) *
          ((5 * 24 + 5 + 24 * Cl + Cl) * (P : ℝ) ^ 4 * (P : ℝ) ^ (ε / 2) *
            (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ 4)) :=
      hinner.trans (hgroup.trans (mul_le_mul_of_nonneg_left (hwin2.trans hexp_win) (by positivity)))
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 1024 * (P : ℝ) ^ 4)
    refine hmul.trans_eq ?_
    rw [hP_split, ← hP_ee]
    ring
  linarith

/-! ### Section 3c: Complete exponential sum `S(q, a)` and cyclic Weyl bound -/

/-- Complete exponential sum `S(q, a) = ∑_{r=0}^{q-1} e(a r^4 / q)`. -/
noncomputable def completeSum (q : ℕ) (a : ℤ) : ℂ :=
  ∑ r ∈ Finset.range q, e ((a : ℝ) * (r : ℝ) ^ 4 / (q : ℝ))

/-- Additive character on `ZMod q`: `eZMod q z = e(z.val / q)`. -/
noncomputable def eZMod (q : ℕ) [NeZero q] (z : ZMod q) : ℂ :=
  e ((z.val : ℝ) / (q : ℝ))

lemma norm_eZMod (q : ℕ) [NeZero q] (z : ZMod q) : ‖eZMod q z‖ = 1 :=
  norm_e _

lemma eZMod_zero (q : ℕ) [NeZero q] : eZMod q 0 = 1 := by
  simp [eZMod, e_zero]

lemma eZMod_natCast (q : ℕ) [NeZero q] (n : ℕ) :
    eZMod q (n : ZMod q) = e ((n : ℝ) / (q : ℝ)) := by
  unfold eZMod
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hval : ((n : ZMod q).val : ℕ) = n % q := ZMod.val_natCast (n := q) n
  rw [hval]
  have hdm : n = n % q + q * (n / q) := by
    have := Nat.div_add_mod n q
    omega
  have hr : (n : ℝ) / (q : ℝ) = ((n % q : ℕ) : ℝ) / (q : ℝ) + ((n / q : ℕ) : ℤ) := by
    have hcast : (n : ℝ) = ((n % q : ℕ) : ℝ) + (q : ℝ) * ((n / q : ℕ) : ℝ) := by
      exact_mod_cast hdm
    rw [hcast, add_div, mul_div_cancel_left₀ _ hq]
    push_cast
    rfl
  rw [hr, e_add_int]

lemma eZMod_intCast (q : ℕ) [NeZero q] (k : ℤ) :
    eZMod q (k : ZMod q) = e ((k : ℝ) / (q : ℝ)) := by
  unfold eZMod
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hzero : ((k - ((k : ZMod q).val : ℤ) : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  obtain ⟨m, hm⟩ := (CharP.intCast_eq_zero_iff (ZMod q) q _).mp hzero
  have hk : k = ((k : ZMod q).val : ℤ) + (q : ℤ) * m := by linarith
  have hr : (k : ℝ) / (q : ℝ) = ((k : ZMod q).val : ℝ) / (q : ℝ) + (m : ℝ) := by
    have hcast : (k : ℝ) = ((k : ZMod q).val : ℝ) + (q : ℝ) * (m : ℝ) := by
      exact_mod_cast hk
    rw [hcast, add_div, mul_div_cancel_left₀ _ hq]
  rw [hr, e_add_int]

lemma eZMod_add (q : ℕ) [NeZero q] (x y : ZMod q) :
    eZMod q (x + y) = eZMod q x * eZMod q y := by
  have hx : ((x.val : ℕ) : ZMod q) = x := ZMod.natCast_zmod_val x
  have hy : ((y.val : ℕ) : ZMod q) = y := ZMod.natCast_zmod_val y
  have hxy : x + y = (((x.val + y.val : ℕ) : ZMod q)) := by
    push_cast; rw [hx, hy]
  rw [hxy, eZMod_natCast]
  unfold eZMod
  rw [← e_add]
  congr 1
  push_cast
  rw [add_div]

lemma eZMod_neg (q : ℕ) [NeZero q] (x : ZMod q) :
    eZMod q (-x) = starRingEnd ℂ (eZMod q x) := by
  have hx : (((-(x.val : ℤ)) : ℤ) : ZMod q) = -x := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [← hx]
  rw [eZMod_intCast]
  unfold eZMod
  rw [← e_neg]
  congr 1
  push_cast
  ring

lemma eZMod_sub (q : ℕ) [NeZero q] (x y : ZMod q) :
    eZMod q (x - y) = eZMod q x * starRingEnd ℂ (eZMod q y) := by
  rw [sub_eq_add_neg, eZMod_add, eZMod_neg]

lemma sum_eZMod_mul (q : ℕ) [NeZero q] (c : ZMod q) :
    (∑ x : ZMod q, eZMod q (c * x)) = if c = 0 then (q : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [eZMod_zero, ZMod.card]
  · simp only [hc, ↓reduceIte]
    have hne1 : eZMod q c ≠ 1 := by
      intro heq
      unfold eZMod e at heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hratio : (((c.val : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I : ℂ) * (((c.val : ℝ) / (q : ℝ) : ℝ) : ℂ)
            = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      have hreal : (c.val : ℝ) / (q : ℝ) = (k : ℝ) := by exact_mod_cast hratio
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
      have hcv_pos : 0 < c.val := by
        rcases Nat.eq_zero_or_pos c.val with h0 | hpos
        · exfalso; exact hc (by rw [← ZMod.natCast_zmod_val c, h0]; simp)
        · exact hpos
      have hcv_lt : c.val < q := ZMod.val_lt c
      have h0 : (0 : ℝ) < (k : ℝ) := by
        rw [← hreal]; exact div_pos (Nat.cast_pos.mpr hcv_pos) hq_pos
      have h1 : (k : ℝ) < 1 := by
        rw [← hreal, div_lt_one hq_pos]; exact_mod_cast hcv_lt
      have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
      have hk1 : k < (1 : ℤ) := by exact_mod_cast h1
      omega
    set S := ∑ x : ZMod q, eZMod q (c * x)
    have hshift : eZMod q c * S = S := by
      calc eZMod q c * S
          = ∑ x : ZMod q, eZMod q c * eZMod q (c * x) := Finset.mul_sum _ _ _
        _ = ∑ x : ZMod q, eZMod q (c * (x + 1)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← eZMod_add]; congr 1; ring
        _ = S := Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun x => eZMod q (c * x))
    have hmul0 : (eZMod q c - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

lemma completeSum_eq_sum_zmod (q : ℕ) [NeZero q] (a : ℤ) :
    completeSum q a = ∑ x : ZMod q, eZMod q ((a : ZMod q) * x ^ 4) := by
  unfold completeSum
  refine Finset.sum_nbij (fun r : ℕ => (r : ZMod q)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hr1 hr2
    have h1 : (r1 : ZMod q).val = r1 := ZMod.val_natCast_of_lt hr1
    have h2 : (r2 : ZMod q).val = r2 := ZMod.val_natCast_of_lt hr2
    dsimp only at heq
    rw [← h1, ← h2, heq]
  · intro x _
    refine ⟨x.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt x)), ZMod.natCast_zmod_val x⟩
  · intro r _
    have hcast : ((a * (r : ℤ) ^ 4 : ℤ) : ZMod q) = (a : ZMod q) * (r : ZMod q) ^ 4 := by
      push_cast; rfl
    rw [← hcast, eZMod_intCast]
    congr 1
    push_cast; ring

lemma completeSum_neg (q : ℕ) (a : ℤ) :
    completeSum q (-a) = starRingEnd ℂ (completeSum q a) := by
  unfold completeSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← e_neg]
  congr 1
  push_cast; ring

lemma norm_completeSum_le_self (q : ℕ) (a : ℤ) : ‖completeSum q a‖ ≤ (q : ℝ) := by
  unfold completeSum
  calc ‖∑ r ∈ Finset.range q, e ((a : ℝ) * (r : ℝ) ^ 4 / (q : ℝ))‖
      ≤ ∑ r ∈ Finset.range q, ‖e ((a : ℝ) * (r : ℝ) ^ 4 / (q : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _r ∈ Finset.range q, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_e _
    _ = (q : ℝ) := by simp

lemma norm_sum_eZMod_sq (q : ℕ) [NeZero q] (f : ZMod q → ZMod q) :
    ((‖∑ x : ZMod q, eZMod q (f x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h : ZMod q, ∑ x : ZMod q, eZMod q (f (x + h) - f x) := by
  have h1 : ((‖∑ x : ZMod q, eZMod q (f x)‖ ^ 2 : ℝ) : ℂ) =
      (∑ y : ZMod q, eZMod q (f y)) * starRingEnd ℂ (∑ x : ZMod q, eZMod q (f x)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul]
  calc ∑ y : ZMod q, eZMod q (f y) * ∑ x : ZMod q, starRingEnd ℂ (eZMod q (f x))
      = ∑ y : ZMod q, ∑ x : ZMod q, eZMod q (f y - f x) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => (eZMod_sub q (f y) (f x)).symm
    _ = ∑ x : ZMod q, ∑ y : ZMod q, eZMod q (f y - f x) := Finset.sum_comm
    _ = ∑ x : ZMod q, ∑ h : ZMod q, eZMod q (f (x + h) - f x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          exact (Equiv.sum_comp (Equiv.addLeft x) (fun y => eZMod q (f y - f x))).symm
    _ = ∑ h : ZMod q, ∑ x : ZMod q, eZMod q (f (x + h) - f x) := Finset.sum_comm

/-- Submultiplicativity of `Nat.gcd` in the first argument: `gcd(u * v, q) ≤ gcd(u, q) * gcd(v, q)`. -/
lemma nat_gcd_mul_le (u v q : ℕ) (hq : 0 < q) :
    Nat.gcd (u * v) q ≤ Nat.gcd u q * Nat.gcd v q := by
  set g1 := Nat.gcd u q
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right u hq
  have hu : g1 ∣ u := Nat.gcd_dvd_left u q
  have hq1 : g1 ∣ q := Nat.gcd_dvd_right u q
  set u' := u / g1
  set q' := q / g1
  have hu_eq : u = g1 * u' := (Nat.mul_div_cancel' hu).symm
  have hq_eq : q = g1 * q' := (Nat.mul_div_cancel' hq1).symm
  have hcop : Nat.Coprime u' q' := by
    have := Nat.coprime_div_gcd_div_gcd hg1_pos (m := u) (n := q)
    simpa [g1, u', q'] using this
  have h1 : Nat.gcd (u * v) q = g1 * Nat.gcd (u' * v) q' := by
    conv_lhs => rw [hu_eq, hq_eq, mul_assoc]
    exact Nat.gcd_mul_left g1 (u' * v) q'
  have h2 : Nat.gcd (u' * v) q' = Nat.gcd v q' := by
    rw [mul_comm u' v]
    exact hcop.gcd_mul_right_cancel v
  have h3 : Nat.gcd v q' ≤ Nat.gcd v q := by
    have hdvd : Nat.gcd v q' ∣ Nat.gcd v q :=
      Nat.dvd_gcd (Nat.gcd_dvd_left v q') ((Nat.gcd_dvd_right v q').trans ⟨g1, by linarith⟩)
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right v hq) hdvd
  rw [h1, h2]
  exact Nat.mul_le_mul_left g1 h3

/-- Number of `r ∈ range q` with `q ∣ M * r` is at most `Nat.gcd M q`. -/
lemma card_mul_dvd_range_le (q M : ℕ) (hq : 0 < q) :
    ((Finset.range q).filter (fun r => q ∣ M * r)).card ≤ Nat.gcd M q := by
  set G := Nat.gcd M q
  have hG_pos : 0 < G := Nat.gcd_pos_of_pos_right M hq
  set q' := q / G
  set M' := M / G
  have hq_eq : q = G * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right M q)).symm
  have hM_eq : M = G * M' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left M q)).symm
  have hq'_pos : 0 < q' := by
    rcases Nat.eq_zero_or_pos q' with h0 | hpos
    · rw [h0, mul_zero] at hq_eq; omega
    · exact hpos
  have hcop : Nat.Coprime M' q' := by
    have := Nat.coprime_div_gcd_div_gcd hG_pos (m := M) (n := q)
    simpa [G, M', q'] using this
  have hcard := Finset.card_le_card_of_injOn (fun r => r / q')
    (s := (Finset.range q).filter (fun r => q ∣ M * r)) (t := Finset.range G)
  rw [Finset.card_range] at hcard
  refine hcard ?_ ?_
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.div_lt_of_lt_mul (by
      calc r < q := hr.1
        _ = G * q' := hq_eq
        _ = q' * G := mul_comm G q')
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at hr1 hr2
    have hd1 : q' ∣ r1 := by
      have : G * q' ∣ G * (M' * r1) := by
        rw [← mul_assoc, ← hq_eq, ← hM_eq]; exact hr1.2
      exact hcop.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hG_pos).mp this)
    have hd2 : q' ∣ r2 := by
      have : G * q' ∣ G * (M' * r2) := by
        rw [← mul_assoc, ← hq_eq, ← hM_eq]; exact hr2.2
      exact hcop.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hG_pos).mp this)
    have h1 := Nat.mul_div_cancel' hd1
    have h2 := Nat.mul_div_cancel' hd2
    dsimp only at heq
    rw [← h1, ← h2, heq]

/-- Number of `r ∈ range q` with `Nat.gcd r q = d` is at most `q / d` (when `d ∣ q`). -/
lemma card_gcd_eq_range_le (q d : ℕ) (hd : d ∣ q) (_hd_pos : 0 < d) :
    ((Finset.range q).filter (fun r => Nat.gcd r q = d)).card ≤ q / d := by
  have hq_eq : q = d * (q / d) := (Nat.mul_div_cancel' hd).symm
  have hcard := Finset.card_le_card_of_injOn (fun r => r / d)
    (s := (Finset.range q).filter (fun r => Nat.gcd r q = d)) (t := Finset.range (q / d))
  rw [Finset.card_range] at hcard
  refine hcard ?_ ?_
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.div_lt_of_lt_mul (hq_eq ▸ hr.1)
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at hr1 hr2
    have hd1 : d ∣ r1 := by rw [← hr1.2]; exact Nat.gcd_dvd_left r1 q
    have hd2 : d ∣ r2 := by rw [← hr2.2]; exact Nat.gcd_dvd_left r2 q
    have h1 := Nat.mul_div_cancel' hd1
    have h2 := Nat.mul_div_cancel' hd2
    dsimp only at heq
    rw [← h1, ← h2, heq]

/-- Counting triples `(h1, h2, h3) ∈ (ZMod q)^3` with `c * h1 * h2 * h3 = 0`. -/
lemma card_zmod_triple_zero_le (q : ℕ) [NeZero q] (c : ℤ) :
    ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
      (fun t => (c : ZMod q) * t.1 * t.2.1 * t.2.2 = 0)).card ≤
      Int.gcd c q * q ^ 2 * q.divisors.card ^ 2 := by
  have hq_pos : 0 < q := NeZero.pos q
  -- First transfer to (range q)^3 using `ZMod.val`
  set S := (Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
    (fun t => (c : ZMod q) * t.1 * t.2.1 * t.2.2 = 0)
  set T := (Finset.range q ×ˢ Finset.range q ×ˢ Finset.range q).filter
    (fun t => q ∣ c.natAbs * t.1 * t.2.1 * t.2.2)
  have hST : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun t => (t.1.val, t.2.1.val, t.2.2.val)) ?_ ?_
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_range, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨ZMod.val_lt t.1, ZMod.val_lt t.2.1, ZMod.val_lt t.2.2⟩, ?_⟩
      have hzero : ((c * (t.1.val : ℤ) * (t.2.1.val : ℤ) * (t.2.2.val : ℤ) : ℤ) : ZMod q) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact ht.2
      have hdvd_int : (q : ℤ) ∣ c * (t.1.val : ℤ) * (t.2.1.val : ℤ) * (t.2.2.val : ℤ) :=
        (CharP.intCast_eq_zero_iff (ZMod q) q _).mp hzero
      have habs := Int.natAbs_dvd_natAbs.mpr hdvd_int
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
        Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast] at habs
      exact habs
    · intro t1 _ t2 _ heq
      dsimp only at heq
      have h1 : t1.1.val = t2.1.val := congrArg Prod.fst heq
      have h2 : t1.2.1.val = t2.2.1.val := congrArg (fun p => p.2.1) heq
      have h3 : t1.2.2.val = t2.2.2.val := congrArg (fun p => p.2.2) heq
      exact Prod.ext (ZMod.val_injective q h1)
        (Prod.ext (ZMod.val_injective q h2) (ZMod.val_injective q h3))
  refine hST.trans ?_
  -- Rewrite T.card as ∑ h1 ∈ range q, ∑ h2 ∈ range q, #{h3 ∈ range q | q ∣ c.natAbs * h1 * h2 * h3}
  have hT_eq : T.card = ∑ h1 ∈ Finset.range q, ∑ h2 ∈ Finset.range q,
      ((Finset.range q).filter (fun h3 => q ∣ c.natAbs * h1 * h2 * h3)).card := by
    rw [Finset.card_filter]
    simp_rw [Finset.card_filter, Finset.sum_product]
  rw [hT_eq]
  have hstep1 : (∑ h1 ∈ Finset.range q, ∑ h2 ∈ Finset.range q,
      ((Finset.range q).filter (fun h3 => q ∣ c.natAbs * h1 * h2 * h3)).card) ≤
      ∑ h1 ∈ Finset.range q, ∑ h2 ∈ Finset.range q,
        Int.gcd c q * Nat.gcd h1 q * Nat.gcd h2 q := by
    refine Finset.sum_le_sum fun h1 _ => Finset.sum_le_sum fun h2 _ => ?_
    refine (card_mul_dvd_range_le q (c.natAbs * h1 * h2) hq_pos).trans ?_
    have hg1 := nat_gcd_mul_le (c.natAbs * h1) h2 q hq_pos
    have hg2 := nat_gcd_mul_le c.natAbs h1 q hq_pos
    have hgc : Nat.gcd c.natAbs q = Int.gcd c q := rfl
    calc Nat.gcd (c.natAbs * h1 * h2) q
        ≤ Nat.gcd (c.natAbs * h1) q * Nat.gcd h2 q := hg1
      _ ≤ (Nat.gcd c.natAbs q * Nat.gcd h1 q) * Nat.gcd h2 q := Nat.mul_le_mul_right _ hg2
      _ = Int.gcd c q * Nat.gcd h1 q * Nat.gcd h2 q := by rw [hgc]
  refine hstep1.trans ?_
  -- Factor as Int.gcd c q * (∑ h ∈ range q, Nat.gcd h q)^2
  have hfactor : (∑ h1 ∈ Finset.range q, ∑ h2 ∈ Finset.range q,
      Int.gcd c q * Nat.gcd h1 q * Nat.gcd h2 q) =
      Int.gcd c q * (∑ h ∈ Finset.range q, Nat.gcd h q) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h2 _ => by ring
  rw [hfactor]
  -- Bound ∑ h ∈ range q, Nat.gcd h q ≤ q * q.divisors.card
  have hsum_gcd : (∑ h ∈ Finset.range q, Nat.gcd h q) ≤ q * q.divisors.card := by
    have hmaps : ∀ h ∈ Finset.range q, Nat.gcd h q ∈ q.divisors := by
      intro h _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right h q, hq_pos.ne'⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h => Nat.gcd h q) hmaps]
    calc ∑ d ∈ q.divisors, ∑ h ∈ (Finset.range q).filter (fun h => Nat.gcd h q = d), Nat.gcd h q
        = ∑ d ∈ q.divisors, ((Finset.range q).filter (fun h => Nat.gcd h q = d)).card * d := by
            refine Finset.sum_congr rfl fun d _ => ?_
            have heq : ∀ h ∈ (Finset.range q).filter (fun h => Nat.gcd h q = d), Nat.gcd h q = d :=
              fun h hh => (Finset.mem_filter.mp hh).2
            rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ d ∈ q.divisors, q := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd).1
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq_pos
            calc ((Finset.range q).filter (fun h => Nat.gcd h q = d)).card * d
                ≤ (q / d) * d := Nat.mul_le_mul_right d (card_gcd_eq_range_le q d hd_dvd hd_pos)
              _ = q := Nat.div_mul_cancel hd_dvd
      _ = q * q.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc Int.gcd c q * (∑ h ∈ Finset.range q, Nat.gcd h q) ^ 2
      ≤ Int.gcd c q * (q * q.divisors.card) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_gcd 2)
    _ = Int.gcd c q * q ^ 2 * q.divisors.card ^ 2 := by ring

/-- Complete exponential sum bound via 3-step cyclic Weyl differencing on `ZMod q`:
`‖completeSum q a‖^8 ≤ 24 * Int.gcd a q * q^7 * d(q)^2`. -/
lemma norm_completeSum_pow8_le (q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    ‖completeSum q a‖ ^ 8 ≤
      24 * (Int.gcd a q : ℝ) * (q : ℝ) ^ 7 * (q.divisors.card : ℝ) ^ 2 := by
  have : NeZero q := ⟨by omega⟩
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  rw [completeSum_eq_sum_zmod q a]
  set A : ZMod q := (a : ZMod q)
  set S : ℂ := ∑ x : ZMod q, eZMod q (A * x ^ 4)
  -- Step 1: ‖S‖^2 ≤ ∑ h1, ‖∑ x, eZMod q (A * ((x+h1)^4 - x^4))‖
  have hstep1 : ‖S‖ ^ 2 ≤ ∑ h1 : ZMod q, ‖∑ x : ZMod q, eZMod q (A * ((x + h1) ^ 4 - x ^ 4))‖ := by
    have hsq := norm_sum_eZMod_sq q (fun x => A * x ^ 4)
    have hre : ‖S‖ ^ 2 = (∑ h1 : ZMod q, ∑ x : ZMod q,
        eZMod q (A * (x + h1) ^ 4 - A * x ^ 4)).re := by
      have := congrArg Complex.re hsq
      rw [Complex.ofReal_re] at this
      exact this
    rw [hre]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun h1 _ => ?_
    refine le_of_eq (congrArg norm (Finset.sum_congr rfl fun x _ => ?_))
    congr 1; ring
  -- Step 2: ‖S‖^4 ≤ q * ∑ h1, ∑ h2, ‖∑ x, eZMod q (A * d2 h1 h2 x)‖
  let d2 (h1 h2 x : ZMod q) : ZMod q := ((x + h1 + h2) ^ 4 - (x + h2) ^ 4) - ((x + h1) ^ 4 - x ^ 4)
  have hstep2 : ‖S‖ ^ 4 ≤ (q : ℝ) * ∑ h1 : ZMod q, ∑ h2 : ZMod q,
      ‖∑ x : ZMod q, eZMod q (A * d2 h1 h2 x)‖ := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod q)))
      (f := fun h1 => ‖∑ x : ZMod q, eZMod q (A * ((x + h1) ^ 4 - x ^ 4))‖)
    have hcard : ((Finset.univ : Finset (ZMod q)).card : ℝ) = q := by
      rw [Finset.card_univ, ZMod.card]
    rw [hcard] at hcs
    have hsq2 : ‖S‖ ^ 4 ≤ (q : ℝ) * ∑ h1 : ZMod q,
        ‖∑ x : ZMod q, eZMod q (A * ((x + h1) ^ 4 - x ^ 4))‖ ^ 2 := by
      calc ‖S‖ ^ 4 = (‖S‖ ^ 2) ^ 2 := by ring
        _ ≤ (∑ h1 : ZMod q, ‖∑ x : ZMod q, eZMod q (A * ((x + h1) ^ 4 - x ^ 4))‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hstep1 2
        _ ≤ (q : ℝ) * ∑ h1 : ZMod q,
            ‖∑ x : ZMod q, eZMod q (A * ((x + h1) ^ 4 - x ^ 4))‖ ^ 2 := hcs
    refine hsq2.trans (mul_le_mul_of_nonneg_left ?_ hqR_pos.le)
    refine Finset.sum_le_sum fun h1 _ => ?_
    have hsq := norm_sum_eZMod_sq q (fun x => A * ((x + h1) ^ 4 - x ^ 4))
    have hre : ‖∑ x : ZMod q, eZMod q (A * ((x + h1) ^ 4 - x ^ 4))‖ ^ 2 =
        (∑ h2 : ZMod q, ∑ x : ZMod q,
          eZMod q (A * ((x + h2 + h1) ^ 4 - (x + h2) ^ 4) - A * ((x + h1) ^ 4 - x ^ 4))).re := by
      have := congrArg Complex.re hsq
      rw [Complex.ofReal_re] at this
      exact this
    rw [hre]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun h2 _ => ?_
    refine le_of_eq (congrArg norm (Finset.sum_congr rfl fun x _ => ?_))
    congr 1; dsimp only [d2]; ring
  -- Step 3: ‖S‖^8 ≤ q^4 * ∑ h1, ∑ h2, ∑ h3, ‖∑ x, eZMod q (A * d3 h1 h2 h3 x)‖
  let d3 (h1 h2 h3 x : ZMod q) : ZMod q := d2 h1 h2 (x + h3) - d2 h1 h2 x
  have hd3_eq : ∀ h1 h2 h3 x : ZMod q,
      d3 h1 h2 h3 x = 24 * h1 * h2 * h3 * x + 12 * h1 * h2 * h3 * (h1 + h2 + h3) := by
    intro h1 h2 h3 x; dsimp only [d3, d2]; ring
  have hstep3 : ‖S‖ ^ 8 ≤ (q : ℝ) ^ 4 * ∑ t : ZMod q × ZMod q × ZMod q,
      ‖∑ x : ZMod q, eZMod q (A * d3 t.1 t.2.1 t.2.2 x)‖ := by
    have hsum_prod : (∑ h1 : ZMod q, ∑ h2 : ZMod q, ‖∑ x : ZMod q, eZMod q (A * d2 h1 h2 x)‖) =
        ∑ p : ZMod q × ZMod q, ‖∑ x : ZMod q, eZMod q (A * d2 p.1 p.2 x)‖ := by
      rw [Fintype.sum_prod_type]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod q × ZMod q)))
      (f := fun p => ‖∑ x : ZMod q, eZMod q (A * d2 p.1 p.2 x)‖)
    have hcard : ((Finset.univ : Finset (ZMod q × ZMod q)).card : ℝ) = (q : ℝ) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
      push_cast; ring
    rw [hcard] at hcs
    have hsq3 : ‖S‖ ^ 8 ≤ (q : ℝ) ^ 4 * ∑ p : ZMod q × ZMod q,
        ‖∑ x : ZMod q, eZMod q (A * d2 p.1 p.2 x)‖ ^ 2 := by
      calc ‖S‖ ^ 8 = (‖S‖ ^ 4) ^ 2 := by ring
        _ ≤ ((q : ℝ) * ∑ p : ZMod q × ZMod q, ‖∑ x : ZMod q, eZMod q (A * d2 p.1 p.2 x)‖) ^ 2 := by
            rw [← hsum_prod]; exact pow_le_pow_left₀ (by positivity) hstep2 2
        _ = (q : ℝ) ^ 2 * (∑ p : ZMod q × ZMod q, ‖∑ x : ZMod q, eZMod q (A * d2 p.1 p.2 x)‖) ^ 2 := by
            ring
        _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 * ∑ p : ZMod q × ZMod q,
            ‖∑ x : ZMod q, eZMod q (A * d2 p.1 p.2 x)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (q : ℝ) ^ 4 * ∑ p : ZMod q × ZMod q,
            ‖∑ x : ZMod q, eZMod q (A * d2 p.1 p.2 x)‖ ^ 2 := by ring
    refine hsq3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hinner : (∑ p : ZMod q × ZMod q, ‖∑ x : ZMod q, eZMod q (A * d2 p.1 p.2 x)‖ ^ 2) ≤
        ∑ p : ZMod q × ZMod q, ∑ h3 : ZMod q,
          ‖∑ x : ZMod q, eZMod q (A * d3 p.1 p.2 h3 x)‖ := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hsq := norm_sum_eZMod_sq q (fun x => A * d2 p.1 p.2 x)
      have hre : ‖∑ x : ZMod q, eZMod q (A * d2 p.1 p.2 x)‖ ^ 2 =
          (∑ h3 : ZMod q, ∑ x : ZMod q,
            eZMod q (A * d2 p.1 p.2 (x + h3) - A * d2 p.1 p.2 x)).re := by
        have := congrArg Complex.re hsq
        rw [Complex.ofReal_re] at this
        exact this
      rw [hre]
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      refine Finset.sum_le_sum fun h3 _ => ?_
      refine le_of_eq (congrArg norm (Finset.sum_congr rfl fun x _ => ?_))
      congr 1; dsimp only [d3]; ring
    refine hinner.trans_eq ?_
    simp only [Fintype.sum_prod_type]
  -- Evaluate the inner linear character sum via orthogonality
  have heval : ∀ t : ZMod q × ZMod q × ZMod q,
      ‖∑ x : ZMod q, eZMod q (A * d3 t.1 t.2.1 t.2.2 x)‖ =
      if ((24 * a : ℤ) : ZMod q) * t.1 * t.2.1 * t.2.2 = 0 then (q : ℝ) else 0 := by
    intro t
    have hphase : (∑ x : ZMod q, eZMod q (A * d3 t.1 t.2.1 t.2.2 x)) =
        eZMod q (A * (12 * t.1 * t.2.1 * t.2.2 * (t.1 + t.2.1 + t.2.2))) *
          ∑ x : ZMod q, eZMod q ((((24 * a : ℤ) : ZMod q) * t.1 * t.2.1 * t.2.2) * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← eZMod_add, hd3_eq]
      congr 1
      dsimp only [A]
      push_cast; ring
    rw [hphase, norm_mul, norm_eZMod, one_mul, sum_eZMod_mul]
    split_ifs
    · simp
    · simp
  simp_rw [heval] at hstep3
  have hsum_ite : (∑ t : ZMod q × ZMod q × ZMod q,
      if ((24 * a : ℤ) : ZMod q) * t.1 * t.2.1 * t.2.2 = 0 then (q : ℝ) else 0) =
      (((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
        (fun t => ((24 * a : ℤ) : ZMod q) * t.1 * t.2.1 * t.2.2 = 0)).card : ℝ) * (q : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  rw [hsum_ite] at hstep3
  have hcnt := card_zmod_triple_zero_le q (24 * a)
  have hgcd24 : Int.gcd (24 * a) q ≤ 24 * Int.gcd a q := by
    have h1 : Int.gcd (24 * a) q = Nat.gcd (24 * a.natAbs) q := by
      change Nat.gcd (24 * a).natAbs q = _
      rw [Int.natAbs_mul]; rfl
    rw [h1]
    calc Nat.gcd (24 * a.natAbs) q
        ≤ Nat.gcd 24 q * Nat.gcd a.natAbs q := nat_gcd_mul_le 24 a.natAbs q hq_pos
      _ ≤ 24 * Nat.gcd a.natAbs q := Nat.mul_le_mul_right _ (Nat.gcd_le_left q (by norm_num))
      _ = 24 * Int.gcd a q := rfl
  have hcntR : (((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
      (fun t => ((24 * a : ℤ) : ZMod q) * t.1 * t.2.1 * t.2.2 = 0)).card : ℝ) ≤
      24 * (Int.gcd a q : ℝ) * (q : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ 2 := by
    have hnat : ((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
        (fun t => ((24 * a : ℤ) : ZMod q) * t.1 * t.2.1 * t.2.2 = 0)).card ≤
        24 * Int.gcd a q * q ^ 2 * q.divisors.card ^ 2 :=
      hcnt.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hgcd24))
    exact_mod_cast hnat
  calc ‖S‖ ^ 8
      ≤ (q : ℝ) ^ 4 * ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q)).filter
          (fun t => ((24 * a : ℤ) : ZMod q) * t.1 * t.2.1 * t.2.2 = 0)).card : ℝ) * (q : ℝ)) := hstep3
    _ ≤ (q : ℝ) ^ 4 * ((24 * (Int.gcd a q : ℝ) * (q : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ 2) * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcntR hqR_pos.le) (by positivity)
    _ = 24 * (Int.gcd a q : ℝ) * (q : ℝ) ^ 7 * (q.divisors.card : ℝ) ^ 2 := by ring

/-- Complete exponential sum bound in `rpow` form:
`‖completeSum q a‖ ≤ (24 * Int.gcd a q)^(1/8) * q^(7/8) * d(q)^(1/4)`. -/
lemma norm_completeSum_le (q : ℕ) (hq : 1 ≤ q) (a : ℤ) :
    ‖completeSum q a‖ ≤
      (24 * (Int.gcd a q : ℝ)) ^ ((1 : ℝ) / 8) * (q : ℝ) ^ ((7 : ℝ) / 8) *
        (q.divisors.card : ℝ) ^ ((1 : ℝ) / 4) := by
  have h8 := norm_completeSum_pow8_le q hq a
  have h1 : 0 ≤ (24 * (Int.gcd a q : ℝ)) := by positivity
  have h2 : 0 ≤ (q : ℝ) := by positivity
  have h3 : 0 ≤ (q.divisors.card : ℝ) := by positivity
  have hr : ‖completeSum q a‖ = (‖completeSum q a‖ ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hr]
  calc (‖completeSum q a‖ ^ (8 : ℕ)) ^ ((1 : ℝ) / 8)
      ≤ (24 * (Int.gcd a q : ℝ) * (q : ℝ) ^ (7 : ℕ) * (q.divisors.card : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) h8 (by norm_num)
    _ = (24 * (Int.gcd a q : ℝ)) ^ ((1 : ℝ) / 8) *
          ((q : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 8) *
          ((q.divisors.card : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 8) := by
        rw [Real.mul_rpow (mul_nonneg h1 (pow_nonneg h2 7)) (pow_nonneg h3 2),
            Real.mul_rpow h1 (pow_nonneg h2 7)]
    _ = (24 * (Int.gcd a q : ℝ)) ^ ((1 : ℝ) / 8) * (q : ℝ) ^ ((7 : ℝ) / 8) *
          (q.divisors.card : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast (q : ℝ) 7, ← Real.rpow_mul h2,
            ← Real.rpow_natCast (q.divisors.card : ℝ) 2, ← Real.rpow_mul h3]
        have h7 : ((7 : ℕ) : ℝ) * ((1 : ℝ) / 8) = 7 / 8 := by norm_num
        have h2' : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 8) = 1 / 4 := by norm_num
        rw [h7, h2']

/-! ### Section 4: Hua's lemma for degree 4 (`k = 4`) and periodicity scaling -/

/-- Exact `L^2` mean value: `∫_0^1 ‖weylSum P α‖^2 dα = P`. -/
lemma hua_1 (P : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 2) = (P : ℝ) := by
  simp_rw [weyl_diff1]
  have hint_const : IntervalIntegrable (fun _ : ℝ => (P : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hcont_sum : Continuous (fun α : ℝ =>
      ∑ h1 ∈ Finset.Icc 1 P, ∑ x ∈ Finset.Icc 1 (P - h1), e (α * (Δ₁ h1 x : ℝ))) := by
    refine continuous_finsetSum _ fun h1 _ => continuous_finsetSum _ fun x _ => ?_
    exact continuous_e.comp (continuous_id.mul continuous_const)
  have hint_re : IntervalIntegrable (fun α : ℝ =>
      2 * (∑ h1 ∈ Finset.Icc 1 P, ∑ x ∈ Finset.Icc 1 (P - h1), e (α * (Δ₁ h1 x : ℝ))).re)
      volume 0 1 :=
    (continuous_const.mul (Complex.continuous_re.comp hcont_sum)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint_const hint_re, intervalIntegral.integral_const,
    sub_zero, one_smul, intervalIntegral.integral_const_mul]
  have hzero : (∫ α in (0 : ℝ)..1,
      (∑ h1 ∈ Finset.Icc 1 P, ∑ x ∈ Finset.Icc 1 (P - h1), e (α * (Δ₁ h1 x : ℝ))).re) = 0 := by
    have hcomp := Complex.reCLM.intervalIntegral_comp_comm
      (hcont_sum.intervalIntegrable (μ := volume) 0 1)
    change (∫ α in (0 : ℝ)..1,
      Complex.reCLM (∑ h1 ∈ Finset.Icc 1 P, ∑ x ∈ Finset.Icc 1 (P - h1), e (α * (Δ₁ h1 x : ℝ)))) = 0
    rw [hcomp]
    have hC : (∫ α in (0 : ℝ)..1,
        ∑ h1 ∈ Finset.Icc 1 P, ∑ x ∈ Finset.Icc 1 (P - h1), e (α * (Δ₁ h1 x : ℝ))) = 0 := by
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun h1 hh1 => ?_
        rw [Finset.mem_Icc] at hh1
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_eq_zero fun x _ => ?_
          have hpos : (Δ₁ h1 x : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Δ₁_pos hh1.1 x).ne'
          have heq : (fun α : ℝ => e (α * (Δ₁ h1 x : ℝ))) =
              (fun α : ℝ => e (((Δ₁ h1 x : ℤ) : ℝ) * α)) := by
            ext α; congr 1; push_cast; ring
          rw [heq, integral_e_int_mul, if_neg hpos]
        · intro x _
          exact (continuous_e.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
      · intro h1 _
        refine (continuous_finsetSum _ fun x _ =>
          continuous_e.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [hC, map_zero]
  rw [hzero, mul_zero, add_zero]

/-- Power expansion of `weylSum P α ^ m` as a sum over `Fin m → Icc 1 P`. -/
lemma weylSum_pow_eq_sum (m P : ℕ) (α : ℝ) :
    weylSum P α ^ m =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 P),
        e (((∑ i : Fin m, (u i : ℤ) ^ 4 : ℤ) : ℝ) * α) := by
  have h1 : weylSum P α ^ m = ∏ _i : Fin m, weylSum P α := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1]
  unfold weylSum
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hprod : ∀ (s : Finset (Fin m)),
      (∏ i ∈ s, e (α * (u i : ℝ) ^ 4)) = e ((∑ i ∈ s, (u i : ℝ) ^ 4) * α) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [e_zero]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, ← e_add]
      congr 1; ring
  rw [hprod Finset.univ]
  congr 1
  push_cast; rfl

/-- Orthogonality identity linking `∫_0^1 ‖f‖^(2m) * Re(∑_{t ∈ T} e(α D(t)))` to fiber counts. -/
lemma integral_norm_weylSum_pow_mul_re_sum {ι : Type*} (m P : ℕ) (T : Finset ι) (D : ι → ℕ) :
    (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ (2 * m) * (∑ t ∈ T, e (α * (D t : ℝ))).re) =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 P),
        ∑ v ∈ Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 P),
          ((T.filter (fun t => (D t : ℤ) =
            (∑ i : Fin m, (v i : ℤ) ^ 4) - (∑ i : Fin m, (u i : ℤ) ^ 4))).card : ℝ) := by
  set Box := Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 P)
  have hcont_f : Continuous (fun α : ℝ =>
      ((‖weylSum P α‖ ^ (2 * m) : ℝ) : ℂ) * ∑ t ∈ T, e (α * (D t : ℝ))) := by
    refine (Complex.continuous_ofReal.comp ((continuous_weylSum P).norm.pow _)).mul ?_
    exact continuous_finsetSum _ fun t _ => continuous_e.comp (continuous_id.mul continuous_const)
  have hre_eq : (fun α : ℝ => ‖weylSum P α‖ ^ (2 * m) * (∑ t ∈ T, e (α * (D t : ℝ))).re) =
      (fun α : ℝ => Complex.reCLM (((‖weylSum P α‖ ^ (2 * m) : ℝ) : ℂ) *
        ∑ t ∈ T, e (α * (D t : ℝ)))) := by
    ext α
    change ‖weylSum P α‖ ^ (2 * m) * (∑ t ∈ T, e (α * (D t : ℝ))).re =
      (((‖weylSum P α‖ ^ (2 * m) : ℝ) : ℂ) * ∑ t ∈ T, e (α * (D t : ℝ))).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre_eq, Complex.reCLM.intervalIntegral_comp_comm (hcont_f.intervalIntegrable 0 1)]
  have hexp : ∀ α : ℝ,
      ((‖weylSum P α‖ ^ (2 * m) : ℝ) : ℂ) * (∑ t ∈ T, e (α * (D t : ℝ))) =
      ∑ u ∈ Box, ∑ v ∈ Box, ∑ t ∈ T,
        e (((((∑ i : Fin m, (u i : ℤ) ^ 4) - (∑ i : Fin m, (v i : ℤ) ^ 4) + (D t : ℤ) : ℤ) : ℝ)) * α) := by
    intro α
    have hnorm : ((‖weylSum P α‖ ^ (2 * m) : ℝ) : ℂ) =
        weylSum P α ^ m * starRingEnd ℂ (weylSum P α ^ m) := by
      have hpow : ‖weylSum P α‖ ^ (2 * m) = ‖weylSum P α ^ m‖ ^ 2 := by
        rw [norm_pow, ← pow_mul, mul_comm]
      rw [hpow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm, weylSum_pow_eq_sum m P α, map_sum, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← e_neg, ← e_add, ← e_add]
    congr 1
    push_cast; ring
  simp_rw [hexp]
  have hint_inner : ∀ (u v : Fin m → ℕ) (t : ι),
      IntervalIntegrable (fun α : ℝ =>
        e (((((∑ i : Fin m, (u i : ℤ) ^ 4) - (∑ i : Fin m, (v i : ℤ) ^ 4) + (D t : ℤ) : ℤ) : ℝ)) * α))
        volume 0 1 := fun _ _ _ =>
    (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hC : (∫ α in (0 : ℝ)..1, ∑ u ∈ Box, ∑ v ∈ Box, ∑ t ∈ T,
      e (((((∑ i : Fin m, (u i : ℤ) ^ 4) - (∑ i : Fin m, (v i : ℤ) ^ 4) + (D t : ℤ) : ℤ) : ℝ)) * α)) =
      ∑ u ∈ Box, ∑ v ∈ Box,
        ((T.filter (fun t => (D t : ℤ) =
          (∑ i : Fin m, (v i : ℤ) ^ 4) - (∑ i : Fin m, (u i : ℤ) ^ 4))).card : ℂ) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · simp_rw [integral_e_int_mul]
          have hcond : ∀ t ∈ T,
              (if (∑ i : Fin m, (u i : ℤ) ^ 4) - (∑ i : Fin m, (v i : ℤ) ^ 4) + (D t : ℤ) = 0
                then (1 : ℂ) else 0) =
              if (D t : ℤ) = (∑ i : Fin m, (v i : ℤ) ^ 4) - (∑ i : Fin m, (u i : ℤ) ^ 4)
                then (1 : ℂ) else 0 := by
            intro t _
            congr 1
            exact propext ⟨fun h => by linarith, fun h => by linarith⟩
          rw [Finset.sum_congr rfl hcond, Finset.sum_boole]
        · intro t _; exact hint_inner u v t
      · intro v _
        refine (continuous_finsetSum T fun t _ =>
          continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    · intro u _
      refine (continuous_finsetSum Box fun v _ => continuous_finsetSum T fun t _ =>
        continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [hC]
  change (∑ u ∈ Box, ∑ v ∈ Box,
    ((T.filter (fun t => (D t : ℤ) =
      (∑ i : Fin m, (v i : ℤ) ^ 4) - (∑ i : Fin m, (u i : ℤ) ^ 4))).card : ℂ)).re = _
  simp [Complex.re_sum]

/-- Uniform upper bound corollary of `integral_norm_weylSum_pow_mul_re_sum`:
if `D t > 0` for all `t ∈ T` and every `1 ≤ K ≤ m * P^4` has at most `B` preimages in `T`,
then the integral is at most `P^(2m) * B`. -/
lemma integral_norm_weylSum_pow_mul_re_sum_le {ι : Type*} (m P : ℕ) (T : Finset ι) (D : ι → ℕ)
    (B : ℝ) (hB : 0 ≤ B)
    (hDpos : ∀ t ∈ T, 0 < D t)
    (hfib : ∀ K : ℕ, 1 ≤ K → K ≤ m * P ^ 4 → ((T.filter (fun t => D t = K)).card : ℝ) ≤ B) :
    (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ (2 * m) * (∑ t ∈ T, e (α * (D t : ℝ))).re) ≤
      (P : ℝ) ^ (2 * m) * B := by
  rw [integral_norm_weylSum_pow_mul_re_sum]
  set Box := Fintype.piFinset (fun _ : Fin m => Finset.Icc 1 P)
  have hcard : (Box.card : ℝ) = (P : ℝ) ^ m := by
    simp [Box, Fintype.card_piFinset]
  calc ∑ u ∈ Box, ∑ v ∈ Box,
        ((T.filter (fun t => (D t : ℤ) =
          (∑ i : Fin m, (v i : ℤ) ^ 4) - (∑ i : Fin m, (u i : ℤ) ^ 4))).card : ℝ)
      ≤ ∑ _u ∈ Box, ∑ _v ∈ Box, B := by
        refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
        set diff : ℤ := (∑ i : Fin m, (v i : ℤ) ^ 4) - (∑ i : Fin m, (u i : ℤ) ^ 4)
        by_cases hpos : 0 < diff
        · set K := diff.toNat
          have hK_cast : (K : ℤ) = diff := Int.toNat_of_nonneg hpos.le
          have hK1 : 1 ≤ K := by omega
          have hK_le : K ≤ m * P ^ 4 := by
            have hv_le : ∑ i : Fin m, (v i : ℤ) ^ 4 ≤ (m : ℤ) * (P : ℤ) ^ 4 := by
              calc ∑ i : Fin m, (v i : ℤ) ^ 4
                  ≤ ∑ _i : Fin m, (P : ℤ) ^ 4 := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    have hvi : v i ∈ Finset.Icc 1 P := Fintype.mem_piFinset.mp hv i
                    rw [Finset.mem_Icc] at hvi
                    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hvi.2) 4
                _ = (m : ℤ) * (P : ℤ) ^ 4 := by simp
            have hu_nn : 0 ≤ ∑ i : Fin m, (u i : ℤ) ^ 4 :=
              Finset.sum_nonneg fun i _ => by positivity
            have hdiff_le : diff ≤ (m : ℤ) * (P : ℤ) ^ 4 := by linarith
            have : (K : ℤ) ≤ ((m * P ^ 4 : ℕ) : ℤ) := by push_cast; linarith
            exact_mod_cast this
          have hfeq : T.filter (fun t => (D t : ℤ) = diff) = T.filter (fun t => D t = K) := by
            ext t; simp only [Finset.mem_filter, ← hK_cast, Int.natCast_inj]
          rw [hfeq]
          exact hfib K hK1 hK_le
        · have hemp : T.filter (fun t => (D t : ℤ) = diff) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro t ht heq
            have : 0 < (D t : ℤ) := by exact_mod_cast hDpos t ht
            omega
          rw [hemp, Finset.card_empty, Nat.cast_zero]
          exact hB
    _ = (Box.card : ℝ) * ((Box.card : ℝ) * B) := by simp [nsmul_eq_mul]
    _ = (P : ℝ) ^ (2 * m) * B := by
        rw [hcard, mul_comm 2 m, pow_mul, sq]; ring

/-- Hua's lemma step 2: `∫_0^1 ‖weylSum P α‖^4 dα ≤ C * P^(2 + ε)`. -/
lemma hua_2 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 1 ≤ P →
      (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 4) ≤ C * (P : ℝ) ^ (2 + ε) := by
  obtain ⟨Cd, hCd_pos, hCd⟩ := card_divisors_le_rpow (ε / 4) (by linarith)
  refine ⟨1 + 2 * Cd, by positivity, fun P hP => ?_⟩
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  let T1 : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 P).sigma (fun h1 => Finset.Icc 1 (P - h1))
  let D1 : (Σ _ : ℕ, ℕ) → ℕ := fun t => Δ₁ t.1 t.2
  have hpoint : ∀ α : ℝ, ‖weylSum P α‖ ^ 4 =
      (P : ℝ) * ‖weylSum P α‖ ^ 2 +
        2 * (‖weylSum P α‖ ^ 2 * (∑ t ∈ T1, e (α * (D1 t : ℝ))).re) := by
    intro α
    have h1 := weyl_diff1 P α
    have hsig : (∑ h1 ∈ Finset.Icc 1 P, ∑ x ∈ Finset.Icc 1 (P - h1), e (α * (Δ₁ h1 x : ℝ))) =
        ∑ t ∈ T1, e (α * (D1 t : ℝ)) := by
      simp only [T1, D1, Finset.sum_sigma]
    rw [hsig] at h1
    have hpow4 : ‖weylSum P α‖ ^ 4 = ‖weylSum P α‖ ^ 2 * ‖weylSum P α‖ ^ 2 := by ring
    rw [hpow4]
    conv_lhs => rhs; rw [h1]
    ring
  simp_rw [hpoint]
  have hint1 : IntervalIntegrable (fun α : ℝ => (P : ℝ) * ‖weylSum P α‖ ^ 2) volume 0 1 :=
    (continuous_const.mul ((continuous_weylSum P).norm.pow 2)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun α : ℝ =>
      2 * (‖weylSum P α‖ ^ 2 * (∑ t ∈ T1, e (α * (D1 t : ℝ))).re)) volume 0 1 := by
    refine (continuous_const.mul (((continuous_weylSum P).norm.pow 2).mul ?_)).intervalIntegrable 0 1
    exact Complex.continuous_re.comp
      (continuous_finsetSum _ fun t _ => continuous_e.comp (continuous_id.mul continuous_const))
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hua_1]
  have hB : (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 2 * (∑ t ∈ T1, e (α * (D1 t : ℝ))).re) ≤
      (P : ℝ) ^ (2 * 1) * (Cd * (P : ℝ) ^ ε) := by
    refine integral_norm_weylSum_pow_mul_re_sum_le 1 P T1 D1 (Cd * (P : ℝ) ^ ε) (by positivity) ?_ ?_
    · intro t ht
      rw [Finset.mem_sigma, Finset.mem_Icc] at ht
      exact Δ₁_pos ht.1.1 t.2
    · intro K hK1 hKle
      have hcard_le : (T1.filter (fun t => D1 t = K)).card ≤ K.divisors.card := by
        refine Finset.card_le_card_of_injOn (fun t => t.1) ?_ ?_
        · intro t ht
          rw [Finset.mem_coe, Finset.mem_filter] at ht
          rw [Finset.mem_coe, Nat.mem_divisors]
          refine ⟨?_, by omega⟩
          rw [← ht.2]; dsimp only [D1]; rw [Δ₁_mul]
          exact dvd_mul_right _ _
        · intro t1 ht1 t2 ht2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at ht1 ht2
          dsimp only at heq
          have ht1_pos : 0 < t1.1 := by
            have := Finset.mem_sigma.mp ht1.1
            exact (Finset.mem_Icc.mp this.1).1
          have hD : Δ₁ t1.1 t1.2 = Δ₁ t1.1 t2.2 := by
            have h1 : Δ₁ t1.1 t1.2 = K := ht1.2
            have h2 : Δ₁ t2.1 t2.2 = K := ht2.2
            rw [← heq] at h2; omega
          have hx : t1.2 = t2.2 := (Δ₁_strictMono ht1_pos).injective hD
          exact Sigma.ext heq (heq_of_eq hx)
      have hK_cast : (K : ℝ) ≤ (P : ℝ) ^ 4 := by
        have : K ≤ P ^ 4 := by simpa using hKle
        exact_mod_cast this
      calc ((T1.filter (fun t => D1 t = K)).card : ℝ)
          ≤ (K.divisors.card : ℝ) := by exact_mod_cast hcard_le
        _ ≤ Cd * (K : ℝ) ^ (ε / 4) := hCd K hK1
        _ ≤ Cd * ((P : ℝ) ^ (4 : ℕ)) ^ (ε / 4) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hK_cast (by linarith)) hCd_pos.le
        _ = Cd * (P : ℝ) ^ ε := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]
            congr 2; ring
  have hP_split : (P : ℝ) ^ (2 + ε) = (P : ℝ) ^ 2 * (P : ℝ) ^ ε := by
    rw [Real.rpow_add hP_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hPe : (1 : ℝ) ≤ (P : ℝ) ^ ε := Real.one_le_rpow hP1 hε.le
  rw [hP_split]
  have hP2 : (P : ℝ) * (P : ℝ) ≤ (P : ℝ) ^ 2 * (P : ℝ) ^ ε := by
    have := mul_le_mul_of_nonneg_left hPe (by positivity : 0 ≤ (P : ℝ) ^ 2)
    linarith [sq (P : ℝ)]
  have hB' : (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 2 * (∑ t ∈ T1, e (α * (D1 t : ℝ))).re) ≤
      Cd * ((P : ℝ) ^ 2 * (P : ℝ) ^ ε) := by
    have : (P : ℝ) ^ (2 * 1) * (Cd * (P : ℝ) ^ ε) = Cd * ((P : ℝ) ^ 2 * (P : ℝ) ^ ε) := by ring
    linarith
  linarith

/-- Hua's lemma step 3: `∫_0^1 ‖weylSum P α‖^8 dα ≤ C * P^(5 + ε)`. -/
lemma hua_3 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 1 ≤ P →
      (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 8) ≤ C * (P : ℝ) ^ (5 + ε) := by
  obtain ⟨C2, hC2_pos, hC2⟩ := hua_2 ε hε
  obtain ⟨Cd, hCd_pos, hCd⟩ := card_divisors_le_rpow (ε / 8) (by linarith)
  let C3 : ℝ := 10 * C2 + 16 * Cd ^ 2 * (2 : ℝ) ^ (ε / 4)
  refine ⟨C3, by positivity, fun P hP => ?_⟩
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  let T2 : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 P).sigma fun h1 =>
      (Finset.Icc 1 (P - h1)).sigma fun h2 => Finset.Icc 1 (P - h1 - h2)
  let D2 : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun t => Δ₂ t.1 t.2.1 t.2.2
  have hpoint : ∀ α : ℝ, ‖weylSum P α‖ ^ 8 ≤
      10 * (P : ℝ) ^ 3 * ‖weylSum P α‖ ^ 4 +
        16 * (P : ℝ) * (‖weylSum P α‖ ^ 4 * (∑ t ∈ T2, e (α * (D2 t : ℝ))).re) := by
    intro α
    have h2 := weyl_diff2 P hP α
    have hsig : (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
        ∑ x ∈ Finset.Icc 1 (P - h1 - h2), e (α * (Δ₂ h1 h2 x : ℝ))) =
        ∑ t ∈ T2, e (α * (D2 t : ℝ)) := by
      simp only [T2, D2, Finset.sum_sigma]
    rw [hsig] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ‖weylSum P α‖ ^ 4)
    have hpow8 : ‖weylSum P α‖ ^ 8 = ‖weylSum P α‖ ^ 4 * ‖weylSum P α‖ ^ 4 := by ring
    linarith
  have hint_lhs : IntervalIntegrable (fun α : ℝ => ‖weylSum P α‖ ^ 8) volume 0 1 :=
    ((continuous_weylSum P).norm.pow 8).intervalIntegrable 0 1
  have hint1 : IntervalIntegrable (fun α : ℝ => 10 * (P : ℝ) ^ 3 * ‖weylSum P α‖ ^ 4) volume 0 1 :=
    (continuous_const.mul ((continuous_weylSum P).norm.pow 4)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun α : ℝ =>
      16 * (P : ℝ) * (‖weylSum P α‖ ^ 4 * (∑ t ∈ T2, e (α * (D2 t : ℝ))).re)) volume 0 1 := by
    refine (continuous_const.mul (((continuous_weylSum P).norm.pow 4).mul ?_)).intervalIntegrable 0 1
    exact Complex.continuous_re.comp
      (continuous_finsetSum _ fun t _ => continuous_e.comp (continuous_id.mul continuous_const))
  have hint_le := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hint_lhs (hint1.add hint2) (fun α _ => hpoint α)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint_le
  have hterm1 : 10 * (P : ℝ) ^ 3 * (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 4) ≤
      10 * C2 * (P : ℝ) ^ (5 + ε) := by
    have h4 := hC2 P hP
    have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 10 * (P : ℝ) ^ 3)
    refine hmul.trans_eq ?_
    have hsplit1 : (P : ℝ) ^ (2 + ε) = (P : ℝ) ^ 2 * (P : ℝ) ^ ε := by
      rw [Real.rpow_add hP_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsplit2 : (P : ℝ) ^ (5 + ε) = (P : ℝ) ^ 5 * (P : ℝ) ^ ε := by
      rw [Real.rpow_add hP_pos, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hsplit1, hsplit2]; ring
  have hB : (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ (2 * 2) * (∑ t ∈ T2, e (α * (D2 t : ℝ))).re) ≤
      (P : ℝ) ^ (2 * 2) * (Cd ^ 2 * (2 : ℝ) ^ (ε / 4) * (P : ℝ) ^ ε) := by
    refine integral_norm_weylSum_pow_mul_re_sum_le 2 P T2 D2
      (Cd ^ 2 * (2 : ℝ) ^ (ε / 4) * (P : ℝ) ^ ε) (by positivity) ?_ ?_
    · intro t ht
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Icc] at ht
      exact Δ₂_pos ht.1.1 ht.2.1.1 t.2.2
    · intro K hK1 hKle
      have hcard_le : (T2.filter (fun t => D2 t = K)).card ≤ K.divisors.card ^ 2 := by
        have hprod_card : (K.divisors ×ˢ K.divisors).card = K.divisors.card ^ 2 := by
          rw [Finset.card_product, sq]
        rw [← hprod_card]
        refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1)) ?_ ?_
        · intro t ht
          rw [Finset.mem_coe, Finset.mem_filter] at ht
          rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
          have hK_eq : K = t.1 * t.2.1 *
              (12 * t.2.2 ^ 2 + 12 * t.2.2 * (t.1 + t.2.1) +
                4 * t.1 ^ 2 + 6 * t.1 * t.2.1 + 4 * t.2.1 ^ 2) := by
            rw [← ht.2]; exact Δ₂_mul t.1 t.2.1 t.2.2
          refine ⟨⟨⟨t.2.1 * (12 * t.2.2 ^ 2 + 12 * t.2.2 * (t.1 + t.2.1) +
            4 * t.1 ^ 2 + 6 * t.1 * t.2.1 + 4 * t.2.1 ^ 2), by linarith⟩, by omega⟩,
            ⟨⟨t.1 * (12 * t.2.2 ^ 2 + 12 * t.2.2 * (t.1 + t.2.1) +
              4 * t.1 ^ 2 + 6 * t.1 * t.2.1 + 4 * t.2.1 ^ 2), by linarith⟩, by omega⟩⟩
        · intro t1 ht1 t2 ht2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at ht1 ht2
          dsimp only at heq
          have h1eq : t1.1 = t2.1 := congrArg Prod.fst heq
          have h2eq : t1.2.1 = t2.2.1 := congrArg Prod.snd heq
          have ht1_mem := ht1.1
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Icc] at ht1_mem
          have hD : Δ₂ t1.1 t1.2.1 t1.2.2 = Δ₂ t1.1 t1.2.1 t2.2.2 := by
            have h1 : Δ₂ t1.1 t1.2.1 t1.2.2 = K := ht1.2
            have h2 : Δ₂ t2.1 t2.2.1 t2.2.2 = K := ht2.2
            rw [← h1eq, ← h2eq] at h2; omega
          have hx : t1.2.2 = t2.2.2 := (Δ₂_strictMono ht1_mem.1.1 ht1_mem.2.1.1).injective hD
          exact Sigma.ext h1eq (heq_of_eq (Sigma.ext h2eq (heq_of_eq hx)))
      have hK_cast : (K : ℝ) ≤ 2 * (P : ℝ) ^ 4 := by exact_mod_cast hKle
      have hrpow : (K : ℝ) ^ (ε / 8) ≤ (2 : ℝ) ^ (ε / 8) * (P : ℝ) ^ (ε / 2) := by
        calc (K : ℝ) ^ (ε / 8)
            ≤ (2 * (P : ℝ) ^ (4 : ℕ)) ^ (ε / 8) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hK_cast (by linarith)
          _ = (2 : ℝ) ^ (ε / 8) * ((P : ℝ) ^ (4 : ℕ)) ^ (ε / 8) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (ε / 8) * (P : ℝ) ^ (ε / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 2; ring
      have hsq_cast : ((K.divisors.card ^ 2 : ℕ) : ℝ) = (K.divisors.card : ℝ) ^ 2 := by
        push_cast; rfl
      calc ((T2.filter (fun t => D2 t = K)).card : ℝ)
          ≤ (K.divisors.card : ℝ) ^ 2 := by rw [← hsq_cast]; exact_mod_cast hcard_le
        _ ≤ (Cd * (K : ℝ) ^ (ε / 8)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hCd K hK1) 2
        _ ≤ (Cd * ((2 : ℝ) ^ (ε / 8) * (P : ℝ) ^ (ε / 2))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hrpow hCd_pos.le) 2
        _ = Cd ^ 2 * ((2 : ℝ) ^ (ε / 8)) ^ 2 * ((P : ℝ) ^ (ε / 2)) ^ 2 := by ring
        _ = Cd ^ 2 * (2 : ℝ) ^ (ε / 4) * (P : ℝ) ^ ε := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (ε / 8)) 2, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((P : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul hP_pos.le]
            congr 2 <;> ring
  have hterm2 : 16 * (P : ℝ) *
      (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 4 * (∑ t ∈ T2, e (α * (D2 t : ℝ))).re) ≤
      (16 * Cd ^ 2 * (2 : ℝ) ^ (ε / 4)) * (P : ℝ) ^ (5 + ε) := by
    have hmul := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 16 * (P : ℝ))
    refine hmul.trans_eq ?_
    have hsplit : (P : ℝ) ^ (5 + ε) = (P : ℝ) ^ 5 * (P : ℝ) ^ ε := by
      rw [Real.rpow_add hP_pos, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hsplit]; ring
  calc (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 8)
      ≤ 10 * (P : ℝ) ^ 3 * (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 4) +
        16 * (P : ℝ) * (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 4 * (∑ t ∈ T2, e (α * (D2 t : ℝ))).re) :=
        hint_le
    _ ≤ 10 * C2 * (P : ℝ) ^ (5 + ε) + (16 * Cd ^ 2 * (2 : ℝ) ^ (ε / 4)) * (P : ℝ) ^ (5 + ε) := by
        linarith
    _ = C3 * (P : ℝ) ^ (5 + ε) := by dsimp only [C3]; ring

/-- Hua's lemma for degree 4: `∫_0^1 ‖weylSum P α‖^16 dα ≤ C * P^(12 + ε)`. -/
lemma hua_4 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 1 ≤ P →
      (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 16) ≤ C * (P : ℝ) ^ (12 + ε) := by
  obtain ⟨C3, hC3_pos, hC3⟩ := hua_3 ε hε
  obtain ⟨Cd, hCd_pos, hCd⟩ := card_divisors_le_rpow (ε / 12) (by linarith)
  let C4 : ℝ := 712 * C3 + 1024 * Cd ^ 3 * (4 : ℝ) ^ (ε / 4)
  refine ⟨C4, by positivity, fun P hP => ?_⟩
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP
  let T3 : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 P).sigma fun h1 =>
      (Finset.Icc 1 (P - h1)).sigma fun h2 =>
        (Finset.Icc 1 (P - h1 - h2)).sigma fun h3 => Finset.Icc 1 (P - h1 - h2 - h3)
  let D3 : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun t => Δ₃ t.1 t.2.1 t.2.2.1 t.2.2.2
  have hpoint : ∀ α : ℝ, ‖weylSum P α‖ ^ 16 ≤
      712 * (P : ℝ) ^ 7 * ‖weylSum P α‖ ^ 8 +
        1024 * (P : ℝ) ^ 4 * (‖weylSum P α‖ ^ 8 * (∑ t ∈ T3, e (α * (D3 t : ℝ))).re) := by
    intro α
    have h3 := weyl_diff3 P hP α
    have hsig : (∑ h1 ∈ Finset.Icc 1 P, ∑ h2 ∈ Finset.Icc 1 (P - h1),
        ∑ h3 ∈ Finset.Icc 1 (P - h1 - h2),
        ∑ x ∈ Finset.Icc 1 (P - h1 - h2 - h3), e (α * (Δ₃ h1 h2 h3 x : ℝ))) =
        ∑ t ∈ T3, e (α * (D3 t : ℝ)) := by
      simp only [T3, D3, Finset.sum_sigma]
    rw [hsig] at h3
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ‖weylSum P α‖ ^ 8)
    have hpow16 : ‖weylSum P α‖ ^ 16 = ‖weylSum P α‖ ^ 8 * ‖weylSum P α‖ ^ 8 := by ring
    linarith
  have hint_lhs : IntervalIntegrable (fun α : ℝ => ‖weylSum P α‖ ^ 16) volume 0 1 :=
    ((continuous_weylSum P).norm.pow 16).intervalIntegrable 0 1
  have hint1 : IntervalIntegrable (fun α : ℝ => 712 * (P : ℝ) ^ 7 * ‖weylSum P α‖ ^ 8) volume 0 1 :=
    (continuous_const.mul ((continuous_weylSum P).norm.pow 8)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun α : ℝ =>
      1024 * (P : ℝ) ^ 4 * (‖weylSum P α‖ ^ 8 * (∑ t ∈ T3, e (α * (D3 t : ℝ))).re)) volume 0 1 := by
    refine (continuous_const.mul (((continuous_weylSum P).norm.pow 8).mul ?_)).intervalIntegrable 0 1
    exact Complex.continuous_re.comp
      (continuous_finsetSum _ fun t _ => continuous_e.comp (continuous_id.mul continuous_const))
  have hint_le := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    hint_lhs (hint1.add hint2) (fun α _ => hpoint α)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint_le
  have hterm1 : 712 * (P : ℝ) ^ 7 * (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 8) ≤
      712 * C3 * (P : ℝ) ^ (12 + ε) := by
    have h8 := hC3 P hP
    have hmul := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 712 * (P : ℝ) ^ 7)
    refine hmul.trans_eq ?_
    have hsplit1 : (P : ℝ) ^ (5 + ε) = (P : ℝ) ^ 5 * (P : ℝ) ^ ε := by
      rw [Real.rpow_add hP_pos, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsplit2 : (P : ℝ) ^ (12 + ε) = (P : ℝ) ^ 12 * (P : ℝ) ^ ε := by
      rw [Real.rpow_add hP_pos, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hsplit1, hsplit2]; ring
  have hB : (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ (2 * 4) * (∑ t ∈ T3, e (α * (D3 t : ℝ))).re) ≤
      (P : ℝ) ^ (2 * 4) * (Cd ^ 3 * (4 : ℝ) ^ (ε / 4) * (P : ℝ) ^ ε) := by
    refine integral_norm_weylSum_pow_mul_re_sum_le 4 P T3 D3
      (Cd ^ 3 * (4 : ℝ) ^ (ε / 4) * (P : ℝ) ^ ε) (by positivity) ?_ ?_
    · intro t ht
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Icc,
        Finset.mem_sigma, Finset.mem_Icc] at ht
      exact Δ₃_pos ht.1.1 ht.2.1.1 ht.2.2.1.1 t.2.2.2
    · intro K hK1 hKle
      have hcard_le : (T3.filter (fun t => D3 t = K)).card ≤ K.divisors.card ^ 3 := by
        have hprod_card : (K.divisors ×ˢ K.divisors ×ˢ K.divisors).card = K.divisors.card ^ 3 := by
          rw [Finset.card_product, Finset.card_product]; ring
        rw [← hprod_card]
        refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1, t.2.2.1)) ?_ ?_
        · intro t ht
          rw [Finset.mem_coe, Finset.mem_filter] at ht
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product,
            Nat.mem_divisors, Nat.mem_divisors, Nat.mem_divisors]
          have hK_eq : K = 12 * t.1 * t.2.1 * t.2.2.1 *
              (2 * t.2.2.2 + t.1 + t.2.1 + t.2.2.1) := by
            rw [← ht.2]; exact Δ₃_mul t.1 t.2.1 t.2.2.1 t.2.2.2
          refine ⟨⟨⟨12 * t.2.1 * t.2.2.1 * (2 * t.2.2.2 + t.1 + t.2.1 + t.2.2.1), by linarith⟩, by omega⟩,
            ⟨⟨12 * t.1 * t.2.2.1 * (2 * t.2.2.2 + t.1 + t.2.1 + t.2.2.1), by linarith⟩, by omega⟩,
            ⟨⟨12 * t.1 * t.2.1 * (2 * t.2.2.2 + t.1 + t.2.1 + t.2.2.1), by linarith⟩, by omega⟩⟩
        · intro t1 ht1 t2 ht2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at ht1 ht2
          dsimp only at heq
          have h1eq : t1.1 = t2.1 := congrArg Prod.fst heq
          have h2eq : t1.2.1 = t2.2.1 := congrArg (fun p => p.2.1) heq
          have h3eq : t1.2.2.1 = t2.2.2.1 := congrArg (fun p => p.2.2) heq
          have ht1_mem := ht1.1
          rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_sigma, Finset.mem_Icc,
            Finset.mem_sigma, Finset.mem_Icc] at ht1_mem
          have hD : Δ₃ t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 = Δ₃ t1.1 t1.2.1 t1.2.2.1 t2.2.2.2 := by
            have h1 : Δ₃ t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 = K := ht1.2
            have h2 : Δ₃ t2.1 t2.2.1 t2.2.2.1 t2.2.2.2 = K := ht2.2
            rw [← h1eq, ← h2eq, ← h3eq] at h2; omega
          have hx : t1.2.2.2 = t2.2.2.2 :=
            (Δ₃_strictMono ht1_mem.1.1 ht1_mem.2.1.1 ht1_mem.2.2.1.1).injective hD
          exact Sigma.ext h1eq (heq_of_eq (Sigma.ext h2eq (heq_of_eq (Sigma.ext h3eq (heq_of_eq hx)))))
      have hK_cast : (K : ℝ) ≤ 4 * (P : ℝ) ^ 4 := by exact_mod_cast hKle
      have hrpow : (K : ℝ) ^ (ε / 12) ≤ (4 : ℝ) ^ (ε / 12) * (P : ℝ) ^ (ε / 3) := by
        calc (K : ℝ) ^ (ε / 12)
            ≤ (4 * (P : ℝ) ^ (4 : ℕ)) ^ (ε / 12) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hK_cast (by linarith)
          _ = (4 : ℝ) ^ (ε / 12) * ((P : ℝ) ^ (4 : ℕ)) ^ (ε / 12) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (4 : ℝ) ^ (ε / 12) * (P : ℝ) ^ (ε / 3) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 2; ring
      have hcub_cast : ((K.divisors.card ^ 3 : ℕ) : ℝ) = (K.divisors.card : ℝ) ^ 3 := by
        push_cast; rfl
      calc ((T3.filter (fun t => D3 t = K)).card : ℝ)
          ≤ (K.divisors.card : ℝ) ^ 3 := by rw [← hcub_cast]; exact_mod_cast hcard_le
        _ ≤ (Cd * (K : ℝ) ^ (ε / 12)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hCd K hK1) 3
        _ ≤ (Cd * ((4 : ℝ) ^ (ε / 12) * (P : ℝ) ^ (ε / 3))) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hrpow hCd_pos.le) 3
        _ = Cd ^ 3 * ((4 : ℝ) ^ (ε / 12)) ^ 3 * ((P : ℝ) ^ (ε / 3)) ^ 3 := by ring
        _ = Cd ^ 3 * (4 : ℝ) ^ (ε / 4) * (P : ℝ) ^ ε := by
            rw [← Real.rpow_natCast ((4 : ℝ) ^ (ε / 12)) 3, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((P : ℝ) ^ (ε / 3)) 3, ← Real.rpow_mul hP_pos.le]
            congr 2 <;> ring
  have hterm2 : 1024 * (P : ℝ) ^ 4 *
      (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 8 * (∑ t ∈ T3, e (α * (D3 t : ℝ))).re) ≤
      (1024 * Cd ^ 3 * (4 : ℝ) ^ (ε / 4)) * (P : ℝ) ^ (12 + ε) := by
    have hmul := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 1024 * (P : ℝ) ^ 4)
    refine hmul.trans_eq ?_
    have hsplit : (P : ℝ) ^ (12 + ε) = (P : ℝ) ^ 12 * (P : ℝ) ^ ε := by
      rw [Real.rpow_add hP_pos, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hsplit]; ring
  calc (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 16)
      ≤ 712 * (P : ℝ) ^ 7 * (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 8) +
        1024 * (P : ℝ) ^ 4 *
          (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 8 * (∑ t ∈ T3, e (α * (D3 t : ℝ))).re) := hint_le
    _ ≤ 712 * C3 * (P : ℝ) ^ (12 + ε) +
        (1024 * Cd ^ 3 * (4 : ℝ) ^ (ε / 4)) * (P : ℝ) ^ (12 + ε) := by linarith
    _ = C4 * (P : ℝ) ^ (12 + ε) := by dsimp only [C4]; ring

/-- Integral of a 1-periodic continuous function over `[0, k]` is `k` times its integral over `[0, 1]`. -/
lemma integral_periodic_zero_nat {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_per : Function.Periodic g 1)
    (k : ℕ) :
    (∫ u in (0 : ℝ)..(k : ℝ), g u) = (k : ℝ) * ∫ u in (0 : ℝ)..1, g u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (0 : ℝ) (k : ℝ))
      (hg_cont.intervalIntegrable (μ := volume) (k : ℝ) ((k + 1 : ℕ) : ℝ))
    have hstep : (∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), g u) = ∫ u in (0 : ℝ)..1, g u := by
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      have hshift : (∫ u in (0 : ℝ)..1, g (u + (k : ℝ))) =
          ∫ u in ((0 : ℝ) + (k : ℝ))..(1 + (k : ℝ)), g u :=
        intervalIntegral.integral_comp_add_right g (k : ℝ)
      rw [zero_add, add_comm 1 (k : ℝ)] at hshift
      rw [← hshift]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simpa [add_comm] using hg_per.nat_mul k u
    rw [← h1, ih, hstep]
    push_cast; ring

/-- Scaling invariance for `L^16` norm of `weylSum`: for `c : ℤ`, `c ≠ 0`,
`∫_0^1 ‖weylSum P (c * α)‖^16 dα = ∫_0^1 ‖weylSum P α‖^16 dα`. -/
lemma integral_weylSum_mul_pow16 (P : ℕ) (c : ℤ) (hc : c ≠ 0) :
    (∫ α in (0 : ℝ)..1, ‖weylSum P ((c : ℝ) * α)‖ ^ 16) =
      ∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 16 := by
  have hneg : ∀ α : ℝ, ‖weylSum P (-α)‖ = ‖weylSum P α‖ := by
    intro α
    have : weylSum P (-α) = starRingEnd ℂ (weylSum P α) := by
      unfold weylSum
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← e_neg]; congr 1; ring
    rw [this, RCLike.norm_conj]
  have habs_eq : ∀ α : ℝ, ‖weylSum P ((c : ℝ) * α)‖ = ‖weylSum P ((c.natAbs : ℝ) * α)‖ := by
    intro α
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · have hc_eq : (c : ℝ) = -(c.natAbs : ℝ) := by
        have h1 : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos hlt.le
        have h2 := congrArg (Int.cast (R := ℝ)) h1
        simp only [Int.cast_natCast, Int.cast_neg] at h2
        linarith
      rw [hc_eq, neg_mul, hneg]
    · have hc_eq : (c : ℝ) = (c.natAbs : ℝ) := by
        have h1 : (c.natAbs : ℤ) = c := Int.ofNat_natAbs_of_nonneg hgt.le
        have h2 := congrArg (Int.cast (R := ℝ)) h1
        simp only [Int.cast_natCast] at h2
        exact h2.symm
      rw [hc_eq]
  simp_rw [habs_eq]
  set k := c.natAbs
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hc)
  let g : ℝ → ℝ := fun α => ‖weylSum P α‖ ^ 16
  have hg_cont : Continuous g := (continuous_weylSum P).norm.pow 16
  have hg_per : Function.Periodic g 1 := by
    intro α; dsimp only [g]; rw [weylSum_periodic P α]
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := (k : ℝ)) g
  simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
  change (∫ α in (0 : ℝ)..1, g ((k : ℝ) * α)) = ∫ α in (0 : ℝ)..1, g α
  rw [hcomp hk_ne, integral_periodic_zero_nat hg_cont hg_per k]
  field_simp [hk_ne]

/-! ### Section 5: Major/minor arc partition, Dirichlet approximation, and minor arcs bound -/

/-- Major arc parameter `Q(P) = ⌊P^(1/10)⌋₊`. -/
noncomputable def QParam (P : ℕ) : ℕ := ⌊(P : ℝ) ^ ((1 : ℝ) / 10)⌋₊

lemma QParam_le_rpow (P : ℕ) : (QParam P : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 10) :=
  Nat.floor_le (by positivity)

lemma rpow_sub_one_lt_QParam (P : ℕ) : (P : ℝ) ^ ((1 : ℝ) / 10) - 1 < (QParam P : ℝ) := by
  have := Nat.lt_floor_add_one ((P : ℝ) ^ ((1 : ℝ) / 10))
  unfold QParam
  linarith

lemma QParam_ge_half_rpow {P : ℕ} (hP : 1024 ≤ P) :
    (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 10) ≤ (QParam P : ℝ) := by
  have h2 : (2 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 10) := by
    have h1024 : ((2 : ℝ) ^ (10 : ℕ)) ≤ (P : ℝ) := by
      have : (1024 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
      linarith [show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num]
    calc (2 : ℝ) = ((2 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) h1024 (by norm_num)
  linarith [rpow_sub_one_lt_QParam P]

lemma QParam_pos {P : ℕ} (hP : 1 ≤ P) : 1 ≤ QParam P := by
  have h1 : (1 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 10) :=
    Real.one_le_rpow (by exact_mod_cast hP) (by norm_num)
  exact Nat.le_floor (by simpa using h1)

lemma QParam_le_self {P : ℕ} (hP : 1 ≤ P) : QParam P ≤ P := by
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have h1 : (P : ℝ) ^ ((1 : ℝ) / 10) ≤ (P : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  rw [Real.rpow_one] at h1
  exact_mod_cast (QParam_le_rpow P).trans h1

lemma two_mul_QParam_cube_lt {P : ℕ} (hP : 2 ≤ P) :
    2 * (QParam P : ℝ) ^ 3 < (P : ℝ) ^ 4 := by
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hQ3 : (QParam P : ℝ) ^ 3 ≤ (P : ℝ) := by
    calc (QParam P : ℝ) ^ (3 : ℕ)
        ≤ ((P : ℝ) ^ ((1 : ℝ) / 10)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (QParam_le_rpow P) 3
      _ = (P : ℝ) ^ ((3 : ℝ) / 10) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (P : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      _ = (P : ℝ) := Real.rpow_one _
  have hP4 : 2 * (P : ℝ) < (P : ℝ) ^ 4 := by
    have hP2' : (4 : ℝ) ≤ (P : ℝ) ^ 2 := by nlinarith
    have hP3' : (8 : ℝ) ≤ (P : ℝ) ^ 3 := by nlinarith
    nlinarith
  linarith

/-- Single major arc around `a / q` of half-width `Q(P) / P^4`. -/
noncomputable def majorArc (P q : ℕ) (a : ℤ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - (QParam P : ℝ) / (P : ℝ) ^ 4)
          ((a : ℝ) / (q : ℝ) + (QParam P : ℝ) / (P : ℝ) ^ 4)

/-- Finite index set of reduced fractions `(q, a)` with `1 ≤ q ≤ Q(P)` and `1 ≤ a ≤ q`. -/
noncomputable def majorIndex (P : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (QParam P)).biUnion fun q =>
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))

lemma mem_majorIndex {P : ℕ} {p : ℕ × ℕ} :
    p ∈ majorIndex P ↔ 1 ≤ p.1 ∧ p.1 ≤ QParam P ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ Nat.Coprime p.2 p.1 := by
  simp only [majorIndex, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, a, ⟨⟨ha1, ha2⟩, hcop⟩, heq⟩
    rcases p with ⟨p1, p2⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hq1, hq2, ha1, ha2, hcop⟩
  · rintro ⟨hp1, hp2, ha1, ha2, hcop⟩
    exact ⟨p.1, ⟨hp1, hp2⟩, p.2, ⟨⟨ha1, ha2⟩, hcop⟩, rfl⟩

/-- Union of major arcs. -/
noncomputable def majorArcs (P : ℕ) : Set ℝ :=
  ⋃ p ∈ majorIndex P, majorArc P p.1 (p.2 : ℤ)

/-- Shifted fundamental domain `(Q/P^4, 1 + Q/P^4]` of length 1. -/
noncomputable def fundDomain (P : ℕ) : Set ℝ :=
  Set.Ioc ((QParam P : ℝ) / (P : ℝ) ^ 4) (1 + (QParam P : ℝ) / (P : ℝ) ^ 4)

/-- Minor arcs `𝔪 = fundDomain P \ majorArcs P`. -/
noncomputable def minorArcs (P : ℕ) : Set ℝ :=
  fundDomain P \ majorArcs P

lemma measurableSet_majorArc (P q : ℕ) (a : ℤ) : MeasurableSet (majorArc P q a) :=
  measurableSet_Icc

lemma measurableSet_majorArcs (P : ℕ) : MeasurableSet (majorArcs P) :=
  Finset.measurableSet_biUnion _ fun p _ => measurableSet_majorArc P p.1 p.2

lemma measurableSet_fundDomain (P : ℕ) : MeasurableSet (fundDomain P) :=
  measurableSet_Ioc

lemma measurableSet_minorArcs (P : ℕ) : MeasurableSet (minorArcs P) :=
  (measurableSet_fundDomain P).diff (measurableSet_majorArcs P)

lemma majorArc_subset_fundDomain {P : ℕ} (hP : 2 ≤ P) {p : ℕ × ℕ} (hp : p ∈ majorIndex P) :
    majorArc P p.1 (p.2 : ℤ) ⊆ fundDomain P := by
  rw [mem_majorIndex] at hp
  rcases hp with ⟨hq1, hqQ, ha1, haq, _⟩
  intro α hα
  rw [majorArc, Set.mem_Icc] at hα
  rw [fundDomain, Set.mem_Ioc]
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hq_pos : (0 : ℝ) < p.1 := by exact_mod_cast hq1
  have hQ_pos : (0 : ℝ) < QParam P := by exact_mod_cast QParam_pos (by omega)
  have hQ1 : (1 : ℝ) ≤ QParam P := by exact_mod_cast QParam_pos (by omega)
  have h2Q3 : 2 * (QParam P : ℝ) ^ 3 < (P : ℝ) ^ 4 := two_mul_QParam_cube_lt hP
  have h2Q2 : 2 * (QParam P : ℝ) ^ 2 < (P : ℝ) ^ 4 := by
    have : (QParam P : ℝ) ^ 2 ≤ (QParam P : ℝ) ^ 3 := by nlinarith
    linarith
  have haq_le : ((p.2 : ℤ) : ℝ) / (p.1 : ℝ) ≤ 1 := by
    rw [div_le_one hq_pos]; exact_mod_cast haq
  have haq_ge : 1 / (QParam P : ℝ) ≤ ((p.2 : ℤ) : ℝ) / (p.1 : ℝ) := by
    rw [div_le_div_iff₀ hQ_pos hq_pos]
    have h1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast ha1
    have h2 : (p.1 : ℝ) ≤ (QParam P : ℝ) := by exact_mod_cast hqQ
    have : (1 : ℝ) * (p.1 : ℝ) ≤ ((p.2 : ℤ) : ℝ) * (QParam P : ℝ) := by
      push_cast; nlinarith
    exact this
  have hgap : 2 * (QParam P : ℝ) / (P : ℝ) ^ 4 < 1 / (QParam P : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hQ_pos]
    linarith
  have h2Q : 2 * (QParam P : ℝ) / (P : ℝ) ^ 4 =
      (QParam P : ℝ) / (P : ℝ) ^ 4 + (QParam P : ℝ) / (P : ℝ) ^ 4 := by ring
  constructor
  · linarith
  · linarith

lemma majorArcs_subset_fundDomain {P : ℕ} (hP : 2 ≤ P) : majorArcs P ⊆ fundDomain P := by
  intro α hα
  simp only [majorArcs, Set.mem_iUnion] at hα
  rcases hα with ⟨p, hp, hmem⟩
  exact majorArc_subset_fundDomain hP hp hmem

lemma majorArcs_pairwiseDisjoint {P : ℕ} (hP : 2 ≤ P) :
    (majorIndex P : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => majorArc P p.1 (p.2 : ℤ)) := by
  intro p1 hp1 p2 hp2 hne
  rw [Finset.mem_coe, mem_majorIndex] at hp1 hp2
  change Disjoint (majorArc P p1.1 (p1.2 : ℤ)) (majorArc P p2.1 (p2.2 : ℤ))
  rw [Set.disjoint_left]
  intro α hα1 hα2
  rw [majorArc, Set.mem_Icc] at hα1 hα2
  have hq1_pos : (0 : ℝ) < p1.1 := by exact_mod_cast hp1.1
  have hq2_pos : (0 : ℝ) < p2.1 := by exact_mod_cast hp2.1
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hQ_pos : (0 : ℝ) < QParam P := by exact_mod_cast QParam_pos (by omega)
  -- The two reduced fractions are distinct
  have hfrac_ne : ((p1.2 : ℤ) : ℝ) / (p1.1 : ℝ) ≠ ((p2.2 : ℤ) : ℝ) / (p2.1 : ℝ) := by
    intro heq
    have hmulR : (p1.2 : ℝ) * (p2.1 : ℝ) = (p2.2 : ℝ) * (p1.1 : ℝ) := by
      have := (div_eq_div_iff hq1_pos.ne' hq2_pos.ne').mp heq
      push_cast at this; exact this
    have hmulN : p1.2 * p2.1 = p2.2 * p1.1 := by exact_mod_cast hmulR
    have hd1 : p1.1 ∣ p2.1 := hp1.2.2.2.2.symm.dvd_of_dvd_mul_left ⟨p2.2, by linarith⟩
    have hd2 : p2.1 ∣ p1.1 := hp2.2.2.2.2.symm.dvd_of_dvd_mul_left ⟨p1.2, by linarith⟩
    have hqeq : p1.1 = p2.1 := Nat.dvd_antisymm hd1 hd2
    have haeq : p1.2 = p2.2 := by
      have : p1.2 * p1.1 = p2.2 * p1.1 := by rw [← hqeq] at hmulN; exact hmulN
      exact Nat.eq_of_mul_eq_mul_right hp1.1 this
    exact hne (Prod.ext hqeq haeq)
  have hdiff_ge : 1 / ((QParam P : ℝ) ^ 2) ≤
      |((p1.2 : ℤ) : ℝ) / (p1.1 : ℝ) - ((p2.2 : ℤ) : ℝ) / (p2.1 : ℝ)| := by
    have hnum_ne : (p1.2 : ℤ) * (p2.1 : ℤ) - (p2.2 : ℤ) * (p1.1 : ℤ) ≠ 0 := by
      intro h0
      apply hfrac_ne
      rw [div_eq_div_iff hq1_pos.ne' hq2_pos.ne']
      have : ((p1.2 : ℤ) : ℝ) * (p2.1 : ℝ) - ((p2.2 : ℤ) : ℝ) * (p1.1 : ℝ) = 0 := by
        exact_mod_cast h0
      linarith
    have hnum_ge : (1 : ℝ) ≤ |((p1.2 : ℤ) : ℝ) * (p2.1 : ℝ) - ((p2.2 : ℤ) : ℝ) * (p1.1 : ℝ)| := by
      have hz : (1 : ℤ) ≤ |(p1.2 : ℤ) * (p2.1 : ℤ) - (p2.2 : ℤ) * (p1.1 : ℤ)| := by
        rcases lt_or_gt_of_ne hnum_ne with hlt | hgt
        · rw [abs_of_neg hlt]; omega
        · rw [abs_of_pos hgt]; omega
      exact_mod_cast hz
    have hsub : ((p1.2 : ℤ) : ℝ) / (p1.1 : ℝ) - ((p2.2 : ℤ) : ℝ) / (p2.1 : ℝ) =
        (((p1.2 : ℤ) : ℝ) * (p2.1 : ℝ) - ((p2.2 : ℤ) : ℝ) * (p1.1 : ℝ)) /
          ((p1.1 : ℝ) * (p2.1 : ℝ)) := by
      field_simp [hq1_pos.ne', hq2_pos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
    have hden_le : (p1.1 : ℝ) * (p2.1 : ℝ) ≤ (QParam P : ℝ) ^ 2 := by
      have h1 : (p1.1 : ℝ) ≤ (QParam P : ℝ) := by exact_mod_cast hp1.2.1
      have h2 : (p2.1 : ℝ) ≤ (QParam P : ℝ) := by exact_mod_cast hp2.2.1
      nlinarith
    calc 1 / (QParam P : ℝ) ^ 2
        ≤ 1 / ((p1.1 : ℝ) * (p2.1 : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hq1_pos hq2_pos) hden_le
      _ ≤ |((p1.2 : ℤ) : ℝ) * (p2.1 : ℝ) - ((p2.2 : ℤ) : ℝ) * (p1.1 : ℝ)| /
            ((p1.1 : ℝ) * (p2.1 : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ge (mul_pos hq1_pos hq2_pos).le
  have hdiff_le : |((p1.2 : ℤ) : ℝ) / (p1.1 : ℝ) - ((p2.2 : ℤ) : ℝ) / (p2.1 : ℝ)| ≤
      2 * (QParam P : ℝ) / (P : ℝ) ^ 4 := by
    have h2Q : 2 * (QParam P : ℝ) / (P : ℝ) ^ 4 =
        (QParam P : ℝ) / (P : ℝ) ^ 4 + (QParam P : ℝ) / (P : ℝ) ^ 4 := by ring
    rw [abs_le]
    constructor <;> linarith [hα1.1, hα1.2, hα2.1, hα2.2]
  have h2Q3 := two_mul_QParam_cube_lt hP
  have hstrict : 2 * (QParam P : ℝ) / (P : ℝ) ^ 4 < 1 / (QParam P : ℝ) ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- Elementary Dirichlet approximation theorem via pigeonhole principle. -/
lemma dirichlet_approx (α : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ q ≤ M ∧ Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  let f : Fin (M + 1) → Fin M := fun j =>
    ⟨⌊(M : ℝ) * Int.fract ((j.val : ℝ) * α)⌋₊, by
      have hlt : (M : ℝ) * Int.fract ((j.val : ℝ) * α) < (M : ℝ) := by
        have := Int.fract_lt_one ((j.val : ℝ) * α)
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hM_pos.le (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨j1, j2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair : ∃ i1 i2 : Fin (M + 1), i1.val < i2.val ∧ f i1 = f i2 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j1, j2, hlt, heq⟩
    · exact ⟨j2, j1, hgt, heq.symm⟩
  obtain ⟨i1, i2, hilt, hfeq⟩ := hpair
  set q0 : ℕ := i2.val - i1.val
  have hq0_pos : 1 ≤ q0 := by omega
  have hq0_le : q0 ≤ M := by omega
  set a0 : ℤ := ⌊(i2.val : ℝ) * α⌋ - ⌊(i1.val : ℝ) * α⌋
  have hval_eq : ⌊(M : ℝ) * Int.fract ((i1.val : ℝ) * α)⌋₊ =
      ⌊(M : ℝ) * Int.fract ((i2.val : ℝ) * α)⌋₊ := congrArg Fin.val hfeq
  have hdiff_fract : |Int.fract ((i2.val : ℝ) * α) - Int.fract ((i1.val : ℝ) * α)| ≤ 1 / (M : ℝ) := by
    set x1 := (M : ℝ) * Int.fract ((i1.val : ℝ) * α)
    set x2 := (M : ℝ) * Int.fract ((i2.val : ℝ) * α)
    have hx1_nn : 0 ≤ x1 := mul_nonneg hM_pos.le (Int.fract_nonneg _)
    have hx2_nn : 0 ≤ x2 := mul_nonneg hM_pos.le (Int.fract_nonneg _)
    have h1a : (⌊x1⌋₊ : ℝ) ≤ x1 := Nat.floor_le hx1_nn
    have h1b : x1 < (⌊x1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x1
    have h2a : (⌊x2⌋₊ : ℝ) ≤ x2 := Nat.floor_le hx2_nn
    have h2b : x2 < (⌊x2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x2
    have hfl : (⌊x1⌋₊ : ℝ) = (⌊x2⌋₊ : ℝ) := by exact_mod_cast hval_eq
    have hMx : |x2 - x1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hfactor : x2 - x1 = (M : ℝ) * (Int.fract ((i2.val : ℝ) * α) - Int.fract ((i1.val : ℝ) * α)) := by
      dsimp only [x1, x2]; ring
    rw [hfactor, abs_mul, abs_of_pos hM_pos] at hMx
    rw [le_div_iff₀ hM_pos]
    linarith
  have hlin : (q0 : ℝ) * α - (a0 : ℝ) =
      Int.fract ((i2.val : ℝ) * α) - Int.fract ((i1.val : ℝ) * α) := by
    have hq0_cast : (q0 : ℝ) = (i2.val : ℝ) - (i1.val : ℝ) :=
      Nat.cast_sub hilt.le
    have ha0_cast : (a0 : ℝ) = (⌊(i2.val : ℝ) * α⌋ : ℝ) - (⌊(i1.val : ℝ) * α⌋ : ℝ) := by
      dsimp only [a0]; push_cast; rfl
    rw [hq0_cast, ha0_cast, Int.fract, Int.fract]
    ring
  -- Reduce (a0, q0) by g = Int.gcd a0 q0
  set g : ℕ := Int.gcd a0 q0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a0.natAbs (by omega)
  have hgdvd_q0 : g ∣ q0 := Nat.gcd_dvd_right a0.natAbs q0
  have hgdvd_a0 : (g : ℤ) ∣ a0 := Int.gcd_dvd_left a0 q0
  set q : ℕ := q0 / g
  set a : ℤ := a0 / (g : ℤ)
  have hq0_eq : q0 = g * q := (Nat.mul_div_cancel' hgdvd_q0).symm
  have ha0_eq : a0 = (g : ℤ) * a := (Int.mul_ediv_cancel' hgdvd_a0).symm
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · rw [h0, mul_zero] at hq0_eq; omega
    · exact hpos
  have hq_le : q ≤ M := (Nat.div_le_self q0 g).trans hq0_le
  have hcop : Int.gcd a q = 1 := by
    have hna : a.natAbs = a0.natAbs / g := by
      have h1 : a0.natAbs = g * a.natAbs := by
        have := congrArg Int.natAbs ha0_eq
        simpa [Int.natAbs_mul] using this
      rw [h1, Nat.mul_div_cancel_left _ hg_pos]
    change Nat.gcd a.natAbs q = 1
    rw [hna]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨q, a, hq_pos, hq_le, hcop, ?_⟩
  have hq_rpos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hq0_rpos : (0 : ℝ) < q0 := by exact_mod_cast hq0_pos
  have hg_rpos : (0 : ℝ) < g := by exact_mod_cast hg_pos
  have hfrac_eq : (a : ℝ) / (q : ℝ) = (a0 : ℝ) / (q0 : ℝ) := by
    have h1 : (q0 : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq0_eq
    have h2 : (a0 : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha0_eq
    rw [h1, h2, mul_div_mul_left _ _ hg_rpos.ne']
  rw [hfrac_eq]
  have hsub_eq : α - (a0 : ℝ) / (q0 : ℝ) = ((q0 : ℝ) * α - (a0 : ℝ)) / (q0 : ℝ) := by
    field_simp [hq0_rpos.ne']
  rw [hsub_eq, abs_div, abs_of_pos hq0_rpos, hlin]
  calc |Int.fract ((i2.val : ℝ) * α) - Int.fract ((i1.val : ℝ) * α)| / (q0 : ℝ)
      ≤ (1 / (M : ℝ)) / (q0 : ℝ) := div_le_div_of_nonneg_right hdiff_fract hq0_rpos.le
    _ = 1 / ((q0 : ℝ) * (M : ℝ)) := by field_simp [hq0_rpos.ne', hM_pos.ne']
    _ ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
        refine one_div_le_one_div_of_le (mul_pos hq_rpos hM_pos) ?_
        have hqle : (q : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast Nat.div_le_self q0 g
        exact mul_le_mul_of_nonneg_right hqle hM_pos.le

/-- Pointwise Weyl saving on the minor arcs: for `P ≥ 1024` and `α ∈ minorArcs P`,
`‖weylSum P α‖ ≤ C * P^(1 - 99/8000)`. -/
lemma norm_weylSum_minorArcs_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ), 1024 ≤ P → ∀ α ∈ minorArcs P,
      ‖weylSum P α‖ ≤ C * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000) := by
  obtain ⟨Cw, hCw_pos, hCw⟩ := weyl_inequality_4 ((1 : ℝ) / 1000) (by norm_num)
  refine ⟨(8 * Cw) ^ ((1 : ℝ) / 8), by positivity, fun P hP α hα => ?_⟩
  have hP1 : 1 ≤ P := by omega
  have hP2 : 2 ≤ P := by omega
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP1
  have hQ_posN : 1 ≤ QParam P := QParam_pos hP1
  have hQ_pos : (0 : ℝ) < QParam P := by exact_mod_cast hQ_posN
  have hQ_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 10) ≤ (QParam P : ℝ) := QParam_ge_half_rpow hP
  have hQ_ge2 : 2 ≤ QParam P := by
    have h2 : (2 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 10) := by
      have h1024 : ((2 : ℝ) ^ (10 : ℕ)) ≤ (P : ℝ) := by
        have : (1024 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
        linarith [show (2 : ℝ) ^ (10 : ℕ) = 1024 by norm_num]
      calc (2 : ℝ) = ((2 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (P : ℝ) ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) h1024 (by norm_num)
    exact Nat.le_floor h2
  -- Apply Dirichlet approximation with M = ⌈P^4 / Q⌉₊
  set M : ℕ := ⌈(P : ℝ) ^ 4 / (QParam P : ℝ)⌉₊
  have hratio_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ 4 / (QParam P : ℝ) := by
    rw [one_le_div hQ_pos]
    have h2Q3 := two_mul_QParam_cube_lt hP2
    have hQ1 : (1 : ℝ) ≤ (QParam P : ℝ) := by exact_mod_cast hQ_posN
    have hQ2 : (QParam P : ℝ) ≤ (QParam P : ℝ) ^ 2 := by nlinarith
    have hQ3 : (QParam P : ℝ) ^ 2 ≤ (QParam P : ℝ) ^ 3 := by nlinarith
    linarith
  have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_ceil ((P : ℝ) ^ 4 / (QParam P : ℝ))
    rw [show ⌈(P : ℝ) ^ 4 / (QParam P : ℝ)⌉₊ = 0 from h0, Nat.cast_zero] at this
    linarith)
  have hM_ge : (P : ℝ) ^ 4 / (QParam P : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ 2 * ((P : ℝ) ^ 4 / (QParam P : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ 4 / (QParam P : ℝ))
    linarith
  obtain ⟨q, a, hq1, hqM, hcop, happrox⟩ := dirichlet_approx α M hM_pos
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hM_rpos : (0 : ℝ) < M := by exact_mod_cast hM_pos
  -- Show q > QParam P (otherwise α ∈ majorArcs P)
  have hq_gt : QParam P < q := by
    by_contra hle
    push Not at hle
    have hclose : |α - (a : ℝ) / (q : ℝ)| ≤ (QParam P : ℝ) / (P : ℝ) ^ 4 := by
      calc |α - (a : ℝ) / (q : ℝ)|
          ≤ 1 / ((q : ℝ) * (M : ℝ)) := happrox
        _ ≤ 1 / (M : ℝ) := by
            refine one_div_le_one_div_of_le hM_rpos ?_
            have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
            nlinarith
        _ ≤ (QParam P : ℝ) / (P : ℝ) ^ 4 := by
            rw [div_le_div_iff₀ hM_rpos (by positivity)]
            have := (div_le_iff₀ hQ_pos).mp hM_ge
            linarith
    have hfd : α ∈ fundDomain P := hα.1
    rw [fundDomain, Set.mem_Ioc] at hfd
    have ha_pos : 0 < a := by
      have h1 : (0 : ℝ) < (a : ℝ) / (q : ℝ) := by
        have := (abs_le.mp hclose).2
        linarith
      have h2 : (0 : ℝ) < (a : ℝ) := (div_pos_iff_of_pos_right hq_pos).mp h1
      exact_mod_cast h2
    have ha_le_q : a ≤ (q : ℤ) := by
      by_contra hgt
      push Not at hgt
      have hage : (q : ℤ) + 1 ≤ a := by omega
      have hdiv_ge : 1 + 1 / (QParam P : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
        have h1 : 1 + 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
          rw [add_div' _ _ _ hq_pos.ne', one_mul]
          refine div_le_div_of_nonneg_right ?_ hq_pos.le
          exact_mod_cast hage
        have h2 : 1 / (QParam P : ℝ) ≤ 1 / (q : ℝ) :=
          one_div_le_one_div_of_le hq_pos (by exact_mod_cast hle)
        linarith
      have h2Q3 := two_mul_QParam_cube_lt hP2
      have hQ1 : (1 : ℝ) ≤ QParam P := by exact_mod_cast hQ_posN
      have h2Q2 : 2 * (QParam P : ℝ) ^ 2 < (P : ℝ) ^ 4 := by
        have : (QParam P : ℝ) ^ 2 ≤ (QParam P : ℝ) ^ 3 := by nlinarith
        linarith
      have hgap : 2 * (QParam P : ℝ) / (P : ℝ) ^ 4 < 1 / (QParam P : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hQ_pos]; linarith
      have h2Q : 2 * (QParam P : ℝ) / (P : ℝ) ^ 4 =
          (QParam P : ℝ) / (P : ℝ) ^ 4 + (QParam P : ℝ) / (P : ℝ) ^ 4 := by ring
      have := (abs_le.mp hclose).1
      linarith
    have hmem_idx : (q, a.toNat) ∈ majorIndex P := by
      rw [mem_majorIndex]
      refine ⟨hq1, hle, by omega, by omega, ?_⟩
      have hna : a.toNat = a.natAbs := by omega
      rw [hna]; exact hcop
    have hmem_arc : α ∈ majorArc P q ((a.toNat : ℕ) : ℤ) := by
      have ha_eq : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
      rw [ha_eq, majorArc, Set.mem_Icc]
      have := abs_le.mp hclose
      constructor <;> linarith
    exact hα.2 (Set.mem_iUnion.mpr ⟨(q, a.toNat), Set.mem_iUnion.mpr ⟨hmem_idx, hmem_arc⟩⟩)
  -- Check hypotheses of weyl_inequality_4: q ≤ P^4 and |α - a/q| ≤ 1/q^2
  have hqP4 : q ≤ P ^ 4 := by
    have hqR : (q : ℝ) ≤ (P : ℝ) ^ 4 := by
      have h1 : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hqM
      have h2 : (2 : ℝ) ≤ (QParam P : ℝ) := by exact_mod_cast hQ_ge2
      have h3 : 2 * ((P : ℝ) ^ 4 / (QParam P : ℝ)) ≤ (P : ℝ) ^ 4 := by
        rw [mul_div_assoc', div_le_iff₀ hQ_pos]
        have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
        nlinarith
      linarith
    exact_mod_cast hqR
  have happrox2 : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
    refine happrox.trans ?_
    rw [sq]
    refine one_div_le_one_div_of_le (mul_pos hq_pos hq_pos) ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hqM) hq_pos.le
  have hweyl := hCw P q a α hP1 hq1 hqP4 hcop happrox2
  -- Bound (1/q + 1/P + q/P^4) ≤ 8 * P^(-1/10)
  have hbrack : 1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ 4 ≤
      8 * (P : ℝ) ^ (-(1 : ℝ) / 10) := by
    have h1 : 1 / (q : ℝ) ≤ 1 / (QParam P : ℝ) :=
      one_div_le_one_div_of_le hQ_pos (by exact_mod_cast hq_gt.le)
    have h2 : 1 / (P : ℝ) ≤ 1 / (QParam P : ℝ) :=
      one_div_le_one_div_of_le hQ_pos (by exact_mod_cast QParam_le_self hP1)
    have h3 : (q : ℝ) / (P : ℝ) ^ 4 ≤ 2 / (QParam P : ℝ) := by
      have hqR : (q : ℝ) ≤ 2 * ((P : ℝ) ^ 4 / (QParam P : ℝ)) :=
        (by exact_mod_cast hqM : (q : ℝ) ≤ (M : ℝ)).trans hM_le
      calc (q : ℝ) / (P : ℝ) ^ 4
          ≤ (2 * ((P : ℝ) ^ 4 / (QParam P : ℝ))) / (P : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right hqR (by positivity)
        _ = 2 / (QParam P : ℝ) := by field_simp [hP_pos.ne', hQ_pos.ne']
    have h4 : 4 / (QParam P : ℝ) ≤ 8 * (P : ℝ) ^ (-(1 : ℝ) / 10) := by
      have hinv : 1 / (QParam P : ℝ) ≤ 2 / (P : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [div_le_div_iff₀ hQ_pos (by positivity)]
        linarith
      have hrneg : (P : ℝ) ^ (-(1 : ℝ) / 10) = 1 / (P : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring, Real.rpow_neg hP_pos.le, ← one_div]
      rw [hrneg]
      linarith [show 4 / (QParam P : ℝ) = 4 * (1 / (QParam P : ℝ)) by ring,
                show 8 * (1 / (P : ℝ) ^ ((1 : ℝ) / 10)) = 4 * (2 / (P : ℝ) ^ ((1 : ℝ) / 10)) by ring]
    have hsumQ : 1 / (QParam P : ℝ) + 1 / (QParam P : ℝ) + 2 / (QParam P : ℝ) =
        4 / (QParam P : ℝ) := by ring
    linarith
  have hpow8 : ‖weylSum P α‖ ^ 8 ≤ (8 * Cw) * (P : ℝ) ^ ((8 : ℝ) - 99 / 1000) := by
    calc ‖weylSum P α‖ ^ 8
        ≤ Cw * (P : ℝ) ^ ((8 : ℝ) + 1 / 1000) *
            (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ 4) := hweyl
      _ ≤ Cw * (P : ℝ) ^ ((8 : ℝ) + 1 / 1000) * (8 * (P : ℝ) ^ (-(1 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_left hbrack (by positivity)
      _ = (8 * Cw) * ((P : ℝ) ^ ((8 : ℝ) + 1 / 1000) * (P : ℝ) ^ (-(1 : ℝ) / 10)) := by ring
      _ = (8 * Cw) * (P : ℝ) ^ ((8 : ℝ) - 99 / 1000) := by
          rw [← Real.rpow_add hP_pos]; congr 2; norm_num
  have hr : ‖weylSum P α‖ = (‖weylSum P α‖ ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  rw [hr]
  calc (‖weylSum P α‖ ^ (8 : ℕ)) ^ ((1 : ℝ) / 8)
      ≤ ((8 * Cw) * (P : ℝ) ^ ((8 : ℝ) - 99 / 1000)) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) hpow8 (by norm_num)
    _ = (8 * Cw) ^ ((1 : ℝ) / 8) * ((P : ℝ) ^ ((8 : ℝ) - 99 / 1000)) ^ ((1 : ℝ) / 8) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = (8 * Cw) ^ ((1 : ℝ) / 8) * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000) := by
        rw [← Real.rpow_mul hP_pos.le]; congr 2; norm_num

/-- AM-GM bound for a 16-fold product of nonnegative reals. -/
lemma prod_16_le_avg_pow16 {ι : Type*} (s : Finset ι) (hs : s.card = 16) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ≤ (1 / 16 : ℝ) * ∑ i ∈ s, f i ^ 16 := by
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => (1 / 16 : ℝ))
    (fun i => f i ^ (16 : ℕ)) (fun _ _ => by norm_num)
    (by simp [hs]) (fun i hi => pow_nonneg (hf i hi) 16)
  have hlhs : (∏ i ∈ s, (f i ^ (16 : ℕ)) ^ ((1 : ℝ) / 16)) = ∏ i ∈ s, f i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i hi)]; norm_num
  rw [hlhs, ← Finset.mul_sum] at h
  exact h

/-- Total minor arcs bound: for `n > 0` and `P ≥ 1024`,
`‖∫ α in minorArcs P, prodWeyl n P α‖ ≤ C * P^(13 - 1/100)`. -/
lemma minor_arcs_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n → 1024 ≤ P →
      ‖∫ α in minorArcs P, prodWeyl n P α‖ ≤ C * (P : ℝ) ^ ((13 : ℝ) - 1 / 100) := by
  obtain ⟨Cmin, hCmin_pos, hCmin⟩ := norm_weylSum_minorArcs_le
  obtain ⟨Chua, hChua_pos, hChua⟩ := hua_4 ((1 : ℝ) / 1000) (by norm_num)
  refine ⟨Cmin * Chua, by positivity, fun n P hn hP => ?_⟩
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP1
  have hP_ge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  -- Step 1: norm_integral_le_integral_norm
  have h1 : ‖∫ α in minorArcs P, prodWeyl n P α‖ ≤ ∫ α in minorArcs P, ‖prodWeyl n P α‖ :=
    norm_integral_le_integral_norm _
  -- Step 2: pointwise bound on minorArcs P via AM-GM on the 16 non-zero indices
  let S16 : Finset (Fin 17) := Finset.univ.erase (0 : Fin 17)
  have hS16_card : S16.card = 16 := by simp [S16]
  have hpoint : ∀ α ∈ minorArcs P,
      ‖prodWeyl n P α‖ ≤
        (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) *
          ((1 / 16 : ℝ) * ∑ j ∈ S16, ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16) := by
    intro α hα
    have hprod : ‖prodWeyl n P α‖ =
        ‖weylSum P α‖ * ∏ j ∈ S16, ‖weylSum P ((coeff n j : ℝ) * α)‖ := by
      unfold prodWeyl
      rw [norm_prod, ← Finset.mul_prod_erase Finset.univ
        (fun j : Fin 17 => ‖weylSum P ((coeff n j : ℝ) * α)‖) (Finset.mem_univ (0 : Fin 17))]
      simp [coeff_zero, S16]
    rw [hprod]
    have h0 := hCmin P hP α hα
    have hamgm := prod_16_le_avg_pow16 S16 hS16_card
      (fun j => ‖weylSum P ((coeff n j : ℝ) * α)‖) (fun _ _ => norm_nonneg _)
    exact mul_le_mul h0 hamgm (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  -- Step 3: integrate over minorArcs P ⊆ fundDomain P
  have hint_prod : IntegrableOn (fun α : ℝ => ‖prodWeyl n P α‖) (minorArcs P) volume := by
    have hsub : minorArcs P ⊆ Set.Icc ((QParam P : ℝ) / (P : ℝ) ^ 4) (1 + (QParam P : ℝ) / (P : ℝ) ^ 4) :=
      Set.sdiff_subset.trans Set.Ioc_subset_Icc_self
    exact (((continuous_prodWeyl n P).norm.continuousOn).integrableOn_Icc).mono_set hsub
  have hcont_rhs : Continuous (fun α : ℝ =>
      (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) *
        ((1 / 16 : ℝ) * ∑ j ∈ S16, ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16)) := by
    refine continuous_const.mul (continuous_const.mul (continuous_finsetSum S16 fun j _ => ?_))
    exact ((continuous_weylSum P).comp (continuous_const.mul continuous_id)).norm.pow 16
  have hint_rhs_fd : IntegrableOn (fun α : ℝ =>
      (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) *
        ((1 / 16 : ℝ) * ∑ j ∈ S16, ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16)) (fundDomain P) volume :=
    (hcont_rhs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_rhs_min : IntegrableOn (fun α : ℝ =>
      (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) *
        ((1 / 16 : ℝ) * ∑ j ∈ S16, ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16)) (minorArcs P) volume :=
    hint_rhs_fd.mono_set Set.sdiff_subset
  have h2 : (∫ α in minorArcs P, ‖prodWeyl n P α‖) ≤
      ∫ α in fundDomain P,
        (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) *
          ((1 / 16 : ℝ) * ∑ j ∈ S16, ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16) := by
    have h2a : (∫ α in minorArcs P, ‖prodWeyl n P α‖) ≤
        ∫ α in minorArcs P,
          (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) *
            ((1 / 16 : ℝ) * ∑ j ∈ S16, ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16) :=
      setIntegral_mono_on hint_prod hint_rhs_min (measurableSet_minorArcs P) hpoint
    have h2b : (∫ α in minorArcs P,
          (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) *
            ((1 / 16 : ℝ) * ∑ j ∈ S16, ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16)) ≤
        ∫ α in fundDomain P,
          (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) *
            ((1 / 16 : ℝ) * ∑ j ∈ S16, ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16) :=
      setIntegral_mono_set hint_rhs_fd
        (Filter.Eventually.of_forall fun α => by
          refine mul_nonneg (by positivity) (mul_nonneg (by norm_num) ?_)
          exact Finset.sum_nonneg fun j _ => by positivity)
        (Filter.Eventually.of_forall Set.sdiff_subset)
    exact h2a.trans h2b
  -- Step 4: evaluate the integral over fundDomain P = Ioc δ (1 + δ) by periodicity + scaling + Hua
  set δ : ℝ := (QParam P : ℝ) / (P : ℝ) ^ 4
  have hδ_le : δ ≤ 1 + δ := by linarith
  have h3 : (∫ α in fundDomain P,
      (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) *
        ((1 / 16 : ℝ) * ∑ j ∈ S16, ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16)) =
      (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) * (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 16) := by
    rw [fundDomain, ← intervalIntegral.integral_of_le hδ_le,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum]
    · have heach : ∀ j ∈ S16,
          (∫ α in δ..(1 + δ), ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16) =
            ∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 16 := by
        intro j _
        let gj : ℝ → ℝ := fun α => ‖weylSum P ((coeff n j : ℝ) * α)‖ ^ 16
        have hgj_per : Function.Periodic gj 1 := by
          intro α
          dsimp only [gj]
          have : (coeff n j : ℝ) * (α + 1) = (coeff n j : ℝ) * α + (coeff n j : ℤ) := by ring
          rw [this]
          have hweyl_int : ∀ (x : ℝ) (k : ℤ), weylSum P (x + k) = weylSum P x := by
            intro x k
            unfold weylSum
            refine Finset.sum_congr rfl fun m _ => ?_
            have : (x + k) * (m : ℝ) ^ 4 = x * (m : ℝ) ^ 4 + ((k * (m : ℤ) ^ 4 : ℤ) : ℝ) := by
              push_cast; ring
            rw [this, e_add_int]
          rw [hweyl_int]
        have hshift := hgj_per.intervalIntegral_add_eq δ 0
        rw [zero_add, add_comm δ 1] at hshift
        exact hshift.trans (integral_weylSum_mul_pow16 P (coeff n j) (coeff_ne_zero hn j))
      rw [Finset.sum_congr rfl heach, Finset.sum_const, hS16_card, nsmul_eq_mul]
      ring
    · intro j _
      exact (((continuous_weylSum P).comp (continuous_const.mul continuous_id)).norm.pow 16).intervalIntegrable _ _
  have h4 : (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) * (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 16) ≤
      (Cmin * Chua) * (P : ℝ) ^ ((13 : ℝ) - 1 / 100) := by
    calc (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) * (∫ α in (0 : ℝ)..1, ‖weylSum P α‖ ^ 16)
        ≤ (Cmin * (P : ℝ) ^ ((1 : ℝ) - 99 / 8000)) * (Chua * (P : ℝ) ^ ((12 : ℝ) + 1 / 1000)) :=
          mul_le_mul_of_nonneg_left (hChua P hP1) (by positivity)
      _ = (Cmin * Chua) * ((P : ℝ) ^ ((1 : ℝ) - 99 / 8000) * (P : ℝ) ^ ((12 : ℝ) + 1 / 1000)) := by
          ring
      _ = (Cmin * Chua) * (P : ℝ) ^ ((13 : ℝ) - 91 / 8000) := by
          rw [← Real.rpow_add hP_pos]; congr 2; norm_num
      _ ≤ (Cmin * Chua) * (P : ℝ) ^ ((13 : ℝ) - 1 / 100) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  exact h1.trans (h2.trans (h3.le.trans h4))

/-! ### Section 6: Oscillatory integral `v0`, singular series, and major arcs asymptotic -/

/-- Lipschitz bound for `e`: `‖e x - e y‖ ≤ 2 * π * |x - y|`. -/
lemma norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add]
    congr 2; ring
  rw [hfac, norm_mul, norm_e, one_mul]
  set t := x - y
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt e ((2 * Real.pi * Complex.I) * e u) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * Complex.I) * (s : ℂ))
        (2 * Real.pi * Complex.I) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (2 * Real.pi * Complex.I)
    have h2 := h1.cexp
    have hf : (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) = e := rfl
    rw [hf] at h2
    refine h2.congr_deriv ?_
    unfold e; ring
  have hint : IntervalIntegrable (fun u : ℝ => (2 * Real.pi * Complex.I) * e u) volume 0 t :=
    (continuous_const.mul continuous_e).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [e_zero] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) t, ‖(2 * Real.pi * Complex.I) * e u‖ ≤ 2 * Real.pi := by
    intro u _
    rw [norm_mul, norm_e, mul_one, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Real.pi)
    (a := (0 : ℝ)) (b := t) (f := fun u => (2 * Real.pi * Complex.I) * e u) hbound
  simpa [sub_zero] using hle

/-- Normalized oscillatory integral `v0(γ) = ∫_0^1 e(γ t^4) dt`. -/
noncomputable def v0 (γ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, e (γ * t ^ 4)

/-- Scaled oscillatory integral `vInt(P, β) = ∫_0^P e(β t^4) dt`. -/
noncomputable def vInt (P : ℕ) (β : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(P : ℝ), e (β * t ^ 4)

lemma vInt_eq_mul_v0 (P : ℕ) (β : ℝ) :
    vInt P β = (P : ℂ) * v0 ((P : ℝ) ^ 4 * β) := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp [vInt, v0]
  · have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
    have hP_cne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP_ne
    have hcomp := intervalIntegral.integral_comp_mul_left
      (a := (0 : ℝ)) (b := 1) (c := (P : ℝ)) (fun u : ℝ => e (β * u ^ 4))
    simp only [mul_zero, mul_one, Complex.real_smul] at hcomp
    have harg : (fun t : ℝ => e (β * ((P : ℝ) * t) ^ 4)) =
        (fun t : ℝ => e (((P : ℝ) ^ 4 * β) * t ^ 4)) := by
      ext t; congr 1; ring
    have hcomp' := hcomp hP_ne
    rw [harg] at hcomp'
    unfold v0 vInt
    rw [hcomp']
    push_cast
    field_simp [hP_cne]

lemma norm_v0_le_one (γ : ℝ) : ‖v0 γ‖ ≤ 1 := by
  unfold v0
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ => e (γ * t ^ 4))
    (fun t _ => by rw [norm_e])
  simpa using h

lemma norm_vInt_le (P : ℕ) (β : ℝ) : ‖vInt P β‖ ≤ (P : ℝ) := by
  rw [vInt_eq_mul_v0, norm_mul, Complex.norm_natCast]
  calc (P : ℝ) * ‖v0 ((P : ℝ) ^ 4 * β)‖
      ≤ (P : ℝ) * 1 := mul_le_mul_of_nonneg_left (norm_v0_le_one _) (Nat.cast_nonneg _)
    _ = (P : ℝ) := mul_one _

lemma continuous_v0 : Continuous v0 := by
  rw [Metric.continuous_iff]
  intro γ ε hε
  refine ⟨ε / (2 * Real.pi + 1), by positivity, fun γ' hdist => ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  unfold v0
  have hint1 : IntervalIntegrable (fun t : ℝ => e (γ' * t ^ 4)) volume 0 1 :=
    (continuous_e.comp (continuous_const.mul (continuous_pow 4))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ => e (γ * t ^ 4)) volume 0 1 :=
    (continuous_e.comp (continuous_const.mul (continuous_pow 4))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖e (γ' * t ^ 4) - e (γ * t ^ 4)‖ ≤ 2 * Real.pi * |γ' - γ| := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Ioc] at ht
    refine (norm_e_sub_e_le _ _).trans ?_
    have hfac : |γ' * t ^ 4 - γ * t ^ 4| = |γ' - γ| * t ^ 4 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t ^ 4)]
    rw [hfac]
    have ht4 : t ^ 4 ≤ 1 := by
      have : t ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ ht.1.le ht.2 4
      simpa using this
    have : |γ' - γ| * t ^ 4 ≤ |γ' - γ| * 1 := mul_le_mul_of_nonneg_left ht4 (abs_nonneg _)
    nlinarith [Real.pi_pos]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simp only [sub_zero, abs_one, mul_one] at hle
  have hdist' : |γ' - γ| < ε / (2 * Real.pi + 1) := by simpa [Real.norm_eq_abs] using hdist
  have h1 : 2 * Real.pi * |γ' - γ| < (2 * Real.pi) * (ε / (2 * Real.pi + 1)) :=
    mul_lt_mul_of_pos_left hdist' (by positivity)
  have h2 : (2 * Real.pi) * (ε / (2 * Real.pi + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi + 1)]
    nlinarith [Real.pi_pos]
  linarith

lemma v0_neg (γ : ℝ) : v0 (-γ) = starRingEnd ℂ (v0 γ) := by
  unfold v0
  have hint : IntervalIntegrable (fun t : ℝ => e (γ * t ^ 4)) volume 0 1 :=
    (continuous_e.comp (continuous_const.mul (continuous_pow 4))).intervalIntegrable 0 1
  have hcomp := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
  change (∫ t in (0 : ℝ)..1, e (-γ * t ^ 4)) =
    Complex.conjCLE.toContinuousLinearMap (∫ t in (0 : ℝ)..1, e (γ * t ^ 4))
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun t _ => ?_
  change e (-γ * t ^ 4) = starRingEnd ℂ (e (γ * t ^ 4))
  rw [← e_neg]; congr 1; ring

/-- Oscillatory decay bound for `v0`: for `|γ| ≥ 1`, `‖v0 γ‖ ≤ 3 * |γ|^(-1/4)`. -/
lemma norm_v0_le_rpow {γ : ℝ} (hγ : 1 ≤ |γ|) :
    ‖v0 γ‖ ≤ 3 * |γ| ^ (-(1 : ℝ) / 4) := by
  have hγ_pos : 0 < |γ| := lt_of_lt_of_le zero_lt_one hγ
  have hγ_ne : γ ≠ 0 := abs_pos.mp hγ_pos
  have hγ_cne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_ne
  set δ : ℝ := |γ| ^ (-(1 : ℝ) / 4)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hγ_pos _
  have hδ_le1 : δ ≤ 1 := by
    calc δ = |γ| ^ (-(1 : ℝ) / 4) := rfl
      _ ≤ |γ| ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hγ (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hδ3 : |γ| * δ ^ 3 = δ⁻¹ := by
    have hpow : δ ^ (3 : ℕ) = |γ| ^ (-(3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le]; congr 1; norm_num
    rw [hpow, show δ⁻¹ = |γ| ^ ((1 : ℝ) / 4) by
      rw [← Real.rpow_neg hγ_pos.le]; congr 1; ring]
    conv_lhs => lhs; rw [← Real.rpow_one |γ|]
    rw [← Real.rpow_add hγ_pos]; congr 1; norm_num
  have hcont_e : Continuous (fun t : ℝ => e (γ * t ^ 4)) :=
    continuous_e.comp (continuous_const.mul (continuous_pow 4))
  -- Split ∫_0^1 = ∫_0^δ + ∫_δ^1
  have hsplit : v0 γ = (∫ t in (0 : ℝ)..δ, e (γ * t ^ 4)) + (∫ t in δ..1, e (γ * t ^ 4)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_e.intervalIntegrable (μ := volume) 0 δ)
      (hcont_e.intervalIntegrable (μ := volume) δ 1)).symm
  -- Part 1: ‖∫_0^δ e(γ t^4)‖ ≤ δ
  have hpart1 : ‖∫ t in (0 : ℝ)..δ, e (γ * t ^ 4)‖ ≤ δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (a := (0 : ℝ)) (b := δ) (f := fun t : ℝ => e (γ * t ^ 4))
      (fun t _ => by rw [norm_e])
    simpa [abs_of_pos hδ_pos] using h
  -- Part 2: FTC with F(t) = e(γ t^4) / (8 π I γ t^3) on [δ, 1]
  set c8 : ℂ := 8 * Real.pi * Complex.I * (γ : ℂ)
  have hc8_ne : c8 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) hγ_cne
  have hc8_norm : ‖c8‖ = 8 * Real.pi * |γ| := by
    dsimp only [c8]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  let F : ℝ → ℂ := fun t => e (γ * t ^ 4) / (c8 * (t : ℂ) ^ 3)
  let R : ℝ → ℂ := fun t => (3 : ℂ) * e (γ * t ^ 4) / (c8 * (t : ℂ) ^ 4)
  have hderiv : ∀ t ∈ Set.uIcc δ 1, HasDerivAt F (e (γ * t ^ 4) - R t) t := by
    intro t ht
    rw [Set.uIcc_of_le hδ_le1, Set.mem_Icc] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
    have ht_cne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hden_ne : c8 * (t : ℂ) ^ 3 ≠ 0 := mul_ne_zero hc8_ne (pow_ne_zero 3 ht_cne)
    have hp4 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 4) (4 * (t : ℂ) ^ 3) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((s ^ 4 : ℝ) : ℂ)) ((4 * t ^ 3 : ℝ) : ℂ) t := by
        simpa using (hasDerivAt_pow 4 t).ofReal_comp
      simpa [Complex.ofReal_pow] using h1
    -- Derivative of e (γ * t^4) is c8 * t^3 * e (γ * t^4)
    have he_deriv : HasDerivAt (fun s : ℝ => e (γ * s ^ 4)) (c8 * (t : ℂ) ^ 3 * e (γ * t ^ 4)) t := by
      have harg : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * ((γ : ℂ) * (s : ℂ) ^ 4))
          (2 * Real.pi * Complex.I * ((γ : ℂ) * (4 * (t : ℂ) ^ 3))) t :=
        (hp4.const_mul (γ : ℂ)).const_mul (2 * Real.pi * Complex.I)
      have hexp := harg.cexp
      have heq_f : (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((γ : ℂ) * (s : ℂ) ^ 4))) =
          (fun s : ℝ => e (γ * s ^ 4)) := by
        ext s; unfold e; congr 1; push_cast; ring
      have heq_d : Complex.exp (2 * Real.pi * Complex.I * ((γ : ℂ) * (t : ℂ) ^ 4)) *
          (2 * Real.pi * Complex.I * ((γ : ℂ) * (4 * (t : ℂ) ^ 3))) =
          c8 * (t : ℂ) ^ 3 * e (γ * t ^ 4) := by
        unfold e; dsimp only [c8]; push_cast; ring
      rw [heq_f, heq_d] at hexp
      exact hexp
    have hden_deriv : HasDerivAt (fun s : ℝ => c8 * (s : ℂ) ^ 3) (c8 * (3 * (t : ℂ) ^ 2)) t := by
      have hp3 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ 3) (3 * (t : ℂ) ^ 2) t := by
        have h1 : HasDerivAt (fun s : ℝ => ((s ^ 3 : ℝ) : ℂ)) ((3 * t ^ 2 : ℝ) : ℂ) t := by
          simpa using (hasDerivAt_pow 3 t).ofReal_comp
        simpa [Complex.ofReal_pow] using h1
      exact hp3.const_mul c8
    have hdiv := he_deriv.div hden_deriv hden_ne
    refine hdiv.congr_deriv ?_
    dsimp only [R]
    field_simp [hc8_ne, ht_cne]
  have hcont_R : ContinuousOn R (Set.uIcc δ 1) := by
    refine ContinuousOn.div (continuousOn_const.mul hcont_e.continuousOn)
      (continuousOn_const.mul ((Complex.continuous_ofReal.pow 4).continuousOn)) ?_
    intro t ht
    rw [Set.uIcc_of_le hδ_le1, Set.mem_Icc] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
    exact mul_ne_zero hc8_ne (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr ht_pos.ne'))
  have hint_R : IntervalIntegrable R volume δ 1 := hcont_R.intervalIntegrable
  have hint_sub : IntervalIntegrable (fun t => e (γ * t ^ 4) - R t) volume δ 1 :=
    (hcont_e.intervalIntegrable (μ := volume) δ 1).sub hint_R
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sub
  rw [intervalIntegral.integral_sub (hcont_e.intervalIntegrable (μ := volume) δ 1) hint_R] at hftc
  have hpart2_eq : (∫ t in δ..1, e (γ * t ^ 4)) = (F 1 - F δ) + ∫ t in δ..1, R t := by
    linear_combination hftc
  -- Bound ‖F 1‖, ‖F δ‖, and ‖∫_δ^1 R t dt‖
  have h8pi : (2 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
  have hF1 : ‖F 1‖ ≤ δ / 2 := by
    dsimp only [F]
    rw [norm_div, norm_e, norm_mul, hc8_norm, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_one, one_pow, mul_one]
    have hle : 1 / (8 * Real.pi * |γ|) ≤ 1 / (2 * δ⁻¹) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : δ⁻¹ ≤ |γ| := by
        rw [← hδ3]
        have : δ ^ 3 ≤ 1 := by
          have := pow_le_pow_left₀ hδ_pos.le hδ_le1 3; simpa using this
        nlinarith
      nlinarith
    calc 1 / (8 * Real.pi * |γ|) ≤ 1 / (2 * δ⁻¹) := hle
      _ = δ / 2 := by field_simp [hδ_pos.ne']
  have hFδ : ‖F δ‖ ≤ δ / 2 := by
    dsimp only [F]
    rw [norm_div, norm_e, norm_mul, hc8_norm, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le,
      mul_assoc, hδ3]
    have hle : 1 / (8 * Real.pi * δ⁻¹) ≤ 1 / (2 * δ⁻¹) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [inv_pos.mpr hδ_pos])
    calc 1 / (8 * Real.pi * δ⁻¹) ≤ 1 / (2 * δ⁻¹) := hle
      _ = δ / 2 := by field_simp [hδ_pos.ne']
  have hIntR : ‖∫ t in δ..1, R t‖ ≤ δ := by
    have hnorm_R : ∀ t ∈ Set.Icc δ 1, ‖R t‖ = (3 / (8 * Real.pi * |γ|)) * (1 / t ^ 4) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
      dsimp only [R]
      rw [norm_div, norm_mul, Complex.norm_ofNat, norm_e, mul_one, norm_mul, hc8_norm,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      field_simp [ht_pos.ne', hγ_pos.ne', Real.pi_pos.ne']
    have h1 : ‖∫ t in δ..1, R t‖ ≤ ∫ t in δ..1, ‖R t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hδ_le1
    have h2 : (∫ t in δ..1, ‖R t‖) = (3 / (8 * Real.pi * |γ|)) * ∫ t in δ..1, (1 / t ^ 4 : ℝ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hδ_le1] at ht
      exact hnorm_R t ht
    have h3 : (∫ t in δ..1, (1 / t ^ 4 : ℝ)) = 1 / (3 * δ ^ 3) - 1 / 3 := by
      have hd : ∀ t ∈ Set.uIcc δ 1,
          HasDerivAt (fun s : ℝ => -(1 / (3 * s ^ 3))) (1 / t ^ 4) t := by
        intro t ht
        rw [Set.uIcc_of_le hδ_le1, Set.mem_Icc] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
        have hp : HasDerivAt (fun s : ℝ => 3 * s ^ 3) (3 * (3 * t ^ 2)) t :=
          ((hasDerivAt_pow 3 t).const_mul 3)
        have hdiv := ((hasDerivAt_const t (1 : ℝ)).div hp (by positivity)).neg
        refine hdiv.congr_deriv ?_
        field_simp [ht_pos.ne']
        ring
      have hint_t4 : IntervalIntegrable (fun t : ℝ => (1 / t ^ 4 : ℝ)) volume δ 1 := by
        refine (ContinuousOn.div continuousOn_const (continuous_pow 4).continuousOn ?_).intervalIntegrable
        intro t ht
        rw [Set.uIcc_of_le hδ_le1, Set.mem_Icc] at ht
        exact pow_ne_zero 4 (lt_of_lt_of_le hδ_pos ht.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_t4]
      ring
    rw [h2, h3] at h1
    have hle1 : (3 / (8 * Real.pi * |γ|)) * (1 / (3 * δ ^ 3) - 1 / 3) ≤
        (3 / (8 * Real.pi * |γ|)) * (1 / (3 * δ ^ 3)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsimp : (3 / (8 * Real.pi * |γ|)) * (1 / (3 * δ ^ 3)) = δ / (8 * Real.pi) := by
      have h1' : (3 / (8 * Real.pi * |γ|)) * (1 / (3 * δ ^ 3)) =
          1 / (8 * Real.pi * (|γ| * δ ^ 3)) := by
        field_simp [Real.pi_pos.ne', hγ_pos.ne', hδ_pos.ne']
      rw [h1', hδ3]
      field_simp [Real.pi_pos.ne', hδ_pos.ne']
    have hle2 : δ / (8 * Real.pi) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three]
    linarith
  rw [hsplit, hpart2_eq]
  have htri1 := norm_add_le (∫ t in (0 : ℝ)..δ, e (γ * t ^ 4)) ((F 1 - F δ) + ∫ t in δ..1, R t)
  have htri2 := norm_add_le (F 1 - F δ) (∫ t in δ..1, R t)
  have htri3 := norm_sub_le (F 1) (F δ)
  linarith

/-- Uniform decay bound for all `γ : ℝ`: `‖v0 γ‖ ≤ 6 / (1 + |γ|)^(1/4)`. -/
lemma norm_v0_le_uniform (γ : ℝ) :
    ‖v0 γ‖ ≤ 6 / (1 + |γ|) ^ ((1 : ℝ) / 4) := by
  have h1g : (1 : ℝ) ≤ 1 + |γ| := by linarith [abs_nonneg γ]
  by_cases hγ : 1 ≤ |γ|
  · have hdecay := norm_v0_le_rpow hγ
    have hγ_pos : 0 < |γ| := lt_of_lt_of_le zero_lt_one hγ
    have h2 : 1 + |γ| ≤ 2 * |γ| := by linarith
    have hrpow : (1 + |γ|) ^ ((1 : ℝ) / 4) ≤ 2 * |γ| ^ ((1 : ℝ) / 4) := by
      calc (1 + |γ|) ^ ((1 : ℝ) / 4)
          ≤ (2 * |γ|) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 4) * |γ| ^ ((1 : ℝ) / 4) :=
            Real.mul_rpow (by norm_num) hγ_pos.le
        _ ≤ 2 * |γ| ^ ((1 : ℝ) / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hrneg : |γ| ^ (-(1 : ℝ) / 4) = 1 / |γ| ^ ((1 : ℝ) / 4) := by
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg hγ_pos.le, ← one_div]
    rw [hrneg] at hdecay
    refine hdecay.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · push Not at hγ
    have h2 : 1 + |γ| ≤ 2 := by linarith
    have hrpow : (1 + |γ|) ^ ((1 : ℝ) / 4) ≤ 2 := by
      calc (1 + |γ|) ^ ((1 : ℝ) / 4)
          ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc ‖v0 γ‖ ≤ 1 := norm_v0_le_one γ
      _ ≤ 6 / 2 := by norm_num
      _ ≤ 6 / (1 + |γ|) ^ ((1 : ℝ) / 4) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith

/-- Product of the 17 oscillatory integrals `∏_{j<17} v0(c_j γ)`. -/
noncomputable def prodV0 (n : ℕ) (γ : ℝ) : ℂ :=
  ∏ j : Fin 17, v0 ((coeff n j : ℝ) * γ)

lemma continuous_prodV0 (n : ℕ) : Continuous (prodV0 n) := by
  unfold prodV0
  refine continuous_finsetProd _ fun j _ => ?_
  exact continuous_v0.comp (continuous_const.mul continuous_id)

lemma prodV0_neg (n : ℕ) (γ : ℝ) : prodV0 n (-γ) = starRingEnd ℂ (prodV0 n γ) := by
  unfold prodV0
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_neg, v0_neg]

lemma norm_prodV0_le {n : ℕ} (hn : 0 < n) (γ : ℝ) :
    ‖prodV0 n γ‖ ≤ (6 : ℝ) ^ 17 * (1 + γ ^ 2)⁻¹ := by
  unfold prodV0
  rw [norm_prod]
  have heach : ∀ j : Fin 17, ‖v0 ((coeff n j : ℝ) * γ)‖ ≤ 6 / (1 + |γ|) ^ ((1 : ℝ) / 4) := by
    intro j
    refine (norm_v0_le_uniform _).trans ?_
    have hc1 : (1 : ℝ) ≤ |(coeff n j : ℝ)| := by
      have : (1 : ℤ) ≤ |coeff n j| := by
        have hne := coeff_ne_zero hn j
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg hlt]; omega
        · rw [abs_of_pos hgt]; omega
      exact_mod_cast this
    have hle : 1 + |γ| ≤ 1 + |(coeff n j : ℝ) * γ| := by
      rw [abs_mul]
      have : |γ| ≤ |(coeff n j : ℝ)| * |γ| := by
        calc |γ| = 1 * |γ| := (one_mul _).symm
          _ ≤ |(coeff n j : ℝ)| * |γ| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.rpow_le_rpow (by positivity) hle (by norm_num))
  have hprod_le : (∏ j : Fin 17, ‖v0 ((coeff n j : ℝ) * γ)‖) ≤
      (6 / (1 + |γ|) ^ ((1 : ℝ) / 4)) ^ (17 : ℕ) := by
    calc (∏ j : Fin 17, ‖v0 ((coeff n j : ℝ) * γ)‖)
        ≤ ∏ _j : Fin 17, (6 / (1 + |γ|) ^ ((1 : ℝ) / 4)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => heach j)
      _ = (6 / (1 + |γ|) ^ ((1 : ℝ) / 4)) ^ (17 : ℕ) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine hprod_le.trans ?_
  rw [div_pow, ← Real.rpow_natCast ((1 + |γ|) ^ ((1 : ℝ) / 4)) 17,
    ← Real.rpow_mul (by positivity : 0 ≤ 1 + |γ|)]
  have h17 : ((1 : ℝ) / 4) * ((17 : ℕ) : ℝ) = 17 / 4 := by norm_num
  rw [h17]
  have hge1 : (1 : ℝ) ≤ 1 + |γ| := by linarith [abs_nonneg γ]
  have hsq_le : 1 + γ ^ 2 ≤ (1 + |γ|) ^ ((17 : ℝ) / 4) := by
    have h1 : 1 + γ ^ 2 ≤ (1 + |γ|) ^ (2 : ℕ) := by
      have : γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
      rw [this]; nlinarith [abs_nonneg γ]
    have h2 : (1 + |γ|) ^ (2 : ℕ) ≤ (1 + |γ|) ^ ((17 : ℝ) / 4) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
    exact h1.trans h2
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity : 0 < 1 + γ ^ 2) hsq_le) (by positivity)

lemma integrable_prodV0 {n : ℕ} (hn : 0 < n) : Integrable (prodV0 n) volume := by
  have hdom : Integrable (fun γ : ℝ => (6 : ℝ) ^ 17 * (1 + γ ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul ((6 : ℝ) ^ 17)
  refine hdom.mono' (continuous_prodV0 n).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (norm_prodV0_le hn)

/-- The singular integral `J(n) = ∫_{-∞}^∞ ∏_{j<17} v0(c_j γ) dγ`. -/
noncomputable def singularIntegral (n : ℕ) : ℂ :=
  ∫ γ : ℝ, prodV0 n γ

/-- Singular series summand `A_n(q)`. -/
noncomputable def singularTerm (n q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
    ∏ j : Fin 17, (completeSum q (coeff n j * (a : ℤ)) / (q : ℂ))

/-- The singular series `𝔖(n) = ∑_{q ≥ 1} A_n(q)`. -/
noncomputable def singularSeries (n : ℕ) : ℂ :=
  ∑' q : ℕ, if 1 ≤ q then singularTerm n q else 0

/-- Bound on `‖singularTerm n q‖` showing absolute convergence:
`‖singularTerm n q‖ ≤ C_s * q^(-433/400)`. -/
lemma norm_singularTerm_le {n : ℕ} (hn : 0 < n) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ q : ℕ, 1 ≤ q →
      ‖singularTerm n q‖ ≤ Cs * (q : ℝ) ^ (-(433 : ℝ) / 400) := by
  obtain ⟨Cd, hCd_pos, hCd⟩ := card_divisors_le_rpow ((1 : ℝ) / 100) (by norm_num)
  let M : ℝ := max 125 (n : ℝ)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let Cs : ℝ := ((24 * M) ^ ((1 : ℝ) / 8) * Cd ^ ((1 : ℝ) / 4)) ^ (17 : ℕ)
  refine ⟨Cs, by positivity, fun q hq => ?_⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  unfold singularTerm
  refine (norm_sum_le _ _).trans ?_
  have heach_a : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      ‖∏ j : Fin 17, (completeSum q (coeff n j * (a : ℤ)) / (q : ℂ))‖ ≤
        Cs * (q : ℝ) ^ (-(833 : ℝ) / 400) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [norm_prod]
    have heach_j : ∀ j : Fin 17,
        ‖completeSum q (coeff n j * (a : ℤ)) / (q : ℂ)‖ ≤
          ((24 * M) ^ ((1 : ℝ) / 8) * Cd ^ ((1 : ℝ) / 4)) * (q : ℝ) ^ (-(49 : ℝ) / 400) := by
      intro j
      rw [norm_div, Complex.norm_natCast]
      have hcs := norm_completeSum_le q hq (coeff n j * (a : ℤ))
      have hgcd_le : (Int.gcd (coeff n j * (a : ℤ)) q : ℝ) ≤ M := by
        have hnat : Int.gcd (coeff n j * (a : ℤ)) q ≤ (coeff n j).natAbs := by
          have h1 : Int.gcd (coeff n j * (a : ℤ)) q = Nat.gcd ((coeff n j).natAbs * a) q := by
            change Nat.gcd (coeff n j * (a : ℤ)).natAbs q = _
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [h1, ha.2.gcd_mul_right_cancel]
          exact Nat.gcd_le_left q (Int.natAbs_pos.mpr (coeff_ne_zero hn j))
        have hcj_le : ((coeff n j).natAbs : ℝ) ≤ M := by
          unfold coeff
          split_ifs
          · exact le_trans (by norm_num) (le_max_left _ _)
          · exact le_trans (by norm_num) (le_max_left _ _)
          · exact le_trans (by norm_num) (le_max_left _ _)
          · exact le_trans (by norm_num) (le_max_left _ _)
          · simp only [Int.natAbs_neg, Int.natAbs_natCast]; exact le_max_right (125 : ℝ) (n : ℝ)
        exact (by exact_mod_cast hnat : (Int.gcd (coeff n j * (a : ℤ)) q : ℝ) ≤ _).trans hcj_le
      have hdiv_le : (q.divisors.card : ℝ) ^ ((1 : ℝ) / 4) ≤
          Cd ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) / 400) := by
        calc (q.divisors.card : ℝ) ^ ((1 : ℝ) / 4)
            ≤ (Cd * (q : ℝ) ^ ((1 : ℝ) / 100)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (hCd q hq) (by norm_num)
          _ = Cd ^ ((1 : ℝ) / 4) * ((q : ℝ) ^ ((1 : ℝ) / 100)) ^ ((1 : ℝ) / 4) :=
              Real.mul_rpow hCd_pos.le (by positivity)
          _ = Cd ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) / 400) := by
              rw [← Real.rpow_mul hq_pos.le]; congr 2; norm_num
      have hnum : ‖completeSum q (coeff n j * (a : ℤ))‖ ≤
          ((24 * M) ^ ((1 : ℝ) / 8) * Cd ^ ((1 : ℝ) / 4)) * (q : ℝ) ^ ((351 : ℝ) / 400) := by
        have h24 : (24 * (Int.gcd (coeff n j * (a : ℤ)) q : ℝ)) ^ ((1 : ℝ) / 8) ≤
            (24 * M) ^ ((1 : ℝ) / 8) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        calc ‖completeSum q (coeff n j * (a : ℤ))‖
            ≤ (24 * (Int.gcd (coeff n j * (a : ℤ)) q : ℝ)) ^ ((1 : ℝ) / 8) *
                (q : ℝ) ^ ((7 : ℝ) / 8) * (q.divisors.card : ℝ) ^ ((1 : ℝ) / 4) := hcs
          _ ≤ (24 * M) ^ ((1 : ℝ) / 8) * (q : ℝ) ^ ((7 : ℝ) / 8) *
                (Cd ^ ((1 : ℝ) / 4) * (q : ℝ) ^ ((1 : ℝ) / 400)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h24 (by positivity)) hdiv_le
                (by positivity) (by positivity)
          _ = ((24 * M) ^ ((1 : ℝ) / 8) * Cd ^ ((1 : ℝ) / 4)) *
                ((q : ℝ) ^ ((7 : ℝ) / 8) * (q : ℝ) ^ ((1 : ℝ) / 400)) := by ring
          _ = ((24 * M) ^ ((1 : ℝ) / 8) * Cd ^ ((1 : ℝ) / 4)) * (q : ℝ) ^ ((351 : ℝ) / 400) := by
              rw [← Real.rpow_add hq_pos]; congr 2; norm_num
      calc ‖completeSum q (coeff n j * (a : ℤ))‖ / (q : ℝ)
          ≤ (((24 * M) ^ ((1 : ℝ) / 8) * Cd ^ ((1 : ℝ) / 4)) * (q : ℝ) ^ ((351 : ℝ) / 400)) / (q : ℝ) :=
            div_le_div_of_nonneg_right hnum hq_pos.le
        _ = ((24 * M) ^ ((1 : ℝ) / 8) * Cd ^ ((1 : ℝ) / 4)) *
              ((q : ℝ) ^ ((351 : ℝ) / 400) * (q : ℝ) ^ (-(1 : ℝ))) := by
            rw [Real.rpow_neg_one, mul_div_assoc, div_eq_mul_inv ((q : ℝ) ^ _)]
        _ = ((24 * M) ^ ((1 : ℝ) / 8) * Cd ^ ((1 : ℝ) / 4)) * (q : ℝ) ^ (-(49 : ℝ) / 400) := by
            rw [← Real.rpow_add hq_pos]; congr 2; norm_num
    calc (∏ j : Fin 17, ‖completeSum q (coeff n j * (a : ℤ)) / (q : ℂ)‖)
        ≤ ∏ _j : Fin 17, (((24 * M) ^ ((1 : ℝ) / 8) * Cd ^ ((1 : ℝ) / 4)) *
            (q : ℝ) ^ (-(49 : ℝ) / 400)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => heach_j j)
      _ = (((24 * M) ^ ((1 : ℝ) / 8) * Cd ^ ((1 : ℝ) / 4)) * (q : ℝ) ^ (-(49 : ℝ) / 400)) ^ (17 : ℕ) := by
          simp
      _ = Cs * ((q : ℝ) ^ (-(49 : ℝ) / 400)) ^ (17 : ℕ) := by rw [mul_pow]
      _ = Cs * (q : ℝ) ^ (-(833 : ℝ) / 400) := by
          rw [← Real.rpow_natCast ((q : ℝ) ^ (-(49 : ℝ) / 400)) 17, ← Real.rpow_mul hq_pos.le]
          congr 2; norm_num
  have hcard_le : (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ (q : ℝ) := by
    have : ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card ≤ (Finset.Icc 1 q).card :=
      Finset.card_filter_le _ _
    simp only [Nat.card_Icc] at this
    exact_mod_cast (by omega : ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card ≤ q)
  calc (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ‖∏ j : Fin 17, (completeSum q (coeff n j * (a : ℤ)) / (q : ℂ))‖)
      ≤ ∑ _a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          (Cs * (q : ℝ) ^ (-(833 : ℝ) / 400)) := Finset.sum_le_sum heach_a
    _ = (((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card : ℝ) *
          (Cs * (q : ℝ) ^ (-(833 : ℝ) / 400)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * (Cs * (q : ℝ) ^ (-(833 : ℝ) / 400)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = Cs * ((q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(833 : ℝ) / 400)) := by rw [Real.rpow_one]; ring
    _ = Cs * (q : ℝ) ^ (-(433 : ℝ) / 400) := by
        rw [← Real.rpow_add hq_pos]; congr 2; norm_num

lemma summable_singularTerm {n : ℕ} (hn : 0 < n) :
    Summable (fun q : ℕ => if 1 ≤ q then singularTerm n q else 0) := by
  obtain ⟨Cs, hCs_pos, hCs⟩ := norm_singularTerm_le hn
  have hp : Summable (fun q : ℕ => Cs * ((q : ℝ) ^ ((433 : ℝ) / 400))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 433 / 400)).mul_left Cs
  refine Summable.of_norm_bounded hp fun q => ?_
  by_cases hq : 1 ≤ q
  · simp only [hq, ↓reduceIte]
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    refine (hCs q hq).trans_eq ?_
    rw [show -(433 : ℝ) / 400 = -((433 : ℝ) / 400) by ring, Real.rpow_neg hq_pos.le]
  · simp only [hq, ↓reduceIte, norm_zero]
    positivity

/-- Major-arc single-sum approximation via block-by-block comparison of length `q`. -/
lemma norm_weylSum_major_approx (P q : ℕ) (hq : 1 ≤ q) (b : ℤ) (θ : ℝ) :
    ‖weylSum P ((b : ℝ) / (q : ℝ) + θ) - (completeSum q b / (q : ℂ)) * vInt P θ‖ ≤
      2 * (q : ℝ) * (1 + 8 * Real.pi * (P : ℝ) ^ 4 * |θ|) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq_cne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  set K : ℕ := P / q
  have hKq_le : K * q ≤ P := Nat.div_mul_le_self P q
  have hrem_lt : P - K * q < q := by
    have hdm := Nat.div_add_mod P q
    have hmod := Nat.mod_lt P (by omega : 0 < q)
    have hKq : q * K + P % q = P := hdm
    have hcomm : K * q = q * K := mul_comm K q
    omega
  -- Lipschitz bound on e(θ t^4) for s, t ∈ [0, P]
  have hlip : ∀ s t : ℝ, 0 ≤ s → s ≤ P → 0 ≤ t → t ≤ P →
      ‖e (θ * t ^ 4) - e (θ * s ^ 4)‖ ≤ 8 * Real.pi * |θ| * (P : ℝ) ^ 3 * |t - s| := by
    intro s t hs0 hsP ht0 htP
    refine (norm_e_sub_e_le _ _).trans ?_
    have hfac : |θ * t ^ 4 - θ * s ^ 4| = |θ| * |t - s| * |t ^ 3 + t ^ 2 * s + t * s ^ 2 + s ^ 3| := by
      have h1 : θ * t ^ 4 - θ * s ^ 4 = θ * (t - s) * (t ^ 3 + t ^ 2 * s + t * s ^ 2 + s ^ 3) := by ring
      rw [h1, abs_mul, abs_mul]
    rw [hfac]
    have hcub : |t ^ 3 + t ^ 2 * s + t * s ^ 2 + s ^ 3| ≤ 4 * (P : ℝ) ^ 3 := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : t ^ 3 ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ ht0 htP 3
      have h2 : s ^ 3 ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hsP 3
      have h3 : t ^ 2 * s ≤ (P : ℝ) ^ 3 := by
        have := mul_le_mul (pow_le_pow_left₀ ht0 htP 2) hsP hs0 (by positivity)
        linarith [show (P : ℝ) ^ 2 * (P : ℝ) = (P : ℝ) ^ 3 by ring]
      have h4 : t * s ^ 2 ≤ (P : ℝ) ^ 3 := by
        have := mul_le_mul htP (pow_le_pow_left₀ hs0 hsP 2) (by positivity) (by positivity)
        linarith [show (P : ℝ) * (P : ℝ) ^ 2 = (P : ℝ) ^ 3 by ring]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcub (by positivity : 0 ≤ 2 * Real.pi * (|θ| * |t - s|))
    linarith
  -- Split weylSum into main part [1, K*q] and tail [K*q + 1, P]
  have hsum_split : weylSum P ((b : ℝ) / (q : ℝ) + θ) =
      (∑ j ∈ Finset.range K, ∑ r ∈ Finset.Icc 1 q,
        e (((b : ℝ) / (q : ℝ) + θ) * ((j * q + r : ℕ) : ℝ) ^ 4)) +
      (∑ m ∈ Finset.Icc (K * q + 1) P, e (((b : ℝ) / (q : ℝ) + θ) * (m : ℝ) ^ 4)) := by
    unfold weylSum
    have hunion : Finset.Icc 1 P = Finset.Icc 1 (K * q) ∪ Finset.Icc (K * q + 1) P := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (K * q)) (Finset.Icc (K * q + 1) P) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      rw [Finset.mem_Icc] at hm1 hm2; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun m => ((m - 1) / q, (m - 1) % q + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      have hlt : m - 1 < q * K := by rw [mul_comm]; omega
      have hdiv : (m - 1) / q < K := Nat.div_lt_of_lt_mul hlt
      have hmod := Nat.mod_lt (m - 1) (by omega : 0 < q)
      omega
    · intro m1 hm1 m2 hm2 heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hm1 hm2
      have h1 : (m1 - 1) / q = (m2 - 1) / q := congrArg Prod.fst heq
      have h2 : (m1 - 1) % q = (m2 - 1) % q := by
        have := congrArg Prod.snd heq; dsimp only at this; omega
      have hd1 := Nat.div_add_mod (m1 - 1) q
      have hd2 := Nat.div_add_mod (m2 - 1) q
      rw [h1, h2] at hd1
      omega
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      refine ⟨p.1 * q + p.2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ?_), ?_⟩
      · have : p.1 * q + q ≤ K * q := by
          have : (p.1 + 1) * q ≤ K * q := Nat.mul_le_mul_right q (by omega)
          linarith
        omega
      · ext
        · dsimp only
          have hsub : p.1 * q + p.2 - 1 = p.2 - 1 + q * p.1 := by ring_nf; omega
          rw [hsub, Nat.add_mul_div_left _ _ (by omega : 0 < q),
            Nat.div_eq_of_lt (by omega : p.2 - 1 < q), zero_add]
        · dsimp only
          have hsub : p.1 * q + p.2 - 1 = p.2 - 1 + q * p.1 := by ring_nf; omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : p.2 - 1 < q)]
          omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      dsimp only
      have hd := Nat.div_add_mod (m - 1) q
      have hm_eq : ((m - 1) / q) * q + ((m - 1) % q + 1) = m := by
        rw [mul_comm]; omega
      rw [hm_eq]
  -- Split vInt into sum over K blocks [j*q, (j+1)*q] plus tail [K*q, P]
  have hcont_e : Continuous (fun t : ℝ => e (θ * t ^ 4)) :=
    continuous_e.comp (continuous_const.mul (continuous_pow 4))
  have hint_blocks : ∀ k : ℕ, (∫ t in (0 : ℝ)..((k * q : ℕ) : ℝ), e (θ * t ^ 4)) =
      ∑ j ∈ Finset.range k, ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), e (θ * t ^ 4) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont_e.intervalIntegrable (μ := volume) _ _)
        (hcont_e.intervalIntegrable (μ := volume) _ _)).symm
  have hint_split : vInt P θ =
      (∑ j ∈ Finset.range K, ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), e (θ * t ^ 4)) +
      (∫ t in ((K * q : ℕ) : ℝ)..(P : ℝ), e (θ * t ^ 4)) := by
    unfold vInt
    rw [← hint_blocks K]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont_e.intervalIntegrable (μ := volume) _ _)
      (hcont_e.intervalIntegrable (μ := volume) _ _)).symm
  -- Identity: ∑_{r ∈ Icc 1 q} e(b * (j*q + r)^4 / q) = completeSum q b
  have hcs_shift : ∀ j : ℕ,
      (∑ r ∈ Finset.Icc 1 q, e ((b : ℝ) * ((j * q + r : ℕ) : ℝ) ^ 4 / (q : ℝ))) = completeSum q b := by
    intro j
    have : NeZero q := ⟨by omega⟩
    rw [completeSum_eq_sum_zmod q b]
    refine Finset.sum_nbij (fun r : ℕ => ((j * q + r : ℕ) : ZMod q)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r1 hr1 r2 hr2 heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hr1 hr2
      dsimp only at heq
      have h1 : (((j * q + r1 : ℕ) : ZMod q)) = (r1 : ZMod q) := by
        push_cast; simp
      have h2 : (((j * q + r2 : ℕ) : ZMod q)) = (r2 : ZMod q) := by
        push_cast; simp
      rw [h1, h2] at heq
      have hmod : r1 % q = r2 % q := by
        have := congrArg ZMod.val heq
        simpa [ZMod.val_natCast] using this
      by_cases h1q : r1 = q
      · by_cases h2q : r2 = q
        · omega
        · rw [h1q, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · by_cases h2q : r2 = q
        · rw [h2q, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
    · intro x _
      by_cases hx0 : x.val = 0
      · refine ⟨q, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq, le_rfl⟩), ?_⟩
        dsimp only
        push_cast
        simp only [ZMod.natCast_self, mul_zero, add_zero]
        rw [← ZMod.natCast_zmod_val x, hx0]; simp
      · refine ⟨x.val, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, (ZMod.val_lt x).le⟩), ?_⟩
        dsimp only
        push_cast
        simp only [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
    · intro r _
      have hcast : ((b * ((j * q + r : ℕ) : ℤ) ^ 4 : ℤ) : ZMod q) =
          (b : ZMod q) * ((j * q + r : ℕ) : ZMod q) ^ 4 := by push_cast; rfl
      rw [← hcast, eZMod_intCast]
      congr 1; push_cast; ring
  -- Bound each block j ∈ range K
  have hblock_err : ∀ j ∈ Finset.range K,
      ‖(∑ r ∈ Finset.Icc 1 q, e (((b : ℝ) / (q : ℝ) + θ) * ((j * q + r : ℕ) : ℝ) ^ 4)) -
        (completeSum q b / (q : ℂ)) *
          (∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), e (θ * t ^ 4))‖ ≤
        16 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ) ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    set c_j : ℂ := e (θ * ((j * q : ℕ) : ℝ) ^ 4)
    have hjq_le : ((j * q : ℕ) : ℝ) ≤ P := by
      have : j * q ≤ K * q := Nat.mul_le_mul_right q hj.le
      exact_mod_cast this.trans hKq_le
    have hj1q_le : (((j + 1) * q : ℕ) : ℝ) ≤ P := by
      have : (j + 1) * q ≤ K * q := Nat.mul_le_mul_right q hj
      exact_mod_cast this.trans hKq_le
    -- Difference 1: sum - completeSum q b * c_j
    have hd1 : ‖(∑ r ∈ Finset.Icc 1 q, e (((b : ℝ) / (q : ℝ) + θ) * ((j * q + r : ℕ) : ℝ) ^ 4)) -
        completeSum q b * c_j‖ ≤ 8 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ) ^ 2 := by
      rw [← hcs_shift j, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r ∈ Finset.Icc 1 q,
            ‖e (((b : ℝ) / (q : ℝ) + θ) * ((j * q + r : ℕ) : ℝ) ^ 4) -
              e ((b : ℝ) * ((j * q + r : ℕ) : ℝ) ^ 4 / (q : ℝ)) * c_j‖
          ≤ ∑ _r ∈ Finset.Icc 1 q, (8 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [Finset.mem_Icc] at hr
            have hfac : e (((b : ℝ) / (q : ℝ) + θ) * ((j * q + r : ℕ) : ℝ) ^ 4) =
                e ((b : ℝ) * ((j * q + r : ℕ) : ℝ) ^ 4 / (q : ℝ)) *
                  e (θ * ((j * q + r : ℕ) : ℝ) ^ 4) := by
              rw [← e_add]; congr 1; ring
            rw [hfac, ← mul_sub, norm_mul, norm_e, one_mul]
            have hleP : ((j * q + r : ℕ) : ℝ) ≤ P := by
              have : j * q + r ≤ (j + 1) * q := by linarith [hr.2]
              exact (by exact_mod_cast this : ((j * q + r : ℕ) : ℝ) ≤ (((j + 1) * q : ℕ) : ℝ)).trans hj1q_le
            refine (hlip _ _ (Nat.cast_nonneg _) hjq_le (Nat.cast_nonneg _) hleP).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsub : ((j * q + r : ℕ) : ℝ) - ((j * q : ℕ) : ℝ) = (r : ℝ) := by push_cast; ring
            rw [hsub, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast hr.2
        _ = (q : ℝ) * (8 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ)) := by simp
        _ = 8 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ) ^ 2 := by ring
    -- Difference 2: (completeSum q b / q) * ∫_{j*q}^{(j+1)*q} e(θ t^4) - completeSum q b * c_j
    have hd2 : ‖(completeSum q b / (q : ℂ)) *
          (∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), e (θ * t ^ 4)) -
        completeSum q b * c_j‖ ≤ 8 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ) ^ 2 := by
      have hconst : completeSum q b * c_j = (completeSum q b / (q : ℂ)) *
          (∫ _t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), c_j) := by
        rw [intervalIntegral.integral_const, Complex.real_smul]
        have hlen : (((j + 1) * q : ℕ) : ℝ) - ((j * q : ℕ) : ℝ) = (q : ℝ) := by push_cast; ring
        rw [hlen]
        push_cast
        field_simp [hq_cne]
      rw [hconst, ← mul_sub, norm_mul,
        ← intervalIntegral.integral_sub (hcont_e.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const]
      have hcs_div : ‖completeSum q b / (q : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast, div_le_one hq_pos]
        exact norm_completeSum_le_self q b
      have hbd : ∀ t ∈ Set.uIoc ((j * q : ℕ) : ℝ) (((j + 1) * q : ℕ) : ℝ),
          ‖e (θ * t ^ 4) - c_j‖ ≤ 8 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ) := by
        intro t ht
        have hle_end : ((j * q : ℕ) : ℝ) ≤ (((j + 1) * q : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_right q (Nat.le_succ j)
        rw [Set.uIoc_of_le hle_end, Set.mem_Ioc] at ht
        refine (hlip _ _ (Nat.cast_nonneg _) hjq_le (le_trans (Nat.cast_nonneg _) ht.1.le)
          (ht.2.trans hj1q_le)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hlen : (((j + 1) * q : ℕ) : ℝ) - ((j * q : ℕ) : ℝ) = (q : ℝ) := by push_cast; ring
        rw [abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2]
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hlen : |(((j + 1) * q : ℕ) : ℝ) - ((j * q : ℕ) : ℝ)| = (q : ℝ) := by
        have : (((j + 1) * q : ℕ) : ℝ) - ((j * q : ℕ) : ℝ) = (q : ℝ) := by push_cast; ring
        rw [this, abs_of_pos hq_pos]
      rw [hlen] at hint_le
      calc ‖completeSum q b / (q : ℂ)‖ *
            ‖∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), (e (θ * t ^ 4) - c_j)‖
          ≤ 1 * (8 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ) * (q : ℝ)) :=
            mul_le_mul hcs_div hint_le (norm_nonneg _) zero_le_one
        _ = 8 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ) ^ 2 := by ring
    have htri : ∀ x y z : ℂ, ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := fun x y z => by
      have : x - y = (x - z) - (y - z) := by ring
      rw [this]; exact norm_sub_le _ _
    exact (htri _ _ (completeSum q b * c_j)).trans (by linarith)
  -- Bound the two tails: sum tail ≤ q and integral tail ≤ q
  have htail1 : ‖∑ m ∈ Finset.Icc (K * q + 1) P,
      e (((b : ℝ) / (q : ℝ) + θ) * (m : ℝ) ^ 4)‖ ≤ (q : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.Icc (K * q + 1) P, ‖e (((b : ℝ) / (q : ℝ) + θ) * (m : ℝ) ^ 4)‖
        = ((Finset.Icc (K * q + 1) P).card : ℝ) := by simp [norm_e]
      _ ≤ (q : ℝ) := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : P + 1 - (K * q + 1) ≤ q)
  have htail2 : ‖(completeSum q b / (q : ℂ)) *
      (∫ t in ((K * q : ℕ) : ℝ)..(P : ℝ), e (θ * t ^ 4))‖ ≤ (q : ℝ) := by
    rw [norm_mul]
    have hcs_div : ‖completeSum q b / (q : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast, div_le_one hq_pos]
      exact norm_completeSum_le_self q b
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (a := ((K * q : ℕ) : ℝ)) (b := (P : ℝ)) (f := fun t => e (θ * t ^ 4))
      (fun _ _ => by rw [norm_e])
    have hlen : |(P : ℝ) - ((K * q : ℕ) : ℝ)| ≤ (q : ℝ) := by
      have hle : ((K * q : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hKq_le
      rw [abs_of_nonneg (by linarith)]
      have hcast : ((P - K * q : ℕ) : ℝ) = (P : ℝ) - ((K * q : ℕ) : ℝ) := Nat.cast_sub hKq_le
      rw [← hcast]
      exact_mod_cast hrem_lt.le
    calc ‖completeSum q b / (q : ℂ)‖ * ‖∫ t in ((K * q : ℕ) : ℝ)..(P : ℝ), e (θ * t ^ 4)‖
        ≤ 1 * (1 * (q : ℝ)) :=
          mul_le_mul hcs_div (hint_le.trans (by linarith)) (norm_nonneg _) zero_le_one
      _ = (q : ℝ) := by ring
  -- Combine main blocks + two tails
  rw [hsum_split, hint_split, mul_add, Finset.mul_sum]
  have hrearr :
      ((∑ j ∈ Finset.range K, ∑ r ∈ Finset.Icc 1 q,
          e (((b : ℝ) / (q : ℝ) + θ) * ((j * q + r : ℕ) : ℝ) ^ 4)) +
        ∑ m ∈ Finset.Icc (K * q + 1) P, e (((b : ℝ) / (q : ℝ) + θ) * (m : ℝ) ^ 4)) -
      ((∑ j ∈ Finset.range K, (completeSum q b / (q : ℂ)) *
          ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), e (θ * t ^ 4)) +
        (completeSum q b / (q : ℂ)) * ∫ t in ((K * q : ℕ) : ℝ)..(P : ℝ), e (θ * t ^ 4)) =
      (∑ j ∈ Finset.range K,
        ((∑ r ∈ Finset.Icc 1 q, e (((b : ℝ) / (q : ℝ) + θ) * ((j * q + r : ℕ) : ℝ) ^ 4)) -
          (completeSum q b / (q : ℂ)) *
            ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), e (θ * t ^ 4))) +
      ((∑ m ∈ Finset.Icc (K * q + 1) P, e (((b : ℝ) / (q : ℝ) + θ) * (m : ℝ) ^ 4)) -
        (completeSum q b / (q : ℂ)) * ∫ t in ((K * q : ℕ) : ℝ)..(P : ℝ), e (θ * t ^ 4)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrearr]
  have hmain_sum :
      ‖∑ j ∈ Finset.range K,
        ((∑ r ∈ Finset.Icc 1 q, e (((b : ℝ) / (q : ℝ) + θ) * ((j * q + r : ℕ) : ℝ) ^ 4)) -
          (completeSum q b / (q : ℂ)) *
            ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), e (θ * t ^ 4))‖ ≤
      16 * Real.pi * |θ| * (P : ℝ) ^ 4 * (q : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range K,
          ‖(∑ r ∈ Finset.Icc 1 q, e (((b : ℝ) / (q : ℝ) + θ) * ((j * q + r : ℕ) : ℝ) ^ 4)) -
            (completeSum q b / (q : ℂ)) *
              ∫ t in ((j * q : ℕ) : ℝ)..(((j + 1) * q : ℕ) : ℝ), e (θ * t ^ 4)‖
        ≤ ∑ _j ∈ Finset.range K, (16 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ) ^ 2) :=
          Finset.sum_le_sum hblock_err
      _ = (K : ℝ) * (16 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((K : ℝ) * (q : ℝ)) * (16 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ)) := by ring
      _ ≤ (P : ℝ) * (16 * Real.pi * |θ| * (P : ℝ) ^ 3 * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hKq_le) (by positivity)
      _ = 16 * Real.pi * |θ| * (P : ℝ) ^ 4 * (q : ℝ) := by ring
  have hboth := (norm_add_le _ _).trans (add_le_add hmain_sum ((norm_sub_le _ _).trans (add_le_add htail1 htail2)))
  linarith

/-- Telescoping bound for finite products of complex numbers. -/
lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (A B : ι → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ i ∈ s, ‖A i‖ ≤ M) (hB : ∀ i ∈ s, ‖B i‖ ≤ M) :
    ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ ≤ M ^ (s.card - 1) * ∑ i ∈ s, ‖A i - B i‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hsplit : A a * ∏ i ∈ s, A i - B a * ∏ i ∈ s, B i =
        (A a - B a) * ∏ i ∈ s, A i + B a * (∏ i ∈ s, A i - ∏ i ∈ s, B i) := by ring
    rw [hsplit]
    have hPA : ‖∏ i ∈ s, A i‖ ≤ M ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖A i‖ ≤ ∏ _i ∈ s, M :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _)
              (fun i hi => hA i (Finset.mem_insert_of_mem hi))
        _ = M ^ s.card := by simp
    have h1 : ‖(A a - B a) * ∏ i ∈ s, A i‖ ≤ M ^ s.card * ‖A a - B a‖ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hPA (norm_nonneg _)
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp only [Finset.prod_empty, sub_self, mul_zero, add_zero, Finset.card_empty, pow_zero,
        one_mul, Finset.sum_empty, Nat.add_sub_cancel] at h1 ⊢
      exact h1
    · have hcard_pos : 1 ≤ s.card := Finset.card_pos.mpr hs_ne
      have hpow_eq : M * M ^ (s.card - 1) = M ^ s.card := by
        rw [← pow_succ', Nat.sub_add_cancel hcard_pos]
      have h2 : ‖B a * (∏ i ∈ s, A i - ∏ i ∈ s, B i)‖ ≤ M ^ s.card * ∑ i ∈ s, ‖A i - B i‖ := by
        rw [norm_mul]
        calc ‖B a‖ * ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖
            ≤ M * (M ^ (s.card - 1) * ∑ i ∈ s, ‖A i - B i‖) :=
              mul_le_mul (hB a (Finset.mem_insert_self a s))
                (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
                    (fun i hi => hB i (Finset.mem_insert_of_mem hi)))
                (norm_nonneg _) hM
          _ = M ^ s.card * ∑ i ∈ s, ‖A i - B i‖ := by rw [← mul_assoc, hpow_eq]
      have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
      simp only [Nat.add_sub_cancel]
      linarith

/-- Major arcs asymptotic: the integral over `majorArcs P` equals
`P^13 * (∑_{q ≤ Q} A(q)) * (∫_{-Q}^Q prodV0 n γ dγ)` up to `O_n(P^(12.5))`. -/
lemma major_arcs_approx {n : ℕ} (_hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 2 ≤ P →
      ‖(∫ α in majorArcs P, prodWeyl n P α) -
        (P : ℂ) ^ 13 *
          (∑ q ∈ Finset.Icc 1 (QParam P), singularTerm n q) *
          (∫ γ in (-(QParam P : ℝ))..(QParam P : ℝ), prodV0 n γ)‖ ≤
        C * (P : ℝ) ^ ((25 : ℝ) / 2) := by
  let M : ℝ := max 125 (n : ℝ)
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C : ℝ := 68 * (1 + 8 * Real.pi * M)
  refine ⟨C, by positivity, fun P hP => ?_⟩
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast hP1
  have hQ_posN : 1 ≤ QParam P := QParam_pos hP1
  have hQ_pos : (0 : ℝ) < QParam P := by exact_mod_cast hQ_posN
  have hQ1 : (1 : ℝ) ≤ QParam P := by exact_mod_cast hQ_posN
  -- Step 1: split ∫_{majorArcs P} into sum over (q, a) ∈ majorIndex P
  have hint_each : ∀ p ∈ majorIndex P,
      IntegrableOn (prodWeyl n P) (majorArc P p.1 (p.2 : ℤ)) volume := fun p _ =>
    (continuous_prodWeyl n P).continuousOn.integrableOn_Icc
  have hsum_maj : (∫ α in majorArcs P, prodWeyl n P α) =
      ∑ p ∈ majorIndex P, ∫ α in majorArc P p.1 (p.2 : ℤ), prodWeyl n P α := by
    unfold majorArcs
    exact integral_biUnion_finset (majorIndex P) (fun p _ => measurableSet_majorArc P p.1 p.2)
      (majorArcs_pairwiseDisjoint hP) hint_each
  -- Step 2: express main term as sum over (q, a) ∈ majorIndex P of ∫_{arc} approx
  let approx (q : ℕ) (a : ℤ) (α : ℝ) : ℂ :=
    ∏ j : Fin 17, ((completeSum q (coeff n j * a) / (q : ℂ)) *
      vInt P ((coeff n j : ℝ) * (α - (a : ℝ) / (q : ℝ))))
  have heval_arc : ∀ p ∈ majorIndex P,
      (∫ α in majorArc P p.1 (p.2 : ℤ), approx p.1 (p.2 : ℤ) α) =
        (P : ℂ) ^ 13 *
          (∏ j : Fin 17, (completeSum p.1 (coeff n j * (p.2 : ℤ)) / (p.1 : ℂ))) *
          (∫ γ in (-(QParam P : ℝ))..(QParam P : ℝ), prodV0 n γ) := by
    intro p hp
    set δ : ℝ := (QParam P : ℝ) / (P : ℝ) ^ 4
    have hδ_nn : 0 ≤ δ := by positivity
    set ctr : ℝ := ((p.2 : ℤ) : ℝ) / (p.1 : ℝ)
    -- Icc integral = intervalIntegral
    rw [majorArc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : ctr - δ ≤ ctr + δ)]
    -- Factor out the α-independent complete sum product
    have hfac : ∀ α : ℝ, approx p.1 (p.2 : ℤ) α =
        (∏ j : Fin 17, (completeSum p.1 (coeff n j * (p.2 : ℤ)) / (p.1 : ℂ))) *
          ((P : ℂ) ^ 17 * prodV0 n ((P : ℝ) ^ 4 * (α - ctr))) := by
      intro α
      dsimp only [approx, prodV0]
      rw [Finset.prod_mul_distrib]
      congr 1
      have hctr : ((p.2 : ℤ) : ℝ) / (p.1 : ℝ) = ctr := rfl
      have hv : ∀ j : Fin 17, vInt P ((coeff n j : ℝ) * (α - ctr)) =
          (P : ℂ) * v0 ((coeff n j : ℝ) * ((P : ℝ) ^ 4 * (α - ctr))) := by
        intro j
        rw [vInt_eq_mul_v0]
        congr 2; ring
      simp_rw [hctr, hv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hfac]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    -- Change variables γ = P^4 * (α - ctr)
    have hshift : (∫ α in (ctr - δ)..(ctr + δ), prodV0 n ((P : ℝ) ^ 4 * (α - ctr))) =
        ∫ β in (-δ)..δ, prodV0 n ((P : ℝ) ^ 4 * β) := by
      have h := intervalIntegral.integral_comp_sub_right
        (fun β => prodV0 n ((P : ℝ) ^ 4 * β)) ctr (a := ctr - δ) (b := ctr + δ)
      simpa [sub_sub_cancel_left, add_sub_cancel_left] using h
    rw [hshift]
    have hP4_ne : (P : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 hP_pos.ne'
    have hscale := intervalIntegral.integral_comp_mul_left
      (a := -δ) (b := δ) (c := (P : ℝ) ^ 4) (prodV0 n) hP4_ne
    simp only [Complex.real_smul] at hscale
    have hend1 : (P : ℝ) ^ 4 * (-δ) = -(QParam P : ℝ) := by
      dsimp only [δ]; field_simp [hP4_ne]
    have hend2 : (P : ℝ) ^ 4 * δ = (QParam P : ℝ) := by
      dsimp only [δ]; field_simp [hP4_ne]
    rw [hend1, hend2] at hscale
    rw [hscale]
    have hP_cne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP_pos.ne'
    push_cast
    field_simp [hP_cne]
  have hmain_eq : (P : ℂ) ^ 13 *
      (∑ q ∈ Finset.Icc 1 (QParam P), singularTerm n q) *
      (∫ γ in (-(QParam P : ℝ))..(QParam P : ℝ), prodV0 n γ) =
      ∑ p ∈ majorIndex P, ∫ α in majorArc P p.1 (p.2 : ℤ), approx p.1 (p.2 : ℤ) α := by
    rw [Finset.sum_congr rfl heval_arc, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    unfold majorIndex singularTerm
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_image]
      intro a1 _ a2 _ h; exact (Prod.mk.inj h).2
    · intro q1 _ q2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  rw [hsum_maj, hmain_eq, ← Finset.sum_sub_distrib]
  -- Step 3: bound each arc difference
  have harc_err : ∀ p ∈ majorIndex P,
      ‖(∫ α in majorArc P p.1 (p.2 : ℤ), prodWeyl n P α) -
        (∫ α in majorArc P p.1 (p.2 : ℤ), approx p.1 (p.2 : ℤ) α)‖ ≤
        C * (QParam P : ℝ) ^ 3 * (P : ℝ) ^ 12 := by
    intro p hp
    rw [mem_majorIndex] at hp
    rcases hp with ⟨hq1, hqQ, _, _, _⟩
    have hq_pos : (0 : ℝ) < p.1 := by exact_mod_cast hq1
    have hcont_approx : Continuous (approx p.1 (p.2 : ℤ)) := by
      unfold approx
      refine continuous_finsetProd _ fun j _ => continuous_const.mul ?_
      have hv : (fun α : ℝ => vInt P ((coeff n j : ℝ) * (α - ((p.2 : ℤ) : ℝ) / (p.1 : ℝ)))) =
          (fun α : ℝ => (P : ℂ) * v0 ((P : ℝ) ^ 4 * ((coeff n j : ℝ) * (α - ((p.2 : ℤ) : ℝ) / (p.1 : ℝ))))) := by
        ext α; exact vInt_eq_mul_v0 _ _
      rw [hv]
      exact continuous_const.mul (continuous_v0.comp (continuous_const.mul (continuous_const.mul (continuous_id.sub continuous_const))))
    have hint_a : IntegrableOn (prodWeyl n P) (majorArc P p.1 (p.2 : ℤ)) volume :=
      (continuous_prodWeyl n P).continuousOn.integrableOn_Icc
    have hint_b : IntegrableOn (approx p.1 (p.2 : ℤ)) (majorArc P p.1 (p.2 : ℤ)) volume :=
      hcont_approx.continuousOn.integrableOn_Icc
    rw [← MeasureTheory.integral_sub hint_a hint_b]
    set δ : ℝ := (QParam P : ℝ) / (P : ℝ) ^ 4
    set ctr : ℝ := ((p.2 : ℤ) : ℝ) / (p.1 : ℝ)
    rw [majorArc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [show 0 ≤ δ by positivity] : ctr - δ ≤ ctr + δ)]
    have hpoint : ∀ α ∈ Set.uIoc (ctr - δ) (ctr + δ),
        ‖prodWeyl n P α - approx p.1 (p.2 : ℤ) α‖ ≤
          34 * (1 + 8 * Real.pi * M) * (QParam P : ℝ) ^ 2 * (P : ℝ) ^ 16 := by
      intro α hα
      rw [Set.uIoc_of_le (by linarith [show 0 ≤ δ by positivity]), Set.mem_Ioc] at hα
      have hβ_le : |α - ctr| ≤ δ := by
        rw [abs_le]; constructor <;> linarith [hα.1, hα.2]
      have htel := norm_prod_sub_prod_le Finset.univ
        (fun j : Fin 17 => weylSum P ((coeff n j : ℝ) * α))
        (fun j : Fin 17 => (completeSum p.1 (coeff n j * (p.2 : ℤ)) / (p.1 : ℂ)) *
          vInt P ((coeff n j : ℝ) * (α - ctr)))
        (P : ℝ) (Nat.cast_nonneg P)
        (fun j _ => norm_weylSum_le P _)
        (fun j _ => by
          rw [norm_mul, norm_div, Complex.norm_natCast]
          have hcs : ‖completeSum p.1 (coeff n j * (p.2 : ℤ))‖ / (p.1 : ℝ) ≤ 1 := by
            rw [div_le_one hq_pos]; exact norm_completeSum_le_self _ _
          calc ‖completeSum p.1 (coeff n j * (p.2 : ℤ))‖ / (p.1 : ℝ) *
                ‖vInt P ((coeff n j : ℝ) * (α - ctr))‖
              ≤ 1 * (P : ℝ) := mul_le_mul hcs (norm_vInt_le P _) (norm_nonneg _) zero_le_one
            _ = (P : ℝ) := one_mul _)
      simp only [Finset.card_univ, Fintype.card_fin] at htel
      refine htel.trans ?_
      have heach_j : ∀ j : Fin 17,
          ‖weylSum P ((coeff n j : ℝ) * α) -
            (completeSum p.1 (coeff n j * (p.2 : ℤ)) / (p.1 : ℂ)) *
              vInt P ((coeff n j : ℝ) * (α - ctr))‖ ≤
            2 * (1 + 8 * Real.pi * M) * (QParam P : ℝ) ^ 2 := by
        intro j
        have harg : (coeff n j : ℝ) * α =
            ((coeff n j * (p.2 : ℤ) : ℤ) : ℝ) / (p.1 : ℝ) + (coeff n j : ℝ) * (α - ctr) := by
          dsimp only [ctr]; push_cast; ring
        rw [harg]
        refine (norm_weylSum_major_approx P p.1 hq1 (coeff n j * (p.2 : ℤ))
          ((coeff n j : ℝ) * (α - ctr))).trans ?_
        have hcj_le : |(coeff n j : ℝ)| ≤ M := by
          unfold coeff
          split_ifs
          · exact le_trans (by norm_num) (le_max_left _ _)
          · exact le_trans (by norm_num) (le_max_left _ _)
          · exact le_trans (by norm_num) (le_max_left _ _)
          · exact le_trans (by norm_num) (le_max_left _ _)
          · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
            exact le_max_right (125 : ℝ) (n : ℝ)
        have hP4β : (P : ℝ) ^ 4 * |(coeff n j : ℝ) * (α - ctr)| ≤ M * (QParam P : ℝ) := by
          rw [abs_mul]
          have h1 : (P : ℝ) ^ 4 * |α - ctr| ≤ (QParam P : ℝ) := by
            have := mul_le_mul_of_nonneg_left hβ_le (by positivity : 0 ≤ (P : ℝ) ^ 4)
            have hcancel : (P : ℝ) ^ 4 * δ = (QParam P : ℝ) := by
              dsimp only [δ]; field_simp [hP_pos.ne']
            linarith
          calc (P : ℝ) ^ 4 * (|(coeff n j : ℝ)| * |α - ctr|)
              = |(coeff n j : ℝ)| * ((P : ℝ) ^ 4 * |α - ctr|) := by ring
            _ ≤ M * (QParam P : ℝ) := mul_le_mul hcj_le h1 (by positivity) hM_pos.le
        have hqleQ : (p.1 : ℝ) ≤ (QParam P : ℝ) := by exact_mod_cast hqQ
        have hbrack : 1 + 8 * Real.pi * (P : ℝ) ^ 4 * |(coeff n j : ℝ) * (α - ctr)| ≤
            (1 + 8 * Real.pi * M) * (QParam P : ℝ) := by
          have : 8 * Real.pi * (P : ℝ) ^ 4 * |(coeff n j : ℝ) * (α - ctr)| ≤
              8 * Real.pi * M * (QParam P : ℝ) := by
            have := mul_le_mul_of_nonneg_left hP4β (by positivity : 0 ≤ 8 * Real.pi)
            linarith
          nlinarith [hQ1]
        calc 2 * (p.1 : ℝ) * (1 + 8 * Real.pi * (P : ℝ) ^ 4 * |(coeff n j : ℝ) * (α - ctr)|)
            ≤ 2 * (QParam P : ℝ) * ((1 + 8 * Real.pi * M) * (QParam P : ℝ)) :=
              mul_le_mul (by linarith) hbrack (by positivity) (by positivity)
          _ = 2 * (1 + 8 * Real.pi * M) * (QParam P : ℝ) ^ 2 := by ring
      have hsum_j : (∑ j : Fin 17, ‖weylSum P ((coeff n j : ℝ) * α) -
            (completeSum p.1 (coeff n j * (p.2 : ℤ)) / (p.1 : ℂ)) *
              vInt P ((coeff n j : ℝ) * (α - ctr))‖) ≤
          34 * (1 + 8 * Real.pi * M) * (QParam P : ℝ) ^ 2 := by
        calc _ ≤ ∑ _j : Fin 17, (2 * (1 + 8 * Real.pi * M) * (QParam P : ℝ) ^ 2) :=
              Finset.sum_le_sum fun j _ => heach_j j
          _ = 34 * (1 + 8 * Real.pi * M) * (QParam P : ℝ) ^ 2 := by simp; ring
      calc (P : ℝ) ^ (17 - 1) * ∑ j : Fin 17, _
          ≤ (P : ℝ) ^ 16 * (34 * (1 + 8 * Real.pi * M) * (QParam P : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_j (by positivity)
        _ = 34 * (1 + 8 * Real.pi * M) * (QParam P : ℝ) ^ 2 * (P : ℝ) ^ 16 := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    have hlen : |(ctr + δ) - (ctr - δ)| = 2 * δ := by
      have : (ctr + δ) - (ctr - δ) = 2 * δ := by ring
      rw [this, abs_of_nonneg (by positivity)]
    rw [hlen] at hint_le
    refine hint_le.trans_eq ?_
    dsimp only [C, δ]
    field_simp [hP_pos.ne']
    ring
  -- Step 4: sum over majorIndex P (cardinality ≤ Q^2) and use Q^5 ≤ P^(1/2)
  have hcard_idx : ((majorIndex P).card : ℝ) ≤ (QParam P : ℝ) ^ 2 := by
    have hsub : majorIndex P ⊆ Finset.Icc 1 (QParam P) ×ˢ Finset.Icc 1 (QParam P) := by
      intro p hp
      rw [mem_majorIndex] at hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1.trans hp.2.1⟩⟩
    have hc : (majorIndex P).card ≤ (QParam P) ^ 2 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_product, Nat.card_Icc, sq]
      simp
    exact_mod_cast hc
  have hQ5 : (QParam P : ℝ) ^ 5 * (P : ℝ) ^ 12 ≤ (P : ℝ) ^ ((25 : ℝ) / 2) := by
    have hq5 : (QParam P : ℝ) ^ (5 : ℕ) ≤ (P : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (QParam P : ℝ) ^ (5 : ℕ)
          ≤ ((P : ℝ) ^ ((1 : ℝ) / 10)) ^ (5 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (QParam_le_rpow P) 5
        _ = (P : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; congr 1; norm_num
    calc (QParam P : ℝ) ^ 5 * (P : ℝ) ^ 12
        ≤ (P : ℝ) ^ ((1 : ℝ) / 2) * (P : ℝ) ^ (12 : ℕ) :=
          mul_le_mul_of_nonneg_right hq5 (by positivity)
      _ = (P : ℝ) ^ ((25 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (P : ℝ) 12, ← Real.rpow_add hP_pos]; congr 1; norm_num
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ majorIndex P,
        ‖(∫ α in majorArc P p.1 (p.2 : ℤ), prodWeyl n P α) -
          (∫ α in majorArc P p.1 (p.2 : ℤ), approx p.1 (p.2 : ℤ) α)‖
      ≤ ∑ _p ∈ majorIndex P, (C * (QParam P : ℝ) ^ 3 * (P : ℝ) ^ 12) :=
        Finset.sum_le_sum harc_err
    _ = ((majorIndex P).card : ℝ) * (C * (QParam P : ℝ) ^ 3 * (P : ℝ) ^ 12) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (QParam P : ℝ) ^ 2 * (C * (QParam P : ℝ) ^ 3 * (P : ℝ) ^ 12) :=
        mul_le_mul_of_nonneg_right hcard_idx (by positivity)
    _ = C * ((QParam P : ℝ) ^ 5 * (P : ℝ) ^ 12) := by ring
    _ ≤ C * (P : ℝ) ^ ((25 : ℝ) / 2) := mul_le_mul_of_nonneg_left hQ5 (by positivity)

/-- Master Hardy–Littlewood circle method asymptotic:
`(∫_0^1 prodWeyl n P α dα) / P^13 → singularSeries n * singularIntegral n` as `P → ∞`. -/
lemma tendsto_integral_prodWeyl_div {n : ℕ} (hn : 0 < n) :
    Filter.Tendsto (fun P : ℕ => (∫ α in (0 : ℝ)..1, prodWeyl n P α) / (P : ℂ) ^ 13)
      Filter.atTop (nhds (singularSeries n * singularIntegral n)) := by
  obtain ⟨Cm, hCm_pos, hCm⟩ := minor_arcs_bound
  obtain ⟨CM, hCM_pos, hCM⟩ := major_arcs_approx hn
  -- QParam P → ∞
  have hQ_tendsto : Filter.Tendsto (fun P : ℕ => (QParam P : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun P : ℕ => (P : ℝ) ^ ((1 : ℝ) / 10) - 1) Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds
    exact Filter.tendsto_atTop_mono (fun P => (rpow_sub_one_lt_QParam P).le) h1
  have hQ_nat_tendsto : Filter.Tendsto QParam Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hQ_tendsto ⊢
    intro b
    obtain ⟨N, hN⟩ := hQ_tendsto (b : ℝ)
    refine ⟨N, fun P hP => ?_⟩
    exact_mod_cast hN P hP
  -- Truncated singular integral → singularIntegral n
  have hJ_tendsto : Filter.Tendsto
      (fun P : ℕ => ∫ γ in (-(QParam P : ℝ))..(QParam P : ℝ), prodV0 n γ)
      Filter.atTop (nhds (singularIntegral n)) := by
    have hneg : Filter.Tendsto (fun P : ℕ => -(QParam P : ℝ)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hQ_tendsto
    exact MeasureTheory.intervalIntegral_tendsto_integral (integrable_prodV0 hn) hneg hQ_tendsto
  -- Truncated singular series → singularSeries n
  have hS_tendsto : Filter.Tendsto
      (fun P : ℕ => ∑ q ∈ Finset.Icc 1 (QParam P), singularTerm n q)
      Filter.atTop (nhds (singularSeries n)) := by
    have hsum := (summable_singularTerm hn).hasSum.tendsto_sum_nat
    have hcomp := hsum.comp (Filter.tendsto_add_atTop_nat 1 |>.comp hQ_nat_tendsto)
    refine hcomp.congr fun P => ?_
    change (∑ q ∈ Finset.range (QParam P + 1), if 1 ≤ q then singularTerm n q else 0) =
      ∑ q ∈ Finset.Icc 1 (QParam P), singularTerm n q
    rw [Finset.sum_range_succ']
    have h0 : (if 1 ≤ (0 : ℕ) then singularTerm n 0 else 0) = 0 := by simp
    rw [h0, add_zero]
    refine Finset.sum_nbij (fun k => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k1 _ k2 _ h; dsimp only at h; omega
    · intro q hq; rw [Finset.mem_coe, Finset.mem_Icc] at hq
      exact ⟨q - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro k _; simp
  -- Main term product tends to singularSeries n * singularIntegral n
  have hmain_tendsto : Filter.Tendsto
      (fun P : ℕ => (∑ q ∈ Finset.Icc 1 (QParam P), singularTerm n q) *
        (∫ γ in (-(QParam P : ℝ))..(QParam P : ℝ), prodV0 n γ))
      Filter.atTop (nhds (singularSeries n * singularIntegral n)) :=
    hS_tendsto.mul hJ_tendsto
  -- Error term tends to 0
  have herr_tendsto : Filter.Tendsto
      (fun P : ℕ => (∫ α in (0 : ℝ)..1, prodWeyl n P α) / (P : ℂ) ^ 13 -
        (∑ q ∈ Finset.Icc 1 (QParam P), singularTerm n q) *
          (∫ γ in (-(QParam P : ℝ))..(QParam P : ℝ), prodV0 n γ))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Filter.Tendsto
        (fun P : ℕ => CM * (P : ℝ) ^ (-(1 : ℝ) / 2) + Cm * (P : ℝ) ^ (-(1 : ℝ) / 100))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun P : ℕ => CM * (P : ℝ) ^ (-(1 : ℝ) / 2)) Filter.atTop (nhds 0) := by
        have heq : (fun P : ℕ => CM * (P : ℝ) ^ (-(1 : ℝ) / 2)) =
            (fun P : ℕ => CM * (P : ℝ) ^ (-((1 : ℝ) / 2))) := by ext P; congr 2; ring
        rw [heq]
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul CM
      have h2 : Filter.Tendsto (fun P : ℕ => Cm * (P : ℝ) ^ (-(1 : ℝ) / 100)) Filter.atTop (nhds 0) := by
        have heq : (fun P : ℕ => Cm * (P : ℝ) ^ (-(1 : ℝ) / 100)) =
            (fun P : ℕ => Cm * (P : ℝ) ^ (-((1 : ℝ) / 100))) := by ext P; congr 2; ring
        rw [heq]
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
          tendsto_natCast_atTop_atTop).const_mul Cm
      simpa using h1.add h2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
    rw [Filter.eventually_atTop]
    refine ⟨1024, fun P hP => ?_⟩
    have hP2 : 2 ≤ P := by omega
    have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
    have hP_cne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP_pos.ne'
    -- Split ∫_0^1 = ∫_{fundDomain P} = ∫_{majorArcs P} + ∫_{minorArcs P}
    have hfd_eq : (∫ α in (0 : ℝ)..1, prodWeyl n P α) =
        (∫ α in majorArcs P, prodWeyl n P α) + (∫ α in minorArcs P, prodWeyl n P α) := by
      set δ : ℝ := (QParam P : ℝ) / (P : ℝ) ^ 4
      have hper := (prodWeyl_periodic n P).intervalIntegral_add_eq 0 δ
      rw [zero_add, add_comm δ 1] at hper
      rw [hper, intervalIntegral.integral_of_le (by linarith : δ ≤ 1 + δ)]
      change (∫ α in fundDomain P, prodWeyl n P α) = _
      have hunion : majorArcs P ∪ minorArcs P = fundDomain P :=
        Set.union_sdiff_cancel (majorArcs_subset_fundDomain hP2)
      have hdisj : Disjoint (majorArcs P) (minorArcs P) := disjoint_sdiff_self_right
      have hint_fd : IntegrableOn (prodWeyl n P) (fundDomain P) volume :=
        ((continuous_prodWeyl n P).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      rw [← hunion, MeasureTheory.setIntegral_union hdisj (measurableSet_minorArcs P)
        (hint_fd.mono_set (majorArcs_subset_fundDomain hP2))
        (hint_fd.mono_set Set.sdiff_subset)]
    rw [hfd_eq]
    have hdiff_eq :
        ((∫ α in majorArcs P, prodWeyl n P α) + (∫ α in minorArcs P, prodWeyl n P α)) / (P : ℂ) ^ 13 -
          (∑ q ∈ Finset.Icc 1 (QParam P), singularTerm n q) *
            (∫ γ in (-(QParam P : ℝ))..(QParam P : ℝ), prodV0 n γ) =
        ((∫ α in majorArcs P, prodWeyl n P α) - (P : ℂ) ^ 13 *
          (∑ q ∈ Finset.Icc 1 (QParam P), singularTerm n q) *
          (∫ γ in (-(QParam P : ℝ))..(QParam P : ℝ), prodV0 n γ)) / (P : ℂ) ^ 13 +
        (∫ α in minorArcs P, prodWeyl n P α) / (P : ℂ) ^ 13 := by
      field_simp [pow_ne_zero 13 hP_cne]
      ring
    rw [hdiff_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_pow, Complex.norm_natCast]
    have hm1 : ‖(∫ α in majorArcs P, prodWeyl n P α) - (P : ℂ) ^ 13 *
        (∑ q ∈ Finset.Icc 1 (QParam P), singularTerm n q) *
        (∫ γ in (-(QParam P : ℝ))..(QParam P : ℝ), prodV0 n γ)‖ / (P : ℝ) ^ 13 ≤
        CM * (P : ℝ) ^ (-(1 : ℝ) / 2) := by
      calc _ ≤ (CM * (P : ℝ) ^ ((25 : ℝ) / 2)) / (P : ℝ) ^ 13 :=
            div_le_div_of_nonneg_right (hCM P hP2) (by positivity)
        _ = CM * ((P : ℝ) ^ ((25 : ℝ) / 2) * (P : ℝ) ^ (-(13 : ℝ))) := by
            rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_natCast (P : ℝ) 13,
              ← Real.rpow_neg hP_pos.le]; norm_num
        _ = CM * (P : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_add hP_pos]; congr 2; norm_num
    have hm2 : ‖∫ α in minorArcs P, prodWeyl n P α‖ / (P : ℝ) ^ 13 ≤
        Cm * (P : ℝ) ^ (-(1 : ℝ) / 100) := by
      calc _ ≤ (Cm * (P : ℝ) ^ ((13 : ℝ) - 1 / 100)) / (P : ℝ) ^ 13 :=
            div_le_div_of_nonneg_right (hCm n P hn hP) (by positivity)
        _ = Cm * ((P : ℝ) ^ ((13 : ℝ) - 1 / 100) * (P : ℝ) ^ (-(13 : ℝ))) := by
            rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_natCast (P : ℝ) 13,
              ← Real.rpow_neg hP_pos.le]; norm_num
        _ = Cm * (P : ℝ) ^ (-(1 : ℝ) / 100) := by
            rw [← Real.rpow_add hP_pos]; congr 2; norm_num
    exact add_le_add hm1 hm2
  have hsum_t := herr_tendsto.add hmain_tendsto
  simpa using hsum_t

/-! ### Section 7a: Reality and positivity of the singular integral `singularIntegral n` -/

/-- Exact real-valued Fourier transform of a real Gaussian with character `e`:
`∫ γ : ℝ, exp(-ε^2 γ^2) * e(γ u) dγ = (√π / ε) * exp(-π^2 u^2 / ε^2)`. -/
lemma integral_gaussian_mul_e {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    (∫ γ : ℝ, (Real.exp (-(ε ^ 2) * γ ^ 2) : ℂ) * e (γ * u)) =
      (((Real.sqrt Real.pi / ε) * Real.exp (-(Real.pi ^ 2 * u ^ 2 / ε ^ 2)) : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < (((ε ^ 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    exact sq_pos_of_pos hε
  have hf := fourierIntegral_gaussian hb ((2 * Real.pi * u : ℝ) : ℂ)
  have hlhs : (fun γ : ℝ => (Real.exp (-(ε ^ 2) * γ ^ 2) : ℂ) * e (γ * u)) =
      (fun γ : ℝ => Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ) * (γ : ℂ)) *
        Complex.exp (-((ε ^ 2 : ℝ) : ℂ) * (γ : ℂ) ^ 2)) := by
    ext γ
    unfold e
    rw [Complex.ofReal_exp, mul_comm]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hlhs, hf]
  have hcpow : ((Real.pi : ℂ) / ((ε ^ 2 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) =
      ((Real.sqrt Real.pi / ε : ℝ) : ℂ) := by
    have harg : (Real.pi : ℂ) / ((ε ^ 2 : ℝ) : ℂ) = ((Real.pi / ε ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [harg, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi / ε ^ 2)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hε.le]
  have hexp : Complex.exp (-(((2 * Real.pi * u : ℝ) : ℂ) ^ 2) / (4 * ((ε ^ 2 : ℝ) : ℂ))) =
      ((Real.exp (-(Real.pi ^ 2 * u ^ 2 / ε ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have hε2 : (ε : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hε.ne')
    push_cast
    field_simp [hε2]
    ring
  rw [hcpow, hexp]
  push_cast; rfl

/-- Lipschitz bound on `[0, 1]` for `t ↦ t^4`: `|a^4 - b^4| ≤ 4 * |a - b|`. -/
lemma quartic_sub_abs_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a ^ 4 - b ^ 4| ≤ 4 * |a - b| := by
  have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
  rw [hfac, abs_mul]
  have hcub : |a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]
    have h1 : a ^ 3 ≤ 1 := by have := pow_le_pow_left₀ ha0 ha1 3; simpa using this
    have h2 : b ^ 3 ≤ 1 := by have := pow_le_pow_left₀ hb0 hb1 3; simpa using this
    have ha2 : a ^ 2 ≤ 1 := by have := pow_le_pow_left₀ ha0 ha1 2; simpa using this
    have hb2 : b ^ 2 ≤ 1 := by have := pow_le_pow_left₀ hb0 hb1 2; simpa using this
    have h3 : a ^ 2 * b ≤ 1 := by nlinarith
    have h4 : a * b ^ 2 ≤ 1 := by nlinarith
    linarith
  have := mul_le_mul_of_nonneg_left hcub (abs_nonneg (a - b))
  linarith

/-- One-dimensional Gaussian integral lower bound over `[0, 1]` around a root `r` of `n * r^4 = F`. -/
lemma inner_gaussian_Icc_lb {n : ℕ} (hn : 0 < n) {ε F r : ℝ} (hε : 0 < ε)
    (hr4 : (n : ℝ) * r ^ 4 = F) (hr_lo : ε / (8 * (n : ℝ)) ≤ r)
    (hr_hi : r + ε / (8 * (n : ℝ)) ≤ 1) :
    Real.sqrt Real.pi * Real.exp (-(Real.pi ^ 2 / 4)) / (4 * (n : ℝ)) ≤
      ∫ s : ℝ, (Real.sqrt Real.pi / ε) *
        Real.exp (-(Real.pi ^ 2 * (F - (n : ℝ) * s ^ 4) ^ 2 / ε ^ 2))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set μ1 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ1 := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  set hw : ℝ := ε / (8 * (n : ℝ))
  have hhw_pos : 0 < hw := by positivity
  set J : Set ℝ := Set.Icc (r - hw) (r + hw)
  have hJ_sub : J ⊆ Set.Icc (0 : ℝ) 1 := by
    intro s hs; rw [Set.mem_Icc] at hs ⊢
    constructor <;> linarith
  let f : ℝ → ℝ := fun s => (Real.sqrt Real.pi / ε) *
    Real.exp (-(Real.pi ^ 2 * (F - (n : ℝ) * s ^ 4) ^ 2 / ε ^ 2))
  have hf_nn : ∀ s, 0 ≤ f s := fun s => by dsimp only [f]; positivity
  have hf_int : Integrable f μ1 := by
    have hf_cont : Continuous f := by
      dsimp only [f]
      refine continuous_const.mul (Real.continuous_exp.comp ?_)
      exact Continuous.neg (Continuous.div_const (continuous_const.mul
        ((continuous_const.sub (continuous_const.mul (continuous_pow 4))).pow 2)) _)
    refine (integrable_const (Real.sqrt Real.pi / ε)).mono' hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (hf_nn s)]
    dsimp only [f]
    have hexp1 : Real.exp (-(Real.pi ^ 2 * (F - (n : ℝ) * s ^ 4) ^ 2 / ε ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.pi ^ 2 * (F - (n : ℝ) * s ^ 4) ^ 2 / ε ^ 2 := by positivity
      linarith
    calc (Real.sqrt Real.pi / ε) * Real.exp _ ≤ (Real.sqrt Real.pi / ε) * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = Real.sqrt Real.pi / ε := mul_one _
  have hf_on_J : ∀ s ∈ J,
      (Real.sqrt Real.pi / ε) * Real.exp (-(Real.pi ^ 2 / 4)) ≤ f s := by
    intro s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hJ_sub hs
    have hdiff_s : |r - s| ≤ hw := by
      rw [Set.mem_Icc] at hs; rw [abs_le]; constructor <;> linarith
    have hG_le : |F - (n : ℝ) * s ^ 4| ≤ ε / 2 := by
      rw [← hr4, ← mul_sub, abs_mul, abs_of_pos hn_pos]
      have hq := quartic_sub_abs_le (by linarith : 0 ≤ r) (by linarith : r ≤ 1) hs01.1 hs01.2
      calc (n : ℝ) * |r ^ 4 - s ^ 4|
          ≤ (n : ℝ) * (4 * |r - s|) := mul_le_mul_of_nonneg_left hq hn_pos.le
        _ ≤ (n : ℝ) * (4 * hw) := mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
        _ = ε / 2 := by dsimp only [hw]; field_simp [hn_pos.ne']; ring
    have hsq_le : (F - (n : ℝ) * s ^ 4) ^ 2 ≤ ε ^ 2 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hG_le 2
      rw [sq_abs] at this
      linarith [show (ε / 2) ^ 2 = ε ^ 2 / 4 by ring]
    dsimp only [f]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hquot : Real.pi ^ 2 * (F - (n : ℝ) * s ^ 4) ^ 2 / ε ^ 2 ≤ Real.pi ^ 2 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]
      nlinarith [sq_nonneg Real.pi]
    linarith
  have h1 : (∫ s in J, f s ∂μ1) ≤ ∫ s : ℝ, f s ∂μ1 :=
    MeasureTheory.setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  have h2 : (∫ _s in J, ((Real.sqrt Real.pi / ε) * Real.exp (-(Real.pi ^ 2 / 4))) ∂μ1) ≤
      ∫ s in J, f s ∂μ1 :=
    MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
      hf_int.integrableOn measurableSet_Icc hf_on_J
  have hμJ : μ1.real J = 2 * hw := by
    rw [Measure.real, Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hJ_sub,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hconst_int : (∫ _s in J, ((Real.sqrt Real.pi / ε) * Real.exp (-(Real.pi ^ 2 / 4))) ∂μ1) =
      Real.sqrt Real.pi * Real.exp (-(Real.pi ^ 2 / 4)) / (4 * (n : ℝ)) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, hμJ]
    dsimp only [hw]
    field_simp [hε.ne', hn_pos.ne']
    ring
  linarith

/-- Sum of the first 16 coefficients is `4 * (1 + 5 + 25 + 125) = 624`. -/
lemma sum_coeff16 (n : ℕ) : (∑ i : Fin 16, (coeff n i.castSucc : ℝ)) = 624 := by
  have heq : ∀ i : Fin 16, coeff n i.castSucc =
      if i.val < 4 then 1 else if i.val < 8 then 5 else if i.val < 12 then 25 else 125 := by
    intro i
    unfold coeff
    have hi : (i.castSucc : Fin 17).val < 16 := i.isLt
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  have hZ : (∑ i : Fin 16, coeff n i.castSucc) = 624 := by
    simp_rw [heq]; decide
  exact_mod_cast hZ

/-- The singular integral `singularIntegral n` is real and strictly positive for all `n ≥ 1`. -/
lemma singularIntegral_real_pos {n : ℕ} (hn : 0 < n) :
    (singularIntegral n).im = 0 ∧ 0 < (singularIntegral n).re := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  -- Part 1: Reality (singularIntegral n).im = 0
  have him : (singularIntegral n).im = 0 := by
    have hconj : starRingEnd ℂ (singularIntegral n) = singularIntegral n := by
      unfold singularIntegral
      have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (integrable_prodV0 hn)
      change Complex.conjCLE.toContinuousLinearMap (∫ γ : ℝ, prodV0 n γ) = _
      rw [← hcomm]
      have heq : (fun γ : ℝ => Complex.conjCLE.toContinuousLinearMap (prodV0 n γ)) =
          (fun γ : ℝ => prodV0 n (-γ)) := by
        ext γ
        change starRingEnd ℂ (prodV0 n γ) = prodV0 n (-γ)
        exact (prodV0_neg n γ).symm
      rw [heq, MeasureTheory.integral_neg_eq_self]
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  refine ⟨him, ?_⟩
  -- Part 2: Strict positivity via Gaussian smoothing + Fubini + explicit interior box
  let μ1 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μ16 : Measure (Fin 16 → ℝ) := Measure.pi (fun _ : Fin 16 => μ1)
  have : IsFiniteMeasure μ1 := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ16 := inferInstance
  let F16 : (Fin 16 → ℝ) → ℝ := fun y => ∑ i : Fin 16, (coeff n i.castSucc : ℝ) * (y i) ^ 4
  have hprodV0_eq : ∀ γ : ℝ, prodV0 n γ =
      ∫ p : ℝ × (Fin 16 → ℝ), e (γ * (F16 p.2 - (n : ℝ) * p.1 ^ 4)) ∂(μ1.prod μ16) := by
    intro γ
    have hsplit17 : prodV0 n γ =
        v0 (-(n : ℝ) * γ) * ∏ i : Fin 16, v0 ((coeff n i.castSucc : ℝ) * γ) := by
      unfold prodV0
      rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      have hlast : (coeff n (Fin.last 16) : ℝ) = -(n : ℝ) := by
        change (coeff n ⟨16, by omega⟩ : ℝ) = -(n : ℝ)
        rw [coeff_last]; push_cast; rfl
      rw [hlast]
    have hv0_eq : ∀ c : ℝ, v0 (c * γ) = ∫ t : ℝ, e (c * γ * t ^ 4) ∂μ1 := by
      intro c
      unfold v0
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hpi16 : (∏ i : Fin 16, v0 ((coeff n i.castSucc : ℝ) * γ)) =
        ∫ y : Fin 16 → ℝ, e (γ * F16 y) ∂μ16 := by
      simp_rw [hv0_eq]
      rw [← MeasureTheory.integral_fin_nat_prod_eq_prod]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      have hprod_e : ∀ (s : Finset (Fin 16)),
          (∏ i ∈ s, e ((coeff n i.castSucc : ℝ) * γ * (y i) ^ 4)) =
            e (γ * ∑ i ∈ s, (coeff n i.castSucc : ℝ) * (y i) ^ 4) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp [e_zero]
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih, ← e_add]
          congr 1; ring
      exact hprod_e Finset.univ
    rw [hsplit17, hv0_eq, hpi16, ← MeasureTheory.integral_prod_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [← e_add]
    congr 1; ring
  -- Choose interior real solution (s0, ..., s0, s16) in (0, 1)^17
  let s0 : ℝ := if n ≤ 624 then (1 / 2 : ℝ) * ((n : ℝ) / 624) ^ ((1 : ℝ) / 4) else 1 / 2
  let s16 : ℝ := if n ≤ 624 then 1 / 2 else (1 / 2 : ℝ) * (624 / (n : ℝ)) ^ ((1 : ℝ) / 4)
  have hs0_pos : 0 < s0 := by dsimp only [s0]; split_ifs <;> positivity
  have hs0_le : s0 ≤ 1 / 2 := by
    dsimp only [s0]
    split_ifs with hle
    · have hr : (n : ℝ) / 624 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast hle
      have hr4 : ((n : ℝ) / 624) ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one (by positivity) hr (by norm_num)
      linarith
    · exact le_rfl
  have hs16_pos : 0 < s16 := by dsimp only [s16]; split_ifs <;> positivity
  have hs16_le : s16 ≤ 1 / 2 := by
    dsimp only [s16]
    split_ifs with hle
    · exact le_rfl
    · have hr : 624 / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; exact_mod_cast (by omega : 624 ≤ n)
      have hr4 : (624 / (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one (by positivity) hr (by norm_num)
      linarith
  have hsol_eq : 624 * s0 ^ 4 = (n : ℝ) * s16 ^ 4 := by
    dsimp only [s0, s16]
    split_ifs
    · have h4 : (((n : ℝ) / 624) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) / 624 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [mul_pow, h4]; field_simp
    · have h4 : ((624 / (n : ℝ)) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 624 / (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [mul_pow, h4]; field_simp [hn_pos.ne']
  -- Build box B16 = [s0 - δ1, s0 + δ1]^16 ⊂ (0, 1)^16
  let η : ℝ := min (s0 / 2) (s16 / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_s0 : η ≤ s0 / 2 := min_le_left _ _
  have hη_s16 : η ≤ s16 / 2 := min_le_right _ _
  have hgap_lo : 0 < (n : ℝ) * (s16 ^ 4 - (s16 - η / 2) ^ 4) := by
    have hpow : (s16 - η / 2) ^ 4 < s16 ^ 4 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    exact mul_pos hn_pos (by linarith)
  have hgap_hi : 0 < (n : ℝ) * ((s16 + η / 2) ^ 4 - s16 ^ 4) := by
    have hpow : s16 ^ 4 < (s16 + η / 2) ^ 4 := pow_lt_pow_left₀ (by linarith) hs16_pos.le (by norm_num)
    exact mul_pos hn_pos (by linarith)
  let δ1 : ℝ := min (η / 2) (min ((n : ℝ) * (s16 ^ 4 - (s16 - η / 2) ^ 4))
    ((n : ℝ) * ((s16 + η / 2) ^ 4 - s16 ^ 4)) / 2496)
  have hδ1_pos : 0 < δ1 := lt_min (by linarith) (div_pos (lt_min hgap_lo hgap_hi) (by norm_num))
  let I0 : Set ℝ := Set.Icc (s0 - δ1) (s0 + δ1)
  let B16 : Set (Fin 16 → ℝ) := Set.univ.pi (fun _ : Fin 16 => I0)
  have hI0_sub : I0 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht; rw [Set.mem_Icc] at ht ⊢
    have hδ1_le : δ1 ≤ η / 2 := min_le_left _ _
    constructor <;> linarith
  -- Uniform root containment on B16
  have hroot_B16 : ∀ y ∈ B16, ∃ r : ℝ,
      (n : ℝ) * r ^ 4 = F16 y ∧ s16 - η / 2 ≤ r ∧ r ≤ s16 + η / 2 := by
    intro y hy
    have hFy_diff : |F16 y - (n : ℝ) * s16 ^ 4| ≤ 2496 * δ1 := by
      have hF_const : (n : ℝ) * s16 ^ 4 = ∑ i : Fin 16, (coeff n i.castSucc : ℝ) * s0 ^ 4 := by
        rw [← Finset.sum_mul, sum_coeff16, hsol_eq]
      rw [hF_const]
      dsimp only [F16]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i : Fin 16,
          |(coeff n i.castSucc : ℝ) * (y i) ^ 4 - (coeff n i.castSucc : ℝ) * s0 ^ 4| ≤
            (coeff n i.castSucc : ℝ) * (4 * δ1) := by
        intro i
        have hyi : y i ∈ I0 := hy i (Set.mem_univ i)
        have hyi01 : y i ∈ Set.Icc (0 : ℝ) 1 := hI0_sub hyi
        have hci_nn : 0 ≤ (coeff n i.castSucc : ℝ) := by
          unfold coeff; simp only [Fin.val_castSucc]; have hi := i.isLt
          split_ifs <;> norm_num
        rw [← mul_sub, abs_mul, abs_of_nonneg hci_nn]
        refine mul_le_mul_of_nonneg_left ?_ hci_nn
        have hq := quartic_sub_abs_le hyi01.1 hyi01.2 hs0_pos.le (by linarith)
        have hdiff : |y i - s0| ≤ δ1 := by
          rw [Set.mem_Icc] at hyi; rw [abs_le]; constructor <;> linarith
        linarith
      calc ∑ i : Fin 16, |(coeff n i.castSucc : ℝ) * (y i) ^ 4 - (coeff n i.castSucc : ℝ) * s0 ^ 4|
          ≤ ∑ i : Fin 16, (coeff n i.castSucc : ℝ) * (4 * δ1) := Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin 16, (coeff n i.castSucc : ℝ)) * (4 * δ1) := (Finset.sum_mul _ _ _).symm
        _ = 2496 * δ1 := by rw [sum_coeff16]; ring
    have h2496_lo : 2496 * δ1 ≤ (n : ℝ) * (s16 ^ 4 - (s16 - η / 2) ^ 4) := by
      have h1 : δ1 ≤ min ((n : ℝ) * (s16 ^ 4 - (s16 - η / 2) ^ 4))
          ((n : ℝ) * ((s16 + η / 2) ^ 4 - s16 ^ 4)) / 2496 := min_le_right _ _
      have h2 := min_le_left ((n : ℝ) * (s16 ^ 4 - (s16 - η / 2) ^ 4))
        ((n : ℝ) * ((s16 + η / 2) ^ 4 - s16 ^ 4))
      linarith
    have h2496_hi : 2496 * δ1 ≤ (n : ℝ) * ((s16 + η / 2) ^ 4 - s16 ^ 4) := by
      have h1 : δ1 ≤ min ((n : ℝ) * (s16 ^ 4 - (s16 - η / 2) ^ 4))
          ((n : ℝ) * ((s16 + η / 2) ^ 4 - s16 ^ 4)) / 2496 := min_le_right _ _
      have h2 := min_le_right ((n : ℝ) * (s16 ^ 4 - (s16 - η / 2) ^ 4))
        ((n : ℝ) * ((s16 + η / 2) ^ 4 - s16 ^ 4))
      linarith
    have hFy_bounds : (n : ℝ) * (s16 - η / 2) ^ 4 ≤ F16 y ∧
        F16 y ≤ (n : ℝ) * (s16 + η / 2) ^ 4 := by
      have hab := abs_le.mp hFy_diff
      constructor <;> linarith
    have hFy_nn : 0 ≤ F16 y := le_trans (by positivity) hFy_bounds.1
    refine ⟨(F16 y / (n : ℝ)) ^ ((1 : ℝ) / 4), ?_, ?_, ?_⟩
    · have h1 : ((F16 y / (n : ℝ)) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = F16 y / (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hFy_nn hn_pos.le)]; norm_num
      rw [h1, mul_div_cancel₀ _ hn_pos.ne']
    · have hlo_nn : 0 ≤ s16 - η / 2 := by linarith
      have hdiv : (s16 - η / 2) ^ (4 : ℕ) ≤ F16 y / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]; linarith [hFy_bounds.1]
      calc s16 - η / 2 = ((s16 - η / 2) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlo_nn]; norm_num
        _ ≤ (F16 y / (n : ℝ)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
    · have hhi_nn : 0 ≤ s16 + η / 2 := by linarith
      have hdiv : F16 y / (n : ℝ) ≤ (s16 + η / 2) ^ (4 : ℕ) := by
        rw [div_le_iff₀ hn_pos]; linarith [hFy_bounds.2]
      calc (F16 y / (n : ℝ)) ^ ((1 : ℝ) / 4)
          ≤ ((s16 + η / 2) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (div_nonneg hFy_nn hn_pos.le) hdiv (by norm_num)
        _ = s16 + η / 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hhi_nn]; norm_num
  -- Lower bound c0 > 0 independent of ε for 0 < ε ≤ 4 * n * η
  let c0 : ℝ := (2 * δ1) ^ 16 * (Real.sqrt Real.pi * Real.exp (-(Real.pi ^ 2 / 4)) / (4 * (n : ℝ)))
  have hc0_pos : 0 < c0 := by positivity
  have hlower : ∀ ε : ℝ, 0 < ε → ε ≤ 4 * (n : ℝ) * η →
      c0 ≤ (∫ γ : ℝ, (Real.exp (-(ε ^ 2) * γ ^ 2) : ℂ) * prodV0 n γ).re := by
    intro ε hε hε_le
    let g_joint : ℝ × (ℝ × (Fin 16 → ℝ)) → ℂ := fun q =>
      (Real.exp (-(ε ^ 2) * q.1 ^ 2) : ℂ) * e (q.1 * (F16 q.2.2 - (n : ℝ) * q.2.1 ^ 4))
    have hcont_joint : Continuous g_joint := by
      dsimp only [g_joint, F16]
      refine (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.pow 2)))).mul ?_
      refine continuous_e.comp (continuous_fst.mul ?_)
      refine (continuous_finsetSum _ fun i _ => continuous_const.mul
        (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).pow 4)).sub ?_
      exact continuous_const.mul ((continuous_fst.comp continuous_snd).pow 4)
    have hint_joint : Integrable g_joint (volume.prod (μ1.prod μ16)) := by
      have hgauss : Integrable (fun γ : ℝ => Real.exp (-(ε ^ 2) * γ ^ 2)) volume :=
        integrable_exp_neg_mul_sq (sq_pos_of_pos hε)
      have hconst1 : Integrable (fun _ : ℝ × (Fin 16 → ℝ) => (1 : ℝ)) (μ1.prod μ16) :=
        integrable_const 1
      have hdom : Integrable (fun q : ℝ × (ℝ × (Fin 16 → ℝ)) =>
          Real.exp (-(ε ^ 2) * q.1 ^ 2) * (1 : ℝ)) (volume.prod (μ1.prod μ16)) :=
        hgauss.mul_prod hconst1
      refine hdom.mono' hcont_joint.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
      dsimp only [g_joint]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_e, mul_one]
    have hswap : (∫ γ : ℝ, (Real.exp (-(ε ^ 2) * γ ^ 2) : ℂ) * prodV0 n γ) =
        ∫ p : ℝ × (Fin 16 → ℝ),
          (((Real.sqrt Real.pi / ε) *
            Real.exp (-(Real.pi ^ 2 * (F16 p.2 - (n : ℝ) * p.1 ^ 4) ^ 2 / ε ^ 2)) : ℝ) : ℂ)
          ∂(μ1.prod μ16) := by
      have hrew : (fun γ : ℝ => (Real.exp (-(ε ^ 2) * γ ^ 2) : ℂ) * prodV0 n γ) =
          (fun γ : ℝ => ∫ p : ℝ × (Fin 16 → ℝ), g_joint (γ, p) ∂(μ1.prod μ16)) := by
        ext γ
        rw [hprodV0_eq γ, ← MeasureTheory.integral_const_mul]
      rw [hrew, MeasureTheory.integral_integral_swap hint_joint]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [g_joint]
      exact integral_gaussian_mul_e hε _
    rw [hswap]
    let K : ℝ × (Fin 16 → ℝ) → ℝ := fun p =>
      (Real.sqrt Real.pi / ε) *
        Real.exp (-(Real.pi ^ 2 * (F16 p.2 - (n : ℝ) * p.1 ^ 4) ^ 2 / ε ^ 2))
    have hK_nn : ∀ p, 0 ≤ K p := fun p => by dsimp only [K]; positivity
    have hK_cont : Continuous K := by
      dsimp only [K, F16]
      refine continuous_const.mul (Real.continuous_exp.comp ?_)
      refine Continuous.neg (Continuous.div_const (continuous_const.mul (Continuous.pow ?_ 2)) _)
      refine (continuous_finsetSum _ fun i _ => continuous_const.mul
        (((continuous_apply i).comp continuous_snd).pow 4)).sub ?_
      exact continuous_const.mul (continuous_fst.pow 4)
    have hK_bdd : ∀ p, ‖K p‖ ≤ Real.sqrt Real.pi / ε := fun p => by
      rw [Real.norm_of_nonneg (hK_nn p)]
      dsimp only [K]
      have hexp1 : Real.exp (-(Real.pi ^ 2 * (F16 p.2 - (n : ℝ) * p.1 ^ 4) ^ 2 / ε ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ Real.pi ^ 2 * (F16 p.2 - (n : ℝ) * p.1 ^ 4) ^ 2 / ε ^ 2 := by positivity
        linarith
      calc (Real.sqrt Real.pi / ε) * Real.exp _ ≤ (Real.sqrt Real.pi / ε) * 1 :=
            mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = Real.sqrt Real.pi / ε := mul_one _
    have hK_int : Integrable K (μ1.prod μ16) :=
      (integrable_const (Real.sqrt Real.pi / ε)).mono' hK_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall hK_bdd)
    have hre_eq : (∫ p : ℝ × (Fin 16 → ℝ), ((K p : ℝ) : ℂ) ∂(μ1.prod μ16)).re =
        ∫ p : ℝ × (Fin 16 → ℝ), K p ∂(μ1.prod μ16) := by
      have hcomm := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hK_int)
      change Complex.reCLM (∫ p, Complex.ofRealCLM (K p) ∂(μ1.prod μ16)) = _
      rw [← hcomm]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp
    rw [hre_eq, MeasureTheory.integral_prod_symm _ hK_int]
    have hB16_meas : MeasurableSet B16 := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have houter_int : Integrable (fun y : Fin 16 → ℝ => ∫ s : ℝ, K (s, y) ∂μ1) μ16 :=
      hK_int.integral_prod_right
    have hrestrict : (∫ y in B16, ∫ s : ℝ, K (s, y) ∂μ1 ∂μ16) ≤
        ∫ y : Fin 16 → ℝ, ∫ s : ℝ, K (s, y) ∂μ1 ∂μ16 :=
      MeasureTheory.setIntegral_le_integral houter_int
        (Filter.Eventually.of_forall fun y => MeasureTheory.integral_nonneg fun s => hK_nn (s, y))
    refine le_trans ?_ hrestrict
    have hinner_lb : ∀ y ∈ B16,
        Real.sqrt Real.pi * Real.exp (-(Real.pi ^ 2 / 4)) / (4 * (n : ℝ)) ≤
          ∫ s : ℝ, K (s, y) ∂μ1 := by
      intro y hy
      obtain ⟨r, hr4, hr_lo, hr_hi⟩ := hroot_B16 y hy
      have hhw : ε / (8 * (n : ℝ)) ≤ η / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hε_le]
      have hr_lo' : ε / (8 * (n : ℝ)) ≤ r := by linarith only [hhw, hr_lo, hη_s16, hη_pos]
      have hr_hi' : r + ε / (8 * (n : ℝ)) ≤ 1 := by linarith only [hhw, hr_hi, hη_s16, hs16_le]
      dsimp only [K, μ1]
      exact inner_gaussian_Icc_lb hn hε hr4 hr_lo' hr_hi'
    have hμB16 : μ16.real B16 = (2 * δ1) ^ 16 := by
      rw [Measure.real]
      have hpi : μ16 B16 = ∏ _i : Fin 16, μ1 I0 := Measure.pi_pi _ _
      rw [hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
      have hμI0 : (μ1 I0).toReal = 2 * δ1 := by
        rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hI0_sub,
          Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hδ1_pos])]
        ring
      rw [hμI0]
    have hconst_outer : (∫ _y in B16,
        (Real.sqrt Real.pi * Real.exp (-(Real.pi ^ 2 / 4)) / (4 * (n : ℝ))) ∂μ16) = c0 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, hμB16]
    rw [← hconst_outer]
    exact MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
      houter_int.integrableOn hB16_meas hinner_lb
  -- Part 3: Pass to the limit ε_k = 1 / (k + 1) → 0 via Dominated Convergence
  let εseq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hDCT : Filter.Tendsto
      (fun k : ℕ => ∫ γ : ℝ, (Real.exp (-(εseq k ^ 2) * γ ^ 2) : ℂ) * prodV0 n γ)
      Filter.atTop (nhds (singularIntegral n)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun γ => ‖prodV0 n γ‖) ?_
      (integrable_prodV0 hn).norm ?_ ?_
    · intro k
      exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2)))).mul (continuous_prodV0 n)).aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun γ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp1 : Real.exp (-(εseq k ^ 2) * γ ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ εseq k ^ 2 * γ ^ 2 := by positivity
        linarith
      calc Real.exp (-(εseq k ^ 2) * γ ^ 2) * ‖prodV0 n γ‖
          ≤ 1 * ‖prodV0 n γ‖ := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
        _ = ‖prodV0 n γ‖ := one_mul _
    · refine Filter.Eventually.of_forall fun γ => ?_
      have hε0 : Filter.Tendsto εseq Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have harg : Filter.Tendsto (fun k : ℕ => -(εseq k ^ 2) * γ ^ 2) Filter.atTop (nhds 0) := by
        have h1 := ((hε0.pow 2).neg).mul_const (γ ^ 2)
        simpa using h1
      have hexp1 : Filter.Tendsto (fun k : ℕ => (Real.exp (-(εseq k ^ 2) * γ ^ 2) : ℂ))
          Filter.atTop (nhds 1) := by
        have h1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp
          ((Real.continuous_exp.continuousAt.tendsto).comp harg)
        change Filter.Tendsto (fun k : ℕ => (Real.exp (-(εseq k ^ 2) * γ ^ 2) : ℂ))
          Filter.atTop (nhds ((Real.exp 0 : ℝ) : ℂ)) at h1
        rwa [Real.exp_zero, Complex.ofReal_one] at h1
      simpa using hexp1.mul_const (prodV0 n γ)
  have hDCT_re : Filter.Tendsto
      (fun k : ℕ => (∫ γ : ℝ, (Real.exp (-(εseq k ^ 2) * γ ^ 2) : ℂ) * prodV0 n γ).re)
      Filter.atTop (nhds (singularIntegral n).re) :=
    (Complex.continuous_re.continuousAt.tendsto).comp hDCT
  have hev_lb : ∀ᶠ k : ℕ in Filter.atTop,
      c0 ≤ (∫ γ : ℝ, (Real.exp (-(εseq k ^ 2) * γ ^ 2) : ℂ) * prodV0 n γ).re := by
    have hε0 : Filter.Tendsto εseq Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hev := (tendsto_order.mp hε0).2 (4 * (n : ℝ) * η) (by positivity)
    filter_upwards [hev] with k hk
    exact hlower (εseq k) (by dsimp only [εseq]; positivity) hk.le
  exact lt_of_lt_of_le hc0_pos (ge_of_tendsto hDCT_re hev_lb)

/-! ### Section 7b: Reality, multiplicativity, Hensel lifting, and positivity of `singularSeries n` -/

lemma completeSum_congr_zmod (q : ℕ) [NeZero q] {a b : ℤ} (h : (a : ZMod q) = (b : ZMod q)) :
    completeSum q a = completeSum q b := by
  rw [completeSum_eq_sum_zmod, completeSum_eq_sum_zmod, h]

lemma singularTerm_one (n : ℕ) : singularTerm n 1 = 1 := by
  unfold singularTerm completeSum
  simp [e_zero]

/-- Each summand `singularTerm n q` (`q ≥ 1`) is real: `(singularTerm n q).im = 0`. -/
lemma singularTerm_im_zero (n q : ℕ) (hq : 1 ≤ q) : (singularTerm n q).im = 0 := by
  have hconj : starRingEnd ℂ (singularTerm n q) = singularTerm n q := by
    by_cases hq1 : q = 1
    · subst hq1; rw [singularTerm_one, map_one]
    · have hq2 : 2 ≤ q := by omega
      have : NeZero q := ⟨by omega⟩
      unfold singularTerm
      rw [map_sum]
      refine Finset.sum_nbij (fun a => q - a) ?_ ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
        have halt : a < q := by
          rcases eq_or_lt_of_le ha.1.2 with haq | hlt
          · rw [haq] at ha; have : q = 1 := by simpa using ha.2
            omega
          · exact hlt
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.eq_one_of_dvd_one
        have hd1 : Nat.gcd (q - a) q ∣ q - a := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd (q - a) q ∣ q := Nat.gcd_dvd_right _ _
        have hda : Nat.gcd (q - a) q ∣ a := (Nat.dvd_sub_iff_right halt.le hd2).mp hd1
        have hdg : Nat.gcd (q - a) q ∣ Nat.gcd a q := Nat.dvd_gcd hda hd2
        rwa [ha.2.gcd_eq_one] at hdg
      · intro a1 ha1 a2 ha2 heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha1 ha2
        dsimp only at heq; omega
      · intro b hb
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb
        have hblt : b < q := by
          rcases eq_or_lt_of_le hb.1.2 with hbq | hlt
          · rw [hbq] at hb; have : q = 1 := by simpa using hb.2
            omega
          · exact hlt
        refine ⟨q - b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩),
          by dsimp only; omega⟩
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.eq_one_of_dvd_one
        have hd1 : Nat.gcd (q - b) q ∣ q - b := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd (q - b) q ∣ q := Nat.gcd_dvd_right _ _
        have hdb : Nat.gcd (q - b) q ∣ b := (Nat.dvd_sub_iff_right hblt.le hd2).mp hd1
        have hdg : Nat.gcd (q - b) q ∣ Nat.gcd b q := Nat.dvd_gcd hdb hd2
        rwa [hb.2.gcd_eq_one] at hdg
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_Icc] at ha
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_div₀, Complex.conj_natCast]
        congr 1
        rw [← completeSum_neg]
        refine completeSum_congr_zmod q ?_
        have hsub : ((q - a : ℕ) : ℤ) = (q : ℤ) - (a : ℤ) := Nat.cast_sub ha.1.2
        rw [hsub]
        push_cast
        simp
  have h := congrArg Complex.im hconj
  simp only [Complex.conj_im] at h
  linarith

/-- Chinese Remainder Theorem multiplicativity of `completeSum`. -/
lemma completeSum_mul_coprime {q1 q2 : ℕ} (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hcop : Nat.Coprime q1 q2)
    (a1 a2 : ℤ) :
    completeSum (q1 * q2) (a1 * (q2 : ℤ) + a2 * (q1 : ℤ)) =
      completeSum q1 a1 * completeSum q2 a2 := by
  have : NeZero q1 := ⟨by omega⟩
  have : NeZero q2 := ⟨by omega⟩
  have : NeZero (q1 * q2) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [completeSum_eq_sum_zmod (q1 * q2), completeSum_eq_sum_zmod q1, completeSum_eq_sum_zmod q2]
  let crt := ZMod.chineseRemainder hcop
  have hterm : ∀ x : ZMod (q1 * q2),
      eZMod (q1 * q2) (((a1 * (q2 : ℤ) + a2 * (q1 : ℤ) : ℤ) : ZMod (q1 * q2)) * x ^ 4) =
      eZMod q1 ((a1 : ZMod q1) * (crt x).1 ^ 4) * eZMod q2 ((a2 : ZMod q2) * (crt x).2 ^ 4) := by
    intro x
    set r := x.val
    have hx : (r : ZMod (q1 * q2)) = x := ZMod.natCast_zmod_val x
    have hcrt_nat : crt (r : ZMod (q1 * q2)) = ((r : ZMod q1), (r : ZMod q2)) := by
      rw [map_natCast]; rfl
    have h1 : (crt x).1 = (r : ZMod q1) := by rw [← hx, hcrt_nat]
    have h2 : (crt x).2 = (r : ZMod q2) := by rw [← hx, hcrt_nat]
    rw [h1, h2]
    conv_lhs => rw [← hx]
    have hl : (((a1 * (q2 : ℤ) + a2 * (q1 : ℤ)) * (r : ℤ) ^ 4 : ℤ) : ZMod (q1 * q2)) =
        ((a1 * (q2 : ℤ) + a2 * (q1 : ℤ) : ℤ) : ZMod (q1 * q2)) * (r : ZMod (q1 * q2)) ^ 4 := by
      push_cast; rfl
    have hr1 : ((a1 * (r : ℤ) ^ 4 : ℤ) : ZMod q1) = (a1 : ZMod q1) * (r : ZMod q1) ^ 4 := by
      push_cast; rfl
    have hr2 : ((a2 * (r : ℤ) ^ 4 : ℤ) : ZMod q2) = (a2 : ZMod q2) * (r : ZMod q2) ^ 4 := by
      push_cast; rfl
    rw [← hl, ← hr1, ← hr2, eZMod_intCast, eZMod_intCast, eZMod_intCast, ← e_add]
    congr 1
    have hq1_ne : (q1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq2_ne : (q2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hq1_ne, hq2_ne]
  simp_rw [hterm]
  rw [← Equiv.sum_comp crt.symm.toEquiv]
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, RingEquiv.apply_symm_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x1 _ => (Finset.mul_sum _ _ _).symm

/-- Rewrite `singularTerm n q` over `ZMod q` (residues coprime to `q`). -/
lemma singularTerm_eq_sum_zmod (n q : ℕ) [NeZero q] :
    singularTerm n q =
      ∑ a ∈ (Finset.univ : Finset (ZMod q)).filter (fun a => Nat.Coprime a.val q),
        ∏ j : Fin 17, (completeSum q (coeff n j * (a.val : ℤ)) / (q : ℂ)) := by
  by_cases hq1 : q = 1
  · subst hq1
    rw [singularTerm_one]
    have hfilt : (Finset.univ : Finset (ZMod 1)).filter (fun a => Nat.Coprime a.val 1) = {0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.coprime_one_right_eq_true, true_iff]
      exact Subsingleton.elim a 0
    rw [hfilt, Finset.sum_singleton]
    simp [completeSum, e_zero]
  · unfold singularTerm
    refine Finset.sum_nbij (fun a : ℕ => (a : ZMod q)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_filter]
      have halt : a < q := by
        rcases eq_or_lt_of_le ha.1.2 with haq | hlt
        · rw [haq] at ha; have : q = 1 := by simpa using ha.2
          omega
        · exact hlt
      exact ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt halt]; exact ha.2⟩
    · intro a1 ha1 a2 ha2 heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha1 ha2
      have h1lt : a1 < q := by
        rcases eq_or_lt_of_le ha1.1.2 with haq | hlt
        · rw [haq] at ha1; have : q = 1 := by simpa using ha1.2
          omega
        · exact hlt
      have h2lt : a2 < q := by
        rcases eq_or_lt_of_le ha2.1.2 with haq | hlt
        · rw [haq] at ha2; have : q = 1 := by simpa using ha2.2
          omega
        · exact hlt
      have hv := congrArg ZMod.val heq
      dsimp only at hv
      rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz
      have hz_pos : 1 ≤ z.val := by
        rcases Nat.eq_zero_or_pos z.val with h0 | hpos
        · rw [h0] at hz; have : q = 1 := by simpa using hz.2
          omega
        · exact hpos
      refine ⟨z.val, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hz_pos, (ZMod.val_lt z).le⟩, hz.2⟩), ZMod.natCast_zmod_val z⟩
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      have halt : a < q := by
        rcases eq_or_lt_of_le ha.1.2 with haq | hlt
        · rw [haq] at ha; have : q = 1 := by simpa using ha.2
          omega
        · exact hlt
      rw [ZMod.val_natCast_of_lt halt]

/-- Multiplicativity of the singular series terms: for `Nat.Coprime q1 q2`,
`singularTerm n (q1 * q2) = singularTerm n q1 * singularTerm n q2`. -/
lemma singularTerm_mul_coprime (n : ℕ) {q1 q2 : ℕ} (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2)
    (hcop : Nat.Coprime q1 q2) :
    singularTerm n (q1 * q2) = singularTerm n q1 * singularTerm n q2 := by
  have : NeZero q1 := ⟨by omega⟩
  have : NeZero q2 := ⟨by omega⟩
  have : NeZero (q1 * q2) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  rw [singularTerm_eq_sum_zmod n (q1 * q2), singularTerm_eq_sum_zmod n q1,
    singularTerm_eq_sum_zmod n q2]
  set U1 := (Finset.univ : Finset (ZMod q1)).filter (fun a => Nat.Coprime a.val q1)
  set U2 := (Finset.univ : Finset (ZMod q2)).filter (fun a => Nat.Coprime a.val q2)
  set U12 := (Finset.univ : Finset (ZMod (q1 * q2))).filter (fun a => Nat.Coprime a.val (q1 * q2))
  rw [Finset.sum_mul]
  have hrhs : (∑ a1 ∈ U1, (∏ j : Fin 17, completeSum q1 (coeff n j * (a1.val : ℤ)) / (q1 : ℂ)) *
      ∑ a2 ∈ U2, ∏ j : Fin 17, completeSum q2 (coeff n j * (a2.val : ℤ)) / (q2 : ℂ)) =
      ∑ p ∈ U1 ×ˢ U2,
        (∏ j : Fin 17, completeSum q1 (coeff n j * (p.1.val : ℤ)) / (q1 : ℂ)) *
        (∏ j : Fin 17, completeSum q2 (coeff n j * (p.2.val : ℤ)) / (q2 : ℂ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a1 _ => Finset.mul_sum _ _ _
  rw [hrhs]
  let crt := ZMod.chineseRemainder hcop
  let Φ : ZMod q1 × ZMod q2 → ZMod (q1 * q2) := fun p =>
    ((p.1.val * q2 + p.2.val * q1 : ℕ) : ZMod (q1 * q2))
  have hcrt_Φ : ∀ p : ZMod q1 × ZMod q2,
      crt (Φ p) = (p.1 * (q2 : ZMod q1), p.2 * (q1 : ZMod q2)) := by
    intro p
    dsimp only [Φ]
    rw [map_natCast]
    ext
    · change ((p.1.val * q2 + p.2.val * q1 : ℕ) : ZMod q1) = p.1 * (q2 : ZMod q1)
      push_cast; simp
    · change ((p.1.val * q2 + p.2.val * q1 : ℕ) : ZMod q2) = p.2 * (q1 : ZMod q2)
      push_cast; simp
  -- Coprimality helper for ZMod elements: Nat.Coprime z.val m ↔ Nat.Coprime (k) m for z = k
  have hcop_mod : ∀ (m k : ℕ) [NeZero m], Nat.Coprime ((k : ZMod m).val) m ↔ Nat.Coprime k m := by
    intro m k _
    rw [ZMod.val_natCast, Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
      ← Nat.gcd_rec m k, Nat.gcd_comm]
  have hΦ_cop : ∀ p : ZMod q1 × ZMod q2,
      Nat.Coprime (Φ p).val (q1 * q2) ↔ Nat.Coprime p.1.val q1 ∧ Nat.Coprime p.2.val q2 := by
    intro p
    dsimp only [Φ]
    rw [hcop_mod, Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : Nat.Coprime (p.1.val * q2) q1 := by
        simpa [Nat.coprime_add_mul_right_left] using h1
      have h2' : Nat.Coprime (p.2.val * q1) q2 := by
        rw [add_comm] at h2
        simpa [Nat.coprime_add_mul_right_left] using h2
      exact ⟨(Nat.coprime_mul_iff_left.mp h1').1, (Nat.coprime_mul_iff_left.mp h2').1⟩
    · rintro ⟨h1, h2⟩
      constructor
      · have : Nat.Coprime (p.1.val * q2) q1 := h1.mul_left hcop.symm
        simpa [Nat.coprime_add_mul_right_left] using this
      · have : Nat.Coprime (p.2.val * q1) q2 := h2.mul_left hcop
        rw [add_comm]
        simpa [Nat.coprime_add_mul_right_left] using this
  have hΦ_inj : Function.Injective Φ := by
    intro p1 p2 heq
    have hcrt_eq := congrArg crt heq
    rw [hcrt_Φ, hcrt_Φ] at hcrt_eq
    have h1 : p1.1 * (q2 : ZMod q1) = p2.1 * (q2 : ZMod q1) := congrArg Prod.fst hcrt_eq
    have h2 : p1.2 * (q1 : ZMod q2) = p2.2 * (q1 : ZMod q2) := congrArg Prod.snd hcrt_eq
    have hu2 : IsUnit (q2 : ZMod q1) :=
      ⟨ZMod.unitOfCoprime q2 hcop.symm, ZMod.coe_unitOfCoprime q2 hcop.symm⟩
    have hu1 : IsUnit (q1 : ZMod q2) :=
      ⟨ZMod.unitOfCoprime q1 hcop, ZMod.coe_unitOfCoprime q1 hcop⟩
    exact Prod.ext (hu2.mul_right_cancel h1) (hu1.mul_right_cancel h2)
  have hΦ_surj : Function.Surjective Φ := by
    have hcard : Fintype.card (ZMod q1 × ZMod q2) = Fintype.card (ZMod (q1 * q2)) := by
      simp [ZMod.card]
    exact ((Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩).2
  refine (Finset.sum_nbij Φ ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_product] at hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hΦ_cop p).mpr ⟨(Finset.mem_filter.mp hp.1).2, (Finset.mem_filter.mp hp.2).2⟩⟩
  · intro p1 _ p2 _ heq; exact hΦ_inj heq
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_filter] at hz
    obtain ⟨p, rfl⟩ := hΦ_surj z
    have hcp := (hΦ_cop p).mp hz.2
    exact ⟨p, Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp.1⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp.2⟩⟩), rfl⟩
  · intro p _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hnum : completeSum (q1 * q2) (coeff n j * ((Φ p).val : ℤ)) =
        completeSum q1 (coeff n j * (p.1.val : ℤ)) *
        completeSum q2 (coeff n j * (p.2.val : ℤ)) := by
      have hmod : ((coeff n j * ((Φ p).val : ℤ) : ℤ) : ZMod (q1 * q2)) =
          (((coeff n j * (p.1.val : ℤ)) * (q2 : ℤ) + (coeff n j * (p.2.val : ℤ)) * (q1 : ℤ) : ℤ) :
            ZMod (q1 * q2)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        dsimp only [Φ]
        push_cast; ring
      rw [completeSum_congr_zmod (q1 * q2) hmod]
      exact completeSum_mul_coprime hq1 hq2 hcop _ _
    rw [hnum]
    push_cast
    ring

/-- Scaling invariance of normalized complete exponential sums:
`completeSum (d * m) (d * b) / (d * m) = completeSum m b / m`. -/
lemma completeSum_mul_cancel {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (b : ℤ) :
    completeSum (d * m) ((d : ℤ) * b) / ((d * m : ℕ) : ℂ) =
      completeSum m b / (m : ℂ) := by
  have hd_cne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_cne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : completeSum (d * m) ((d : ℤ) * b) = (d : ℂ) * completeSum m b := by
    have hbij : completeSum (d * m) ((d : ℤ) * b) =
        ∑ p ∈ Finset.range d ×ˢ Finset.range m,
          e ((((d : ℤ) * b : ℤ) : ℝ) * ((p.1 * m + p.2 : ℕ) : ℝ) ^ 4 / ((d * m : ℕ) : ℝ)) := by
      unfold completeSum
      refine Finset.sum_nbij (fun r => (r / m, r % m)) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt r (by omega)⟩
      · intro r1 _ r2 _ heq
        have h1 : r1 / m = r2 / m := congrArg Prod.fst heq
        have h2 : r1 % m = r2 % m := congrArg Prod.snd heq
        have hd1 := Nat.div_add_mod r1 m
        have hd2 := Nat.div_add_mod r2 m
        rw [h1, h2] at hd1; omega
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        refine ⟨p.1 * m + p.2, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), ?_⟩
        · have : (p.1 + 1) * m ≤ d * m := Nat.mul_le_mul_right m hp.1
          linarith
        · ext
          · dsimp only
            rw [add_comm, mul_comm p.1 m, Nat.add_mul_div_left _ _ (by omega : 0 < m),
              Nat.div_eq_of_lt hp.2, zero_add]
          · dsimp only
            rw [add_comm, mul_comm p.1 m, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2]
      · intro r _
        dsimp only
        have hr_eq : r / m * m + r % m = r := by rw [mul_comm]; exact Nat.div_add_mod r m
        rw [hr_eq]
    rw [hbij, Finset.sum_product]
    have hinner : ∀ k : ℕ, (∑ s ∈ Finset.range m,
        e ((((d : ℤ) * b : ℤ) : ℝ) * ((k * m + s : ℕ) : ℝ) ^ 4 / ((d * m : ℕ) : ℝ))) =
        completeSum m b := by
      intro k
      unfold completeSum
      refine Finset.sum_congr rfl fun s _ => ?_
      have : NeZero m := ⟨by omega⟩
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (((d : ℤ) * b : ℤ) : ℝ) * ((k * m + s : ℕ) : ℝ) ^ 4 / ((d * m : ℕ) : ℝ) =
          ((b * ((k * m + s : ℕ) : ℤ) ^ 4 : ℤ) : ℝ) / (m : ℝ) := by
        push_cast; field_simp [hd_ne, hm_ne]
      have h2 : (b : ℝ) * (s : ℝ) ^ 4 / (m : ℝ) = ((b * (s : ℤ) ^ 4 : ℤ) : ℝ) / (m : ℝ) := by
        push_cast; ring
      rw [h1, h2, ← eZMod_intCast m, ← eZMod_intCast m]
      congr 1
      push_cast; simp
    simp_rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  push_cast
  field_simp [hd_cne, hm_cne]

/-- Count of solutions to `∑_{j<17} c_j x_j^4 = 0` in `(ZMod M)^17`. -/
def localCount (n M : ℕ) [NeZero M] : ℕ :=
  ((Finset.univ : Finset (Fin 17 → ZMod M)).filter
    fun x => ∑ j : Fin 17, (coeff n j : ZMod M) * (x j) ^ 4 = 0).card

/-- Orthogonality identity for prime powers:
`∑_{e=0}^E A_n(p^e) = localCount n (p^E) / p^(16 * E)`. -/
lemma sum_singularTerm_prime_pow (n p E : ℕ) (hp : p.Prime) [NeZero (p ^ E)] :
    (∑ e ∈ Finset.range (E + 1), singularTerm n (p ^ e)) =
      (localCount n (p ^ E) : ℂ) / (p : ℂ) ^ (16 * E) := by
  set M := p ^ E
  have hM_pos : 1 ≤ M := Nat.one_le_pow E p hp.pos
  have hM_cne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Express localCount n M via character orthogonality on ZMod M
  have horth : ((localCount n M : ℂ) / (M : ℂ) ^ 16) =
      ∑ b : ZMod M, ∏ j : Fin 17, (completeSum M (coeff n j * (b.val : ℤ)) / (M : ℂ)) := by
    have hsum1 : (M : ℂ) * (localCount n M : ℂ) =
        ∑ x : Fin 17 → ZMod M, ∑ b : ZMod M,
          eZMod M (b * ∑ j : Fin 17, (coeff n j : ZMod M) * (x j) ^ 4) := by
      have hinner : ∀ x : Fin 17 → ZMod M,
          (∑ b : ZMod M, eZMod M (b * ∑ j : Fin 17, (coeff n j : ZMod M) * (x j) ^ 4)) =
            if ∑ j : Fin 17, (coeff n j : ZMod M) * (x j) ^ 4 = 0 then (M : ℂ) else 0 := by
        intro x
        have h := sum_eZMod_mul M (∑ j : Fin 17, (coeff n j : ZMod M) * (x j) ^ 4)
        rw [← h]
        refine Finset.sum_congr rfl fun b _ => by rw [mul_comm]
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
      rfl
    have hswap : (∑ x : Fin 17 → ZMod M, ∑ b : ZMod M,
          eZMod M (b * ∑ j : Fin 17, (coeff n j : ZMod M) * (x j) ^ 4)) =
        ∑ b : ZMod M, ∏ j : Fin 17, completeSum M (coeff n j * (b.val : ℤ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hprod : ∀ x : Fin 17 → ZMod M,
          eZMod M (b * ∑ j : Fin 17, (coeff n j : ZMod M) * (x j) ^ 4) =
          ∏ j : Fin 17, eZMod M (((coeff n j * (b.val : ℤ) : ℤ) : ZMod M) * (x j) ^ 4) := by
        intro x
        rw [Finset.mul_sum]
        have hprod_e : ∀ (s : Finset (Fin 17)),
            eZMod M (∑ j ∈ s, b * ((coeff n j : ZMod M) * (x j) ^ 4)) =
            ∏ j ∈ s, eZMod M (((coeff n j * (b.val : ℤ) : ℤ) : ZMod M) * (x j) ^ 4) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp [eZMod_zero]
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.prod_cons, eZMod_add, ih]
            congr 2
            push_cast; rw [ZMod.natCast_zmod_val]; ring
        exact hprod_e Finset.univ
      simp_rw [hprod]
      have hfintype := (Fintype.prod_sum
        (fun (j : Fin 17) (r : ZMod M) => eZMod M (((coeff n j * (b.val : ℤ) : ℤ) : ZMod M) * r ^ 4))).symm
      rw [hfintype]
      refine Finset.prod_congr rfl fun j _ => (completeSum_eq_sum_zmod M _).symm
    have hdiv : ((localCount n M : ℂ) / (M : ℂ) ^ 16) =
        ((M : ℂ) * (localCount n M : ℂ)) / (M : ℂ) ^ 17 := by
      field_simp [hM_cne]
    rw [hdiv, hsum1, hswap, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hM16 : (M : ℂ) ^ 16 = (p : ℂ) ^ (16 * E) := by
    dsimp only [M]; push_cast; rw [← pow_mul, mul_comm E 16]
  rw [← hM16, horth]
  -- Partition ZMod M by gcd(b.val, p^E) = p^(E - e) for e ∈ range (E + 1)
  have hpart : (∑ b : ZMod M, ∏ j : Fin 17, (completeSum M (coeff n j * (b.val : ℤ)) / (M : ℂ))) =
      ∑ e ∈ Finset.range (E + 1),
        ∑ b ∈ (Finset.univ : Finset (ZMod M)).filter (fun b => Nat.gcd b.val M = p ^ (E - e)),
          ∏ j : Fin 17, (completeSum M (coeff n j * (b.val : ℤ)) / (M : ℂ)) := by
    have hmaps : ∀ b ∈ (Finset.univ : Finset (ZMod M)),
        E - padicValNat p (Nat.gcd b.val M) ∈ Finset.range (E + 1) := by
      intro b _
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun b : ZMod M => E - padicValNat p (Nat.gcd b.val M)) hmaps]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mem_range] at he
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hdvd : Nat.gcd b.val M ∣ p ^ E := Nat.gcd_dvd_right b.val M
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hpad : padicValNat p (Nat.gcd b.val M) = k := by
      have : Fact p.Prime := ⟨hp⟩
      rw [hk_eq, padicValNat.prime_pow]
    rw [hpad, hk_eq]
    constructor
    · intro hsub
      have : k = E - e := by omega
      rw [this]
    · intro hpeq
      have : k = E - e := Nat.pow_right_injective hp.two_le hpeq
      omega
  rw [hpart]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_range] at he
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  have : NeZero (p ^ e) := ⟨by omega⟩
  rw [singularTerm_eq_sum_zmod n (p ^ e)]
  have hM_fac : M = p ^ (E - e) * p ^ e := by
    dsimp only [M]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  refine (Finset.sum_nbij (fun b : ZMod M => ((b.val / p ^ (E - e) : ℕ) : ZMod (p ^ e))) ?_ ?_ ?_ ?_).symm
  · intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdiv_lt : b.val / p ^ (E - e) < p ^ e := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← hM_fac]; exact ZMod.val_lt b
    rw [ZMod.val_natCast_of_lt hdiv_lt]
    have hgd := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right b.val hM_pos) (m := b.val) (n := M)
    rw [hb.2] at hgd
    have hMdiv : M / p ^ (E - e) = p ^ e := by
      rw [hM_fac, Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    rwa [hMdiv] at hgd
  · intro b1 hb1 b2 hb2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
    have h1lt : b1.val / p ^ (E - e) < p ^ e :=
      Nat.div_lt_of_lt_mul (hM_fac ▸ ZMod.val_lt b1)
    have h2lt : b2.val / p ^ (E - e) < p ^ e :=
      Nat.div_lt_of_lt_mul (hM_fac ▸ ZMod.val_lt b2)
    have hv := congrArg ZMod.val heq
    dsimp only at hv
    rw [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
    have hd1 : p ^ (E - e) ∣ b1.val := by rw [← hb1.2]; exact Nat.gcd_dvd_left _ _
    have hd2 : p ^ (E - e) ∣ b2.val := by rw [← hb2.2]; exact Nat.gcd_dvd_left _ _
    have hveq : b1.val = b2.val := by
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hv]
    exact ZMod.val_injective M hveq
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    have halt : p ^ (E - e) * a.val < M := by
      rw [hM_fac]; exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) (pow_pos hp.pos _)
    refine ⟨((p ^ (E - e) * a.val : ℕ) : ZMod M), Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩), ?_⟩
    · rw [ZMod.val_natCast_of_lt halt, hM_fac, Nat.gcd_mul_left, ha.2.gcd_eq_one, mul_one]
    · dsimp only
      rw [ZMod.val_natCast_of_lt halt, Nat.mul_div_cancel_left _ (pow_pos hp.pos _),
        ZMod.natCast_zmod_val]
  · intro b hb
    rw [Finset.mem_filter] at hb
    have hlt : b.val / p ^ (E - e) < p ^ e := Nat.div_lt_of_lt_mul (hM_fac ▸ ZMod.val_lt b)
    rw [ZMod.val_natCast_of_lt hlt]
    have hdvd : p ^ (E - e) ∣ b.val := by rw [← hb.2]; exact Nat.gcd_dvd_left _ _
    have hbeq : b.val = p ^ (E - e) * (b.val / p ^ (E - e)) := (Nat.mul_div_cancel' hdvd).symm
    refine Finset.prod_congr rfl fun j _ => ?_
    have harg : coeff n j * (b.val : ℤ) =
        ((p ^ (E - e) : ℕ) : ℤ) * (coeff n j * ((b.val / p ^ (E - e) : ℕ) : ℤ)) := by
      conv_lhs => rw [hbeq]
      push_cast; ring
    rw [harg]
    have hres := completeSum_mul_cancel (Nat.one_le_pow (E - e) p hp.pos) hpe_pos
      (coeff n j * ((b.val / p ^ (E - e) : ℕ) : ℤ))
    simpa [← hM_fac] using hres

/-- One-step modular Hensel lift for `A - n * t^4 ≡ 0 (mod p^k)` with `p ∤ t` and `k ≥ 2 v_p(4n) + 1`. -/
lemma hensel_step_quartic {n p v k : ℕ} (hp : p.Prime) (_hn : 0 < n)
    (hv : p ^ v ∣ 4 * n) (hv_max : ¬ p ^ (v + 1) ∣ 4 * n) (hk : 2 * v + 1 ≤ k)
    {A t : ℤ} (ht_ndvd : ¬ (p : ℤ) ∣ t) (hcong : ((p : ℤ) ^ k) ∣ A - (n : ℤ) * t ^ 4) :
    ∃ t' : ℤ, ¬ (p : ℤ) ∣ t' ∧ ((p : ℤ) ^ (k + 1)) ∣ A - (n : ℤ) * t' ^ 4 := by
  obtain ⟨uN, huN⟩ := hv
  have hu_ndvd_nat : ¬ p ∣ uN := by
    intro hd
    obtain ⟨w, rfl⟩ := hd
    apply hv_max
    refine ⟨w, ?_⟩
    rw [huN, pow_succ]; ring
  have hu_ndvd : ¬ (p : ℤ) ∣ (uN : ℤ) := by
    intro hd; exact hu_ndvd_nat (Int.natCast_dvd_natCast.mp hd)
  obtain ⟨m, hm⟩ := hcong
  -- In ZMod p (a field since p.Prime), (uN : ZMod p) * (t : ZMod p)^3 ≠ 0
  have : Fact p.Prime := ⟨hp⟩
  have hunit_ne : ((((uN : ℤ) * t ^ 3 : ℤ)) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ (uN : ℤ) * t ^ 3 := (CharP.intCast_eq_zero_iff (ZMod p) p _).mp h0
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hdvd with h1 | h2
    · exact hu_ndvd h1
    · exact ht_ndvd ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow h2)
  let sZ : ZMod p := (m : ZMod p) * ((((uN : ℤ) * t ^ 3 : ℤ)) : ZMod p)⁻¹
  let s : ℤ := (sZ.val : ℤ)
  have hs_cong : (p : ℤ) ∣ m - (uN : ℤ) * t ^ 3 * s := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    have hsplit : ((m - (uN : ℤ) * t ^ 3 * s : ℤ) : ZMod p) =
        (m : ZMod p) - ((((uN : ℤ) * t ^ 3 : ℤ)) : ZMod p) * (s : ZMod p) := by
      push_cast; ring
    rw [hsplit]
    have hs_eq : (s : ZMod p) = sZ := by
      dsimp only [s]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hs_eq]
    dsimp only [sZ]
    rw [mul_left_comm, mul_inv_cancel₀ hunit_ne, mul_one, sub_self]
  let t' : ℤ := t + s * (p : ℤ) ^ (k - v)
  refine ⟨t', ?_, ?_⟩
  · -- ¬ (p : ℤ) ∣ t' because k - v ≥ 1
    intro hd
    have hp_kv : (p : ℤ) ∣ s * (p : ℤ) ^ (k - v) := by
      have h1 : 1 ≤ k - v := by omega
      have hpow : (p : ℤ) ^ (k - v) = (p : ℤ) * (p : ℤ) ^ (k - v - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h1]
      exact ⟨s * (p : ℤ) ^ (k - v - 1), by rw [hpow]; ring⟩
    have : (p : ℤ) ∣ t' - s * (p : ℤ) ^ (k - v) := dvd_sub hd hp_kv
    exact ht_ndvd (by simpa [t'] using this)
  · -- (p : ℤ)^(k+1) ∣ A - n * t'^4
    have hexp : A - (n : ℤ) * t' ^ 4 =
        (A - (n : ℤ) * t ^ 4) - (4 * (n : ℤ)) * t ^ 3 * s * (p : ℤ) ^ (k - v) -
        (n : ℤ) * (p : ℤ) ^ (2 * (k - v)) *
          (6 * t ^ 2 * s ^ 2 + 4 * t * s ^ 3 * (p : ℤ) ^ (k - v) + s ^ 4 * (p : ℤ) ^ (2 * (k - v))) := by
      dsimp only [t']
      have h2kv : (p : ℤ) ^ (2 * (k - v)) = ((p : ℤ) ^ (k - v)) ^ 2 := by
        rw [← pow_mul, mul_comm]
      rw [h2kv]; ring
    rw [hexp]
    have h4n : 4 * (n : ℤ) = (p : ℤ) ^ v * (uN : ℤ) := by exact_mod_cast huN
    have hlin_eq : (A - (n : ℤ) * t ^ 4) - (4 * (n : ℤ)) * t ^ 3 * s * (p : ℤ) ^ (k - v) =
        (p : ℤ) ^ k * (m - (uN : ℤ) * t ^ 3 * s) := by
      rw [hm, h4n]
      have hp_add : (p : ℤ) ^ v * (p : ℤ) ^ (k - v) = (p : ℤ) ^ k := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      calc (p : ℤ) ^ k * m - (p : ℤ) ^ v * (uN : ℤ) * t ^ 3 * s * (p : ℤ) ^ (k - v)
          = (p : ℤ) ^ k * m - ((p : ℤ) ^ v * (p : ℤ) ^ (k - v)) * ((uN : ℤ) * t ^ 3 * s) := by ring
        _ = (p : ℤ) ^ k * m - (p : ℤ) ^ k * ((uN : ℤ) * t ^ 3 * s) := by rw [hp_add]
        _ = (p : ℤ) ^ k * (m - (uN : ℤ) * t ^ 3 * s) := by ring
    have hd1 : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ k * (m - (uN : ℤ) * t ^ 3 * s) := by
      obtain ⟨q, hq⟩ := hs_cong
      exact ⟨q, by rw [hq, pow_succ]; ring⟩
    have hd2 : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ (2 * (k - v)) :=
      pow_dvd_pow (p : ℤ) (by omega : k + 1 ≤ 2 * (k - v))
    rw [hlin_eq]
    exact dvd_sub hd1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _)

/-- Local solution count lower bound via Hensel lifting from `Loc n p (2 * v_p(4n) + 1)`:
`p^(16 * (E - e0)) ≤ localCount n (p^E)` for all `E ≥ e0`. -/
lemma localCount_prime_pow_ge {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hloc_p : ∀ e : ℕ, ∃ w x y z : Fin 4 → ℤ,
      (∑ i, w i ^ 4) + 5 * (∑ i, x i ^ 4) + 25 * (∑ i, y i ^ 4) + 125 * (∑ i, z i ^ 4) ≡
        (n : ℤ) [ZMOD (p : ℤ) ^ e]) :
    ∃ e0 : ℕ, ∀ (E : ℕ), e0 ≤ E → ∀ [NeZero (p ^ E)],
      p ^ (16 * (E - e0)) ≤ localCount n (p ^ E) := by
  have : Fact p.Prime := ⟨hp⟩
  set v : ℕ := padicValNat p (4 * n)
  have h4n_ne : 4 * n ≠ 0 := by omega
  have hv_dvd : p ^ v ∣ 4 * n := pow_padicValNat_dvd
  have hv_max : ¬ p ^ (v + 1) ∣ 4 * n := by
    intro hd
    have hle := padicValNat_dvd_iff_le h4n_ne |>.mp hd
    omega
  set e0 : ℕ := 2 * v + 1
  refine ⟨e0, fun E hE _ => ?_⟩
  obtain ⟨w0, x0, y0, z0, hcong0⟩ := hloc_p e0
  let v0 : Fin 16 → ℤ := fun i =>
    if h1 : i.val < 4 then w0 ⟨i.val, h1⟩
    else if h2 : i.val < 8 then x0 ⟨i.val - 4, by omega⟩
    else if h3 : i.val < 12 then y0 ⟨i.val - 8, by omega⟩
    else z0 ⟨i.val - 12, by omega⟩
  have hF0 : (∑ i : Fin 16, coeff n i.castSucc * (v0 i) ^ 4) =
      (∑ i : Fin 4, w0 i ^ 4) + 5 * (∑ i : Fin 4, x0 i ^ 4) +
      25 * (∑ i : Fin 4, y0 i ^ 4) + 125 * (∑ i : Fin 4, z0 i ^ 4) := by
    have h17 := sum_fin17 (fun j : Fin 17 =>
      if hj : j.val < 16 then coeff n j * (v0 ⟨j.val, hj⟩) ^ 4 else 0)
    have hcast : (∑ i : Fin 16, coeff n i.castSucc * (v0 i) ^ 4) =
        ∑ j : Fin 17, if hj : j.val < 16 then coeff n j * (v0 ⟨j.val, hj⟩) ^ 4 else 0 := by
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hcast, h17]
    simp only [lt_self_iff_false, ↓reduceDIte, add_zero]
    have hb0 : (∑ i : Fin 4, if hj : i.val < 16 then coeff n ⟨i.val, by omega⟩ * (v0 ⟨i.val, hj⟩) ^ 4 else 0) =
        ∑ i : Fin 4, w0 i ^ 4 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.isLt
      simp [coeff, v0, hi, (by omega : i.val < 16)]
    have hb1 : (∑ i : Fin 4, if hj : i.val + 4 < 16 then coeff n ⟨i.val + 4, by omega⟩ * (v0 ⟨i.val + 4, hj⟩) ^ 4 else 0) =
        5 * ∑ i : Fin 4, x0 i ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.isLt
      have h1 : ¬ (i.val + 4 < 4) := by omega
      have h2 : i.val + 4 < 8 := by omega
      have h3 : i.val + 4 < 16 := by omega
      simp [coeff, v0, h1, h2, h3]
    have hb2 : (∑ i : Fin 4, if hj : i.val + 8 < 16 then coeff n ⟨i.val + 8, by omega⟩ * (v0 ⟨i.val + 8, hj⟩) ^ 4 else 0) =
        25 * ∑ i : Fin 4, y0 i ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.isLt
      have h1 : ¬ (i.val + 8 < 4) := by omega
      have h2 : ¬ (i.val + 8 < 8) := by omega
      have h3 : i.val + 8 < 12 := by omega
      have h4 : i.val + 8 < 16 := by omega
      simp [coeff, v0, h1, h2, h3, h4]
    have hb3 : (∑ i : Fin 4, if hj : i.val + 12 < 16 then coeff n ⟨i.val + 12, by omega⟩ * (v0 ⟨i.val + 12, hj⟩) ^ 4 else 0) =
        125 * ∑ i : Fin 4, z0 i ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := i.isLt
      have h1 : ¬ (i.val + 12 < 4) := by omega
      have h2 : ¬ (i.val + 12 < 8) := by omega
      have h3 : ¬ (i.val + 12 < 12) := by omega
      have h4 : i.val + 12 < 16 := by omega
      simp [coeff, v0, h1, h2, h3, h4]
    rw [hb0, hb1, hb2, hb3]
  -- For any lift u : Fin 16 → Fin (p^(E - e0)), lift coordinates and Hensel-lift t
  let r0 : Fin 16 → ℕ := fun i => (v0 i % ((p ^ e0 : ℕ) : ℤ)).toNat
  have hr0_lt : ∀ i : Fin 16, r0 i < p ^ e0 := by
    intro i
    have hpos : (0 : ℤ) < ((p ^ e0 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos e0
    have h1 := Int.emod_lt_of_pos (v0 i) hpos
    have h2 := Int.emod_nonneg (v0 i) hpos.ne'
    dsimp only [r0]; omega
  have hr0_cong : ∀ i : Fin 16, ((p : ℤ) ^ e0) ∣ ((r0 i : ℤ) - v0 i) := by
    intro i
    have hpos : (0 : ℤ) < ((p ^ e0 : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos e0
    have hnn := Int.emod_nonneg (v0 i) hpos.ne'
    have hcast : (r0 i : ℤ) = v0 i % ((p ^ e0 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
    rw [hcast]
    have hdm := Int.emod_add_mul_ediv (v0 i) ((p ^ e0 : ℕ) : ℤ)
    refine ⟨-(v0 i / ((p ^ e0 : ℕ) : ℤ)), ?_⟩
    push_cast at hdm ⊢
    linarith
  have hlift_exists : ∀ u : Fin 16 → Fin (p ^ (E - e0)),
      ∃ t : ℤ, ((p : ℤ) ^ E) ∣
        (∑ i : Fin 16, coeff n i.castSucc * (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ)) ^ 4) -
          (n : ℤ) * t ^ 4 := by
    intro u
    set A : ℤ := ∑ i : Fin 16, coeff n i.castSucc * (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ)) ^ 4
    have hA_cong0 : ((p : ℤ) ^ e0) ∣ A - (n : ℤ) * (1 : ℤ) ^ 4 := by
      have hdiff_A : ((p : ℤ) ^ e0) ∣ A - ∑ i : Fin 16, coeff n i.castSucc * (v0 i) ^ 4 := by
        dsimp only [A]
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        rw [← mul_sub]
        refine dvd_mul_of_dvd_right ?_ _
        have hbase : ((p : ℤ) ^ e0) ∣ (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ) - v0 i) := by
          have h1 : (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ) - v0 i) =
              ((r0 i : ℤ) - v0 i) + ((u i).val : ℤ) * (p : ℤ) ^ e0 := by push_cast; ring
          rw [h1]
          exact dvd_add (hr0_cong i) (dvd_mul_left _ _)
        have hfac : (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ)) ^ 4 - (v0 i) ^ 4 =
            (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ) - v0 i) *
              ((((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ)) ^ 3 +
               (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ)) ^ 2 * v0 i +
               (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ)) * (v0 i) ^ 2 + (v0 i) ^ 3) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_left hbase _
      have hF0_dvd : ((p : ℤ) ^ e0) ∣ (∑ i : Fin 16, coeff n i.castSucc * (v0 i) ^ 4) - (n : ℤ) := by
        rw [hF0]
        exact Int.ModEq.dvd hcong0.symm
      have hcomb := dvd_add hdiff_A hF0_dvd
      simpa using hcomb
    -- Inductively lift from e0 to e0 + d = E
    have hind : ∀ d : ℕ, ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ ((p : ℤ) ^ (e0 + d)) ∣ A - (n : ℤ) * t ^ 4 := by
      intro d
      induction d with
      | zero =>
        refine ⟨1, ?_, by simpa using hA_cong0⟩
        intro hd
        have : p ∣ 1 := Int.natCast_dvd_natCast.mp hd
        exact hp.not_dvd_one this
      | succ d ih =>
        obtain ⟨t, ht_ndvd, hcong_d⟩ := ih
        exact hensel_step_quartic hp hn hv_dvd hv_max (by omega : 2 * v + 1 ≤ e0 + d) ht_ndvd hcong_d
    obtain ⟨t, _, ht⟩ := hind (E - e0)
    rw [Nat.add_sub_cancel' hE] at ht
    exact ⟨t, ht⟩
  -- Build injection (Fin 16 → Fin (p^(E - e0))) → solution set of localCount n (p^E)
  choose tLift htLift using hlift_exists
  let solMap : (Fin 16 → Fin (p ^ (E - e0))) → (Fin 17 → ZMod (p ^ E)) := fun u j =>
    if hj : j.val < 16 then
      ((r0 ⟨j.val, hj⟩ + (u ⟨j.val, hj⟩).val * p ^ e0 : ℕ) : ZMod (p ^ E))
    else
      (tLift u : ZMod (p ^ E))
  have hcard_dom : (Finset.univ : Finset (Fin 16 → Fin (p ^ (E - e0)))).card = p ^ (16 * (E - e0)) := by
    simp [Fintype.card_pi, pow_mul, mul_comm]
  rw [← hcard_dom]
  unfold localCount
  refine Finset.card_le_card_of_injOn solMap ?_ ?_
  · intro u _
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hlast : (coeff n (Fin.last 16) : ZMod (p ^ E)) * (solMap u (Fin.last 16)) ^ 4 =
        -((n : ZMod (p ^ E)) * (tLift u : ZMod (p ^ E)) ^ 4) := by
      change (coeff n ⟨16, by omega⟩ : ZMod (p ^ E)) * (solMap u ⟨16, by omega⟩) ^ 4 = _
      rw [coeff_last]
      dsimp only [solMap]
      simp only [lt_self_iff_false, ↓reduceDIte]
      push_cast; ring
    have hfirst : (∑ i : Fin 16, (coeff n i.castSucc : ZMod (p ^ E)) * (solMap u i.castSucc) ^ 4) =
        ((∑ i : Fin 16, coeff n i.castSucc * (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ)) ^ 4 : ℤ) :
          ZMod (p ^ E)) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [solMap]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta]
      push_cast; rfl
    rw [hfirst, hlast, ← sub_eq_add_neg]
    have hcast_eq :
        ((∑ i : Fin 16, coeff n i.castSucc * (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ)) ^ 4 : ℤ) : ZMod (p ^ E)) -
          (n : ZMod (p ^ E)) * (tLift u : ZMod (p ^ E)) ^ 4 =
        (((∑ i : Fin 16, coeff n i.castSucc * (((r0 i + (u i).val * p ^ e0 : ℕ) : ℤ)) ^ 4) -
          (n : ℤ) * (tLift u) ^ 4 : ℤ) : ZMod (p ^ E)) := by
      push_cast; rfl
    rw [hcast_eq, CharP.intCast_eq_zero_iff (ZMod (p ^ E)) (p ^ E)]
    exact_mod_cast htLift u
  · intro u1 _ u2 _ heq
    ext i
    have hi_eq := congrFun heq i.castSucc
    dsimp only [solMap] at hi_eq
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta] at hi_eq
    have hlt1 : r0 i + (u1 i).val * p ^ e0 < p ^ E := by
      have h1 : (u1 i).val + 1 ≤ p ^ (E - e0) := (u1 i).isLt
      have h2 : ((u1 i).val + 1) * p ^ e0 ≤ p ^ (E - e0) * p ^ e0 := Nat.mul_le_mul_right _ h1
      have h3 : p ^ (E - e0) * p ^ e0 = p ^ E := by rw [← pow_add, Nat.sub_add_cancel hE]
      have := hr0_lt i
      linarith
    have hlt2 : r0 i + (u2 i).val * p ^ e0 < p ^ E := by
      have h1 : (u2 i).val + 1 ≤ p ^ (E - e0) := (u2 i).isLt
      have h2 : ((u2 i).val + 1) * p ^ e0 ≤ p ^ (E - e0) * p ^ e0 := Nat.mul_le_mul_right _ h1
      have h3 : p ^ (E - e0) * p ^ e0 = p ^ E := by rw [← pow_add, Nat.sub_add_cancel hE]
      have := hr0_lt i
      linarith
    have hv := congrArg ZMod.val hi_eq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    have hmul : (u1 i).val * p ^ e0 = (u2 i).val * p ^ e0 := by omega
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e0) hmul

/-- Elementary finite product inequality: if `∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1`, then
`1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`. -/
lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have hs_ih := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have h1 : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hs_ih (by linarith)
    nlinarith

/-- Tail of a summable nonnegative series on `ℕ` tends to `0`. -/
lemma tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Filter.Tendsto (fun M : ℕ => ∑' k : ℕ, if M ≤ k then f k else 0) Filter.atTop (nhds 0) := by
  have hsplit : ∀ M : ℕ, (∑' k : ℕ, if M ≤ k then f k else 0) =
      (∑' k : ℕ, f k) - ∑ k ∈ Finset.range M, f k := by
    intro M
    have h1 := hf.sum_add_tsum_nat_add M
    have hshift : (∑' j : ℕ, f (j + M)) = ∑' k : ℕ, if M ≤ k then f k else 0 := by
      have hha : HasSum (fun j : ℕ => f (j + M)) (∑' j : ℕ, f (j + M)) :=
        (hf.comp_injective (add_left_injective M)).hasSum
      have hs2 : HasSum (fun k : ℕ => if M ≤ k then f k else 0) (∑' j : ℕ, f (j + M)) := by
        refine (hasSum_iff_hasSum_of_ne_zero_bij (fun j : Function.support (fun j : ℕ => f (j + M)) => j.1 + M)
          ?_ ?_ ?_).mpr hha
        · intro j1 j2 h; exact Subtype.ext (add_right_cancel h)
        · intro k hk
          have hkM : M ≤ k := by
            by_contra hlt
            exact hk (by simp [hlt])
          have hfk : f k ≠ 0 := by simpa [hkM] using hk
          refine ⟨⟨k - M, by simpa [Nat.sub_add_cancel hkM] using hfk⟩, ?_⟩
          dsimp only; omega
        · intro j; simp
      exact hs2.tsum_eq.symm
    rw [← hshift]; linarith
  simp_rw [hsplit]
  have ht := (tendsto_const_nhds (x := ∑' k : ℕ, f k)).sub hf.hasSum.tendsto_sum_nat
  simpa using ht

/-- Finite Euler product approximation for any absolutely convergent multiplicative function `A` on `ℕ`. -/
lemma euler_product_approx {A : ℕ → ℝ} (hA0 : A 0 = 0) (hA1 : A 1 = 1)
    (hA_mul : ∀ {q1 q2 : ℕ}, 1 ≤ q1 → 1 ≤ q2 → Nat.Coprime q1 q2 → A (q1 * q2) = A q1 * A q2)
    (hA_summ : Summable A) (hA_norm_summ : Summable (fun q : ℕ => |A q|))
    (hA_pp_summ : ∀ p : ℕ, p.Prime → Summable (fun e : ℕ => A (p ^ e))) (M : ℕ) :
    |(∑' q : ℕ, A q) - ∏ p ∈ (Finset.range M).filter Nat.Prime, ∑' e : ℕ, A (p ^ e)| ≤
      ∑' q : ℕ, if M ≤ q then |A q| else 0 := by
  set S := (Finset.range M).filter Nat.Prime
  have hfin_bound : ∀ E : ℕ, M ≤ E →
      |(∑' q : ℕ, A q) - ∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), A (p ^ e)| ≤
        ∑' q : ℕ, if M ≤ q then |A q| else 0 := by
    intro E hEM
    let Box := Fintype.piFinset (fun _ : S => Finset.range (E + 1))
    let eval : (S → ℕ) → ℕ := fun f => ∏ p : S, p.1 ^ (f p)
    have heval_inj : Function.Injective eval := by
      intro f1 f2 heq
      ext p
      have hp_prime : p.1.Prime := (Finset.mem_filter.mp p.2).2
      have hfac1 : (eval f1).factorization p.1 = f1 p := by
        dsimp only [eval]
        rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (Finset.mem_filter.mp q.2).2.ne_zero),
          Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single p]
        · rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
        · intro q _ hqp
          have hq_prime : q.1.Prime := (Finset.mem_filter.mp q.2).2
          rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne (fun h => hqp (Subtype.ext h.symm))]
        · intro h; exact absurd (Finset.mem_univ p) h
      have hfac2 : (eval f2).factorization p.1 = f2 p := by
        dsimp only [eval]
        rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (Finset.mem_filter.mp q.2).2.ne_zero),
          Finsupp.finsetSum_apply]
        rw [Finset.sum_eq_single p]
        · rw [hp_prime.factorization_pow, Finsupp.single_eq_same]
        · intro q _ hqp
          have hq_prime : q.1.Prime := (Finset.mem_filter.mp q.2).2
          rw [hq_prime.factorization_pow, Finsupp.single_eq_of_ne (fun h => hqp (Subtype.ext h.symm))]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [← hfac1, ← hfac2, heq]
    have hA_eval : ∀ f : S → ℕ, A (eval f) = ∏ p : S, A (p.1 ^ (f p)) := by
      intro f
      dsimp only [eval]
      have hind_prod : ∀ (T : Finset S), A (∏ p ∈ T, p.1 ^ (f p)) = ∏ p ∈ T, A (p.1 ^ (f p)) := by
        intro T
        induction T using Finset.induction with
        | empty => simp [hA1]
        | insert p T hpT ih =>
          rw [Finset.prod_insert hpT, Finset.prod_insert hpT, ← ih]
          refine hA_mul (Nat.one_le_pow _ _ (Finset.mem_filter.mp p.2).2.pos) ?_ ?_
          · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q _ =>
              pow_ne_zero _ (Finset.mem_filter.mp q.2).2.ne_zero)
          · refine Nat.Coprime.prod_right fun q hqT => ?_
            refine Nat.Coprime.pow _ _ ?_
            have hp_pr := (Finset.mem_filter.mp p.2).2
            have hq_pr := (Finset.mem_filter.mp q.2).2
            have hne : p.1 ≠ q.1 := fun h => hpT (Subtype.ext h ▸ hqT)
            exact (hp_pr.coprime_iff_not_dvd).mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hd))
      exact hind_prod Finset.univ
    have hprod_eq : (∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), A (p ^ e)) =
        ∑ q ∈ Box.image eval, A q := by
      rw [Finset.sum_image (fun f1 _ f2 _ h => heval_inj h)]
      simp_rw [hA_eval]
      rw [← Finset.prod_coe_sort S (fun p => ∑ e ∈ Finset.range (E + 1), A (p ^ e)),
        Finset.prod_univ_sum]
    have hcov : ∀ q : ℕ, 1 ≤ q → q < M → q ∈ Box.image eval := by
      intro q hq1 hqM
      rw [Finset.mem_image]
      refine ⟨fun p : S => q.factorization p.1, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro p
        rw [Finset.mem_range]
        have hp_pr := (Finset.mem_filter.mp p.2).2
        have h2pow : 2 ^ (q.factorization p.1) ≤ q := by
          calc 2 ^ (q.factorization p.1)
              ≤ p.1 ^ (q.factorization p.1) := Nat.pow_le_pow_left hp_pr.two_le _
            _ ≤ q := Nat.le_of_dvd hq1 (Nat.ordProj_dvd q p.1)
        have hlt2 : q.factorization p.1 < 2 ^ (q.factorization p.1) := Nat.lt_two_pow_self
        omega
      · dsimp only [eval]
        have hpf_sub : q.primeFactors ⊆ S := by
          intro p hp
          rw [Finset.mem_filter, Finset.mem_range]
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hp_le := Nat.le_of_dvd hq1 (Nat.dvd_of_mem_primeFactors hp)
          exact ⟨by omega, hp_pr⟩
        have hprod_S : (∏ p : S, p.1 ^ (q.factorization p.1)) =
            ∏ p ∈ S, p ^ (q.factorization p) :=
          Finset.prod_coe_sort S (fun p => p ^ (q.factorization p))
        rw [hprod_S]
        have hprod_eq_pf : (∏ p ∈ S, p ^ (q.factorization p)) =
            ∏ p ∈ q.primeFactors, p ^ (q.factorization p) := by
          refine (Finset.prod_subset hpf_sub fun p _ hp_not => ?_).symm
          have h0 : q.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ q.factorization.support := Finsupp.mem_support_iff.mpr hne
            rw [Nat.support_factorization] at hmem
            exact hp_not hmem
          rw [h0, pow_zero]
        rw [hprod_eq_pf]
        exact Nat.prod_factorization_pow_eq_self (by omega)
    set Qset := Box.image eval
    have htail_summ : Summable (fun q : ℕ => if M ≤ q then |A q| else 0) :=
      Summable.of_nonneg_of_le (fun q => by split_ifs <;> positivity)
        (fun q => by split_ifs; exact le_rfl; exact abs_nonneg _) hA_norm_summ
    have hN_bound : ∀ N : ℕ, (∀ q ∈ Qset, q < N) →
        |(∑ q ∈ Finset.range N, A q) - ∑ q ∈ Qset, A q| ≤
          ∑' q : ℕ, if M ≤ q then |A q| else 0 := by
      intro N hN
      have hsub : Qset ⊆ Finset.range N := fun q hq => Finset.mem_range.mpr (hN q hq)
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ q ∈ Finset.range N \ Qset, |A q| ≤ if M ≤ q then |A q| else 0 := by
        intro q hq
        rw [Finset.mem_sdiff] at hq
        by_cases hqM : M ≤ q
        · simp [hqM]
        · push Not at hqM
          by_cases hq0 : q = 0
          · subst hq0; simp [hA0]
          · exfalso; exact hq.2 (hcov q (by omega) hqM)
      calc ∑ q ∈ Finset.range N \ Qset, |A q|
          ≤ ∑ q ∈ Finset.range N \ Qset, (if M ≤ q then |A q| else 0) := Finset.sum_le_sum hterm_le
        _ ≤ ∑' q : ℕ, if M ≤ q then |A q| else 0 :=
            htail_summ.sum_le_tsum _ (fun q _ => by split_ifs <;> positivity)
    rw [hprod_eq]
    have htend_N : Filter.Tendsto (fun N : ℕ => |(∑ q ∈ Finset.range N, A q) - ∑ q ∈ Qset, A q|)
        Filter.atTop (nhds |(∑' q : ℕ, A q) - ∑ q ∈ Qset, A q|) :=
      (continuous_abs.continuousAt.tendsto).comp
        (hA_summ.hasSum.tendsto_sum_nat.sub tendsto_const_nhds)
    have hev_N : ∀ᶠ N : ℕ in Filter.atTop,
        |(∑ q ∈ Finset.range N, A q) - ∑ q ∈ Qset, A q| ≤
          ∑' q : ℕ, if M ≤ q then |A q| else 0 := by
      rw [Filter.eventually_atTop]
      refine ⟨(Qset.sup id) + 1, fun N hN => hN_bound N fun q hq => ?_⟩
      have : q ≤ Qset.sup id := Finset.le_sup (f := id) hq
      omega
    exact le_of_tendsto htend_N hev_N
  have htend_E : Filter.Tendsto
      (fun E : ℕ => |(∑' q : ℕ, A q) - ∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), A (p ^ e)|)
      Filter.atTop (nhds |(∑' q : ℕ, A q) - ∏ p ∈ S, ∑' e : ℕ, A (p ^ e)|) := by
    refine (continuous_abs.continuousAt.tendsto).comp (tendsto_const_nhds.sub ?_)
    refine tendsto_finsetProd S fun p hp => ?_
    exact ((hA_pp_summ p (Finset.mem_filter.mp hp).2).hasSum.tendsto_sum_nat).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hev_E : ∀ᶠ E : ℕ in Filter.atTop,
      |(∑' q : ℕ, A q) - ∏ p ∈ S, ∑ e ∈ Finset.range (E + 1), A (p ^ e)| ≤
        ∑' q : ℕ, if M ≤ q then |A q| else 0 := by
    rw [Filter.eventually_atTop]; exact ⟨M, hfin_bound⟩
  exact le_of_tendsto htend_E hev_E

/-- The singular series `singularSeries n` is real and strictly positive under local solvability. -/
lemma singularSeries_real_pos {n : ℕ} (hn : 0 < n)
    (hloc : ∀ p : ℕ, p.Prime → ∀ e : ℕ, ∃ w x y z : Fin 4 → ℤ,
      (∑ i, w i ^ 4) + 5 * (∑ i, x i ^ 4) + 25 * (∑ i, y i ^ 4) + 125 * (∑ i, z i ^ 4) ≡
        (n : ℤ) [ZMOD (p : ℤ) ^ e]) :
    (singularSeries n).im = 0 ∧ 0 < (singularSeries n).re := by
  obtain ⟨Cs, hCs_pos, hCs⟩ := norm_singularTerm_le hn
  have hsumm := summable_singularTerm hn
  let A : ℕ → ℝ := fun q => if 1 ≤ q then (singularTerm n q).re else 0
  have hA_eq : ∀ q : ℕ, (if 1 ≤ q then singularTerm n q else 0) = ((A q : ℝ) : ℂ) := by
    intro q
    dsimp only [A]
    split_ifs with hq
    · apply Complex.ext
      · simp
      · simp [singularTerm_im_zero n q hq]
    · simp
  have hA_summ : Summable A := by
    have hre := Complex.reCLM.summable hsumm
    refine hre.congr fun q => ?_
    change (if 1 ≤ q then singularTerm n q else 0).re = A q
    rw [hA_eq q, Complex.ofReal_re]
  have hA_norm_summ : Summable (fun q : ℕ => |A q|) := by
    have hp : Summable (fun q : ℕ => Cs * ((q : ℝ) ^ ((433 : ℝ) / 400))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 433 / 400)).mul_left Cs
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun q => ?_) hp
    dsimp only [A]
    split_ifs with hq
    · have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
      have hre_le : |(singularTerm n q).re| ≤ ‖singularTerm n q‖ := Complex.abs_re_le_norm _
      refine hre_le.trans ((hCs q hq).trans_eq ?_)
      rw [show -(433 : ℝ) / 400 = -((433 : ℝ) / 400) by ring, Real.rpow_neg hq_pos.le]
    · simp only [abs_zero]; positivity
  -- Part 1: Reality (singularSeries n).im = 0 and (singularSeries n).re = ∑' q, A q
  have hS_eq : singularSeries n = (((∑' q : ℕ, A q) : ℝ) : ℂ) := by
    unfold singularSeries
    simp_rw [hA_eq]
    exact (Complex.ofRealCLM.map_tsum hA_summ).symm
  have hS_im : (singularSeries n).im = 0 := by rw [hS_eq, Complex.ofReal_im]
  have hS_re : (singularSeries n).re = ∑' q : ℕ, A q := by rw [hS_eq, Complex.ofReal_re]
  refine ⟨hS_im, ?_⟩
  rw [hS_re]
  have hA0 : A 0 = 0 := by simp [A]
  have hA1 : A 1 = 1 := by simp [A, singularTerm_one]
  have hA_mul : ∀ {q1 q2 : ℕ}, 1 ≤ q1 → 1 ≤ q2 → Nat.Coprime q1 q2 →
      A (q1 * q2) = A q1 * A q2 := by
    intro q1 q2 hq1 hq2 hcop
    have hq12 : 1 ≤ q1 * q2 := Nat.mul_pos hq1 hq2
    have hm := singularTerm_mul_coprime n hq1 hq2 hcop
    have h1 := congrArg Complex.re hm
    rw [Complex.mul_re, singularTerm_im_zero n q1 hq1, singularTerm_im_zero n q2 hq2,
      mul_zero, sub_zero] at h1
    simp only [A, hq12, hq1, hq2, ↓reduceIte]
    exact h1
  let σ : ℕ → ℝ := fun p => ∑' e : ℕ, A (p ^ e)
  have hA_pp_bound : ∀ (p : ℕ), p.Prime → ∀ e : ℕ,
      |A (p ^ e)| ≤ Cs * ((p : ℝ) ^ (-(433 : ℝ) / 400)) ^ e := by
    intro p hp e
    have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hre_le : |A (p ^ e)| ≤ ‖singularTerm n (p ^ e)‖ := by
      simp only [A, hpe, ↓reduceIte]; exact Complex.abs_re_le_norm _
    refine hre_le.trans ((hCs (p ^ e) hpe).trans_eq ?_)
    congr 1
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp_pos.le,
      mul_comm (e : ℝ), Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  have hA_pp_summ : ∀ (p : ℕ), p.Prime → Summable (fun e : ℕ => A (p ^ e)) := by
    intro p hp
    have hr_lt : (p : ℝ) ^ (-(433 : ℝ) / 400) < 1 := by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      calc (p : ℝ) ^ (-(433 : ℝ) / 400) < (p : ℝ) ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt hp1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    have hgeom : Summable (fun e : ℕ => Cs * ((p : ℝ) ^ (-(433 : ℝ) / 400)) ^ e) :=
      (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left Cs
    exact Summable.of_norm_bounded hgeom (fun e => by simpa [Real.norm_eq_abs] using hA_pp_bound p hp e)
  have hσ_pos : ∀ p : ℕ, p.Prime → 0 < σ p := by
    intro p hp
    obtain ⟨e0, he0⟩ := localCount_prime_pow_ge hn hp (hloc p hp)
    have hpart_ge : ∀ E : ℕ, e0 ≤ E → ((p : ℝ) ^ (16 * e0))⁻¹ ≤ ∑ e ∈ Finset.range (E + 1), A (p ^ e) := by
      intro E hE
      have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
      have hid := sum_singularTerm_prime_pow n p E hp
      have hre_id := congrArg Complex.re hid
      have hlhs : (∑ e ∈ Finset.range (E + 1), singularTerm n (p ^ e)).re =
          ∑ e ∈ Finset.range (E + 1), A (p ^ e) := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
        simp [A, hpe]
      have hrhs : ((localCount n (p ^ E) : ℂ) / (p : ℂ) ^ (16 * E)).re =
          (localCount n (p ^ E) : ℝ) / (p : ℝ) ^ (16 * E) := by
        have hcast : ((localCount n (p ^ E) : ℂ) / (p : ℂ) ^ (16 * E)) =
            (((localCount n (p ^ E) : ℝ) / (p : ℝ) ^ (16 * E) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.ofReal_re]
      rw [hlhs, hrhs] at hre_id
      rw [hre_id]
      have hcnt : ((p ^ (16 * (E - e0)) : ℕ) : ℝ) ≤ (localCount n (p ^ E) : ℝ) := by
        exact_mod_cast he0 E hE
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
      calc ((p : ℝ) ^ (16 * e0))⁻¹
          = (p : ℝ) ^ (16 * (E - e0)) / (p : ℝ) ^ (16 * E) := by
            have h16 : 16 * (E - e0) + 16 * e0 = 16 * E := by omega
            rw [← h16, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ hp_pos.ne'), one_div]
        _ ≤ (localCount n (p ^ E) : ℝ) / (p : ℝ) ^ (16 * E) :=
            div_le_div_of_nonneg_right (by simpa [Nat.cast_pow] using hcnt) (by positivity)
    have htend : Filter.Tendsto (fun E : ℕ => ∑ e ∈ Finset.range (E + 1), A (p ^ e))
        Filter.atTop (nhds (σ p)) :=
      ((hA_pp_summ p hp).hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have hev : ∀ᶠ E : ℕ in Filter.atTop,
        ((p : ℝ) ^ (16 * e0))⁻¹ ≤ ∑ e ∈ Finset.range (E + 1), A (p ^ e) := by
      rw [Filter.eventually_atTop]; exact ⟨e0, hpart_ge⟩
    have hpos_lb : (0 : ℝ) < ((p : ℝ) ^ (16 * e0))⁻¹ := by
      have : (0 : ℝ) < p := by exact_mod_cast hp.pos
      positivity
    exact lt_of_lt_of_le hpos_lb (ge_of_tendsto htend hev)
  have hσ_sub_one : ∀ p : ℕ, p.Prime →
      |σ p - 1| ≤ 2 * Cs * ((p : ℝ) ^ ((433 : ℝ) / 400))⁻¹ := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    set r : ℝ := (p : ℝ) ^ (-(433 : ℝ) / 400)
    have hr_le_half : r ≤ 1 / 2 := by
      have h1 : r ≤ (2 : ℝ) ^ (-(433 : ℝ) / 400) := by
        dsimp only [r]
        rw [show -(433 : ℝ) / 400 = -((433 : ℝ) / 400) by ring, Real.rpow_neg hp_pos.le,
          Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))
      have h2 : (2 : ℝ) ^ (-(433 : ℝ) / 400) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_neg_one] at h2
      linarith
    have hsplit : σ p = 1 + ∑' e : ℕ, A (p ^ (e + 1)) := by
      dsimp only [σ]
      rw [(hA_pp_summ p hp).tsum_eq_zero_add]
      simp [hA1]
    rw [hsplit, add_sub_cancel_left]
    have hsumm_shift : Summable (fun e : ℕ => A (p ^ (e + 1))) :=
      (hA_pp_summ p hp).comp_injective Nat.succ_injective
    have hgeom : Summable (fun e : ℕ => (Cs * r) * r ^ e) :=
      (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left (Cs * r)
    have hbd : ∀ e : ℕ, ‖A (p ^ (e + 1))‖ ≤ (Cs * r) * r ^ e := by
      intro e
      rw [Real.norm_eq_abs]
      refine (hA_pp_bound p hp (e + 1)).trans_eq ?_
      rw [pow_succ']; ring
    have htsum_le : |∑' e : ℕ, A (p ^ (e + 1))| ≤ ∑' e : ℕ, (Cs * r) * r ^ e := by
      have := norm_tsum_le_tsum_norm (hsumm_shift.norm)
      rw [Real.norm_eq_abs] at this
      exact this.trans (Summable.tsum_le_tsum hbd hsumm_shift.norm hgeom)
    have hgeom_val : (∑' e : ℕ, (Cs * r) * r ^ e) = (Cs * r) * (1 - r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    rw [hgeom_val] at htsum_le
    have hinv_le : (1 - r)⁻¹ ≤ 2 := by
      have : (1 / 2 : ℝ) ≤ 1 - r := by linarith
      calc (1 - r)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
        _ = 2 := by norm_num
    have hr_eq : r = ((p : ℝ) ^ ((433 : ℝ) / 400))⁻¹ := by
      dsimp only [r]
      rw [show -(433 : ℝ) / 400 = -((433 : ℝ) / 400) by ring, Real.rpow_neg hp_pos.le]
    calc |∑' e : ℕ, A (p ^ (e + 1))|
        ≤ (Cs * r) * (1 - r)⁻¹ := htsum_le
      _ ≤ (Cs * r) * 2 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 2 * Cs * ((p : ℝ) ^ ((433 : ℝ) / 400))⁻¹ := by rw [hr_eq]; ring
  have htail_p_summ : Summable (fun p : ℕ => 2 * Cs * ((p : ℝ) ^ ((433 : ℝ) / 400))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 433 / 400)).mul_left (2 * Cs)
  have htail_p_zero := tendsto_tsum_tail_zero htail_p_summ
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htail_p_zero).2 (1 / 2) (by norm_num))
  let P0 : ℝ := ∏ p ∈ (Finset.range M0).filter Nat.Prime, σ p
  have hP0_pos : 0 < P0 := Finset.prod_pos fun p hp => hσ_pos p (Finset.mem_filter.mp hp).2
  have hprod_lb : ∀ M : ℕ, M0 ≤ M → (1 / 2 : ℝ) * P0 ≤ ∏ p ∈ (Finset.range M).filter Nat.Prime, σ p := by
    intro M hM
    set S0 := (Finset.range M0).filter Nat.Prime
    set SM := (Finset.range M).filter Nat.Prime
    have hsub : S0 ⊆ SM := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    rw [← Finset.prod_sdiff hsub]
    dsimp only [P0]
    refine mul_le_mul_of_nonneg_right ?_ hP0_pos.le
    have ha0 : ∀ p ∈ SM \ S0, 0 ≤ |σ p - 1| := fun _ _ => abs_nonneg _
    have hsum_le : ∑ p ∈ SM \ S0, |σ p - 1| ≤ 1 / 2 := by
      have htail_summ_M0 : Summable (fun p : ℕ => if M0 ≤ p then 2 * Cs * ((p : ℝ) ^ ((433 : ℝ) / 400))⁻¹ else 0) :=
        Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity)
          (fun p => by split_ifs; exact le_rfl; positivity) htail_p_summ
      calc ∑ p ∈ SM \ S0, |σ p - 1|
          ≤ ∑ p ∈ SM \ S0, (if M0 ≤ p then 2 * Cs * ((p : ℝ) ^ ((433 : ℝ) / 400))⁻¹ else 0) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hp
            have hpM0 : M0 ≤ p := by by_contra hlt; exact hp.2 ⟨by omega, hp.1.2⟩
            simp only [hpM0, ↓reduceIte]
            exact hσ_sub_one p hp.1.2
        _ ≤ ∑' p : ℕ, if M0 ≤ p then 2 * Cs * ((p : ℝ) ^ ((433 : ℝ) / 400))⁻¹ else 0 :=
            htail_summ_M0.sum_le_tsum _ (fun p _ => by split_ifs <;> positivity)
        _ ≤ 1 / 2 := (hM0 M0 le_rfl).le
    have ha1 : ∀ p ∈ SM \ S0, |σ p - 1| ≤ 1 := fun p hp => by
      have hle : |σ p - 1| ≤ ∑ q ∈ SM \ S0, |σ q - 1| :=
        Finset.single_le_sum (f := fun q => |σ q - 1|) (fun q _ => abs_nonneg _) hp
      linarith
    have hone_sub := one_sub_sum_le_prod_one_sub (SM \ S0) (fun p => |σ p - 1|) ha0 ha1
    have hprod_le : (∏ p ∈ SM \ S0, (1 - |σ p - 1|)) ≤ ∏ p ∈ SM \ S0, σ p := by
      refine Finset.prod_le_prod (fun p hp => by linarith [ha1 p hp]) fun p hp => ?_
      have := (abs_le.mp (le_rfl : |σ p - 1| ≤ |σ p - 1|)).1
      linarith
    linarith
  have htail_A_zero := tendsto_tsum_tail_zero hA_norm_summ
  obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htail_A_zero).2 ((1 / 4 : ℝ) * P0) (mul_pos (by norm_num) hP0_pos))
  let M := max M0 M1
  have h1 := hprod_lb M (le_max_left M0 M1)
  have h2 := euler_product_approx hA0 hA1 hA_mul hA_summ hA_norm_summ hA_pp_summ M
  have h3 := (hM1 M (le_max_right M0 M1)).le
  have h4 := (abs_le.mp (h2.trans h3)).1
  linarith only [h1, h4, hP0_pos]

end MO74932H1

/-! ### Section 8: Final assembly of `OMA.solution : OMA.R_mo_74932_R1.H1` -/

theorem OMA.solution : OMA.R_mo_74932_R1.H1 := by
  unfold OMA.R_mo_74932_R1.H1
  dsimp only
  intro n hn hloc
  have hJ := MO74932H1.singularIntegral_real_pos hn
  have hS := MO74932H1.singularSeries_real_pos hn hloc
  have hprod_pos : 0 < (MO74932H1.singularSeries n * MO74932H1.singularIntegral n).re := by
    rw [Complex.mul_re, hS.1, hJ.1, mul_zero, sub_zero]
    exact mul_pos hS.2 hJ.2
  have htend := (Complex.continuous_re.continuousAt.tendsto).comp
    (MO74932H1.tendsto_integral_prodWeyl_div hn)
  have hev := (tendsto_order.mp htend).1 0 hprod_pos
  obtain ⟨P0, hP0⟩ := Filter.eventually_atTop.mp hev
  let P : ℕ := max P0 1
  have hP_pos_div : 0 < ((∫ α in (0 : ℝ)..1, MO74932H1.prodWeyl n P α) / (P : ℂ) ^ 13).re :=
    hP0 P (le_max_left P0 1)
  have hP_rpos : (0 : ℝ) < (P : ℝ) ^ 13 := by
    have : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
    positivity
  have hre_div : ((∫ α in (0 : ℝ)..1, MO74932H1.prodWeyl n P α) / (P : ℂ) ^ 13).re =
      (∫ α in (0 : ℝ)..1, MO74932H1.prodWeyl n P α).re / (P : ℝ) ^ 13 := by
    have hcast : ((P : ℂ) ^ 13) = (((P : ℝ) ^ 13 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.div_ofReal_re]
  rw [hre_div] at hP_pos_div
  have hP_pos_int : 0 < (∫ α in (0 : ℝ)..1, MO74932H1.prodWeyl n P α).re :=
    (div_pos_iff_of_pos_right hP_rpos).mp hP_pos_div
  exact MO74932H1.rational_sol_of_re_integral_pos hP_pos_int
