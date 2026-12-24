import OMAStatements.S_mo_275595
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open scoped Real ComplexConjugate
open Complex (I Gamma)
open OMA.S_mo_275595

namespace SpinProof

private lemma sinh_ne {t : ℝ} (ht : t ≠ 0) : Real.sinh (π * t) ≠ 0 :=
  mt Real.sinh_eq_zero.mp (mul_ne_zero Real.pi_pos.ne' ht)

private lemma gammaI (t : ℝ) (ht : t ≠ 0) :
    ‖Gamma (t * I)‖ ^ 2 = π / (t * Real.sinh (π * t)) := by
  let z : ℂ := t * I
  have hc : conj z = -z := by simp [z]
  have hs : Complex.sin (π * z) = (Real.sinh (π * t) : ℂ) * I := by
    rw [Complex.ofReal_sinh, Complex.ofReal_mul, ← Complex.sin_mul_I, mul_assoc]
  have h := Complex.Gamma_mul_Gamma_one_sub z
  rw [sub_eq_add_neg, add_comm 1, Complex.Gamma_add_one _ (by simp [z, ht]),
      show Gamma (-z) = conj (Gamma z) by rw [← hc, Complex.Gamma_conj],
      mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs] at h
  have h' := (eq_div_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr (sinh_ne ht))
    Complex.I_ne_zero)).mp h
  apply (eq_div_iff (mul_ne_zero ht (sinh_ne ht))).mpr
  have hr := congrArg Complex.re h'
  simp only [z, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hr
  linarith

private lemma gammaHalf (t : ℝ) :
    ‖Gamma (((1 / 2 : ℝ) : ℂ) + t * I)‖ ^ 2 = π / Real.cosh (π * t) := by
  let z : ℂ := ((1 / 2 : ℝ) : ℂ) + t * I
  have hc : 1 - z = conj z := by
    simp only [z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hs : Complex.sin (π * z) = (Real.cosh (π * t) : ℂ) := by
    have e : (π : ℂ) * z = (π : ℂ) / 2 + ((π * t : ℝ) : ℂ) * I := by
      unfold z
      push_cast
      ring
    rw [e, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      one_mul, zero_mul, add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
  have h := Complex.Gamma_mul_Gamma_one_sub z
  rw [hc, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, hs] at h
  rw [← Complex.ofReal_div] at h
  exact congrArg Complex.re h

private lemma shift (x t : ℝ) (ht : t ≠ 0) (k : ℕ) :
    ‖Gamma ((x : ℂ) + t * I + k)‖ ^ 2 =
      ‖Gamma ((x : ℂ) + t * I)‖ ^ 2 *
        ∏ j ∈ Finset.range k, (t ^ 2 + ((j : ℝ) + x) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : (x : ℂ) + t * I + k ≠ 0 := by
      intro h
      simpa [ht] using congrArg Complex.im h
    have e : ‖(x : ℂ) + t * I + k‖ ^ 2 = t ^ 2 + ((k : ℝ) + x) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hn, norm_mul,
      mul_pow, e, ih, Finset.prod_range_succ]
    ring

private lemma ratios (m : ℕ) (t : ℝ) (hm : 1 ≤ m) (ht : t ≠ 0) :
    ‖Gamma (((m - 1 : ℕ) : ℂ) + t * I)‖ ^ 2 / ‖Gamma (t * I)‖ ^ 2 =
      ∏ j ∈ Finset.range (m - 1), (t ^ 2 + (j : ℝ) ^ 2) ∧
    ‖Gamma ((((m : ℝ) - 1 / 2 : ℝ) : ℂ) + t * I)‖ ^ 2 / ‖Gamma (t * I)‖ ^ 2 =
      t * Real.tanh (π * t) * ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1 / 2) ^ 2) ∧
    ‖Gamma ((m : ℂ) + t * I)‖ ^ 2 / ‖Gamma (((1 / 2 : ℝ) : ℂ) + t * I)‖ ^ 2 =
      t * (Real.tanh (π * t))⁻¹ *
        ∏ j ∈ Finset.range (m - 1), (t ^ 2 + ((j : ℝ) + 1) ^ 2) := by
  obtain _ | n := m
  · omega
  rw [Nat.succ_sub_one]
  have hs := sinh_ne ht
  have hc := (Real.cosh_pos (π * t)).ne'
  have hp := Real.pi_pos.ne'
  have h0 := shift 0 t ht n
  simp only [Complex.ofReal_zero, zero_add, add_zero] at h0
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm, h0, gammaI t ht]
    field_simp
  · have e : ((((n.succ : ℝ) - 1 / 2 : ℝ) : ℂ) + t * I) =
        ((1 / 2 : ℝ) : ℂ) + t * I + n := by push_cast; ring
    rw [e, shift _ _ ht, gammaHalf, gammaI _ ht, Real.tanh_eq_sinh_div_cosh]
    field_simp
    simp only [mul_comm]
  · have e : (n.succ : ℂ) + t * I = ((1 : ℝ) : ℂ) + t * I + n := by push_cast; ring
    have h1 := shift 0 t ht 1
    simp only [Complex.ofReal_zero, zero_add, Nat.cast_one, Finset.prod_range_one,
      Nat.cast_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at h1
    rw [e, shift _ _ ht, Complex.ofReal_one, add_comm (1 : ℂ), h1,
      gammaHalf, gammaI _ ht, Real.tanh_eq_sinh_div_cosh]
    field_simp

private lemma rho_eq {m : ℕ} (i : Fin (m - 1)) : rhoB m i = rhoD m i + 1 / 2 := by
  unfold rhoB rhoD
  rw [show m - 1 - i.val = m - 2 - i.val + 1 by omega, Nat.cast_add, Nat.cast_one]
  ring

private lemma rho_nonneg {m : ℕ} (i : Fin (m - 1)) : 0 ≤ rhoD m i :=
  Nat.cast_nonneg _

private lemma rho_pos {m : ℕ} (i : Fin (m - 1)) : 0 < rhoB m i := by
  rw [rho_eq]
  exact add_pos_of_nonneg_of_pos (rho_nonneg i) (by norm_num)

private lemma rho_lt {m : ℕ} {i j : Fin (m - 1)} (h : i < j) : rhoD m j < rhoD m i := by
  unfold rhoD
  exact_mod_cast (show m - 2 - j.val < m - 2 - i.val by omega)

private lemma rhoB_lt {m : ℕ} {i j : Fin (m - 1)} (h : i < j) : rhoB m j < rhoB m i := by
  rw [rho_eq, rho_eq]
  exact add_lt_add_left (rho_lt h) _

private lemma diff_pos {x y : ℝ} (hy : 0 ≤ y) (h : y < x) : 0 < x ^ 2 - y ^ 2 :=
  sub_pos.mpr ((sq_lt_sq₀ hy (hy.trans h.le)).mpr h)

private lemma dimB_zero (m : ℕ) : weylDimB m (fun _ => 0) = 1 := by
  unfold weylDimB
  simp only [zero_add, div_self (rho_pos _).ne', Finset.prod_const_one, one_mul]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
  exact div_self (diff_pos (rho_pos j).le (rhoB_lt (Finset.mem_filter.mp hj).2)).ne'

private lemma dimD_zero (m : ℕ) : weylDimD m (fun _ => 0) = 1 := by
  unfold weylDimD
  simp only [zero_add]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
  exact div_self (diff_pos (rho_nonneg j) (rho_lt (Finset.mem_filter.mp hj).2)).ne'

private lemma dimB_pos (m : ℕ) (a : Fin (m - 1) → ℝ) (ha : IsDominantB m a) :
    0 < weylDimB m a := by
  have hp (i) := add_pos_of_nonneg_of_pos (ha.1 i) (rho_pos i)
  unfold weylDimB
  refine mul_pos (Finset.prod_pos fun i _ => div_pos (hp i) (rho_pos i))
    (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_)
  have h := (Finset.mem_filter.mp hj).2
  exact div_pos (diff_pos (hp j).le (add_lt_add_of_le_of_lt (ha.2 i j h) (rhoB_lt h)))
    (diff_pos (rho_pos j).le (rhoB_lt h))

private lemma dimD_pos (m : ℕ) (a : Fin (m - 1) → ℝ) (ha : IsDominantD m a) :
    0 < weylDimD m a := by
  unfold weylDimD
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
  have h := (Finset.mem_filter.mp hj).2
  refine div_pos (sub_pos.mpr (sq_lt_sq.mpr ?_)) (diff_pos (rho_nonneg j) (rho_lt h))
  calc
    |a j + rhoD m j| ≤ |a j| + |rhoD m j| := abs_add_le _ _
    _ = |a j| + rhoD m j := by rw [abs_of_nonneg (rho_nonneg j)]
    _ < a i + rhoD m i := add_lt_add_of_le_of_lt (ha i j h) (rho_lt h)
    _ ≤ _ := le_abs_self _

private lemma revProd (m : ℕ) (f : ℝ → ℝ) :
    ∏ i : Fin (m - 1), f (rhoD m i) = ∏ j ∈ Finset.range (m - 1), f j := by
  unfold rhoD
  rw [show m - 2 = m - 1 - 1 by omega,
    ← Finset.prod_range_reflect (fun j => f j) (m - 1)]
  exact Fin.prod_univ_eq_prod_range (fun j => f ((m - 1 - 1 - j : ℕ) : ℝ)) _

private noncomputable def den (n : ℕ) : ℝ :=
  π ^ ((n : ℝ) - 1 / 2) * Real.Gamma ((n : ℝ) - 1 / 2)

private lemma den_one : den 1 = π := by
  unfold den
  rw [Nat.cast_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt Real.pi_pos.le]

private lemma den_succ (n : ℕ) (hn : 1 ≤ n) :
    den (n + 1) = π * ((n : ℝ) - 1 / 2) * den n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold den
  rw [Nat.cast_succ, show (n : ℝ) + 1 - 1 / 2 = n - 1 / 2 + 1 by ring,
    Real.rpow_add Real.pi_pos, Real.rpow_one, Real.Gamma_add_one (by linarith)]
  ring

private lemma small :
    (∀ (a : Fin 0 → ℝ) (t : ℝ),
      plancherelEven 1 false a t = t * Real.tanh (π * t) / π ∧
      plancherelEven 1 true a t = t * (Real.tanh (π * t))⁻¹ / π) ∧
    (∀ (a : Fin 1 → ℝ) (t : ℝ),
      plancherelOdd 2 a t = 2 / π ^ 2 * (t ^ 2 + (a 0) ^ 2)) ∧
    (∀ (a : Fin 2 → ℝ) (t : ℝ),
      plancherelOdd 3 a t =
        4 / (3 * π ^ 3) * ((a 0 + 1) ^ 2 - (a 1) ^ 2) *
          (t ^ 2 + (a 0 + 1) ^ 2) * (t ^ 2 + (a 1) ^ 2)) ∧
    (∀ (a : Fin 3 → ℝ) (t : ℝ),
      plancherelOdd 4 a t =
        2 / (45 * π ^ 4) *
          (((a 0 + 2) ^ 2 - (a 1 + 1) ^ 2) *
           ((a 0 + 2) ^ 2 - (a 2) ^ 2) *
           ((a 1 + 1) ^ 2 - (a 2) ^ 2)) *
          (t ^ 2 + (a 0 + 2) ^ 2) * (t ^ 2 + (a 1 + 1) ^ 2) * (t ^ 2 + (a 2) ^ 2)) := by
  have d2 : den 2 = π ^ 2 / 2 := by rw [den_succ 1 (by decide), den_one]; push_cast; ring
  have d3 : den 3 = 3 * π ^ 3 / 4 := by rw [den_succ 2 (by decide), d2]; push_cast; ring
  have d4 : den 4 = 15 * π ^ 4 / 8 := by rw [den_succ 3 (by decide), d3]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a t
    constructor <;> simp [plancherelEven, weylDimB] <;> ring
  · intro a t
    unfold plancherelOdd
    rw [← den, d2]
    simp only [weylDimD, Nat.reduceSub, Finset.prod_filter, Fin.prod_univ_one]
    norm_num [rhoD]
  · intro a t
    unfold plancherelOdd
    rw [← den, d3]
    simp only [weylDimD, Nat.reduceSub, Finset.prod_filter, Fin.prod_univ_two]
    norm_num [rhoD]
    ring
  · intro a t
    unfold plancherelOdd
    rw [← den, d4]
    simp only [weylDimD, Nat.reduceSub, Finset.prod_filter, Fin.prod_univ_three]
    simp +decide only [↓reduceIte]
    norm_num [rhoD]
    generalize (a 0 + 2) ^ 2 = x
    generalize (a 1 + 1) ^ 2 = y
    generalize a 2 ^ 2 = z
    ring

end SpinProof

open SpinProof

theorem OMA.solution : type_of% @OMA.S_mo_275595.main := by
  refine ⟨ratios, ?_, ⟨dimB_pos, dimD_pos, ?_, ?_, ?_, ?_, ?_⟩, small⟩
  · intro m t hm ht
    obtain ⟨h0, hh, h1⟩ := ratios m t hm ht
    refine ⟨?_, ?_, ?_⟩
    · conv_rhs => rw [div_mul_eq_div_div_swap, hh,
        ← revProd m (fun x => t ^ 2 + (x + 1 / 2) ^ 2)]
      simp only [plancherelEven, Bool.false_eq_true, ↓reduceIte, dimB_zero,
        zero_add, rho_eq]
      ring
    · conv_rhs => rw [div_mul_eq_div_div_swap, mul_div_assoc, h1,
        ← revProd m (fun x => t ^ 2 + (x + 1) ^ 2)]
      have e (i : Fin (m - 1)) : 1 / 2 + rhoB m i = rhoD m i + 1 := by
        rw [rho_eq]
        ring
      simp only [plancherelEven, ↓reduceIte, e]
      ring
    · conv_rhs => rw [div_mul_eq_div_div_swap, h0, ← revProd m (fun x => t ^ 2 + x ^ 2)]
      simp only [plancherelOdd, dimD_zero, zero_add]
      ring
  · intro m b a t hm ha ht
    have hth : 0 < Real.tanh (π * t) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ht)) (Real.cosh_pos _)
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    unfold plancherelEven
    refine mul_pos (mul_pos ?_ (div_pos (mul_pos ht (dimB_pos m a ha))
      (mul_pos (pow_pos Real.pi_pos m) (Real.Gamma_pos_of_pos hm'))))
      (Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg _))
    split
    · exact inv_pos.mpr hth
    · exact hth
  · intro m b a t
    cases b <;> simp [plancherelEven, Real.tanh_neg] <;> ring
  · intro m a t hm ha ht
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : (0 : ℝ) < m - 1 / 2 := by linarith
    unfold plancherelOdd
    exact mul_pos (div_pos (dimD_pos m a ha)
      (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hp)))
      (Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg _))
  · intro m a t
    simp [plancherelOdd]
  · intro m a t a'
    have hsq (i : Fin (m - 1)) : (a' i + rhoD m i) ^ 2 = (a i + rhoD m i) ^ 2 := by
      dsimp only [a']
      split
      · have he : rhoD m i = 0 := by
          unfold rhoD
          rw [show m - 2 - i.val = 0 by omega, Nat.cast_zero]
        rw [he, add_zero, add_zero, neg_sq]
      · rfl
    simp only [plancherelOdd, weylDimD, hsq, and_self]
