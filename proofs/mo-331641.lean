import OMAStatements.S_mo_331641
import Mathlib

noncomputable section

open intervalIntegral MeasureTheory.MeasureSpace Set Polynomial Real Filter
open scoped Nat

namespace MO331641

variable {n : ℕ} {θ : ℝ}

def I (n : ℕ) (θ : ℝ) : ℝ := ∫ x in (-1)..1, (1 - x ^ 2) ^ n * cos (x * θ)

variable {n : ℕ} {θ : ℝ}

lemma I_zero : I 0 θ * θ = 2 * sin θ := by
  rw [mul_comm, I]
  simp [mul_integral_comp_mul_right, two_mul]

lemma recursion' (n : ℕ) :
    I (n + 1) θ * θ ^ 2 = - (2 * 2 * ((n + 1) * (0 ^ n * cos θ))) +
      2 * (n + 1) * (2 * n + 1) * I n θ - 4 * (n + 1) * n * I (n - 1) θ := by
  rw [I]
  let f (x : ℝ) : ℝ := 1 - x ^ 2
  let u₁ (x : ℝ) : ℝ := f x ^ (n + 1)
  let u₁' (x : ℝ) : ℝ := - (2 * (n + 1) * x * f x ^ n)
  let v₁ (x : ℝ) : ℝ := sin (x * θ)
  let v₁' (x : ℝ) : ℝ := cos (x * θ) * θ
  let u₂ (x : ℝ) : ℝ := x * (f x) ^ n
  let u₂' (x : ℝ) : ℝ := (f x) ^ n - 2 * n * x ^ 2 * (f x) ^ (n - 1)
  let v₂ (x : ℝ) : ℝ := cos (x * θ)
  let v₂' (x : ℝ) : ℝ := -sin (x * θ) * θ
  have hfd : Continuous f := by fun_prop
  have hu₁d : Continuous u₁' := by fun_prop
  have hv₁d : Continuous v₁' := by fun_prop
  have hu₂d : Continuous u₂' := by fun_prop
  have hv₂d : Continuous v₂' := by fun_prop
  have hu₁_eval_one : u₁ 1 = 0 := by simp only [u₁, f]; simp
  have hu₁_eval_neg_one : u₁ (-1) = 0 := by simp only [u₁, f]; simp
  have t : u₂ 1 * v₂ 1 - u₂ (-1) * v₂ (-1) = 2 * (0 ^ n * cos θ) := by simp [u₂, v₂, f, ← two_mul]
  have hf (x) : HasDerivAt f (- 2 * x) x := by
    convert! (hasDerivAt_pow 2 x).const_sub 1 using 1
    simp
  have hu₁ (x) : HasDerivAt u₁ (u₁' x) x := by
    convert! (hf x).pow _ using 1
    simp only [Nat.add_succ_sub_one, u₁', Nat.cast_add_one]
    ring
  have hv₁ (x) : HasDerivAt v₁ (v₁' x) x := (hasDerivAt_mul_const θ).sin
  have hu₂ (x) : HasDerivAt u₂ (u₂' x) x := by
    convert! (hasDerivAt_id' x).fun_mul ((hf x).fun_pow _) using 1
    simp only [u₂']
    ring
  have hv₂ (x) : HasDerivAt v₂ (v₂' x) x := (hasDerivAt_mul_const θ).cos
  convert_to (∫ (x : ℝ) in (-1)..1, u₁ x * v₁' x) * θ = _ using 1
  · simp_rw [u₁, v₁', f, ← intervalIntegral.integral_mul_const, sq θ, mul_assoc]
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₁ x) (fun x _ => hv₁ x)
    (hu₁d.intervalIntegrable _ _) (hv₁d.intervalIntegrable _ _), hu₁_eval_one, hu₁_eval_neg_one,
    zero_mul, zero_mul, sub_zero, zero_sub, ← integral_neg, ← integral_mul_const]
  convert_to ((-2 : ℝ) * (n + 1)) * ∫ (x : ℝ) in (-1)..1, (u₂ x * v₂' x) = _ using 1
  · rw [← integral_const_mul]
    congr 1 with x
    dsimp [u₁', v₁, u₂, v₂']
    ring
  rw [integral_mul_deriv_eq_deriv_mul (fun x _ => hu₂ x) (fun x _ => hv₂ x)
    (hu₂d.intervalIntegrable _ _) (hv₂d.intervalIntegrable _ _),
    mul_sub, t, neg_mul, neg_mul, neg_mul, sub_neg_eq_add]
  have (x : _) : u₂' x = (2 * n + 1) * f x ^ n - 2 * n * f x ^ (n - 1) := by
    cases n with
    | zero => simp [u₂']
    | succ n => ring!
  simp_rw [this, sub_mul, mul_assoc _ _ (v₂ _)]
  have : Continuous v₂ := by fun_prop
  rw [mul_mul_mul_comm, integral_sub, mul_sub, add_sub_assoc]
  · congr 1
    simp_rw [integral_const_mul]
    ring!
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma recursion (n : ℕ) :
    I (n + 2) θ * θ ^ 2 =
      2 * (n + 2) * (2 * n + 3) * I (n + 1) θ - 4 * (n + 2) * (n + 1) * I n θ := by
  rw [recursion' (n + 1)]
  push_cast
  ring

lemma I_one : I 1 θ * θ ^ 3 = 4 * sin θ - 4 * θ * cos θ := by
  rw [_root_.pow_succ, ← mul_assoc, recursion' 0, sub_mul, add_mul, mul_assoc _ (I 0 θ), I_zero]
  ring


def sP : ℕ → ℤ[X]
  | 0 => C 2
  | 1 => C 4
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • sP (n + 1) + monomial 1 (-4) * sP n

def cP : ℕ → ℤ[X]
  | 0 => 0
  | 1 => C (-4)
  | n + 2 => ((2 : ℤ) * (2 * n + 3)) • cP (n + 1) + monomial 1 (-4) * cP n

lemma sP_natDegree_le : ∀ n : ℕ, (sP n).natDegree ≤ n
  | 0 | 1 => by simp [sP]
  | n + 2 => by
    rw [sP]
    refine natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans ?_) ?_
    · exact (sP_natDegree_le (n + 1)).trans (by simp)
    refine natDegree_mul_le.trans ?_
    have h0 := sP_natDegree_le n
    have h1 : (monomial 1 (-4 : ℤ)).natDegree ≤ 1 := natDegree_monomial_le _
    omega

lemma key_eval (θ : ℝ) : ∀ n : ℕ,
    I n θ * θ ^ (2 * n + 1) = n ! * ((sP n).eval₂ (Int.castRingHom _) (θ ^ 2) * sin θ +
      θ * (cP n).eval₂ (Int.castRingHom _) (θ ^ 2) * cos θ)
  | 0 => by simp [sP, cP, I_zero]
  | 1 => by simp [I_one, sP, cP]; ring
  | n + 2 => by
      calc I (n + 2) θ * θ ^ (2 * (n + 2) + 1) = I (n + 2) θ * θ ^ 2 * θ ^ (2 * n + 3) := by ring
        _ = 2 * (n + 2) * (2 * n + 3) * (I (n + 1) θ * θ ^ (2 * (n + 1) + 1)) -
            4 * (n + 2) * (n + 1) * θ ^ 2 * (I n θ * θ ^ (2 * n + 1)) := by rw [recursion]; ring
        _ = _ := by
          rw [key_eval θ (n + 1), key_eval θ n]
          simp [sP, cP, Nat.factorial_succ]
          ring

lemma is_integer {p : ℤ[X]} (a b : ℤ) {k : ℕ} (hp : p.natDegree ≤ k) :
    ∃ z : ℤ, p.eval₂ (Int.castRingHom ℝ) (a / b) * b ^ k = z := by
  rcases eq_or_ne b 0 with rfl | hb
  · rcases k.eq_zero_or_pos with rfl | hk
    · exact ⟨p.coeff 0, by simp⟩
    exact ⟨0, by simp [hk.ne']⟩
  refine ⟨∑ i ∈ p.support, p.coeff i * a ^ i * b ^ (k - i), ?_⟩
  conv => lhs; rw [← sum_monomial_eq p]
  rw [eval₂_sum, sum, Finset.sum_mul, Int.cast_sum]
  simp only [eval₂_monomial, eq_intCast, div_pow, Int.cast_mul, Int.cast_pow]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have ik := (le_natDegree_of_mem_supp i hi).trans hp
  rw [mul_assoc, div_mul_comm, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_pow,
    ← pow_sub_mul_pow b ik, ← Int.cast_div_charZero, Int.mul_ediv_cancel _ (pow_ne_zero _ hb),
    ← mul_assoc, mul_right_comm, ← Int.cast_pow]
  exact dvd_mul_left _ _

open Filter

lemma I_pos : 0 < I n (π / 2) := by
  refine integral_pos (by simp) (by fun_prop) ?_ ⟨0, by simp⟩
  refine fun x hx => mul_nonneg (pow_nonneg ?_ _) ?_
  · rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  refine cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_ <;>
  nlinarith [hx.1, hx.2, pi_pos]

lemma I_le (n : ℕ) : I n (π / 2) ≤ 2 := by
  rw [← norm_of_nonneg I_pos.le]
  refine (norm_integral_le_of_norm_le_const ?_).trans (show (1 : ℝ) * _ ≤ _ by norm_num)
  intro x hx
  simp only [uIoc_of_le, neg_le_self_iff, zero_le_one, mem_Ioc] at hx
  rw [norm_eq_abs, abs_mul, abs_pow]
  refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) ?_) (abs_nonneg _) (abs_cos_le_one _)
  rw [abs_le]
  constructor <;> nlinarith

lemma not_irrational_exists_rep {x : ℝ} :
    ¬Irrational x → ∃ (a : ℤ) (b : ℕ), 0 < b ∧ x = a / b := by
  rw [Irrational, not_not, mem_range]
  rintro ⟨q, rfl⟩
  exact ⟨q.num, q.den, q.pos, by exact_mod_cast (Rat.num_div_den _).symm⟩


theorem irr_pi_sq : Irrational (π ^ 2) := by
  apply Irrational.of_div_natCast 4
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num]
  by_contra h'
  obtain ⟨a, b, hb, h⟩ := not_irrational_exists_rep h'
  have ha : (0 : ℝ) < a := by
    have : 0 < (a : ℝ) / b := h ▸ (by positivity : (0 : ℝ) < π ^ 2 / 4)
    rwa [lt_div_iff₀ (by positivity), zero_mul] at this
  have hθ : (π / 2) ^ 2 = (a : ℝ) / b := by rw [← h]; ring
  have j : ∀ᶠ n : ℕ in atTop, (a : ℝ) ^ n / n ! * (π / 2 * I n (π / 2)) < 1 := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (a : ℝ)).eventually_lt_const
      (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [this] with n hn
    have hI : π / 2 * I n (π / 2) ≤ 4 := by
      have h1 := I_le n
      have h2 := pi_le_four
      have h3 := I_pos (n := n)
      nlinarith [pi_pos]
    have hpos : 0 ≤ (a : ℝ) ^ n / n ! := by positivity
    nlinarith
  obtain ⟨n, hn⟩ := j.exists
  have hn' : 0 < (a : ℝ) ^ n / n ! * (π / 2 * I n (π / 2)) := by
    have := I_pos (n := n)
    have := pi_pos
    positivity
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (sP n).eval₂ (Int.castRingHom ℝ) ((a : ℝ) / (b : ℝ)) * (b : ℝ) ^ n = z := by
    obtain ⟨z, hz⟩ := is_integer a b (sP_natDegree_le n)
    exact ⟨z, by simpa using hz⟩
  have e := key_eval (π / 2) n
  rw [cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one, add_zero, hθ] at e
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hf : (0 : ℝ) < n ! := by positivity
  have hp : (π / 2) ^ (2 * n + 1) = (π / 2) * ((a : ℝ) / b) ^ n := by
    rw [pow_succ, pow_mul, hθ]; ring
  rw [hp] at e
  have hab : ((a : ℝ) / b) ^ n * (b : ℝ) ^ n = (a : ℝ) ^ n := by
    rw [div_pow, div_mul_cancel₀]; positivity
  have hmain : (a : ℝ) ^ n / n ! * (π / 2 * I n (π / 2)) =
      eval₂ (Int.castRingHom ℝ) ((a : ℝ) / b) (sP n) * b ^ n := by
    rw [div_mul_eq_mul_div, div_eq_iff hf.ne']
    linear_combination (b : ℝ) ^ n * e - (π / 2 * I n (π / 2)) * hab
  have : (0 : ℝ) < z ∧ (z : ℝ) < 1 := by
    rw [← hz, ← hmain]; exact ⟨hn', hn⟩
  norm_cast at this
  lia

theorem final : type_of% @OMA.S_mo_331641.main := by
  refine ⟨irrational_pi, irr_pi_sq, ?_⟩
  rw [hasSum_zeta_two.tsum_eq]
  have := irr_pi_sq.div_natCast (m := 6) (by norm_num)
  simpa using this

end MO331641

theorem OMA.solution : type_of% @OMA.S_mo_331641.main := MO331641.final
