import OMAStatements.S_mo_343530
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open OMA.S_mo_343530
open scoped ContDiff

namespace OMA.P_mo_343530

lemma w_one (x : ℝ) : 1 ≤ weight x := le_max_left _ _
lemma w_pos (x : ℝ) : 0 < weight x := zero_lt_one.trans_le (w_one x)

lemma gauss_deriv (x : ℝ) : HasDerivAt gaussian (-x * gaussian x) x := by
  unfold gaussian
  have h : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
    have hh : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    have hdiv := (hh.div_const 2).neg
    convert hdiv using 1 <;> first | rfl | ring
  convert h.exp using 1 <;> ring

lemma derivative_poly (c : ℝ) (j : ℕ) :
    ∃ p : Polynomial ℝ, iteratedDeriv j (fun x => c * gaussian x) =
      fun x => p.eval x * gaussian x := by
  induction j with
  | zero =>
    refine ⟨Polynomial.C c, ?_⟩
    simp
  | succ j ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.derivative - p * Polynomial.X, ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    change deriv ((fun x => p.eval x) * gaussian) x = _
    rw [((p.hasDerivAt x).mul (gauss_deriv x)).deriv]
    simp
    ring

lemma gauss_weight (s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : ℝ, weight x ^ s * gaussian x ≤ C := by
  obtain ⟨n, hn⟩ := exists_nat_ge s
  refine ⟨(n.factorial : ℝ) * Real.exp 1, by positivity, ?_⟩
  intro x
  have hw : weight x ≤ 1 + x ^ 2 / 2 := by
    unfold weight
    apply max_le
    · nlinarith [sq_nonneg x]
    · have h := sq_nonneg (|x| - 1)
      rw [sub_sq, sq_abs] at h
      nlinarith
  have hx : 0 ≤ 1 + x ^ 2 / 2 := by positivity
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (1 + x ^ 2 / 2) hx n)
  calc
    weight x ^ s * gaussian x ≤ weight x ^ n * gaussian x := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (w_one x) hn
    _ ≤ (1 + x ^ 2 / 2) ^ n * gaussian x := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w_pos x).le hw _) (Real.exp_pos _).le
    _ ≤ (Real.exp (1 + x ^ 2 / 2) * (n.factorial : ℝ)) * gaussian x :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by
      unfold gaussian
      rw [mul_right_comm, ← Real.exp_add, mul_comm]
      congr 2
      ring

lemma poly_weight (p : Polynomial ℝ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, weight x ^ s * |p.eval x * gaussian x| ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, hA, hpa⟩ := hp
    obtain ⟨B, hB, hqb⟩ := hq
    refine ⟨A + B, add_nonneg hA hB, ?_⟩
    intro x
    rw [Polynomial.eval_add, add_mul]
    calc
      _ ≤ weight x ^ s * (|p.eval x * gaussian x| + |q.eval x * gaussian x|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg (w_pos x).le _)
      _ ≤ A + B := by rw [mul_add]; exact add_le_add (hpa x) (hqb x)
  | monomial n a =>
    obtain ⟨B, hB, hb⟩ := gauss_weight (s + n)
    refine ⟨|a| * B, by positivity, ?_⟩
    intro x
    have hpow : |x| ^ n ≤ weight x ^ n :=
      pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    have hg : 0 ≤ gaussian x := (Real.exp_pos _).le
    simp only [Polynomial.eval_monomial, abs_mul, abs_pow, abs_of_nonneg hg]
    calc
      _ = |a| * (weight x ^ s * |x| ^ n * gaussian x) := by ring
      _ ≤ |a| * (weight x ^ s * weight x ^ n * gaussian x) := by
        gcongr
        exact Real.rpow_nonneg (w_pos x).le _
      _ = |a| * (weight x ^ (s + n) * gaussian x) := by
        rw [Real.rpow_add (w_pos x), Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

lemma order_all (c m : ℝ) : MultiplierOrder m (fun x => c * gaussian x) := by
  constructor
  · unfold gaussian
    fun_prop
  · intro j
    obtain ⟨p, hp⟩ := derivative_poly c j
    obtain ⟨C, hC, h⟩ := poly_weight p (-(m - j))
    refine ⟨C, hC, ?_⟩
    intro x
    rw [hp]
    have hh := h x
    rw [Real.rpow_neg (w_pos x).le, inv_mul_eq_div] at hh
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (w_pos x) _)).mp hh

lemma zero_order (m : ℝ) : MultiplierOrder m (fun _ => 0) := by
  simpa using order_all 0 m

end OMA.P_mo_343530

open OMA.P_mo_343530

theorem OMA.solution : type_of% @OMA.S_mo_343530.main := by
  intro m
  have hg (r : ℝ) : MultiplierOrder r gaussian := by
    simpa using order_all 1 r
  constructor
  · exact ⟨hg m, zero_order m, by simpa using hg (m - 1)⟩
  · exact ⟨order_all _ m, zero_order m, by simpa using order_all (Real.sqrt (2 * Real.pi)) (m - 1)⟩
