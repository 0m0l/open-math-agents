import OMAStatements.S_oeis_a322202
import Mathlib

namespace A322202P

open OMA.S_oeis_a322202 Finset MvPolynomial ArithmeticFunction

lemma coeff_pow (m j n : ℕ) :
    coeff (Finsupp.single 0 n + Finsupp.single 1 n) ((X 0 ^ m + X 1 ^ m : MvPolynomial (Fin 2) ℚ) ^ j)
    = ∑ i ∈ range (j + 1), if m * i = n ∧ m * (j - i) = n then (j.choose i : ℚ) else 0 := by
  rw [add_pow, coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, X_pow_eq_monomial, X_pow_eq_monomial, ← map_natCast C, C_apply,
    monomial_mul, monomial_mul, coeff_monomial]
  simp [Finsupp.ext_iff, Fin.forall_fin_two, eq_comm]

lemma inner (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 (2 * n), (1 / (j : ℚ)) * ∑ i ∈ range (j + 1),
        (if m * i = n ∧ m * (j - i) = n then (j.choose i : ℚ) else 0)
    = if m ∣ n then (1 / ((2 * (n / m) : ℕ) : ℚ)) * ((2 * (n / m)).choose (n / m) : ℚ) else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    rw [Nat.mul_div_cancel_left q hm, sum_eq_single (2 * q), sum_eq_single q]
    · simp [show 2 * q - q = q by omega]
    all_goals intros; simp_all [Nat.one_le_iff_ne_zero.1 hm]
    · exact absurd ‹2 * q < q› (by omega)
    · exact .inr (sum_eq_zero fun x _ => if_neg (by omega))
    · exact .inl (by by_contra; nlinarith [‹1 ≤ 2 * q → m * q < q› (by omega)])
  · exact sum_eq_zero fun j _ => mul_eq_zero_of_right _ (sum_eq_zero fun i _ => if_neg fun h' => h ⟨i, h'.1.symm⟩)

lemma c_closed (n : ℕ) (hn : 1 ≤ n) :
    c n = ∑ d ∈ n.divisors, (n : ℚ) / d * ((2 * d).choose d : ℚ) := by
  unfold c
  simp only [coeff_pow]
  rw [sum_congr rfl fun m hm => inner m n (mem_Icc.1 hm).1 hn, ← sum_filter,
    ← Ico_add_one_right_eq_Icc, ← Nat.divisors, Nat.sum_div_divisors n
    (fun d => (1 / ((2 * d : ℕ) : ℚ)) * ((2 * d).choose d : ℚ)), mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  push_cast
  field_simp

def phiA : ArithmeticFunction ℕ := ⟨Nat.totient, by simp⟩

def cbA : ArithmeticFunction ℕ := ⟨fun e => if e = 0 then 0 else (2 * e).choose e, rfl⟩

lemma nat_identity (n : ℕ) :
    ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, (2 * e).choose e * (d / e).totient
      = ∑ e ∈ n.divisors, (2 * e).choose e * (n / e) := by
  have key : (cbA * phiA * zeta) n = (cbA * (phiA * zeta)) n := by rw [mul_assoc]
  rw [ArithmeticFunction.mul_zeta_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => cbA x * (phiA * zeta) y)] at key
  convert key using 1 <;> refine sum_congr rfl fun d hd => ?_
  · rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => cbA x * phiA y)]
    exact sum_congr rfl fun e he => by simp [cbA, (Nat.pos_of_mem_divisors he).ne']; exact .inl rfl
  · rw [mul_zeta_apply]; simp [cbA, (Nat.pos_of_mem_divisors hd).ne']
    exact .inl (Nat.sum_totient _).symm

lemma euler_weight (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (d : ℚ) * A123611 d = c n := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (nat_identity n)
  simp only [Nat.cast_sum, Nat.cast_mul] at h
  rw [c_closed n hn]
  convert h using 1 <;> refine sum_congr rfl fun d hd => ?_ <;>
    have := (Nat.pos_of_mem_divisors hd).ne'
  · have : (d : ℚ) ≠ 0 := by simpa
    simp [A123611, *, mul_comm]; field_simp
  · rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by simpa)]; ring

open PowerSeries in
lemma a_zero : a 0 = 1 := by
  have h0 : constantCoeff (PowerSeries.mk fun k => c k / k : ℚ⟦X⟧) = 0 := by simp
  rw [a, coeff_zero_eq_constantCoeff_apply]
  erw [constantCoeff_subst (.of_constantCoeff_zero' h0), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [hd]; exact .inr h0

open PowerSeries in
lemma a_succ (n : ℕ) :
    a (n + 1) * (n + 1) = ∑ k ∈ range (n + 1), c (k + 1) * a (n - k) := by
  have hd := derivative_subst (f := exp ℚ) (HasSubst.of_constantCoeff_zero' (a := PowerSeries.mk fun k => c k / k) (by simp))
  rw [derivative_exp, mul_comm] at hd
  have hc := congrArg (coeff n) hd
  rw [coeff_derivative, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (d⁄dX ℚ (PowerSeries.mk fun k => c k / k)) *
      coeff j ((exp ℚ).subst (PowerSeries.mk fun k => c k / k : ℚ⟦X⟧)))] at hc
  unfold a
  rw [hc]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_derivative, coeff_mk]
  have : (k : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

theorem all (n : ℕ) : a n = eulerTransform A123611 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [a_zero, eulerTransform]
    · rw [eulerTransform, eq_div_iff (by positivity), a_succ,
        Fin.sum_univ_eq_sum_range (fun k => (∑ d ∈ (k + 1).divisors, (d : ℚ) * A123611 d) *
          eulerTransform A123611 (n - k)) (n + 1)]
      exact sum_congr rfl fun k hk => by rw [euler_weight (k + 1) (by omega), ih (n - k) (by omega)]

end A322202P

theorem OMA.solution : type_of% @OMA.S_oeis_a322202.main := A322202P.all
