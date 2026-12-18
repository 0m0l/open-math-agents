import OMAStatements.S_oeis_a364184
import Mathlib

namespace OMA.P_oeis_a364184

open Nat

lemma hd {X Q : ℕ} (c d : ℕ) (h : c * d = 72) : c * X / Q = 72 * X / Q / d := by
  rw [Nat.div_div_eq_div_mul, ← h, mul_right_comm, Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))]

lemma floor_even (m q : ℕ) :
    12 * m / q + 9 * m / q + 8 * m / q + 2 * m / q ≤ 24 * m / q + 4 * m / q + 3 * m / q := by
  rw [hd 2 36 rfl, hd 3 24 rfl, hd 4 18 rfl, hd 8 9 rfl, hd 9 8 rfl, hd 12 6 rfl, hd 24 3 rfl]
  obtain ⟨t, r, hr, h⟩ : ∃ t r, r < 72 ∧ 72 * m / q = 72 * t + r := ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ 72).symm⟩
  rw [h]
  interval_cases r <;> omega

lemma floor_gen (N Q : ℕ) :
    3 * N / Q + 12 * N / Q + 18 * N / Q + 8 * N / Q + 2 * N / Q ≤ 24 * N / Q + 4 * N / Q + 6 * N / Q + 9 * N / Q := by
  rw [hd 2 36 rfl, hd 3 24 rfl, hd 4 18 rfl, hd 6 12 rfl, hd 8 9 rfl, hd 9 8 rfl, hd 12 6 rfl, hd 18 4 rfl, hd 24 3 rfl]
  obtain ⟨t, r, hr, h⟩ : ∃ t r, r < 72 ∧ 72 * N / Q = 72 * t + r := ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ 72).symm⟩
  rw [h]
  interval_cases r <;> omega

lemma floor_odd (k q : ℕ) :
    (3 * k + 1) / q + (12 * k + 6) / q + (18 * k + 9) / q + (8 * k + 4) / q + (2 * k + 1) / q ≤ (24 * k + 12) / q + (4 * k + 2) / q + (6 * k + 3) / q + (9 * k + 4) / q := by
  have h (c a) (e : c * (2 * k + 1) / 2 = a) : a / q = c * (2 * k + 1) / (2 * q) := by
    rw [← e, Nat.div_div_eq_div_mul]
  rw [h 3 (3 * k + 1) (by omega), h 4 (4 * k + 2) (by omega), h 6 (6 * k + 3) (by omega), h 8 (8 * k + 4) (by omega), h 9 (9 * k + 4) (by omega), h 12 (12 * k + 6) (by omega), h 18 (18 * k + 9) (by omega), h 24 (24 * k + 12) (by omega), h 2 (2 * k + 1) (by omega)]
  exact floor_gen (2 * k + 1) (2 * q)

lemma fact_val (p n B : ℕ) (hp : p.Prime) (h : n < B) :
    (n !).factorization p = ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma fmul (a b p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]; rfl

lemma dvd_even (m : ℕ) :
    (12 * m)! * (9 * m)! * (8 * m)! * (2 * m)! ∣ (24 * m)! * (4 * m)! * (3 * m)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [fmul]
    simp (disch := omega) only [fact_val p _ (24 * m + 1) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_even m (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (3 * k + 1)! * (12 * k + 6)! * (18 * k + 9)! * (8 * k + 4)! * (2 * k + 1)! ∣ (24 * k + 12)! * (4 * k + 2)! * (6 * k + 3)! * (9 * k + 4)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [fmul]
    simp (disch := omega) only [fact_val p _ (24 * k + 13) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma odd_fact (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364184.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a364184.a
  have e0 : (12 * ((2 * m : ℕ) : ℝ) + 1) = ((24 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (2 * ((2 * m : ℕ) : ℝ) + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (3 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((3 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (6 * ((2 * m : ℕ) : ℝ) + 1) = ((12 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (9 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((9 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e5 : (4 * ((2 * m : ℕ) : ℝ) + 1) = ((8 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4, e5]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((24 * m)! * (4 * m)! * (3 * m)! : ℕ) : ℝ)) =
      ((((12 * m)! * (9 * m)! * (8 * m)! * (2 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364184.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (12 * k + 6) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364184.a
  have e0 : (12 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((24 * k + 12 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((4 * k + 2 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e2 : (3 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((3 * k + 1 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e3 : (6 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((12 * k + 6 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e4 : (9 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((9 * k + 4 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e5 : (4 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((8 * k + 4 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, e5, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have d3 : ((2 * (3 * k + 1) + 1 : ℕ)‼ : ℝ) =
      (((6 * k + 3)! : ℕ) : ℝ) / (2 ^ (3 * k + 1) * (((3 * k + 1)! : ℕ) : ℝ)) := by
    have h := odd_fact (3 * k + 1)
    have h2 : 2 * (3 * k + 1) + 1 = 6 * k + 3 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d9 : ((2 * (9 * k + 4) + 1 : ℕ)‼ : ℝ) =
      (((18 * k + 9)! : ℕ) : ℝ) / (2 ^ (9 * k + 4) * (((9 * k + 4)! : ℕ) : ℝ)) := by
    have h := odd_fact (9 * k + 4)
    have h2 : 2 * (9 * k + 4) + 1 = 18 * k + 9 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  rw [d3, d9]
  have hcr : (c : ℝ) = ((((24 * k + 12)! * (4 * k + 2)! * (6 * k + 3)! * (9 * k + 4)! : ℕ) : ℝ)) /
      ((((3 * k + 1)! * (12 * k + 6)! * (18 * k + 9)! * (8 * k + 4)! * (2 * k + 1)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.P_oeis_a364184

theorem OMA.solution : type_of% @OMA.S_oeis_a364184.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a364184.a_even m
  · exact OMA.P_oeis_a364184.a_odd m
