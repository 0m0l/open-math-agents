import OMAStatements.S_oeis_a347858
import Mathlib

namespace OMA.P_oeis_a347858

open Nat

lemma hd {X Q : ℕ} (c d : ℕ) (h : c * d = 36) : c * X / Q = 36 * X / Q / d := by
  rw [Nat.div_div_eq_div_mul, ← h, mul_right_comm, Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))]

lemma floor_even (m q : ℕ) :
    6 * m / q + 4 * m / q + 9 * m / q ≤ 18 * m / q + m / q := by
  have h1 : m / q = 36 * m / q / 36 := by
    rw [Nat.div_div_eq_div_mul, show 36 * m = m * 36 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  rw [hd 4 9 rfl, hd 6 6 rfl, hd 9 4 rfl, hd 18 2 rfl]
  obtain ⟨t, r, hr, h⟩ : ∃ t r, r < 36 ∧ 36 * m / q = 36 * t + r := ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ 36).symm⟩
  rw [h]
  interval_cases r <;> omega

lemma floor_gen (N Q : ℕ) :
    N / Q + 6 * N / Q + 4 * N / Q ≤ 2 * N / Q + 9 * N / Q := by
  have h1 : N / Q = 36 * N / Q / 36 := by
    rw [Nat.div_div_eq_div_mul, show 36 * N = N * 36 by ring,
      Nat.mul_div_mul_right _ _ (by norm_num)]
  rw [hd 2 18 rfl, hd 4 9 rfl, hd 6 6 rfl, hd 9 4 rfl]
  obtain ⟨t, r, hr, h⟩ : ∃ t r, r < 36 ∧ 36 * N / Q = 36 * t + r := ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ 36).symm⟩
  rw [h]
  interval_cases r <;> omega

lemma floor_odd (k q : ℕ) :
    (k) / q + (6 * k + 3) / q + (4 * k + 2) / q ≤ (2 * k + 1) / q + (9 * k + 4) / q := by
  have h1 : (k) / q = (2 * k + 1) / (2 * q) := by
    rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  have h (c a) (e : c * (2 * k + 1) / 2 = a) : a / q = c * (2 * k + 1) / (2 * q) := by
    rw [← e, Nat.div_div_eq_div_mul]
  rw [h 4 (4 * k + 2) (by omega), h 6 (6 * k + 3) (by omega), h 9 (9 * k + 4) (by omega), h 2 (2 * k + 1) (by omega), h 1 k (by omega), one_mul]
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
    (6 * m)! * (4 * m)! * (9 * m)! ∣ (18 * m)! * (m)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [fmul]
    simp (disch := omega) only [fact_val p _ (18 * m + 1) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_even m (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (k)! * (6 * k + 3)! * (4 * k + 2)! ∣ (2 * k + 1)! * (9 * k + 4)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [fmul]
    simp (disch := omega) only [fact_val p _ (9 * k + 5) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma odd_fact (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a347858.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a347858.a
  have e0 : (9 * ((2 * m : ℕ) : ℝ) + 1) = ((18 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (((2 * m : ℕ) : ℝ) / 2 + 1) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (3 * ((2 * m : ℕ) : ℝ) + 1) = ((6 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (2 * ((2 * m : ℕ) : ℝ) + 1) = ((4 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (9 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((9 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((18 * m)! * (m)! : ℕ) : ℝ)) =
      ((((6 * m)! * (4 * m)! * (9 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a347858.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (16 * k + 8) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a347858.a
  have e0 : (9 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((18 * k + 9 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((k : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e2 : (3 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((6 * k + 3 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e3 : (2 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((4 * k + 2 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e4 : (9 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((9 * k + 4 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have d1 : ((2 * (k) + 1 : ℕ)‼ : ℝ) =
      (((2 * k + 1)! : ℕ) : ℝ) / (2 ^ (k) * (((k)! : ℕ) : ℝ)) := by
    have h := odd_fact (k)
    have h2 : 2 * (k) + 1 = 2 * k + 1 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d9 : ((2 * (9 * k + 4) + 1 : ℕ)‼ : ℝ) =
      (((18 * k + 9)! : ℕ) : ℝ) / (2 ^ (9 * k + 4) * (((9 * k + 4)! : ℕ) : ℝ)) := by
    have h := odd_fact (9 * k + 4)
    have h2 : 2 * (9 * k + 4) + 1 = 18 * k + 9 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  rw [d1, d9]
  have hcr : (c : ℝ) = ((((2 * k + 1)! * (9 * k + 4)! : ℕ) : ℝ)) /
      ((((k)! * (6 * k + 3)! * (4 * k + 2)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.P_oeis_a347858

theorem OMA.solution : type_of% @OMA.S_oeis_a347858.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a347858.a_even m
  · exact OMA.P_oeis_a347858.a_odd m
