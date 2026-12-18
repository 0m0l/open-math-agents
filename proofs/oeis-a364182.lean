import OMAStatements.S_oeis_a364182
import Mathlib

namespace OMA.P_oeis_a364182

open Nat

lemma hd {X Q : ℕ} (c d : ℕ) (h : c * d = 120) : c * X / Q = 120 * X / Q / d := by
  rw [Nat.div_div_eq_div_mul, ← h, mul_right_comm, Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))]

lemma floor_even (m q : ℕ) :
    12 * m / q + 8 * m / q + 5 * m / q ≤ 24 * m / q + m / q := by
  have h1 := hd (X := m) (Q := q) 1 120 rfl
  rw [one_mul] at h1
  rw [h1, hd 5 24 rfl, hd 8 15 rfl, hd 12 10 rfl, hd 24 5 rfl]
  obtain ⟨t, r, hr, h⟩ : ∃ t r, r < 120 ∧ 120 * m / q = 120 * t + r := ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ 120).symm⟩
  rw [h]
  interval_cases r <;> omega

lemma floor_gen (N Q : ℕ) :
    N / Q + 12 * N / Q + 8 * N / Q + 10 * N / Q ≤ 24 * N / Q + 2 * N / Q + 5 * N / Q := by
  have h1 := hd (X := N) (Q := Q) 1 120 rfl
  rw [one_mul] at h1
  rw [h1, hd 2 60 rfl, hd 5 24 rfl, hd 8 15 rfl, hd 10 12 rfl, hd 12 10 rfl, hd 24 5 rfl]
  obtain ⟨t, r, hr, h⟩ : ∃ t r, r < 120 ∧ 120 * N / Q = 120 * t + r := ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ 120).symm⟩
  rw [h]
  interval_cases r <;> omega

lemma floor_odd (k q : ℕ) :
    (k) / q + (12 * k + 6) / q + (8 * k + 4) / q + (10 * k + 5) / q ≤ (24 * k + 12) / q + (2 * k + 1) / q + (5 * k + 2) / q := by
  have h1 : (k) / q = (2 * k + 1) / (2 * q) := by
    rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  have h (c a) (e : c * (2 * k + 1) / 2 = a) : a / q = c * (2 * k + 1) / (2 * q) := by
    rw [← e, Nat.div_div_eq_div_mul]
  rw [h1, h 5 (5 * k + 2) (by omega), h 8 (8 * k + 4) (by omega), h 10 (10 * k + 5) (by omega), h 12 (12 * k + 6) (by omega), h 24 (24 * k + 12) (by omega), h 2 (2 * k + 1) (by omega)]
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
    (12 * m)! * (8 * m)! * (5 * m)! ∣ (24 * m)! * (m)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [fmul]
    simp (disch := omega) only [fact_val p _ (24 * m + 1) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_even m (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dvd_odd (k : ℕ) :
    (k)! * (12 * k + 6)! * (8 * k + 4)! * (10 * k + 5)! ∣ (24 * k + 12)! * (2 * k + 1)! * (5 * k + 2)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [fmul]
    simp (disch := omega) only [fact_val p _ (24 * k + 13) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => floor_odd k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma odd_fact (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma a_even (m : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364182.a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_even m
  refine ⟨(c : ℤ), ?_⟩
  unfold OMA.S_oeis_a364182.a
  have e0 : (12 * ((2 * m : ℕ) : ℝ) + 1) = ((24 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (((2 * m : ℕ) : ℝ) / 2 + 1) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (6 * ((2 * m : ℕ) : ℝ) + 1) = ((12 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (4 * ((2 * m : ℕ) : ℝ) + 1) = ((8 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (5 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((5 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((24 * m)! * (m)! : ℕ) : ℝ)) =
      ((((12 * m)! * (8 * m)! * (5 * m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma a_odd (k : ℕ) : ∃ z : ℤ, OMA.S_oeis_a364182.a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dvd_odd k
  refine ⟨(2 ^ (8 * k + 4) * c : ℕ), ?_⟩
  unfold OMA.S_oeis_a364182.a
  have e0 : (12 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((24 * k + 12 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((k : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e2 : (6 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((12 * k + 6 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e3 : (4 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((8 * k + 4 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e4 : (5 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((5 * k + 2 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have d1 : ((2 * (k) + 1 : ℕ)‼ : ℝ) =
      (((2 * k + 1)! : ℕ) : ℝ) / (2 ^ (k) * (((k)! : ℕ) : ℝ)) := by
    have h := odd_fact (k)
    have h2 : 2 * (k) + 1 = 2 * k + 1 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d5 : ((2 * (5 * k + 2) + 1 : ℕ)‼ : ℝ) =
      (((10 * k + 5)! : ℕ) : ℝ) / (2 ^ (5 * k + 2) * (((5 * k + 2)! : ℕ) : ℝ)) := by
    have h := odd_fact (5 * k + 2)
    have h2 : 2 * (5 * k + 2) + 1 = 10 * k + 5 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  rw [d1, d5]
  have hcr : (c : ℝ) = ((((24 * k + 12)! * (2 * k + 1)! * (5 * k + 2)! : ℕ) : ℝ)) /
      ((((k)! * (12 * k + 6)! * (8 * k + 4)! * (10 * k + 5)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.P_oeis_a364182

theorem OMA.solution : type_of% @OMA.S_oeis_a364182.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact OMA.P_oeis_a364182.a_even m
  · exact OMA.P_oeis_a364182.a_odd m
