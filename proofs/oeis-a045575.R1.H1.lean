import OMAReductions.R_oeis_a045575_R1
import Mathlib

private theorem oma_step_bound (a b : ℕ)
    (hab : a ≤ b) (hb : 0 < b) :
    (b + 1) ^ a ≤ 3 * b ^ a := by
  have hbR : (0 : ℝ) < (b : ℝ) := by
    exact_mod_cast hb
  have hbase : (1 : ℝ) ≤ 1 + (b : ℝ)⁻¹ := by
    have h : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
    linarith
  have hp :
      (1 + (b : ℝ)⁻¹) ^ a ≤
        (1 + (b : ℝ)⁻¹) ^ b :=
    pow_le_pow_right₀ hbase hab
  have he :
      (1 + (b : ℝ)⁻¹) ^ b ≤ Real.exp 1 :=
    Real.one_add_inv_pow_le_exp
  have hthree : Real.exp 1 < 3 := by
    first
    | exact Real.exp_one_lt_three
    | linarith [Real.exp_one_lt_d9]
  have ht : (1 + (b : ℝ)⁻¹) ^ a ≤ 3 :=
    hp.trans (he.trans hthree.le)
  have hm := mul_le_mul_of_nonneg_right ht
    (show (0 : ℝ) ≤ (b : ℝ) ^ a by positivity)
  have hh :
      (1 + (b : ℝ)⁻¹) * (b : ℝ) =
        (b : ℝ) + 1 := by
    field_simp [ne_of_gt hbR] <;> ring
  rw [← mul_pow, hh] at hm
  exact_mod_cast hm

private theorem oma_ratio_three_aux
    (a : ℕ) (ha : 3 ≤ a) (k : ℕ) :
    5 * (a + 1 + k) ^ a ≤
      4 * a ^ (a + 1 + k) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    by_cases h : a = 3
    · subst a
      decide
    · have ha4 : 4 ≤ a := by omega
      have hs :=
        oma_step_bound a a le_rfl (by omega)
      rw [pow_succ a a]
      calc
        5 * (a + 1) ^ a
            ≤ 5 * (3 * a ^ a) :=
          Nat.mul_le_mul_left 5 hs
        _ = (5 * 3) * a ^ a := by ring
        _ ≤ (4 * a) * a ^ a :=
          Nat.mul_le_mul_right (a ^ a) (by omega)
        _ = 4 * (a ^ a * a) := by ring
  | succ k ih =>
    change
      5 * (a + 1 + k + 1) ^ a ≤
        4 * a ^ (a + 1 + k + 1)
    have hs :=
      oma_step_bound a (a + 1 + k)
        (by omega) (by omega)
    rw [pow_succ a (a + 1 + k)]
    calc
      5 * (a + 1 + k + 1) ^ a
          ≤ 5 * (3 * (a + 1 + k) ^ a) :=
        Nat.mul_le_mul_left 5 hs
      _ = 3 * (5 * (a + 1 + k) ^ a) := by ring
      _ ≤ a * (4 * a ^ (a + 1 + k)) :=
        Nat.mul_le_mul ha ih
      _ = 4 * (a ^ (a + 1 + k) * a) := by ring

private theorem oma_ratio_three
    (a b : ℕ) (ha : 3 ≤ a) (hab : a < b) :
    5 * b ^ a ≤ 4 * a ^ b := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + 1 + k :=
    ⟨b - (a + 1), by omega⟩
  subst b
  exact oma_ratio_three_aux a ha k

private theorem oma_ratio_two_aux (k : ℕ) :
    5 * (5 + k) ^ 2 ≤ 4 * 2 ^ (5 + k) := by
  induction k with
  | zero =>
    decide
  | succ k ih =>
    change
      5 * (5 + k + 1) ^ 2 ≤
        4 * 2 ^ (5 + k + 1)
    have hs :
        (5 + k + 1) ^ 2 ≤ 2 * (5 + k) ^ 2 := by
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2)]
    rw [pow_succ (2 : ℕ) (5 + k)]
    calc
      5 * (5 + k + 1) ^ 2
          ≤ 5 * (2 * (5 + k) ^ 2) :=
        Nat.mul_le_mul_left 5 hs
      _ = 2 * (5 * (5 + k) ^ 2) := by ring
      _ ≤ 2 * (4 * 2 ^ (5 + k)) :=
        Nat.mul_le_mul_left 2 ih
      _ = 4 * (2 ^ (5 + k) * 2) := by ring

private theorem oma_ratio_two
    (b : ℕ) (hb : 5 ≤ b) :
    5 * b ^ 2 ≤ 4 * 2 ^ b := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = 5 + k :=
    ⟨b - 5, by omega⟩
  subst b
  exact oma_ratio_two_aux k

private theorem oma_small_box
    (x y : ℕ)
    (hx : 1 < x)
    (hy : 1 < y)
    (hpos : 0 < x ^ y - y ^ x)
    (hhi : x ^ y - y ^ x < 10 ^ 30) :
    x ≤ 21 ∧ y ≤ 101 := by
  have hstrict : y ^ x < x ^ y := by omega
  by_cases hsmall : x ≤ 4 ∧ y ≤ 4
  · omega
  have hxy : x < y := by
    by_contra! h
    have hne : x ≠ y := by
      intro he
      subst y
      exact (lt_irrefl _) hstrict
    have hyx : y < x := by omega
    by_cases hy2 : y = 2
    · subst y
      have hx5 : 5 ≤ x := by omega
      have hr := oma_ratio_two x hx5
      omega
    · have hy3 : 3 ≤ y := by omega
      have hr := oma_ratio_three y x hy3 hyx
      omega
  have hr : 5 * y ^ x ≤ 4 * x ^ y := by
    by_cases hx2 : x = 2
    · subst x
      exact oma_ratio_two y (by omega)
    · exact oma_ratio_three x y (by omega) hxy
  have hp : x ^ y < 5 * 10 ^ 30 := by omega
  have hy101 : y ≤ 101 := by
    by_contra! h
    have ha : (2 : ℕ) ^ 102 ≤ 2 ^ y :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hb : (2 : ℕ) ^ y ≤ x ^ y :=
      Nat.pow_le_pow_left (by omega) y
    have hc : 5 * (10 : ℕ) ^ 30 < 2 ^ 102 := by
      decide
    exact (not_lt_of_ge (ha.trans hb)) (hp.trans hc)
  have hx21 : x ≤ 21 := by
    by_contra! h
    have ha : (22 : ℕ) ^ 23 ≤ 22 ^ y :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hb : (22 : ℕ) ^ y ≤ x ^ y :=
      Nat.pow_le_pow_left (by omega) y
    have hc : 5 * (10 : ℕ) ^ 30 < 22 ^ 23 := by
      decide
    exact (not_lt_of_ge (ha.trans hb)) (hp.trans hc)
  exact ⟨hx21, hy101⟩

set_option maxHeartbeats 5000000 in
private theorem oma_finite_certificate
    (x : ℕ) (hx : 2 ≤ x) (hx' : x ≤ 21) :
    ∀ y : Fin 102,
      let v := x ^ (y : ℕ) - (y : ℕ) ^ x
      let d := Nat.log 10 v + 1
      12 ≤ d → d ≤ 30 →
        v ≤ 10 ^ d - d ^ 10 := by
  interval_cases x <;> decide

theorem OMA.solution : OMA.R_oeis_a045575_R1.H1 := by
  intro d x y hd hd30 hx hy hle hlo hhi
  have hpos : 0 < x ^ y - y ^ x :=
    (pow_pos (by decide : (0 : ℕ) < 10) _).trans_le hlo
  have hupper : x ^ y - y ^ x < 10 ^ 30 :=
    hhi.trans_le
      (Nat.pow_le_pow_right (by decide) hd30)
  obtain ⟨hxb, hyb⟩ :=
    oma_small_box x y hx hy hpos hupper
  have hd' : d - 1 + 1 = d := by omega
  have hhi' : x ^ y - y ^ x < 10 ^ (d - 1 + 1) := by
    rw [hd']
    exact hhi
  have hlog :
      Nat.log 10 (x ^ y - y ^ x) = d - 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow hlo hhi'
  have hdigits :
      Nat.log 10 (x ^ y - y ^ x) + 1 = d := by omega
  have hc :=
    oma_finite_certificate x (by omega) hxb
      ⟨y, by omega⟩
  change
    12 ≤ Nat.log 10 (x ^ y - y ^ x) + 1 →
    Nat.log 10 (x ^ y - y ^ x) + 1 ≤ 30 →
    x ^ y - y ^ x ≤
      10 ^ (Nat.log 10 (x ^ y - y ^ x) + 1) -
        (Nat.log 10 (x ^ y - y ^ x) + 1) ^ 10 at hc
  rw [hdigits] at hc
  exact hc (by omega) hd30
