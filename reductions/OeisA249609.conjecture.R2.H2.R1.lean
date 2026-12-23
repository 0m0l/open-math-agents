import OMAReductions.R_OeisA249609_conjecture_R2

/-!
# Reduction of the positive-offset cases of OEIS A249609

We eliminate every offset `1 ≤ d < 15` and the infinite family
`d = 2 ^ a + 1` with `1 ≤ a` and either `3 * a ≤ e` or `(e - a) % 2 = 1`.

The proof uses binary digit counts, an exact formula for the third binomial
coefficient, and disjoint binary blocks. The remaining obligations are the
power-of-two boundary case and the positive offsets outside these families.
-/

namespace OMA.R_OeisA249609_conjecture_R2_H2_R1

/-! ## Binary digit counts -/

private def w (n : ℕ) : ℕ :=
  (Nat.digits 2 n).count 1

private theorem w_zero : w 0 = 0 := by
  decide

private theorem w_one : w 1 = 1 := by
  decide

private theorem w_two : w 2 = 1 := by
  decide

private theorem w_three : w 3 = 2 := by
  decide

private theorem evil_of_even {n : ℕ} (h : w n % 2 = 0) :
    OeisA249609.isEvil n = true := by
  unfold w at h
  simp [OeisA249609.isEvil, Nat.even_iff, h]

private theorem w_step (n : ℕ) :
    w n = n % 2 + w (n / 2) := by
  by_cases hn : n = 0
  · subst n
    decide
  have hd : Nat.digits 2 n = n % 2 :: Nat.digits 2 (n / 2) := by
    apply Nat.digits_def' <;> omega
  unfold w
  rw [hd]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;>
    simp [h, List.count_cons, Nat.add_comm]

private theorem w_add_two_pow_mul (a b k : ℕ) (ha : a < 2 ^ k) :
    w (a + 2 ^ k * b) = w a + w b := by
  induction k generalizing a with
  | zero =>
      have ha0 : a = 0 := by
        rw [pow_zero] at ha
        omega
      subst a
      simp [w_zero]
  | succ k ih =>
      rw [pow_succ] at ha ⊢
      have heq : a + 2 ^ k * 2 * b = a + 2 * (2 ^ k * b) := by
        ring
      rw [heq]
      have hm : (a + 2 * (2 ^ k * b)) % 2 = a % 2 := by omega
      have hd : (a + 2 * (2 ^ k * b)) / 2 = a / 2 + 2 ^ k * b := by
        omega
      have hlt : a / 2 < 2 ^ k := by omega
      rw [w_step (a + 2 * (2 ^ k * b)), hm, hd, ih (a / 2) hlt]
      have hw := w_step a
      omega

private theorem w_mul_two_pow (m k : ℕ) :
    w (2 ^ k * m) = w m := by
  have h := w_add_two_pow_mul 0 m k (by positivity)
  simpa only [zero_add, w_zero] using h

private theorem w_mul_two_pow_right (m k : ℕ) :
    w (m * 2 ^ k) = w m := by
  rw [Nat.mul_comm, w_mul_two_pow]

private theorem w_double (m : ℕ) :
    w (2 * m) = w m := by
  simpa using w_mul_two_pow m 1

private theorem w_four (i n : ℕ) (hi : i < 4) :
    w (4 * n + i) = w n + w i := by
  rw [Nat.add_comm (4 * n) i]
  exact (w_add_two_pow_mul i n 2 hi).trans (Nat.add_comm _ _)

private theorem four_pow (j : ℕ) :
    4 ^ j = 2 ^ (2 * j) := by
  rw [pow_mul]
  rfl

private theorem four_pow_sq (j : ℕ) :
    4 ^ j = (2 ^ j) ^ 2 := by
  rw [four_pow, Nat.mul_comm 2 j, pow_mul]

/-! ## The alternating binary numbers -/

private def Y (j : ℕ) : ℕ :=
  (4 ^ j - 1) / 3

private theorem Y_zero : Y 0 = 0 := by
  decide

private theorem Y_spec (j : ℕ) :
    3 * Y j + 1 = 4 ^ j := by
  have hm : 4 ^ j % 3 = 1 := by
    rw [Nat.pow_mod, show 4 % 3 = 1 by decide, one_pow] <;> decide
  have hp : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
  unfold Y
  omega

private theorem Y_lt (j : ℕ) :
    Y j < 4 ^ j := by
  have h := Y_spec j
  omega

private theorem Y_succ (j : ℕ) :
    Y (j + 1) = 4 * Y j + 1 := by
  have h := Y_spec j
  have hs := Y_spec (j + 1)
  rw [pow_succ] at hs
  omega

private theorem Y_add (i j : ℕ) :
    Y (i + j) = Y i + 4 ^ i * Y j := by
  have h₁ := Y_spec i
  have h₂ := Y_spec j
  have h₃ := Y_spec (i + j)
  rw [pow_add] at h₃
  have hm : 4 ^ i * (3 * Y j + 1) = 4 ^ i * 4 ^ j := by
    rw [h₂]
  nlinarith only [h₁, h₃, hm]

private theorem w_Y (j : ℕ) :
    w (Y j) = j := by
  induction j with
  | zero =>
      rw [Y_zero, w_zero]
  | succ j ih =>
      rw [Y_succ, w_four 1 (Y j) (by decide), ih, w_one]

private theorem Y_add_one_lt (j : ℕ) (hj : 1 ≤ j) :
    Y j + 1 < 2 ^ (2 * j) := by
  rw [← four_pow]
  have hp : 4 ^ 1 ≤ 4 ^ j :=
    Nat.pow_le_pow_right (by decide) hj
  have h := Y_spec j
  omega

private theorem w_Y_add_one (j : ℕ) (hj : 1 ≤ j) :
    w (Y j + 1) = j := by
  cases j with
  | zero => omega
  | succ j =>
      rw [Y_succ, Nat.add_assoc]
      change w (4 * Y j + 2) = j + 1
      rw [w_four 2 (Y j) (by decide), w_Y, w_two]

/-! ## Exact binomial identities -/

private theorem twice_choose_two (m : ℕ) :
    2 * m.choose 2 = m * (m - 1) := by
  change (2 : ℕ).factorial * m.choose 2 = _
  rw [← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero]
  ring

private theorem six_choose_three (m : ℕ) :
    6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  change (3 : ℕ).factorial * m.choose 3 = _
  rw [← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  ring

private theorem six_choose_three_succ (t : ℕ) :
    6 * (t + 1).choose 3 + t = t ^ 3 := by
  cases t with
  | zero => decide
  | succ t =>
      rw [six_choose_three]
      have h₁ : t.succ + 1 - 1 = t + 1 := by omega
      have h₂ : t.succ + 1 - 2 = t := by omega
      rw [h₁, h₂]
      ring

private theorem two_pow_split (e : ℕ) (he : 1 ≤ e) :
    2 ^ e = 2 * 2 ^ (e - 1) := by
  calc
    2 ^ e = 2 ^ ((e - 1) + 1) := by
      rw [Nat.sub_add_cancel he]
    _ = 2 * 2 ^ (e - 1) := by
      rw [pow_succ, Nat.mul_comm]

set_option maxHeartbeats 800000 in
private theorem choose_three_shift (e d : ℕ) (he : 1 ≤ e) (hd : 1 ≤ d) :
    (2 ^ e + d).choose 3 =
      2 ^ (e - 1) * (Y e + 2 ^ e * (d - 1) + (d - 1) ^ 2) +
        d.choose 3 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = t + 1 := ⟨d - 1, by omega⟩
  rw [show 2 ^ e + (t + 1) = 2 ^ e + t + 1 by omega,
    Nat.add_sub_cancel]
  have hy : 3 * Y e + 1 = (2 ^ e) ^ 2 := by
    rw [Y_spec, four_pow_sq]
  have hx := two_pow_split e he
  have h :
      6 * (2 ^ e + t + 1).choose 3 + (2 ^ e + t) =
        6 * (2 ^ (e - 1) * (Y e + 2 ^ e * t + t ^ 2) +
          (t + 1).choose 3) + (2 ^ e + t) := by
    calc
      6 * (2 ^ e + t + 1).choose 3 + (2 ^ e + t) =
          (2 ^ e + t) ^ 3 := six_choose_three_succ _
      _ = 2 ^ e * (3 * Y e + 1) +
          3 * (2 ^ e) ^ 2 * t + 3 * 2 ^ e * t ^ 2 +
          (6 * (t + 1).choose 3 + t) := by
            rw [hy, six_choose_three_succ]
            ring
      _ = 6 * (2 ^ (e - 1) * (Y e + 2 ^ e * t + t ^ 2) +
            (t + 1).choose 3) + (2 ^ e + t) := by
            rw [hx]
            ring
  omega

private theorem choose_three_pow_add_one (a : ℕ) (ha : 1 ≤ a) :
    (2 ^ a + 1).choose 3 = 2 ^ (a - 1) * Y a := by
  rw [choose_three_shift a 1 ha (by decide)]
  simp [show (1 : ℕ).choose 3 = 0 by decide]

/-! ## Alternating blocks for the infinite family -/

private theorem w_Y_interleave (a t : ℕ) :
    w (Y a + 2 * Y t) = a + t := by
  induction a generalizing t with
  | zero =>
      rw [Y_zero, zero_add, w_double, w_Y, zero_add]
  | succ a ih =>
      cases t with
      | zero =>
          rw [Y_zero, mul_zero, add_zero, w_Y, add_zero]
      | succ t =>
          rw [Y_succ a, Y_succ t]
          have h :
              4 * Y a + 1 + 2 * (4 * Y t + 1) =
                4 * (Y a + 2 * Y t) + 3 := by
            ring
          rw [h, w_four 3 (Y a + 2 * Y t) (by decide),
            ih t, w_three]
          omega

private theorem w_Y_interleave_shift (a t r : ℕ) :
    w (Y a + 2 * (4 ^ r * Y t)) = a + t := by
  induction r generalizing a with
  | zero =>
      simpa only [pow_zero, one_mul] using w_Y_interleave a t
  | succ r ih =>
      cases a with
      | zero =>
          rw [Y_zero, zero_add, w_double, four_pow,
            w_mul_two_pow, w_Y, zero_add]
      | succ a =>
          rw [Y_succ a, pow_succ]
          have h :
              4 * Y a + 1 + 2 * (4 ^ r * 4 * Y t) =
                4 * (Y a + 2 * (4 ^ r * Y t)) + 1 := by
            ring
          rw [h, w_four 1 (Y a + 2 * (4 ^ r * Y t)) (by decide),
            ih a, w_one]
          omega

private theorem w_family_low (a b : ℕ)
    (hcase : 2 * a ≤ b ∨ b % 2 = 1) :
    w (Y a + 2 ^ b * Y a) = a + a := by
  rcases hcase with hlarge | hodd
  · have hlt : Y a < 2 ^ b := by
      have h₁ := Y_lt a
      rw [four_pow] at h₁
      exact lt_of_lt_of_le h₁
        (Nat.pow_le_pow_right (by decide) hlarge)
    rw [w_add_two_pow_mul (Y a) (Y a) b hlt, w_Y]
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, b = 2 * r + 1 :=
      ⟨b / 2, by omega⟩
    subst b
    rw [pow_succ, ← four_pow]
    have h :
        Y a + 4 ^ r * 2 * Y a =
          Y a + 2 * (4 ^ r * Y a) := by
      ring
    rw [h, w_Y_interleave_shift]

private theorem family_low_lt (a b : ℕ) :
    Y a + 2 ^ b * Y a < 2 ^ (b + 2 * a) := by
  rw [pow_add, ← four_pow]
  have hp : 0 < 2 ^ b := by positivity
  have hl : Y a ≤ 2 ^ b * Y a := by
    simpa only [one_mul] using
      Nat.mul_le_mul_right (Y a) (show 1 ≤ 2 ^ b from hp)
  have hy : Y a + Y a < 4 ^ a := by
    have h := Y_spec a
    omega
  calc
    Y a + 2 ^ b * Y a ≤ 2 ^ b * (Y a + Y a) := by
      rw [Nat.mul_add]
      omega
    _ < 2 ^ b * 4 ^ a := Nat.mul_lt_mul_of_pos_left hy hp

private theorem w_family_tail (b : ℕ) (hb : 2 ≤ b) :
    w (Y b + 1 + 2 ^ b) = b + b % 2 := by
  obtain ⟨c, hc, he⟩ :
      ∃ c : ℕ, 1 ≤ c ∧ (b = c + c ∨ b = c + c + 1) :=
    ⟨b / 2, by omega, by omega⟩
  have hlt := Y_add_one_lt c hc
  have hw := w_Y_add_one c hc
  rcases he with rfl | rfl
  · have h :
        Y (c + c) + 1 + 2 ^ (c + c) =
          (Y c + 1) + 2 ^ (2 * c) * (Y c + 1) := by
      rw [Y_add c c, ← two_mul c, ← four_pow c]
      ring
    rw [h, w_add_two_pow_mul (Y c + 1) (Y c + 1) (2 * c) hlt, hw]
    omega
  · have h :
        Y (c + c + 1) + 1 + 2 ^ (c + c + 1) =
          (Y c + 1) + 2 ^ (2 * c) * (4 * Y c + 3) := by
      rw [pow_succ 2 (c + c), Nat.add_assoc c c 1,
        Y_add c (c + 1), Y_succ c, ← two_mul c, ← four_pow c]
      ring
    rw [h, w_add_two_pow_mul (Y c + 1) (4 * Y c + 3) (2 * c) hlt,
      hw, w_four 3 (Y c) (by decide), w_Y, w_three]
    omega

set_option maxHeartbeats 800000 in
private theorem choose_three_family (a b : ℕ) (ha : 1 ≤ a) :
    (2 ^ (a + b) + (2 ^ a + 1)).choose 3 =
      2 ^ (a - 1) *
        ((Y a + 2 ^ b * Y a) +
          2 ^ (b + 2 * a) * (Y b + 1 + 2 ^ b)) := by
  rw [choose_three_shift (a + b) (2 ^ a + 1) (by omega) (Nat.succ_pos _),
    choose_three_pow_add_one a ha, Nat.add_sub_cancel, Y_add a b,
    show a + b - 1 = a - 1 + b by omega,
    pow_add (2 : ℕ) (a - 1) b, pow_add (2 : ℕ) a b,
    pow_add (2 : ℕ) b (2 * a), ← four_pow a, four_pow_sq a]
  ring

private theorem w_choose_three_family (a b : ℕ) (ha : 1 ≤ a)
    (hb : 2 ≤ b) (hcase : 2 * a ≤ b ∨ b % 2 = 1) :
    w ((2 ^ (a + b) + (2 ^ a + 1)).choose 3) =
      (a + b) + a + b % 2 := by
  rw [choose_three_family a b ha, w_mul_two_pow,
    w_add_two_pow_mul (Y a + 2 ^ b * Y a) (Y b + 1 + 2 ^ b)
      (b + 2 * a) (family_low_lt a b),
    w_family_low a b hcase, w_family_tail b hb]
  omega

private theorem w_choose_three_family_odd (a b : ℕ) (ha : 1 ≤ a)
    (hb : 3 ≤ b) (ho : b % 2 = 1) :
    w ((2 ^ (a + b) + (2 ^ a + 1)).choose 3) =
      (a + b) + a + 1 := by
  rw [w_choose_three_family a b ha (by omega) (Or.inr ho), ho]

private theorem w_choose_three_family_even (a b : ℕ) (ha : 1 ≤ a)
    (hb : 2 * a ≤ b) (he : b % 2 = 0) :
    w ((2 ^ (a + b) + (2 ^ a + 1)).choose 3) =
      (a + b) + a := by
  rw [w_choose_three_family a b ha (by omega) (Or.inl hb), he, add_zero]

/-! ## The adjacent-exponent case -/

private theorem choose_two_adjacent (a : ℕ) (ha : 1 ≤ a) :
    (2 ^ (a + 1) + (2 ^ a + 1)).choose 2 =
      2 ^ (a - 1) * (3 + 2 ^ a * 9) := by
  have h :
      2 * (2 ^ (a + 1) + (2 ^ a + 1)).choose 2 =
        2 * (2 ^ (a - 1) * (3 + 2 ^ a * 9)) := by
    rw [twice_choose_two, pow_succ]
    rw [show 2 ^ a * 2 + (2 ^ a + 1) - 1 =
      2 ^ a * 2 + 2 ^ a by omega]
    rw [two_pow_split a ha]
    ring
  omega

private theorem w_choose_two_adjacent (a : ℕ) (ha : 3 ≤ a) :
    w ((2 ^ (a + 1) + (2 ^ a + 1)).choose 2) = 4 := by
  have hp : 2 ^ 3 ≤ 2 ^ a :=
    Nat.pow_le_pow_right (by decide) ha
  have hlt : 3 < 2 ^ a := by omega
  rw [choose_two_adjacent a (by omega), w_mul_two_pow,
    w_add_two_pow_mul 3 9 a hlt, w_three, show w 9 = 2 by decide]

/-! ## Private forms of the hypotheses and conclusion -/

private def testTwo (e d : ℕ) : Prop :=
  if 0 < d ∧ 2 * d - 1 < 2 ^ e ∧ d * (d - 1) < 2 ^ e then
    (Nat.digits 2 (d - 1)).count 1 % 2 ≠
      (Nat.digits 2 (d.choose 2)).count 1 % 2
  else OeisA249609.isEvil ((2 ^ e + d).choose 2) = false

private def testRange (e d : ℕ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 8 →
    OeisA249609.isEvil ((2 ^ e + d).choose k) = false

private def conclusion (e d : ℕ) : Prop :=
  ∃ k : ℕ, 9 ≤ k ∧ k ≤ (2 ^ e + d) / 2 ∧
    OeisA249609.isEvil ((2 ^ e + d).choose k) = true

private theorem fail_two (e d : ℕ) (ht : testTwo e d)
    (hf : ¬ (0 < d ∧ 2 * d - 1 < 2 ^ e ∧ d * (d - 1) < 2 ^ e))
    (hv : OeisA249609.isEvil ((2 ^ e + d).choose 2) = true) :
    False := by
  unfold testTwo at ht
  rw [if_neg hf, hv] at ht
  contradiction

private theorem fail_range (e d k : ℕ) (hr : testRange e d)
    (hk : 3 ≤ k) (hk' : k ≤ 8)
    (hv : OeisA249609.isEvil ((2 ^ e + d).choose k) = true) :
    False := by
  have h := hr k hk hk'
  rw [hv] at h
  contradiction

private theorem exponent_ge_four (e d : ℕ)
    (hd : d < 2 ^ e) (hn : 18 ≤ 2 ^ e + d) :
    4 ≤ e := by
  by_contra! h
  have hp : 2 ^ e ≤ 2 ^ 3 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem family_contradiction (e a : ℕ) (ha : 1 ≤ a)
    (hd : 2 ^ a + 1 < 2 ^ e)
    (hn : 18 ≤ 2 ^ e + (2 ^ a + 1))
    (hcase : 3 * a ≤ e ∨ (e - a) % 2 = 1)
    (ht : testTwo e (2 ^ a + 1))
    (hr : testRange e (2 ^ a + 1)) :
    False := by
  have he := exponent_ge_four e (2 ^ a + 1) hd hn
  have hae : a < e := by
    by_contra! h
    have hp : 2 ^ e ≤ 2 ^ a :=
      Nat.pow_le_pow_right (by decide) h
    omega
  by_cases hadj : e = a + 1
  · subst e
    have ha3 : 3 ≤ a := by omega
    apply fail_two (a + 1) (2 ^ a + 1) ht
    · rw [pow_succ]
      omega
    · apply evil_of_even
      rw [w_choose_two_adjacent a ha3]
  · obtain ⟨b, rfl⟩ : ∃ b : ℕ, e = a + b := ⟨e - a, by omega⟩
    have hb : 2 ≤ b := by omega
    have hc : 2 * a ≤ b ∨ b % 2 = 1 := by omega
    apply fail_range (a + b) (2 ^ a + 1) 3 hr (by decide) (by decide)
    apply evil_of_even
    rw [w_choose_three_family a b ha hb hc]
    omega

/-! ## The carry-free calculation for offset twelve -/

private theorem w_Y_window (c t : ℕ) (hc : 4 ≤ c)
    (ht : 85 + t < 256) :
    w (Y c + t) + 4 = w (85 + t) + c := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, c = 4 + j := ⟨c - 4, by omega⟩
  rw [Y_add 4 j, show Y 4 = 85 by decide]
  have h :
      85 + 4 ^ 4 * Y j + t = (85 + t) + 2 ^ 8 * Y j := by
    ring
  rw [h, w_add_two_pow_mul (85 + t) (Y j) 8 ht, w_Y]
  omega

private theorem Y_window_lt (c : ℕ) (hc : 4 ≤ c) :
    Y c + 121 < 2 ^ (2 * c) := by
  rw [← four_pow]
  have hp : 4 ^ 4 ≤ 4 ^ c :=
    Nat.pow_le_pow_right (by decide) hc
  have hy := Y_spec c
  omega

private theorem w_twelve_inner_even (c : ℕ) (hc : 4 ≤ c) :
    w (Y (c + c) + 121 + 2 ^ (c + c) * 11) + 1 = c + c := by
  have h :
      Y (c + c) + 121 + 2 ^ (c + c) * 11 =
        (Y c + 121) + 2 ^ (2 * c) * (Y c + 11) := by
    rw [Y_add c c, ← two_mul c, ← four_pow c]
    ring
  rw [h, w_add_two_pow_mul (Y c + 121) (Y c + 11)
    (2 * c) (Y_window_lt c hc)]
  have hl := w_Y_window c 121 hc (by decide)
  have hh := w_Y_window c 11 hc (by decide)
  rw [show w (85 + 121) = 5 by decide] at hl
  rw [show w (85 + 11) = 2 by decide] at hh
  omega

private theorem w_twelve_inner_odd (c : ℕ) (hc : 4 ≤ c) :
    w (Y (c + c + 1) + 121 + 2 ^ (c + c + 1) * 11) =
      c + c + 3 := by
  have h :
      Y (c + c + 1) + 121 + 2 ^ (c + c + 1) * 11 =
        (Y c + 121) + 2 ^ (2 * c) * (Y (c + 1) + 22) := by
    rw [pow_succ 2 (c + c), Nat.add_assoc c c 1,
      Y_add c (c + 1), ← two_mul c, ← four_pow c]
    ring
  rw [h, w_add_two_pow_mul (Y c + 121) (Y (c + 1) + 22)
    (2 * c) (Y_window_lt c hc)]
  have hl := w_Y_window c 121 hc (by decide)
  have hh := w_Y_window (c + 1) 22 (by omega) (by decide)
  rw [show w (85 + 121) = 5 by decide] at hl
  rw [show w (85 + 22) = 5 by decide] at hh
  omega

private theorem w_choose_three_twelve (e : ℕ) (he : 9 ≤ e) :
    w ((2 ^ e + 12).choose 3) = e + 4 + 3 * (e % 2) := by
  have hp : 2 ^ 8 ≤ 2 ^ (e - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hlo : 220 < 2 ^ (e - 1) := by omega
  have h :
      (2 ^ e + 12).choose 3 =
        220 + 2 ^ (e - 1) * (Y e + 121 + 2 ^ e * 11) := by
    rw [choose_three_shift e 12 (by omega) (by decide),
      show (12 : ℕ).choose 3 = 220 by decide,
      show (12 : ℕ) - 1 = 11 by decide]
    ring
  rw [h, w_add_two_pow_mul 220 (Y e + 121 + 2 ^ e * 11)
    (e - 1) hlo, show w 220 = 5 by decide]
  obtain ⟨c, hc, heq⟩ :
      ∃ c : ℕ, 4 ≤ c ∧ (e = c + c ∨ e = c + c + 1) :=
    ⟨e / 2, by omega, by omega⟩
  rcases heq with rfl | rfl
  · have hw := w_twelve_inner_even c hc
    omega
  · rw [w_twelve_inner_odd c hc]
    omega

private theorem twelve_large_contradiction (e : ℕ) (he : 9 ≤ e)
    (hr : testRange e 12) :
    False := by
  apply fail_range e 12 3 hr (by decide) (by decide)
  apply evil_of_even
  rw [w_choose_three_twelve e he]
  omega

/-! ## Kernel-checkable certificates for the finite coefficients

The descending factorial avoids evaluating the recursive definition of
`Nat.choose` on large inputs. A bounded binary recursion similarly permits
the digit counts to be checked by ordinary kernel reduction.
-/

private def boundedWeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, n => n % 2 + boundedWeight s (n / 2)

private theorem boundedWeight_eq (s n : ℕ) (hn : n < 2 ^ s) :
    w n = boundedWeight s n := by
  induction s generalizing n with
  | zero =>
      have hn0 : n = 0 := by
        rw [pow_zero] at hn
        omega
      subst n
      rw [w_zero]
      rfl
  | succ s ih =>
      rw [pow_succ] at hn
      rw [w_step n]
      change n % 2 + w (n / 2) =
        n % 2 + boundedWeight s (n / 2)
      rw [ih (n / 2) (by omega)]

private theorem choose_certificate (n k v : ℕ)
    (hc : n.descFactorial k = k.factorial * v) :
    n.choose k = v := by
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hc
  exact mul_left_cancel₀ (Nat.factorial_pos k).ne' hc

private theorem evil_certificate (n k v : ℕ)
    (hc : n.descFactorial k = k.factorial * v)
    (hb : v < 2 ^ 40)
    (hw : boundedWeight 40 v % 2 = 0) :
    OeisA249609.isEvil (n.choose k) = true := by
  rw [choose_certificate n k v hc]
  apply evil_of_even
  rw [boundedWeight_eq 40 v hb]
  exact hw

private theorem evil_21_2 :
    OeisA249609.isEvil ((21 : ℕ).choose 2) = true := by
  exact evil_certificate 21 2 210 (by decide) (by decide) (by decide)

private theorem evil_22_2 :
    OeisA249609.isEvil ((22 : ℕ).choose 2) = true := by
  exact evil_certificate 22 2 231 (by decide) (by decide) (by decide)

private theorem evil_26_2 :
    OeisA249609.isEvil ((26 : ℕ).choose 2) = true := by
  exact evil_certificate 26 2 325 (by decide) (by decide) (by decide)

private theorem evil_28_2 :
    OeisA249609.isEvil ((28 : ℕ).choose 2) = true := by
  exact evil_certificate 28 2 378 (by decide) (by decide) (by decide)

-- The weight of 820 is five, not four. At n = 41 the third
-- coefficient, 10660, has weight six and gives the contradiction.
private theorem evil_41_3 :
    OeisA249609.isEvil ((41 : ℕ).choose 3) = true := by
  exact evil_certificate 41 3 10660 (by decide) (by decide) (by decide)

private theorem evil_42_4 :
    OeisA249609.isEvil ((42 : ℕ).choose 4) = true := by
  exact evil_certificate 42 4 111930 (by decide) (by decide) (by decide)

private theorem evil_44_2 :
    OeisA249609.isEvil ((44 : ℕ).choose 2) = true := by
  exact evil_certificate 44 2 946 (by decide) (by decide) (by decide)

private theorem evil_74_2 :
    OeisA249609.isEvil ((74 : ℕ).choose 2) = true := by
  exact evil_certificate 74 2 2701 (by decide) (by decide) (by decide)

private theorem choose_76_9 :
    (76 : ℕ).choose 9 = 142466675900 := by
  exact choose_certificate 76 9 142466675900 (by decide)

private theorem evil_76_9 :
    OeisA249609.isEvil ((76 : ℕ).choose 9) = true := by
  rw [choose_76_9]
  apply evil_of_even
  rw [boundedWeight_eq 40 142466675900 (by decide)]
  decide

private theorem choose_137_4 :
    (137 : ℕ).choose 4 = 14043870 := by
  exact choose_certificate 137 4 14043870 (by decide)

private theorem evil_137_4 :
    OeisA249609.isEvil ((137 : ℕ).choose 4) = true := by
  rw [choose_137_4]
  apply evil_of_even
  rw [boundedWeight_eq 40 14043870 (by decide)]
  decide

private theorem evil_140_2 :
    OeisA249609.isEvil ((140 : ℕ).choose 2) = true := by
  exact evil_certificate 140 2 9730 (by decide) (by decide) (by decide)

private theorem choose_268_3 :
    (268 : ℕ).choose 3 = 3172316 := by
  exact choose_certificate 268 3 3172316 (by decide)

private theorem evil_268_3 :
    OeisA249609.isEvil ((268 : ℕ).choose 3) = true := by
  rw [choose_268_3]
  apply evil_of_even
  rw [boundedWeight_eq 40 3172316 (by decide)]
  decide

/-! ## Elimination of the positive offsets below fifteen -/

private theorem small_evil_values (d : ℕ) (hd : 1 ≤ d) (hlt : d < 15)
    (hv : OeisA249609.isEvil d = true) :
    d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 9 ∨ d = 10 ∨ d = 12 := by
  interval_cases d <;> revert hv <;> decide

private theorem offset_three (e : ℕ) (he : 4 ≤ e)
    (hd : 3 < 2 ^ e) (hn : 18 ≤ 2 ^ e + 3)
    (ht : testTwo e 3) (hr : testRange e 3) :
    conclusion e 3 := by
  exact (family_contradiction e 1 (by decide) hd hn
    (Or.inl (by omega)) ht hr).elim

private theorem offset_five (e : ℕ) (he : 4 ≤ e)
    (hd : 5 < 2 ^ e) (hn : 18 ≤ 2 ^ e + 5)
    (ht : testTwo e 5) (hr : testRange e 5) :
    conclusion e 5 := by
  by_cases h : e = 4
  · subst e
    exact (fail_two 4 5 ht (by decide) evil_21_2).elim
  · have hc : 3 * 2 ≤ e ∨ (e - 2) % 2 = 1 := by omega
    exact (family_contradiction e 2 (by decide) hd hn hc ht hr).elim

private theorem offset_six (e : ℕ) (he : 4 ≤ e)
    (ht : testTwo e 6) :
    conclusion e 6 := by
  by_cases h : e = 4
  · subst e
    exact (fail_two 4 6 ht (by decide) evil_22_2).elim
  · have hp : 2 ^ 5 ≤ 2 ^ e :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hc : 0 < (6 : ℕ) ∧ 2 * 6 - 1 < 2 ^ e ∧
        6 * (6 - 1) < 2 ^ e := by omega
    unfold testTwo at ht
    rw [if_pos hc] at ht
    exfalso
    apply ht
    decide

private theorem offset_nine (e : ℕ) (he : 4 ≤ e)
    (hd : 9 < 2 ^ e) (hn : 18 ≤ 2 ^ e + 9)
    (ht : testTwo e 9) (hr : testRange e 9) :
    conclusion e 9 := by
  by_cases h₅ : e = 5
  · subst e
    exact (fail_range 5 9 3 hr (by decide) (by decide) evil_41_3).elim
  by_cases h₇ : e = 7
  · subst e
    exact (fail_range 7 9 4 hr (by decide) (by decide) evil_137_4).elim
  have hc : 3 * 3 ≤ e ∨ (e - 3) % 2 = 1 := by omega
  exact (family_contradiction e 3 (by decide) hd hn hc ht hr).elim

private theorem offset_ten (e : ℕ) (he : 4 ≤ e)
    (ht : testTwo e 10) (hr : testRange e 10) :
    conclusion e 10 := by
  by_cases h : 7 ≤ e
  · have hp : 2 ^ 7 ≤ 2 ^ e :=
      Nat.pow_le_pow_right (by decide) h
    have hc : 0 < (10 : ℕ) ∧ 2 * 10 - 1 < 2 ^ e ∧
        10 * (10 - 1) < 2 ^ e := by omega
    unfold testTwo at ht
    rw [if_pos hc] at ht
    exfalso
    apply ht
    decide
  · rcases (show e = 4 ∨ e = 5 ∨ e = 6 by omega) with rfl | rfl | rfl
    · exact (fail_two 4 10 ht (by decide) evil_26_2).elim
    · exact (fail_range 5 10 4 hr (by decide) (by decide) evil_42_4).elim
    · exact (fail_two 6 10 ht (by decide) evil_74_2).elim

private theorem offset_twelve (e : ℕ) (he : 4 ≤ e)
    (ht : testTwo e 12) (hr : testRange e 12) :
    conclusion e 12 := by
  by_cases h : 9 ≤ e
  · exact (twelve_large_contradiction e h hr).elim
  · rcases (show e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · exact (fail_two 4 12 ht (by decide) evil_28_2).elim
    · exact (fail_two 5 12 ht (by decide) evil_44_2).elim
    · exact ⟨9, by decide, by decide, evil_76_9⟩
    · exact (fail_two 7 12 ht (by decide) evil_140_2).elim
    · exact (fail_range 8 12 3 hr (by decide) (by decide) evil_268_3).elim

private theorem small_positive_offsets (e d : ℕ)
    (hpos : 1 ≤ d) (hlt : d < 15)
    (hd : d < 2 ^ e) (hn : 18 ≤ 2 ^ e + d)
    (hv : OeisA249609.isEvil d = true)
    (ht : testTwo e d) (hr : testRange e d) :
    conclusion e d := by
  have he := exponent_ge_four e d hd hn
  rcases small_evil_values d hpos hlt hv with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact offset_three e he hd hn ht hr
  · exact offset_five e he hd hn ht hr
  · exact offset_six e he ht
  · exact offset_nine e he hd hn ht hr
  · exact offset_ten e he ht hr
  · exact offset_twelve e he ht hr

/-! ## Boundary arithmetic -/

private theorem exponent_ge_five (e : ℕ) (hn : 18 ≤ 2 ^ e) :
    5 ≤ e := by
  by_contra! h
  have hp : 2 ^ e ≤ 2 ^ 4 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem half_two_pow (e : ℕ) (he : 1 ≤ e) :
    2 ^ e / 2 = 2 ^ (e - 1) := by
  have h := two_pow_split e he
  omega

/-! ## Remaining obligations and the reduction -/

/-- The `d = 0` (`n = 2 ^ e`) boundary case. -/
def H1 : Prop :=
  ∀ e : ℕ, 5 ≤ e →
    OeisA249609.isEvil ((2 ^ e).choose 2) = false →
    (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e).choose k) = false) →
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ 2 ^ (e - 1) ∧
      OeisA249609.isEvil ((2 ^ e).choose k) = true

/-- Positive offsets `15 ≤ d < 2 ^ e` outside the eliminated `d = 2 ^ a + 1` family. -/
def H2 : Prop :=
  ∀ e d : ℕ, 15 ≤ d → d < 2 ^ e →
    ¬ (∃ a : ℕ, 1 ≤ a ∧ d = 2 ^ a + 1 ∧ (3 * a ≤ e ∨ (e - a) % 2 = 1)) →
    OeisA249609.isEvil d = true →
    (if 0 < d ∧ 2 * d - 1 < 2 ^ e ∧ d * (d - 1) < 2 ^ e then
      (Nat.digits 2 (d - 1)).count 1 % 2 ≠ (Nat.digits 2 (d.choose 2)).count 1 % 2
    else OeisA249609.isEvil ((2 ^ e + d).choose 2) = false) →
    (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e + d).choose k) = false) →
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ (2 ^ e + d) / 2 ∧
      OeisA249609.isEvil ((2 ^ e + d).choose k) = true

/-- Reduction after eliminating the small positive offsets and the infinite family. -/
theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R2.H2 := by
  intro h₁ h₂ e d hd hn hv ht hr
  by_cases hz : d = 0
  · subst d
    simp only [Nat.add_zero] at hn hr ⊢
    have he := exponent_ge_five e hn
    have hk : OeisA249609.isEvil ((2 ^ e).choose 2) = false := by
      simpa using ht
    rw [half_two_pow e (by omega)]
    exact h₁ e he hk hr
  · by_cases hs : d < 15
    · exact small_positive_offsets e d (by omega) hs hd hn hv ht hr
    · by_cases hf :
          ∃ a : ℕ, 1 ≤ a ∧ d = 2 ^ a + 1 ∧
            (3 * a ≤ e ∨ (e - a) % 2 = 1)
      · obtain ⟨a, ha, rfl, hc⟩ := hf
        exact (family_contradiction e a ha hd hn hc ht hr).elim
      · exact h₂ e d (by omega) hd hf hv ht hr

end OMA.R_OeisA249609_conjecture_R2_H2_R1
