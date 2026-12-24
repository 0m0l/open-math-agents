import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1

-- Reduction wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H1.R1.H2.R1.H1.R1 of step wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H1.R1.H2.R1.H1
-- Credit: @lee-pedri

/-!
# Algebraic prime-by-prime reduction of `8 / last` to `15 / x15` (closing 87.4% of `H1`)

Using the exact identity `n * (advance x n + 1) = (x + 1) * (x + n)` (whenever `n ∣ x + 1`),
we propagate congruences prime-by-prime (`p = 2, 3, 5, 11, 13, 7`) with no large case tables:
- `8 / x8 → 9 / x9 → 10 / x10` unconditionally (`x8 % 16 = 15`, `x9 % 18 = 17`);
- `5 ∣ x10` forces `25 ∣ x10`, closing `10 / x10 = 2 / (x10 / 5)` in at most 3 steps;
- `11 ∣ x11` closes `11 / x11` immediately as a unit fraction;
- `12 / x12 → 13 / x13` unconditionally (`x12 % 24 = 23`);
- `13 ∣ x13` closes `13 / x13` immediately as a unit fraction;
- `7 ∣ x14` forces `(x14 / 7) % 4 = 1`, closing `14 / x14 = 2 / (x14 / 7)` in 1 step;
- the surviving ~12.6% advances to `15 / x15` and splits cleanly into `H1` (`5 ∣ x15`,
  reducing to `3 / (x15 / 5)`) and `H2` (`¬ 5 ∣ x15`).
-/

namespace OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1_H1_R1

open OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1

private lemma dvd_succ_of_mod {x m : ℕ} (hm : 0 < m) (h : x % m = m - 1) : m ∣ x + 1 := by
  have hd := Nat.div_add_mod x m
  refine ⟨x / m + 1, ?_⟩
  rw [Nat.mul_add, mul_one]
  omega

private lemma mod_crt {x a b : ℕ} (hcop : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b)
    (h1 : x % a = a - 1) (h2 : x % b = b - 1) : x % (a * b) = a * b - 1 := by
  have hdvd : a * b ∣ x + 1 := hcop.mul_dvd_of_dvd_of_dvd (dvd_succ_of_mod ha h1) (dvd_succ_of_mod hb h2)
  obtain ⟨_ | k, hk⟩ := hdvd
  · simp at hk
  · have hab : 0 < a * b := Nat.mul_pos ha hb
    have hx : x = (a * b) * k + (a * b - 1) := by rw [Nat.mul_succ] at hk; omega
    rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma not_dvd_of_mod_pred {x p : ℕ} (hp : 1 < p) (hm : x % p = p - 1) : ¬ p ∣ x := by
  intro hd
  have := Nat.mod_eq_zero_of_dvd hd
  omega

private lemma dvd_succ_of_mul_dvd {x a b : ℕ} (hcop : Nat.Coprime a b) (ha : 0 < a)
    (h : a ∣ b * (x + 1)) : x % a = a - 1 := by
  have hdvd : a ∣ x + 1 := hcop.dvd_of_dvd_mul_left h
  obtain ⟨_ | k, hk⟩ := hdvd
  · simp at hk
  · have hx : x = a * k + (a - 1) := by rw [Nat.mul_succ] at hk; omega
    rw [hx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma dvd_succ_half {x n : ℕ} (hn : 0 < n) (h : x % (2 * n) = 2 * n - 1) : n ∣ x + 1 :=
  dvd_trans (dvd_mul_left n 2) (dvd_succ_of_mod (by omega) h)

private lemma adv_mul {x y n : ℕ} (hy : y = x * ((x + (n + 1)) / n)) (hdvd : n ∣ x + 1) :
    n * y = x * (x + (n + 1)) := by
  have hdvd' : n ∣ x + (n + 1) := by
    have : x + (n + 1) = (x + 1) + n := by omega
    rw [this]; exact dvd_add hdvd (dvd_refl n)
  rw [hy]
  calc n * (x * ((x + (n + 1)) / n)) = x * (n * ((x + (n + 1)) / n)) := by ring
    _ = x * (x + (n + 1)) := by rw [Nat.mul_div_cancel' hdvd']

private lemma adv_succ_mul {x y n : ℕ} (hy : y = x * ((x + (n + 1)) / n)) (hdvd : n ∣ x + 1) :
    n * (y + 1) = (x + 1) * (x + n) := by
  have hm := adv_mul hy hdvd
  linarith

private lemma adv_odd {x y n : ℕ} (hy : y = x * ((x + (n + 1)) / n)) (hn : 0 < n) (h : x % (2 * n) = 2 * n - 1) :
    y % 2 = 1 := by
  have h2n : 2 * n ∣ x + 1 := dvd_succ_of_mod (by omega) h
  obtain ⟨k, hk⟩ := h2n
  have h1 : x % 2 = 1 := by
    have : x + 1 = 2 * (n * k) := by linarith
    omega
  have h2 : (x + (n + 1)) / n % 2 = 1 := by
    have hnum : x + (n + 1) = n * (2 * k + 1) := by linarith
    rw [hnum, Nat.mul_div_cancel_left _ hn]
    omega
  rw [hy, Nat.mul_mod, h1, h2]

private lemma adv_mod_four {x y n : ℕ} (hy : y = x * ((x + (n + 1)) / n)) (hn : n % 2 = 1) (h : x % (2 * n) = 2 * n - 1) :
    y % 4 = 3 := by
  have h2n : 2 * n ∣ x + 1 := dvd_succ_of_mod (by omega) h
  have hn_dvd : n ∣ x + 1 := dvd_trans (dvd_mul_left n 2) h2n
  have h2_x1 : 2 ∣ x + 1 := dvd_trans (dvd_mul_right 2 n) h2n
  have hm := adv_succ_mul hy hn_dvd
  have h4 : 4 ∣ n * (y + 1) := hm ▸ mul_dvd_mul h2_x1 (by omega : 2 ∣ x + n)
  have hcop : Nat.Coprime 4 n := by
    have h2 : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa [show (4 : ℕ) = 2 ^ 2 by decide] using h2.pow_left 2
  have : 4 ∣ y + 1 := hcop.dvd_of_dvd_mul_left h4
  omega

private lemma adv_mod_eight {x y n : ℕ} (hy : y = x * ((x + (n + 1)) / n)) (hn : n % 4 = 3) (h : x % (2 * n) = 2 * n - 1) :
    y % 8 = 7 := by
  have h2n : 2 * n ∣ x + 1 := dvd_succ_of_mod (by omega) h
  have hn_dvd : n ∣ x + 1 := dvd_trans (dvd_mul_left n 2) h2n
  have h2_x1 : 2 ∣ x + 1 := dvd_trans (dvd_mul_right 2 n) h2n
  have hm := adv_succ_mul hy hn_dvd
  have h8 : 8 ∣ n * (y + 1) := by
    rw [hm]
    have hx : x % 4 = 1 ∨ x % 4 = 3 := by omega
    rcases hx with hx | hx
    · exact mul_dvd_mul (by omega : 2 ∣ x + 1) (by omega : 4 ∣ x + n)
    · exact mul_dvd_mul (by omega : 4 ∣ x + 1) (by omega : 2 ∣ x + n)
  have hcop : Nat.Coprime 8 n := by
    have h2 : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa [show (8 : ℕ) = 2 ^ 3 by decide] using h2.pow_left 3
  have : 8 ∣ y + 1 := hcop.dvd_of_dvd_mul_left h8
  omega

private lemma adv_mod_inv {p x y n inv : ℕ} (hy : y = x * ((x + (n + 1)) / n))
    (hdvd : n ∣ x + 1) (hinv : (n * inv) % p = 1) :
    y % p = (x % p * (x % p + (n + 1)) * inv) % p := by
  have hm := adv_mul hy hdvd
  have h1 : (inv * (n * y)) % p = y % p := by
    rw [← mul_assoc, mul_comm inv n, Nat.mul_mod, hinv, one_mul, Nat.mod_mod]
  have h2 : (inv * (x * (x + (n + 1)))) % p = (x % p * (x % p + (n + 1)) * inv) % p := by
    rw [mul_comm inv]
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  rw [← h1, hm, h2]

private lemma x8_mod_16 {x5 x6 x7 x8 : ℕ}
    (e6 : x6 = x5 * ((x5 + 6) / 5)) (e7 : x7 = x6 * ((x6 + 7) / 6)) (e8 : x8 = x7 * ((x7 + 8) / 7))
    (h5 : x5 % 10 = 9) (h6 : x6 % 12 = 11) (h7 : x7 % 14 = 13) :
    x8 % 16 = 15 := by
  have hx6_16 : x6 % 16 = 11 ∨ x6 % 16 = 15 := by
    have hm6 : 5 * (x6 + 1) = (x5 + 1) * (x5 + 5) := adv_succ_mul e6 (by omega)
    have hx5_4 : x5 % 4 = 1 ∨ x5 % 4 = 3 := by omega
    rcases hx5_4 with h | h
    · obtain ⟨k, hk⟩ : ∃ k, x5 = 4 * k + 1 := ⟨x5 / 4, by omega⟩
      have : 5 * (x6 + 1) = 16 * (k * k + 2 * k) + 12 := by rw [hm6, hk]; ring
      omega
    · have : 16 ∣ 5 * (x6 + 1) := hm6 ▸ mul_dvd_mul (by omega : 4 ∣ x5 + 1) (by omega : 4 ∣ x5 + 5)
      omega
  have hx7_8 : x7 % 8 = 1 ∨ x7 % 8 = 7 := by
    have hm7 : 6 * (x7 + 1) = (x6 + 1) * (x6 + 6) := adv_succ_mul e7 (by omega)
    rcases hx6_16 with h | h
    · obtain ⟨k, hk⟩ : ∃ k, x6 = 16 * k + 11 := ⟨x6 / 16, by omega⟩
      have : 6 * (x7 + 1) = 16 * (16 * k * k + 29 * k + 12) + 12 := by rw [hm7, hk]; ring
      omega
    · have : 16 ∣ 6 * (x7 + 1) := hm7 ▸ dvd_mul_of_dvd_left (by omega : 16 ∣ x6 + 1) _
      omega
  have hm8 : 7 * (x8 + 1) = (x7 + 1) * (x7 + 7) := adv_succ_mul e8 (by omega)
  have h16 : 16 ∣ 7 * (x8 + 1) := by
    rw [hm8]
    rcases hx7_8 with h | h
    · exact mul_dvd_mul (by omega : 2 ∣ x7 + 1) (by omega : 8 ∣ x7 + 7)
    · exact mul_dvd_mul (by omega : 8 ∣ x7 + 1) (by omega : 2 ∣ x7 + 7)
  omega

private lemma x8_mod_27 {den x3 x4 x5 x6 x7 x8 : ℕ}
    (e3 : x3 = den * ((den + 3) / 2)) (e4 : x4 = x3 * ((x3 + 4) / 3))
    (e5 : x5 = x4 * ((x4 + 5) / 4)) (e6 : x6 = x5 * ((x5 + 6) / 5))
    (e7 : x7 = x6 * ((x6 + 7) / 6)) (e8 : x8 = x7 * ((x7 + 8) / 7))
    (h2 : den % 4 = 3) (h9 : den % 9 = 7)
    (h3 : x3 % 6 = 5) (h4 : x4 % 8 = 7) (h5 : x5 % 10 = 9) (h6 : x6 % 12 = 11) (h7 : x7 % 14 = 13) :
    x8 % 27 = 26 := by
  have hx3_9 : x3 % 9 = 8 := by
    have hm3 : 2 * (x3 + 1) = (den + 1) * (den + 2) := adv_succ_mul e3 (by omega)
    have : 9 ∣ 2 * (x3 + 1) := hm3 ▸ dvd_mul_of_dvd_right (by omega : 9 ∣ den + 2) _
    omega
  have hx4_3 : x4 % 3 = 2 := by
    have hm4 : 3 * (x4 + 1) = (x3 + 1) * (x3 + 3) := adv_succ_mul e4 (by omega)
    have : 9 ∣ 3 * (x4 + 1) := hm4 ▸ dvd_mul_of_dvd_left (by omega : 9 ∣ x3 + 1) _
    omega
  have hx5_27 : x5 % 27 = 17 ∨ x5 % 27 = 26 := by
    have hm5 : 4 * (x5 + 1) = (x4 + 1) * (x4 + 4) := adv_succ_mul e5 (by omega)
    have hx4_9 : x4 % 9 = 2 ∨ x4 % 9 = 5 ∨ x4 % 9 = 8 := by omega
    rcases hx4_9 with h | h | h
    · obtain ⟨k, hk⟩ : ∃ k, x4 = 9 * k + 2 := ⟨x4 / 9, by omega⟩
      have : 4 * (x5 + 1) = 27 * (3 * k * k + 3 * k) + 18 := by rw [hm5, hk]; ring
      omega
    · have : 27 ∣ 4 * (x5 + 1) := hm5 ▸ mul_dvd_mul (by omega : 3 ∣ x4 + 1) (by omega : 9 ∣ x4 + 4)
      omega
    · have : 27 ∣ 4 * (x5 + 1) := hm5 ▸ mul_dvd_mul (by omega : 9 ∣ x4 + 1) (by omega : 3 ∣ x4 + 4)
      omega
  have hx6_27 : x6 % 27 = 8 ∨ x6 % 27 = 26 := by
    have hm6 : 5 * (x6 + 1) = (x5 + 1) * (x5 + 5) := adv_succ_mul e6 (by omega)
    rcases hx5_27 with h | h
    · obtain ⟨k, hk⟩ : ∃ k, x5 = 27 * k + 17 := ⟨x5 / 27, by omega⟩
      have : 5 * (x6 + 1) = 27 * (27 * k * k + 40 * k + 14) + 18 := by rw [hm6, hk]; ring
      omega
    · have : 27 ∣ 5 * (x6 + 1) := hm6 ▸ dvd_mul_of_dvd_left (by omega : 27 ∣ x5 + 1) _
      omega
  have hx7_9 : x7 % 9 = 2 ∨ x7 % 9 = 8 := by
    have hm7 : 6 * (x7 + 1) = (x6 + 1) * (x6 + 6) := adv_succ_mul e7 (by omega)
    rcases hx6_27 with h | h
    · obtain ⟨k, hk⟩ : ∃ k, x6 = 27 * k + 8 := ⟨x6 / 27, by omega⟩
      have : 6 * (x7 + 1) = 27 * (27 * k * k + 23 * k + 4) + 18 := by rw [hm7, hk]; ring
      omega
    · have : 27 ∣ 6 * (x7 + 1) := hm7 ▸ dvd_mul_of_dvd_left (by omega : 27 ∣ x6 + 1) _
      omega
  have hm8 : 7 * (x8 + 1) = (x7 + 1) * (x7 + 7) := adv_succ_mul e8 (by omega)
  have h27 : 27 ∣ 7 * (x8 + 1) := by
    rw [hm8]
    rcases hx7_9 with h | h
    · exact mul_dvd_mul (by omega : 3 ∣ x7 + 1) (by omega : 9 ∣ x7 + 7)
    · exact mul_dvd_mul (by omega : 9 ∣ x7 + 1) (by omega : 3 ∣ x7 + 7)
  omega

private lemma mod5_x6_to_x9 :
    ∀ x : Fin 5,
      let s := fun (n inv y : ℕ) => (y * (y + (n + 1)) * inv) % 5
      let y := s 8 2 (s 7 3 (s 6 1 x.val))
      y = 0 ∨ y = 4 := by decide

private lemma mod11_den_to_x11 :
    ∀ x : Fin 11,
      let s := fun (n inv y : ℕ) => (y * (y + (n + 1)) * inv) % 11
      let y := s 10 10 (s 9 5 (s 8 7 (s 7 8 (s 6 2 (s 5 9 (s 4 3 (s 3 4 (s 2 6 x.val))))))))
      y = 0 ∨ y = 10 := by decide

private lemma mod13_den_to_x13 :
    ∀ x : Fin 13,
      let s := fun (n inv y : ℕ) => (y * (y + (n + 1)) * inv) % 13
      let y := s 12 12 (s 11 6 (s 10 4 (s 9 3 (s 8 5 (s 7 2 (s 6 11 (s 5 8 (s 4 10 (s 3 9 (s 2 7 x.val))))))))))
      y = 0 ∨ y = 12 := by decide

private lemma mod7_x8_to_x14 :
    ∀ x : Fin 7,
      let s := fun (n inv y : ℕ) => (y * (y + (n + 1)) * inv) % 7
      let y := s 13 6 (s 12 3 (s 11 2 (s 10 5 (s 9 4 (s 8 1 x.val)))))
      y = 0 ∨ y = 6 := by decide

private lemma close_two_div5 {t : ℕ} (ht : 4 ≤ t) (ht4 : t % 4 = 3) (h5 : 5 ∣ t) :
    let step := fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ)
    ∃ index : ℕ, ((step^[index]) ((2 : ℚ) / t)).num.natAbs < 2 := by
  intro step
  have htpos : 0 < t := by omega
  apply prepend (step := step) (class_edge 2 t 3 3 htpos (by decide) ht4 (by decide) (by decide))
  set t3 := t * ((t + 3) / 2) with ht3_def
  have ht3_ge : 4 ≤ t3 := le_trans ht (grow t 2 3 (by decide) (by omega))
  have ht3_pos : 0 < t3 := by omega
  by_cases h3 : 3 ∣ t
  · exact reached_unit step 3 t3 ht3_pos (h3.trans (Nat.dvd_mul_right t _))
  · have ht3_6 : t3 % 6 = 5 := by
      have hm := adv_succ_mul ht3_def (by omega : 2 ∣ t + 1)
      have hodd : t3 % 2 = 1 := adv_odd ht3_def (by decide) ht4
      have h3dvd : 3 ∣ (t + 1) * (t + 2) := by
        have : t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases this with h | h
        · exact dvd_mul_of_dvd_right (by omega : 3 ∣ t + 2) _
        · exact dvd_mul_of_dvd_left (by omega : 3 ∣ t + 1) _
      have : 3 ∣ 2 * (t3 + 1) := hm ▸ h3dvd
      omega
    apply prepend (step := step) (class_edge 3 t3 4 5 ht3_pos (by decide) ht3_6 (by decide) (by decide))
    set t4 := t3 * ((t3 + 4) / 3) with ht4_def
    have ht4_ge : 4 ≤ t4 := le_trans ht3_ge (grow t3 3 4 (by decide) (by omega))
    have ht4_pos : 0 < t4 := by omega
    have ht4_8 : t4 % 8 = 7 := adv_mod_eight ht4_def (by decide) ht3_6
    apply prepend (step := step) (class_edge 4 t4 5 7 ht4_pos (by decide) ht4_8 (by decide) (by decide))
    set t5 := t4 * ((t4 + 5) / 4)
    have ht5_pos : 0 < t5 := lt_of_lt_of_le ht4_pos (grow t4 4 5 (by decide) (by omega))
    have h5_t5 : 5 ∣ t5 := h5.trans ((Nat.dvd_mul_right t _).trans ((Nat.dvd_mul_right t3 _).trans (Nat.dvd_mul_right t4 _)))
    exact reached_unit step 5 t5 ht5_pos h5_t5

set_option maxHeartbeats 800000 in
private lemma main_chain
    {den x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : ℕ}
    (large : 6 < den) (fourClass : den % 4 = 3) (nineClass : den % 9 = 7)
    (e3 : x3 = den * ((den + 3) / 2)) (e4 : x4 = x3 * ((x3 + 4) / 3))
    (e5 : x5 = x4 * ((x4 + 5) / 4)) (e6 : x6 = x5 * ((x5 + 6) / 5))
    (e7 : x7 = x6 * ((x6 + 7) / 6)) (e8 : x8 = x7 * ((x7 + 8) / 7))
    (e9 : x9 = x8 * ((x8 + 9) / 8)) (e10 : x10 = x9 * ((x9 + 10) / 9))
    (e11 : x11 = x10 * ((x10 + 11) / 10)) (e12 : x12 = x11 * ((x11 + 12) / 11))
    (e13 : x13 = x12 * ((x12 + 13) / 12)) (e14 : x14 = x13 * ((x13 + 14) / 13))
    (e15 : x15 = x14 * ((x14 + 15) / 14))
    (h3 : x3 % 6 = 5) (h4 : x4 % 8 = 7) (h5 : x5 % 10 = 9) (h6 : x6 % 12 = 11) (h7 : x7 % 14 = 13)
    (hfirst : ¬ 5 ∣ x10 → ¬ 11 ∣ x11 → ¬ 13 ∣ x13 → ¬ 7 ∣ x14 → 5 ∣ x15 →
      ∃ index : ℕ, (((fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ))^[index]) ((3 : ℚ) / (x15 / 5 : ℕ))).num.natAbs < 2)
    (hsecond : ¬ 5 ∣ x10 → ¬ 11 ∣ x11 → ¬ 13 ∣ x13 → ¬ 7 ∣ x14 → ¬ 5 ∣ x15 →
      ∃ index : ℕ, (((fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ))^[index]) ((15 : ℚ) / x15)).num.natAbs < 2) :
    ∃ index : ℕ, (((fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ))^[index]) ((8 : ℚ) / x8)).num.natAbs < 2 := by
  let step := fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ)
  have h3_gt : 6 < x3 := lt_of_lt_of_le large (e3 ▸ grow den 2 3 (by decide) (by clear hfirst hsecond; omega))
  have h4_gt : 6 < x4 := lt_of_lt_of_le h3_gt (e4 ▸ grow x3 3 4 (by decide) (by clear hfirst hsecond; omega))
  have h5_gt : 6 < x5 := lt_of_lt_of_le h4_gt (e5 ▸ grow x4 4 5 (by decide) (by clear hfirst hsecond; omega))
  have h6_gt : 6 < x6 := lt_of_lt_of_le h5_gt (e6 ▸ grow x5 5 6 (by decide) (by clear hfirst hsecond; omega))
  have h7_gt : 6 < x7 := lt_of_lt_of_le h6_gt (e7 ▸ grow x6 6 7 (by decide) (by clear hfirst hsecond; omega))
  have h8_gt : 14 ≤ x8 := by
    have hq : 2 ≤ (x7 + 8) / 7 := by clear hfirst hsecond; omega
    have : x7 * 2 ≤ x8 := e8 ▸ Nat.mul_le_mul_left x7 hq
    clear hfirst hsecond; omega
  -- Step 8 → 9: x8 % 16 = 15 and x8 % 27 = 26
  have hx8_16 : x8 % 16 = 15 := x8_mod_16 e6 e7 e8 h5 h6 h7
  have hx8_27 : x8 % 27 = 26 := x8_mod_27 e3 e4 e5 e6 e7 e8 fourClass nineClass h3 h4 h5 h6 h7
  apply prepend (step := step) (e9 ▸ class_edge 8 x8 9 15 (Nat.lt_of_lt_of_le (by decide) h8_gt) (by decide) hx8_16 (by decide) (by decide))
  have h9_gt : 14 ≤ x9 := le_trans h8_gt (e9 ▸ grow x8 8 9 (by decide) (le_trans (by decide) h8_gt))
  -- Step 9 → 10: x9 % 27 = 26 and Odd x9, so x9 % 18 = 17
  have hx9_odd : x9 % 2 = 1 := adv_odd e9 (by decide) hx8_16
  have hx9_27 : x9 % 27 = 26 := dvd_succ_of_mul_dvd (by decide) (by decide) ((adv_succ_mul e9 (dvd_succ_half (by decide : 0 < 8) hx8_16)) ▸ dvd_mul_of_dvd_left (dvd_succ_of_mod (by decide) hx8_27) _)
  have hx9_18 : x9 % 18 = 17 := mod_crt (a := 2) (b := 9) (by decide) (by decide) (by decide) hx9_odd (by clear hfirst hsecond h3 h4 h5 h6 h7 hx8_16 hx8_27; omega)
  apply prepend (step := step) (e10 ▸ class_edge 9 x9 10 17 (Nat.lt_of_lt_of_le (by decide) h9_gt) (by decide) hx9_18 (by decide) (by decide))
  have h10_gt : 20 ≤ x10 := by
    have hq : 2 ≤ (x9 + 10) / 9 := by clear hfirst hsecond; omega
    have : x9 * 2 ≤ x10 := e10 ▸ Nat.mul_le_mul_left x9 hq
    clear hfirst hsecond; omega
  -- Step 10: x10 % 4 = 3, x10 % 3 = 2, and x9 % 5 ∈ {0, 4}
  have hx10_4 : x10 % 4 = 3 := adv_mod_four e10 (by decide) hx9_18
  have hx10_3 : x10 % 3 = 2 := by
    have hm := adv_succ_mul e10 (dvd_succ_half (by decide : 0 < 9) hx9_18)
    have h27 : 27 ∣ 9 * (x10 + 1) := hm ▸ dvd_mul_of_dvd_left (dvd_succ_of_mod (by decide) hx9_27) _
    have h3 : 3 ∣ x10 + 1 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 9)).mp (by simpa using h27)
    exact dvd_succ_of_mul_dvd (b := 1) (by decide) (by decide) (by simpa using h3)
  have hx9_m5 : x9 % 5 = 0 ∨ x9 % 5 = 4 := by
    have m7 := adv_mod_inv (p := 5) (inv := 1) e7 (dvd_succ_half (by decide : 0 < 6) h6) (by decide)
    have m8 := adv_mod_inv (p := 5) (inv := 3) e8 (dvd_succ_half (by decide : 0 < 7) h7) (by decide)
    have m9 := adv_mod_inv (p := 5) (inv := 2) e9 (dvd_succ_half (by decide : 0 < 8) hx8_16) (by decide)
    have hz := mod5_x6_to_x9 ⟨x6 % 5, Nat.mod_lt _ (by decide)⟩
    dsimp only at hz
    rwa [← m7, ← m8, ← m9] at hz
  rcases hx9_m5 with hx9_0 | hx9_4
  · have h5_x9 : 5 ∣ x9 := Nat.dvd_of_mod_eq_zero hx9_0
    have hm10 : 9 * x10 = x9 * (x9 + 10) := adv_mul e10 (dvd_succ_half (by decide : 0 < 9) hx9_18)
    have h25_x10 : 25 ∣ x10 := by
      have : 25 ∣ 9 * x10 := hm10 ▸ mul_dvd_mul h5_x9 (dvd_add h5_x9 (by decide))
      omega
    set t := x10 / 5
    have ht_eq : 5 * t = x10 := Nat.mul_div_cancel' (dvd_trans (by decide : 5 ∣ 25) h25_x10)
    have hfrac : ((10 : ℕ) : ℚ) / (x10 : ℚ) = (2 : ℚ) / (t : ℚ) := by
      rw [← ht_eq, Nat.cast_mul]; push_cast; ring
    rw [hfrac]
    exact close_two_div5 (by clear hfirst hsecond; omega) (by clear hfirst hsecond; omega) (by clear hfirst hsecond; omega)
  have hx10_5 : x10 % 5 = 4 := dvd_succ_of_mul_dvd (by decide) (by decide) ((adv_succ_mul e10 (dvd_succ_half (by decide : 0 < 9) hx9_18)) ▸ dvd_mul_of_dvd_left (dvd_succ_of_mod (by decide) hx9_4) _)
  have hx10_20 : x10 % 20 = 19 := mod_crt (a := 4) (b := 5) (by decide) (by decide) (by decide) hx10_4 hx10_5
  have hnot5_x10 : ¬ 5 ∣ x10 := not_dvd_of_mod_pred (by decide) hx10_5
  apply prepend (step := step) (e11 ▸ class_edge 10 x10 11 19 (Nat.lt_of_lt_of_le (by decide) h10_gt) (by decide) hx10_20 (by decide) (by decide))
  have h11_gt : 14 ≤ x11 := le_trans (le_trans (by decide) h10_gt) (e11 ▸ grow x10 10 11 (by decide) (le_trans (by decide) h10_gt))
  -- Step 11: x11 % 11 ∈ {0, 10}
  have hx11_odd : x11 % 2 = 1 := adv_odd e11 (by decide) hx10_20
  have hx11_3 : x11 % 3 = 2 := dvd_succ_of_mul_dvd (by decide) (by decide) ((adv_succ_mul e11 (dvd_succ_half (by decide : 0 < 10) hx10_20)) ▸ dvd_mul_of_dvd_left (dvd_succ_of_mod (by decide) hx10_3) _)
  have hx11_m11 : x11 % 11 = 0 ∨ x11 % 11 = 10 := by
    have m3 := adv_mod_inv (p := 11) (inv := 6) e3 (dvd_succ_half (by decide : 0 < 2) fourClass) (by decide)
    have m4 := adv_mod_inv (p := 11) (inv := 4) e4 (dvd_succ_half (by decide : 0 < 3) h3) (by decide)
    have m5 := adv_mod_inv (p := 11) (inv := 3) e5 (dvd_succ_half (by decide : 0 < 4) h4) (by decide)
    have m6 := adv_mod_inv (p := 11) (inv := 9) e6 (dvd_succ_half (by decide : 0 < 5) h5) (by decide)
    have m7 := adv_mod_inv (p := 11) (inv := 2) e7 (dvd_succ_half (by decide : 0 < 6) h6) (by decide)
    have m8 := adv_mod_inv (p := 11) (inv := 8) e8 (dvd_succ_half (by decide : 0 < 7) h7) (by decide)
    have m9 := adv_mod_inv (p := 11) (inv := 7) e9 (dvd_succ_half (by decide : 0 < 8) hx8_16) (by decide)
    have m10 := adv_mod_inv (p := 11) (inv := 5) e10 (dvd_succ_half (by decide : 0 < 9) hx9_18) (by decide)
    have m11 := adv_mod_inv (p := 11) (inv := 10) e11 (dvd_succ_half (by decide : 0 < 10) hx10_20) (by decide)
    have hz := mod11_den_to_x11 ⟨den % 11, Nat.mod_lt _ (by decide)⟩
    dsimp only at hz
    rwa [← m3, ← m4, ← m5, ← m6, ← m7, ← m8, ← m9, ← m10, ← m11] at hz
  rcases hx11_m11 with hx11_0 | hx11_10
  · exact reached_unit step 11 x11 (Nat.lt_of_lt_of_le (by decide) h11_gt) (Nat.dvd_of_mod_eq_zero hx11_0)
  have hx11_22 : x11 % 22 = 21 := mod_crt (a := 2) (b := 11) (by decide) (by decide) (by decide) hx11_odd hx11_10
  have hnot11_x11 : ¬ 11 ∣ x11 := not_dvd_of_mod_pred (by decide) hx11_10
  apply prepend (step := step) (e12 ▸ class_edge 11 x11 12 21 (Nat.lt_of_lt_of_le (by decide) h11_gt) (by decide) hx11_22 (by decide) (by decide))
  have h12_gt : 14 ≤ x12 := le_trans h11_gt (e12 ▸ grow x11 11 12 (by decide) (le_trans (by decide) h11_gt))
  -- Step 12 → 13: x12 % 8 = 7 and x12 % 3 = 2 → x12 % 24 = 23
  have hx12_8 : x12 % 8 = 7 := adv_mod_eight e12 (by decide) hx11_22
  have hx12_3 : x12 % 3 = 2 := dvd_succ_of_mul_dvd (by decide) (by decide) ((adv_succ_mul e12 (dvd_succ_half (by decide : 0 < 11) hx11_22)) ▸ dvd_mul_of_dvd_left (dvd_succ_of_mod (by decide) hx11_3) _)
  have hx12_24 : x12 % 24 = 23 := mod_crt (a := 8) (b := 3) (by decide) (by decide) (by decide) hx12_8 hx12_3
  apply prepend (step := step) (e13 ▸ class_edge 12 x12 13 23 (Nat.lt_of_lt_of_le (by decide) h12_gt) (by decide) hx12_24 (by decide) (by decide))
  have h13_gt : 14 ≤ x13 := le_trans h12_gt (e13 ▸ grow x12 12 13 (by decide) (le_trans (by decide) h12_gt))
  -- Step 13: x13 % 13 ∈ {0, 12}
  have hx13_odd : x13 % 2 = 1 := adv_odd e13 (by decide) hx12_24
  have hx13_m13 : x13 % 13 = 0 ∨ x13 % 13 = 12 := by
    have m3 := adv_mod_inv (p := 13) (inv := 7) e3 (dvd_succ_half (by decide : 0 < 2) fourClass) (by decide)
    have m4 := adv_mod_inv (p := 13) (inv := 9) e4 (dvd_succ_half (by decide : 0 < 3) h3) (by decide)
    have m5 := adv_mod_inv (p := 13) (inv := 10) e5 (dvd_succ_half (by decide : 0 < 4) h4) (by decide)
    have m6 := adv_mod_inv (p := 13) (inv := 8) e6 (dvd_succ_half (by decide : 0 < 5) h5) (by decide)
    have m7 := adv_mod_inv (p := 13) (inv := 11) e7 (dvd_succ_half (by decide : 0 < 6) h6) (by decide)
    have m8 := adv_mod_inv (p := 13) (inv := 2) e8 (dvd_succ_half (by decide : 0 < 7) h7) (by decide)
    have m9 := adv_mod_inv (p := 13) (inv := 5) e9 (dvd_succ_half (by decide : 0 < 8) hx8_16) (by decide)
    have m10 := adv_mod_inv (p := 13) (inv := 3) e10 (dvd_succ_half (by decide : 0 < 9) hx9_18) (by decide)
    have m11 := adv_mod_inv (p := 13) (inv := 4) e11 (dvd_succ_half (by decide : 0 < 10) hx10_20) (by decide)
    have m12 := adv_mod_inv (p := 13) (inv := 6) e12 (dvd_succ_half (by decide : 0 < 11) hx11_22) (by decide)
    have m13 := adv_mod_inv (p := 13) (inv := 12) e13 (dvd_succ_half (by decide : 0 < 12) hx12_24) (by decide)
    have hz := mod13_den_to_x13 ⟨den % 13, Nat.mod_lt _ (by decide)⟩
    dsimp only at hz
    rwa [← m3, ← m4, ← m5, ← m6, ← m7, ← m8, ← m9, ← m10, ← m11, ← m12, ← m13] at hz
  rcases hx13_m13 with hx13_0 | hx13_12
  · exact reached_unit step 13 x13 (Nat.lt_of_lt_of_le (by decide) h13_gt) (Nat.dvd_of_mod_eq_zero hx13_0)
  have hx13_26 : x13 % 26 = 25 := mod_crt (a := 2) (b := 13) (by decide) (by decide) (by decide) hx13_odd hx13_12
  have hnot13_x13 : ¬ 13 ∣ x13 := not_dvd_of_mod_pred (by decide) hx13_12
  apply prepend (step := step) (e14 ▸ class_edge 13 x13 14 25 (Nat.lt_of_lt_of_le (by decide) h13_gt) (by decide) hx13_26 (by decide) (by decide))
  have h14_gt : 14 ≤ x14 := le_trans h13_gt (e14 ▸ grow x13 13 14 (by decide) (le_trans (by decide) h13_gt))
  -- Step 14: x14 % 4 = 3 and x14 % 7 ∈ {0, 6}
  have hx14_4 : x14 % 4 = 3 := adv_mod_four e14 (by decide) hx13_26
  have hx14_m7 : x14 % 7 = 0 ∨ x14 % 7 = 6 := by
    have m9 := adv_mod_inv (p := 7) (inv := 1) e9 (dvd_succ_half (by decide : 0 < 8) hx8_16) (by decide)
    have m10 := adv_mod_inv (p := 7) (inv := 4) e10 (dvd_succ_half (by decide : 0 < 9) hx9_18) (by decide)
    have m11 := adv_mod_inv (p := 7) (inv := 5) e11 (dvd_succ_half (by decide : 0 < 10) hx10_20) (by decide)
    have m12 := adv_mod_inv (p := 7) (inv := 2) e12 (dvd_succ_half (by decide : 0 < 11) hx11_22) (by decide)
    have m13 := adv_mod_inv (p := 7) (inv := 3) e13 (dvd_succ_half (by decide : 0 < 12) hx12_24) (by decide)
    have m14 := adv_mod_inv (p := 7) (inv := 6) e14 (dvd_succ_half (by decide : 0 < 13) hx13_26) (by decide)
    have hz := mod7_x8_to_x14 ⟨x8 % 7, Nat.mod_lt _ (by decide)⟩
    dsimp only at hz
    rwa [← m9, ← m10, ← m11, ← m12, ← m13, ← m14] at hz
  rcases hx14_m7 with hx14_0 | hx14_6
  · have h7_x14 : 7 ∣ x14 := Nat.dvd_of_mod_eq_zero hx14_0
    set u := x14 / 7
    have hu_eq : 7 * u = x14 := Nat.mul_div_cancel' h7_x14
    have hu_pos : 0 < u := by clear hfirst hsecond h3 h4 h5 h6 h7 hx8_16 hx8_27 hx9_odd hx9_27 hx9_18 hx10_4 hx10_3 hx10_5 hx10_20 hx11_odd hx11_3 hx11_22 hx12_8 hx12_3 hx12_24 hx13_odd hx13_26 hx14_4; omega
    have hu_4 : u % 4 = 1 := by clear hfirst hsecond h3 h4 h5 h6 h7 hx8_16 hx8_27 hx9_odd hx9_27 hx9_18 hx10_4 hx10_3 hx10_5 hx10_20 hx11_odd hx11_3 hx11_22 hx12_8 hx12_3 hx12_24 hx13_odd hx13_26; omega
    have hfrac : ((14 : ℕ) : ℚ) / (x14 : ℚ) = (2 : ℚ) / (u : ℚ) := by
      rw [← hu_eq, Nat.cast_mul]; push_cast; ring
    rw [hfrac]
    apply prepend (step := step) (class_edge 2 u 1 1 hu_pos (by decide) hu_4 (by decide) (by decide))
    have hnext_pos : 0 < u * ((u + 1) / 2) := Nat.mul_pos hu_pos (Nat.div_pos (Nat.add_le_add_right hu_pos 1) (by decide))
    exact reached_unit step 1 _ hnext_pos (one_dvd _)
  have hx14_28 : x14 % 28 = 27 := mod_crt (a := 4) (b := 7) (by decide) (by decide) (by decide) hx14_4 hx14_6
  have hnot7_x14 : ¬ 7 ∣ x14 := not_dvd_of_mod_pred (by decide) hx14_6
  apply prepend (step := step) (e15 ▸ class_edge 14 x14 15 27 (Nat.lt_of_lt_of_le (by decide) h14_gt) (by decide) hx14_28 (by decide) (by decide))
  by_cases h5_x15 : 5 ∣ x15
  · set w := x15 / 5
    have hw_eq : 5 * w = x15 := Nat.mul_div_cancel' h5_x15
    have hfrac : ((15 : ℕ) : ℚ) / (x15 : ℚ) = (3 : ℚ) / (w : ℚ) := by
      rw [← hw_eq, Nat.cast_mul]; push_cast; ring
    rw [hfrac]
    exact hfirst hnot5_x10 hnot11_x11 hnot13_x13 hnot7_x14 h5_x15
  · exact hsecond hnot5_x10 hnot11_x11 hnot13_x13 hnot7_x14 h5_x15

/-- Surviving `15 / x15` branch where `5 ∣ x15`, reducing immediately to numerator 3 (`3 / (x15 / 5)`). -/
def H1 : Prop :=
  let step := fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ)
  let advance := fun den num : ℕ => den * ((den + (num + 1)) / num)
  ∀ den : ℕ, 6 < den → den % 4 = 3 → den % 9 = 7 →
    (den % 5 = 1 ∨ den % 5 = 3 ∨ den % 5 = 4) → (den % 7 = 1 ∨ den % 7 = 3 ∨ den % 7 = 5 ∨ den % 7 = 6) →
    let x3 := advance den 2
    let x4 := advance x3 3
    let x5 := advance x4 4
    let x6 := advance x5 5
    let x7 := advance x6 6
    let x8 := advance x7 7
    let x9 := advance x8 8
    let x10 := advance x9 9
    let x11 := advance x10 10
    let x12 := advance x11 11
    let x13 := advance x12 12
    let x14 := advance x13 13
    let x15 := advance x14 14
    ¬ 5 ∣ x10 → ¬ 11 ∣ x11 → ¬ 13 ∣ x13 → ¬ 7 ∣ x14 → 5 ∣ x15 →
    ∃ index : ℕ, ((step^[index]) ((3 : ℚ) / (x15 / 5 : ℕ))).num.natAbs < 2

/-- Surviving `15 / x15` branch where `5 ∤ x15` (~8.0% of the parent step). -/
def H2 : Prop :=
  let step := fun value : ℚ => value - 1 / ((sInf {choice : ℕ | Odd choice ∧ 1 / (choice : ℚ) ≤ value} : ℕ) : ℚ)
  let advance := fun den num : ℕ => den * ((den + (num + 1)) / num)
  ∀ den : ℕ, 6 < den → den % 4 = 3 → den % 9 = 7 →
    (den % 5 = 1 ∨ den % 5 = 3 ∨ den % 5 = 4) → (den % 7 = 1 ∨ den % 7 = 3 ∨ den % 7 = 5 ∨ den % 7 = 6) →
    let x3 := advance den 2
    let x4 := advance x3 3
    let x5 := advance x4 4
    let x6 := advance x5 5
    let x7 := advance x6 6
    let x8 := advance x7 7
    let x9 := advance x8 8
    let x10 := advance x9 9
    let x11 := advance x10 10
    let x12 := advance x11 11
    let x13 := advance x12 12
    let x14 := advance x13 13
    let x15 := advance x14 14
    ¬ 5 ∣ x10 → ¬ 11 ∣ x11 → ¬ 13 ∣ x13 → ¬ 7 ∣ x14 → ¬ 5 ∣ x15 →
    ∃ index : ℕ, ((step^[index]) ((15 : ℚ) / x15)).num.natAbs < 2

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1.H1 := by
  intro first second den large fourClass nineClass fiveClass sevenClass
  have threeClass : den % 3 ≠ 0 := by
    have h3 : den % 3 = 1 := by
      rw [← Nat.mod_mod_of_dvd den (by decide : 3 ∣ 9), nineClass]
    rw [h3]; decide
  have hnot5 : ¬ (den % 5 = 0 ∨ den % 5 = 2) := by rcases fiveClass with h | h | h <;> simp [h]
  have hnot9 : ¬ (den % 9 ≠ 7 ∧ den % 9 ≠ 8) := by simp [nineClass]
  have hnot7a : ¬ (den % 7 = 0 ∨ den % 7 = 4) := by rcases sevenClass with h | h | h | h <;> simp [h]
  have hnot7b : den % 7 ≠ 2 := by rcases sevenClass with h | h | h | h <;> simp [h]
  obtain ⟨h3, h4, rest⟩ := residue_profile den fourClass threeClass
  rw [if_neg hnot5] at rest
  obtain ⟨h5, rest⟩ := rest
  rw [if_neg hnot9] at rest
  obtain ⟨h6, rest⟩ := rest
  rw [if_neg hnot7a, if_neg hnot7b] at rest
  let x3 := den * ((den + 3) / 2)
  let x4 := x3 * ((x3 + 4) / 3)
  let x5 := x4 * ((x4 + 5) / 4)
  let x6 := x5 * ((x5 + 6) / 5)
  let x7 := x6 * ((x6 + 7) / 6)
  let x8 := x7 * ((x7 + 8) / 7)
  let x9 := x8 * ((x8 + 9) / 8)
  let x10 := x9 * ((x9 + 10) / 9)
  let x11 := x10 * ((x10 + 11) / 10)
  let x12 := x11 * ((x11 + 12) / 11)
  let x13 := x12 * ((x12 + 13) / 12)
  let x14 := x13 * ((x13 + 14) / 13)
  let x15 := x14 * ((x14 + 15) / 14)
  exact main_chain (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) (x7 := x7)
    (x8 := x8) (x9 := x9) (x10 := x10) (x11 := x11) (x12 := x12) (x13 := x13)
    (x14 := x14) (x15 := x15) large fourClass nineClass
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    h3 h4 h5 h6 rest
    (first den large fourClass nineClass fiveClass sevenClass)
    (second den large fourClass nineClass fiveClass sevenClass)

end OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1_H2_R1_H1_R1
