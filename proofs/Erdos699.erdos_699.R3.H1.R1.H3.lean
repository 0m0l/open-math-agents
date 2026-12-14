import OMAReductions.R_Erdos699_erdos_699_R3_H1_R1

/-!
Proof of `Erdos699.erdos_699.R3.H1.R1.H3`: for `50000 ≤ i`, `12 * i < n`, `3 * i < j ≤ 4 * i`,
and `j ≤ n / 2`, there is a prime `p ≥ i` dividing `gcd (n.choose i) (n.choose j)`.

This adapts the tail argument `E699B3.tail3c` from `Erdos699.erdos_699.R3` to the band
`j ≤ 4 * i` with threshold `i ≥ 50000` and `n > 12 * i`, using the midpoint inequality,
`gcd ≤ primorial i * n ^ π'(√n + 1)`, the Chebyshev bound on `log (primorial i)`, and
the wheel-30 bound `7 * π'(x) ≤ 2 * x`.
-/

namespace OMA.P_Erdos699_R3_H1_R1_H3

open Real

private theorem log1024_le : Real.log 1024 ≤ 6.9315 := by
  have h : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [E699N3.log2_hi']

private theorem log12_ge : 2.4849 ≤ Real.log 12 := by
  have h : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [E699N3.log2_lo', E699N3.log3_lo]

private theorem log16384_le : Real.log 16384 ≤ 9.7041 := by
  have h : Real.log 16384 = 14 * Real.log 2 := by
    rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [h]
  linarith [E699N3.log2_hi']

private theorem log_ratio_ge (I : ℝ) (hI : 50000 ≤ I) :
    1.1891 ≤ Real.log ((23 * I + 1) / (7 * I + 1)) := by
  have hsplit : (23 * I + 1) / (7 * I + 1) = (16 / 5) * ((115 * I + 5) / (112 * I + 16)) := by
    field_simp
    ring
  rw [hsplit, Real.log_mul (by norm_num) (by positivity)]
  have h16 : (1.1631 : ℝ) ≤ Real.log (16 / 5) := by
    have h : Real.log (16 / 5) = 4 * Real.log 2 - Real.log 5 := by
      rw [show (16 / 5 : ℝ) = 2 ^ 4 / 5 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      ring
    rw [h]
    linarith [E699N3.log2_lo', E699N3.log5_hi]
  have hrem : (0.026 : ℝ) ≤ Real.log ((115 * I + 5) / (112 * I + 16)) := by
    have hlog := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < (115 * I + 5) / (112 * I + 16) by positivity)
    rw [inv_div] at hlog
    have h1 : (0.026 : ℝ) ≤ 1 - (112 * I + 16) / (115 * I + 5) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      linarith
    linarith
  linarith

private theorem tail_base (I : ℝ) (hI : 50000 ≤ I) :
    (4 / 7) * (Real.sqrt (12 * I) + 1) * Real.log (Real.sqrt (12 * I)) +
      5 * (Real.log I + 1) ^ 2 + (1105552 / 1000000) * I <
      I * Real.log ((23 * I + 1) / (7 * I + 1)) := by
  set r := Real.sqrt (12 * I) with hrdef
  have hr2 : r ^ 2 = 12 * I := Real.sq_sqrt (by linarith)
  have hr : 774 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hq := log_ratio_ge I hI
  have hlr := E699B3.log_le_lin r 1024 (by linarith) (by norm_num)
  have h1024 := log1024_le
  have hlogr : Real.log r ≤ 5.9315 + r / 1024 := by linarith
  have hI0 : 0 < I := by linarith
  have hlogI : Real.log I = 2 * Real.log r - Real.log 12 := by
    have : I = r ^ 2 / 12 := by rw [hr2]; ring
    rw [this, Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  have h12 := log12_ge
  have hlI0 : 0 ≤ Real.log I + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ I by linarith)
    linarith
  have hsq : (Real.log I + 1) ^ 2 ≤ (10.3781 + r / 512) ^ 2 := by
    apply pow_le_pow_left₀ hlI0
    rw [hlogI]
    linarith
  have step1 : (4 / 7) * (r + 1) * Real.log r ≤ (4 / 7) * (r + 1) * (5.9315 + r / 1024) := by
    apply mul_le_mul_of_nonneg_left hlogr
    positivity
  have step3 : I * 1.1891 ≤ I * Real.log ((23 * I + 1) / (7 * I + 1)) :=
    mul_le_mul_of_nonneg_left hq hI0.le
  nlinarith [sq_nonneg (r - 774)]

private theorem tail_slope (I t t0 : ℝ) (hI : 50000 ≤ I) (ht : 0 < t) (ht0 : 774 ≤ t0)
    (h10 : t ^ 10 ≤ (4 * I) ^ 7) : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤ I / t := by
  set w := I / t with hw
  have hw0 : 0 < w := by positivity
  have hIw : I = w * t := by rw [hw]; field_simp
  have ht3 : t ^ 3 ≤ 16384 * w ^ 7 := by
    have : t ^ 7 * t ^ 3 ≤ t ^ 7 * (16384 * w ^ 7) := by
      calc t ^ 7 * t ^ 3 = t ^ 10 := by ring
        _ ≤ (4 * I) ^ 7 := h10
        _ = t ^ 7 * (16384 * w ^ 7) := by rw [hIw]; ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hw6 : 6 ≤ w := by
    by_contra hlt
    push Not at hlt
    have hw10 : w ^ 10 < 6 ^ 10 := pow_lt_pow_left₀ hlt hw0.le (by norm_num)
    have : I ^ 3 ≤ 16384 * w ^ 10 := by
      have : t ^ 10 * I ^ 3 ≤ t ^ 10 * (16384 * w ^ 10) := by
        calc t ^ 10 * I ^ 3 ≤ (4 * I) ^ 7 * I ^ 3 := by
              apply mul_le_mul_of_nonneg_right h10
              positivity
          _ = 16384 * I ^ 10 := by ring
          _ = t ^ 10 * (16384 * w ^ 10) := by rw [hIw]; ring
      exact le_of_mul_le_mul_left this (by positivity)
    have hI3 : (50000 : ℝ) ^ 3 ≤ I ^ 3 := pow_le_pow_left₀ (by norm_num) hI 3
    norm_num at hw10 hI3
    linarith
  have hlogt : 3 * Real.log t ≤ Real.log 16384 + 7 * Real.log w := by
    have h := Real.log_le_log (by positivity) ht3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have hlw : Real.log w ≤ w / 2.718 := by
    have h := E699B3.log_le_lin w (Real.exp 1) hw0 (Real.exp_pos 1)
    rw [Real.log_exp] at h
    have he : (2.718 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have : w / Real.exp 1 ≤ w / 2.718 := div_le_div_of_nonneg_left hw0.le (by norm_num) he
    linarith
  have h16384 := log16384_le
  have ht0' : 1 / t0 ≤ 1 / 774 := one_div_le_one_div_of_le (by norm_num) ht0
  have hlt : Real.log t ≤ (9.7041 + 7 * (w / 2.718)) / 3 := by linarith
  have hfin : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤
      (4 / 7) * ((9.7041 + 7 * (w / 2.718)) / 3 + 1 + 1 / 774) := by linarith
  have : (4 / 7) * ((9.7041 + 7 * (w / 2.718)) / 3 + 1 + 1 / 774) ≤ w := by
    norm_num
    linarith
  linarith

private theorem key_real (I x S Lp : ℝ) (hI : 50000 ≤ I) (hx : 12 * I < x) (h5 : x ^ 5 ≤ (4 * I) ^ 7)
    (hS : S ≤ 2 * (Real.sqrt x + 1) / 7)
    (hP : Lp ≤ (1105552 / 1000000) * I + 5 * (Real.log I + 1) ^ 2) :
    Lp + S * Real.log x + I * Real.log (7 * I + 1) < I * Real.log (2 * x + 1 - I) := by
  set t := Real.sqrt x with htdef
  set t0 := Real.sqrt (12 * I) with ht0def
  have hx0 : 0 ≤ x := by linarith
  have htx : t ^ 2 = x := Real.sq_sqrt hx0
  have ht02 : t0 ^ 2 = 12 * I := Real.sq_sqrt (by linarith)
  have ht0 : 774 ≤ t0 := Real.le_sqrt_of_sq_le (by nlinarith)
  have htt : t0 < t := Real.sqrt_lt_sqrt (by linarith) hx
  have ht : 0 < t := by linarith
  have h10 : t ^ 10 ≤ (4 * I) ^ 7 := by
    rw [show t ^ 10 = (t ^ 2) ^ 5 by ring, htx]
    exact h5
  have hlogx : Real.log x = 2 * Real.log t := by
    rw [← htx, Real.log_pow]
    push_cast
    ring
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hSlog : S * Real.log x ≤ (4 / 7) * (t + 1) * Real.log t := by
    rw [hlogx]
    have := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2 * Real.log t by linarith)
    nlinarith
  have hbase := tail_base I hI
  rw [← ht0def] at hbase
  have hinc := E699B3.tail_incr I t t0 (by linarith) (by linarith) htt.le ht02
  have hslope := tail_slope I t t0 hI ht ht0 h10
  have hrhs := E699B3.tail_rhs t t0 (by linarith) htt.le
  have hA : Real.log (2 * x + 1 - I) = Real.log (7 * I + 1) +
      Real.log ((23 * I + 1) / (7 * I + 1)) + Real.log ((2 * t ^ 2 + 1 - I) / (23 * I + 1)) := by
    rw [htx, Real.log_div (by positivity) (by positivity),
      Real.log_div (by nlinarith) (by positivity)]
    ring
  rw [hA]
  have hmul : (t - t0) * ((4 / 7) * (Real.log t + 1 + 1 / t0)) ≤ (t - t0) * (I / t) :=
    mul_le_mul_of_nonneg_left hslope (by linarith)
  have hIt : I * ((t - t0) / t) = (t - t0) * (I / t) := by ring
  nlinarith

theorem tail4 (n i j : ℕ) (hi : 50000 ≤ i) (hn : 12 * i < n) (h3i : 3 * i < j)
    (hj4 : j ≤ 4 * i) (hjn : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hij : i < j := by omega
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  obtain ⟨c, _, hcpi, hpow⟩ := E699B3.counting (by omega) hij hjn hcon
  have h7c : 7 * c ≤ 2 * i :=
    le_trans (Nat.mul_le_mul_left 7 hcpi) (E699B3.prime_bound27 (by omega))
  have hn0 : 0 < n := by omega
  have h57 := E699B3.seven_bound hn0 (by omega) h7c hpow
  have hj7 : j ^ 7 ≤ (4 * i) ^ 7 := Nat.pow_le_pow_left hj4 7
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hgcap := E699B3.gcd_cap4 hij hjn' hcon
  set s := (Nat.primesBelow (Nat.sqrt n + 1)).card with hsdef
  set g := Nat.gcd (n.choose i) (n.choose j)
  have hsq : 774 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hs7 : 7 * s ≤ 2 * (Nat.sqrt n + 1) := by
    rw [hsdef, Nat.primesBelow_card_eq_primeCounting']
    exact E699B3.prime_bound27 (by omega)
  have hCj : 0 < j.choose i := Nat.choose_pos hij.le
  have hCn : 0 < n.choose i := Nat.choose_pos (by omega)
  have hA : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hCn) hCj)
      (E699B3.choose_dvd_gcd_mul hij.le)
  have hmid := E699B3.midpoint_choose (by omega : 0 < i) hij.le hjn'
  have h2j : 2 * j + 1 - i ≤ 7 * i + 1 := by omega
  have hkey : (2 * n + 1 - i) ^ i ≤ primorial i * n ^ s * (7 * i + 1) ^ i := by
    have h1 : j.choose i * (2 * n + 1 - i) ^ i ≤ j.choose i * (g * (2 * j + 1 - i) ^ i) := by
      calc j.choose i * (2 * n + 1 - i) ^ i ≤ n.choose i * (2 * j + 1 - i) ^ i := hmid
        _ ≤ (g * j.choose i) * (2 * j + 1 - i) ^ i := Nat.mul_le_mul_right _ hA
        _ = j.choose i * (g * (2 * j + 1 - i) ^ i) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hCj
    calc (2 * n + 1 - i) ^ i ≤ g * (2 * j + 1 - i) ^ i := h2
      _ ≤ (primorial i * n ^ s) * (7 * i + 1) ^ i :=
          Nat.mul_le_mul hgcap (Nat.pow_le_pow_left h2j i)
  have hR : ((2 * n + 1 - i : ℕ) : ℝ) ^ i ≤
      (primorial i : ℝ) * (n : ℝ) ^ s * ((7 * i + 1 : ℕ) : ℝ) ^ i := by
    exact_mod_cast hkey
  have hcast : ((2 * n + 1 - i : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - i := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast] at hR
  push_cast at hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 1 - i := by
    have : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
    linarith
  have hprim : (0 : ℝ) < (primorial i : ℝ) := by exact_mod_cast primorial_pos i
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hiR : (50000 : ℝ) ≤ i := by exact_mod_cast hi
  have hxR : 12 * (i : ℝ) < n := by exact_mod_cast hn
  have h5R : (n : ℝ) ^ 5 ≤ (4 * (i : ℝ)) ^ 7 := by exact_mod_cast le_trans h57 hj7
  have hS : (s : ℝ) ≤ 2 * (Real.sqrt n + 1) / 7 := by
    have h1 : (7 : ℝ) * s ≤ 2 * ((Nat.sqrt n : ℝ) + 1) := by exact_mod_cast hs7
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    linarith
  have := key_real i n s _ hiR hxR h5R hS (E699N3.log_primorial_le i)
  linarith

end OMA.P_Erdos699_R3_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R3_H1_R1.H3 :=
  OMA.P_Erdos699_R3_H1_R1_H3.tail4
