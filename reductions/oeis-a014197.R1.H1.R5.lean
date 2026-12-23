import OMAReductions.R_oeis_a014197_R1
import Mathlib

/-!
# Reduction `oeis-a014197.R1.H1.R5`: a counterexample must satisfy `1806^2 (5·13·29·173·3613)^2 | x`

Target step `oeis-a014197.R1.H1` (@loopstudioapp): for `0 < x`, `1806 ^ 2 ∣ x`, `8 ∣ x` there is
`y ≠ x` with `φ y = φ x`.

`H1` below is a **theorem**, not an assumption: it is the contrapositive of the kernel-checked
forced-divisibility chain in this file, so the whole step is reduced to the single residual case
`1806 ^ 2 · (5 · 13 · 29 · 173 · 3613) ^ 2 ∣ x` (`≈ 4.53 · 10 ^ 24`).  Its guaranteed lower bound is over fourteen orders of magnitude larger than either of `R4`'s residuals and
adds five squared-prime constraints to the merged `R1` chain.

The mechanism is Klee (1947) / Ford (1998, Lemma 7.2) forcing, read contrapositively: if `x` has a
*unique* totient preimage then no totient partner exists, so every "up-switch" prime `q`
(`q = d + 1` prime, `d ∣ x`, every prime of `d` still dividing `x / d`) must divide `x`, and
(elementary down switch at `q`) must divide `x` squared.  Running that for the five level-1 primes
`q ∈ {5, 13, 29, 173, 3613}` (available from these base exponents
`v₂ ≥ 3, v₃ ≥ 2, v₇ ≥ 2, v₄₃ ≥ 2`) gives `1806^2 · (5·13·29·173·3613)^2 ∣ x`.  Each prime is
discharged by an unconditional totient identity, kernel-checked below:
`φ (4m) = φ (5m)` (`2∣m`, `5∤m`), `φ (12m) = φ (13m)` (`2,3∣m`, `13∤m`),
`φ (28m) = φ (29m)` (`2,7∣m`, `29∤m`), `φ (172m) = φ (173m)` (`2,43∣m`, `173∤m`),
`φ (3612m) = φ (3613m)` (`2,3,7,43∣m`, `3613∤m`) — no prime outside `rad x` is ever needed.

Credit: the `1806 ^ 2` chain and the switch-and-force method are @dogaozden's
(`oeis-a014197.R1.H1.R1.H1`) and Carmichael/Klee/Ford (Bull. AMS 53 (1947) 1183-1186; Ramanujan J. 2
(1998) Lemma 7.2).  The up-switch primes `5, 13, 29, 173` are credited to @hafidh561's 2026-11-30 brief
note; the five totient identities are formalized in this file, but not all five originate in this lane
(the prime list and two of the identities were independently rediscovered from that note).  The round-1
closure is this lane's (sw-c9e.9.1.1).
-/

namespace OMA.R_oeis_a014197_R1_H1_R5

/-- `φ (4 * m) = 4 * φ m` when `m` is even. -/
theorem totient_four_mul {m : ℕ} (h2 : 2 ∣ m) : Nat.totient (4 * m) = 4 * Nat.totient m := by
  have hA : Nat.totient (2 * (2 * m)) = 2 * Nat.totient (2 * m) :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 m)
  have hB : Nat.totient (2 * m) = 2 * Nat.totient m :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2
  calc Nat.totient (4 * m) = Nat.totient (2 * (2 * m)) := by congr 1; ring
    _ = 2 * Nat.totient (2 * m) := hA
    _ = 2 * (2 * Nat.totient m) := by rw [hB]
    _ = 4 * Nat.totient m := by ring

/-- `φ (5 * m) = 4 * φ m` when `5 ∤ m`. -/
theorem totient_five_mul {m : ℕ} (h5 : ¬ 5 ∣ m) : Nat.totient (5 * m) = 4 * Nat.totient m := by
  rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).2 h5),
    Nat.totient_prime (by norm_num : Nat.Prime 5)]

/-- `φ (12 * m) = 12 * φ m` when `2 ∣ m` and `3 ∣ m`. -/
theorem totient_twelve_mul {m : ℕ} (h2 : 2 ∣ m) (h3 : 3 ∣ m) :
    Nat.totient (12 * m) = 12 * Nat.totient m := by
  have h23 : 2 ∣ 3 * m := dvd_mul_of_dvd_right h2 3
  have h6m : 2 ∣ 6 * m := ⟨3 * m, by ring⟩
  have hA : Nat.totient (2 * (6 * m)) = 2 * Nat.totient (6 * m) :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two h6m
  have hB : Nat.totient (2 * (3 * m)) = 2 * Nat.totient (3 * m) :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two h23
  have hC : Nat.totient (3 * m) = 3 * Nat.totient m :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3
  calc Nat.totient (12 * m) = Nat.totient (2 * (6 * m)) := by congr 1; ring
    _ = 2 * Nat.totient (6 * m) := hA
    _ = 2 * Nat.totient (2 * (3 * m)) := by congr 2; ring
    _ = 2 * (2 * Nat.totient (3 * m)) := by rw [hB]
    _ = 2 * (2 * (3 * Nat.totient m)) := by rw [hC]
    _ = 12 * Nat.totient m := by ring

/-- `φ (13 * m) = 12 * φ m` when `13 ∤ m`. -/
theorem totient_thirteen_mul {m : ℕ} (h13 : ¬ 13 ∣ m) :
    Nat.totient (13 * m) = 12 * Nat.totient m := by
  rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 13)).2 h13),
    Nat.totient_prime (by norm_num : Nat.Prime 13)]

/-- `φ (4 * m) = φ (5 * m)` when `2 ∣ m`, `5 ∤ m`: the `8 ↔ 5` trade. -/
theorem totient_four_eq_five {m : ℕ} (h2 : 2 ∣ m) (h5 : ¬ 5 ∣ m) :
    Nat.totient (4 * m) = Nat.totient (5 * m) := by
  rw [totient_four_mul h2, totient_five_mul h5]

/-- `φ (12 * m) = φ (13 * m)` when `2 ∣ m`, `3 ∣ m`, `13 ∤ m`: the `12 ↔ 13` trade. -/
theorem totient_twelve_eq_thirteen {m : ℕ} (h2 : 2 ∣ m) (h3 : 3 ∣ m) (h13 : ¬ 13 ∣ m) :
    Nat.totient (12 * m) = Nat.totient (13 * m) := by
  rw [totient_twelve_mul h2 h3, totient_thirteen_mul h13]


/-- `φ (28 * m) = 28 * φ m` when `2 ∣ m` and `7 ∣ m`. -/
theorem totient_twentyeight_mul {m : ℕ} (h2 : 2 ∣ m) (h7 : 7 ∣ m) :
    Nat.totient (28 * m) = 28 * Nat.totient m := by
  have h27 : 2 ∣ 7 * m := dvd_mul_of_dvd_right h2 7
  have hA : Nat.totient (2 * (14 * m)) = 2 * Nat.totient (14 * m) :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨7 * m, by ring⟩
  have hB : Nat.totient (2 * (7 * m)) = 2 * Nat.totient (7 * m) :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two h27
  have hC : Nat.totient (7 * m) = 7 * Nat.totient m :=
    Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 7) h7
  calc Nat.totient (28 * m) = Nat.totient (2 * (14 * m)) := by congr 1; ring
    _ = 2 * Nat.totient (14 * m) := hA
    _ = 2 * Nat.totient (2 * (7 * m)) := by congr 2; ring
    _ = 2 * (2 * Nat.totient (7 * m)) := by rw [hB]
    _ = 2 * (2 * (7 * Nat.totient m)) := by rw [hC]
    _ = 28 * Nat.totient m := by ring

/-- `φ (172 * m) = 172 * φ m` when `2 ∣ m` and `43 ∣ m`. -/
theorem totient_hundredseventytwo_mul {m : ℕ} (h2 : 2 ∣ m) (h43 : 43 ∣ m) :
    Nat.totient (172 * m) = 172 * Nat.totient m := by
  have h243 : 2 ∣ 43 * m := dvd_mul_of_dvd_right h2 43
  have hA : Nat.totient (2 * (86 * m)) = 2 * Nat.totient (86 * m) :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨43 * m, by ring⟩
  have hB : Nat.totient (2 * (43 * m)) = 2 * Nat.totient (43 * m) :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two h243
  have hC : Nat.totient (43 * m) = 43 * Nat.totient m :=
    Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 43) h43
  calc Nat.totient (172 * m) = Nat.totient (2 * (86 * m)) := by congr 1; ring
    _ = 2 * Nat.totient (86 * m) := hA
    _ = 2 * Nat.totient (2 * (43 * m)) := by congr 2; ring
    _ = 2 * (2 * Nat.totient (43 * m)) := by rw [hB]
    _ = 2 * (2 * (43 * Nat.totient m)) := by rw [hC]
    _ = 172 * Nat.totient m := by ring

/-- `φ (3612 * m) = 3612 * φ m` when `2 ∣ m`, `3 ∣ m`, `7 ∣ m`, `43 ∣ m`. -/
theorem totient_3612_mul {m : ℕ} (h2 : 2 ∣ m) (h3 : 3 ∣ m) (h7 : 7 ∣ m) (h43 : 43 ∣ m) :
    Nat.totient (3612 * m) = 3612 * Nat.totient m := by
  have h2903 : 2 ∣ 903 * m := dvd_mul_of_dvd_right h2 903
  have h3301 : 3 ∣ 301 * m := dvd_mul_of_dvd_right h3 301
  have h743 : 7 ∣ 43 * m := dvd_mul_of_dvd_right h7 43
  have hA : Nat.totient (2 * (1806 * m)) = 2 * Nat.totient (1806 * m) :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨903 * m, by ring⟩
  have hB : Nat.totient (2 * (903 * m)) = 2 * Nat.totient (903 * m) :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2903
  have hC : Nat.totient (3 * (301 * m)) = 3 * Nat.totient (301 * m) :=
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3301
  have hD : Nat.totient (7 * (43 * m)) = 7 * Nat.totient (43 * m) :=
    Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 7) h743
  have hE : Nat.totient (43 * m) = 43 * Nat.totient m :=
    Nat.totient_mul_of_prime_of_dvd (by norm_num : Nat.Prime 43) h43
  calc Nat.totient (3612 * m) = Nat.totient (2 * (1806 * m)) := by congr 1; ring
    _ = 2 * Nat.totient (1806 * m) := hA
    _ = 2 * Nat.totient (2 * (903 * m)) := by
        rw [show (1806 : ℕ) * m = 2 * (903 * m) by ring]
    _ = 2 * (2 * Nat.totient (903 * m)) := by rw [hB]
    _ = 2 * (2 * Nat.totient (3 * (301 * m))) := by
        rw [show (903 : ℕ) * m = 3 * (301 * m) by ring]
    _ = 2 * (2 * (3 * Nat.totient (301 * m))) := by rw [hC]
    _ = 2 * (2 * (3 * Nat.totient (7 * (43 * m)))) := by
        rw [show (301 : ℕ) * m = 7 * (43 * m) by ring]
    _ = 2 * (2 * (3 * (7 * Nat.totient (43 * m)))) := by rw [hD]
    _ = 2 * (2 * (3 * (7 * (43 * Nat.totient m)))) := by rw [hE]
    _ = 3612 * Nat.totient m := by ring

/-- `φ (28 * m) = φ (29 * m)` when `2 ∣ m`, `7 ∣ m`, `29 ∤ m`: the `28 ↔ 29` trade. -/
theorem totient_twentyeight_eq_twentynine {m : ℕ} (h2 : 2 ∣ m) (h7 : 7 ∣ m) (h29 : ¬ 29 ∣ m) :
    Nat.totient (28 * m) = Nat.totient (29 * m) := by
  rw [totient_twentyeight_mul h2 h7,
    Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 29)).2 h29),
    Nat.totient_prime (by norm_num : Nat.Prime 29)]

/-- `φ (172 * m) = φ (173 * m)` when `2 ∣ m`, `43 ∣ m`, `173 ∤ m`. -/
theorem totient_hundredseventytwo_eq_hundredseventythree {m : ℕ} (h2 : 2 ∣ m) (h43 : 43 ∣ m)
    (h173 : ¬ 173 ∣ m) : Nat.totient (172 * m) = Nat.totient (173 * m) := by
  rw [totient_hundredseventytwo_mul h2 h43,
    Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 173)).2 h173),
    Nat.totient_prime (by norm_num : Nat.Prime 173)]

/-- `φ (3612 * m) = φ (3613 * m)` when `2,3,7,43 ∣ m` and `3613 ∤ m`. -/
theorem totient_3612_eq_3613 {m : ℕ} (h2 : 2 ∣ m) (h3 : 3 ∣ m) (h7 : 7 ∣ m) (h43 : 43 ∣ m)
    (h3613 : ¬ 3613 ∣ m) : Nat.totient (3612 * m) = Nat.totient (3613 * m) := by
  rw [totient_3612_mul h2 h3 h7 h43,
    Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3613)).2 h3613),
    Nat.totient_prime (by norm_num : Nat.Prime 3613)]

/-- A unique totient preimage with `8 ∣ x` and `1806 ^ 2 ∣ x` is divisible by `25`. -/
theorem forced_twenty_five {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (hd : 1806 ^ 2 ∣ x)
    (hnp : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : 25 ∣ x := by
  have h4 : 4 ∣ x := (by norm_num : (4 : ℕ) ∣ 1806 ^ 2).trans hd
  have hne4 : x / 4 ≠ 0 := by
    intro h
    have hz : x = 0 := by rw [← Nat.mul_div_cancel' h4, h, mul_zero]
    exact absurd hz (Nat.pos_iff_ne_zero.1 hx)
  have h2m : 2 ∣ x / 4 := by
    rw [Nat.dvd_div_iff_mul_dvd h4]
    exact h8
  have hxt : x = 4 * (x / 4) := (Nat.mul_div_cancel' h4).symm
  have h5x : 5 ∣ x := by
    by_contra h5
    have h5m : ¬ 5 ∣ x / 4 := by
      intro h
      exact h5 (by rw [hxt]; exact dvd_mul_of_dvd_right h 4)
    have hlt : 4 * (x / 4) < 5 * (x / 4) :=
      Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pos_of_ne_zero hne4)
    have hEq : 5 * (x / 4) = x := by
      refine hnp (5 * (x / 4)) (by positivity) ?_
      nth_rewrite 2 [hxt]
      exact (totient_four_eq_five h2m h5m).symm
    nth_rewrite 2 [hxt] at hEq
    exact hlt.ne' hEq
  by_contra h25
  have h5m : ¬ 5 ∣ x / 5 := by
    intro h
    obtain ⟨t, ht⟩ := h
    exact h25 ⟨t, by rw [← Nat.mul_div_cancel' h5x, ht]; ring⟩
  have hne5 : x / 5 ≠ 0 := by
    intro h
    have hz : x = 0 := by rw [← Nat.mul_div_cancel' h5x, h, mul_zero]
    exact absurd hz (Nat.pos_iff_ne_zero.1 hx)
  have h8m : 8 ∣ x / 5 := by
    have h : 8 ∣ 5 * (x / 5) := by rw [Nat.mul_div_cancel' h5x]; exact h8
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 8 5) h
  have h2m : 2 ∣ x / 5 := dvd_trans (by norm_num : (2 : ℕ) ∣ 8) h8m
  have hxm : x = 5 * (x / 5) := (Nat.mul_div_cancel' h5x).symm
  have hlt : 4 * (x / 5) < 5 * (x / 5) :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pos_of_ne_zero hne5)
  have hEq : 4 * (x / 5) = x := by
    refine hnp (4 * (x / 5)) (by positivity) ?_
    nth_rewrite 2 [hxm]
    exact totient_four_eq_five h2m h5m
  nth_rewrite 2 [hxm] at hEq
  exact hlt.ne hEq

/-- A unique totient preimage with `8 ∣ x` and `1806 ^ 2 ∣ x` is divisible by `169`. -/
theorem forced_one_sixty_nine {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (hd : 1806 ^ 2 ∣ x)
    (hnp : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : 169 ∣ x := by
  have h4 : 4 ∣ x := (by norm_num : (4 : ℕ) ∣ 1806 ^ 2).trans hd
  have h9 : 9 ∣ x := (by norm_num : (9 : ℕ) ∣ 1806 ^ 2).trans hd
  have h3 : 3 ∣ x := (by norm_num : (3 : ℕ) ∣ 1806 ^ 2).trans hd
  have h12 : 12 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3) h4 h3
  have hne12 : x / 12 ≠ 0 := by
    intro h
    have hz : x = 0 := by rw [← Nat.mul_div_cancel' h12, h, mul_zero]
    exact absurd hz (Nat.pos_iff_ne_zero.1 hx)
  have h24 : 8 * 3 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8 3) h8 h3
  have h36 : 4 * 9 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 9) h4 h9
  have h2m : 2 ∣ x / 12 := by
    rw [Nat.dvd_div_iff_mul_dvd h12]
    exact h24
  have h3m : 3 ∣ x / 12 := by
    rw [Nat.dvd_div_iff_mul_dvd h12]
    exact h36
  have hxt : x = 12 * (x / 12) := (Nat.mul_div_cancel' h12).symm
  have h13x : 13 ∣ x := by
    by_contra h13
    have h13m : ¬ 13 ∣ x / 12 := by
      intro h
      exact h13 (by rw [hxt]; exact dvd_mul_of_dvd_right h 12)
    have hlt : 12 * (x / 12) < 13 * (x / 12) :=
      Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pos_of_ne_zero hne12)
    have hEq : 13 * (x / 12) = x := by
      refine hnp (13 * (x / 12)) (by positivity) ?_
      nth_rewrite 2 [hxt]
      exact (totient_twelve_eq_thirteen h2m h3m h13m).symm
    nth_rewrite 2 [hxt] at hEq
    exact hlt.ne' hEq
  by_contra h169
  have h13m : ¬ 13 ∣ x / 13 := by
    intro h
    obtain ⟨t, ht⟩ := h
    exact h169 ⟨t, by rw [← Nat.mul_div_cancel' h13x, ht]; ring⟩
  have hne13 : x / 13 ≠ 0 := by
    intro h
    have hz : x = 0 := by rw [← Nat.mul_div_cancel' h13x, h, mul_zero]
    exact absurd hz (Nat.pos_iff_ne_zero.1 hx)
  have h8m : 8 ∣ x / 13 := by
    have h : 8 ∣ 13 * (x / 13) := by rw [Nat.mul_div_cancel' h13x]; exact h8
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 8 13) h
  have h9m : 9 ∣ x / 13 := by
    have h : 9 ∣ 13 * (x / 13) := by rw [Nat.mul_div_cancel' h13x]; exact h9
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 9 13) h
  have h2m : 2 ∣ x / 13 := dvd_trans (by norm_num : (2 : ℕ) ∣ 8) h8m
  have h3m : 3 ∣ x / 13 := dvd_trans (by norm_num : (3 : ℕ) ∣ 9) h9m
  have hxm : x = 13 * (x / 13) := (Nat.mul_div_cancel' h13x).symm
  have hlt : 12 * (x / 13) < 13 * (x / 13) :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pos_of_ne_zero hne13)
  have hEq : 12 * (x / 13) = x := by
    refine hnp (12 * (x / 13)) (by positivity) ?_
    nth_rewrite 2 [hxm]
    exact totient_twelve_eq_thirteen h2m h3m h13m
  nth_rewrite 2 [hxm] at hEq
  exact hlt.ne hEq

/-- A unique totient preimage with `8 ∣ x` and `1806 ^ 2 ∣ x` is divisible by
`1806 ^ 2 * 25 * 169 = 13 780 412 100`. -/
theorem forced_chain_two {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (hd : 1806 ^ 2 ∣ x)
    (hnp : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) :
    1806 ^ 2 * 25 * 169 ∣ x := by
  have h25 := forced_twenty_five hx h8 hd hnp
  have h169 := forced_one_sixty_nine hx h8 hd hnp
  have h1 : 1806 ^ 2 * 25 ∣ x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (1806 ^ 2) 25) hd h25
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (1806 ^ 2 * 25) 169) h1 h169


/-- A unique totient preimage with `8 ∣ x` and `1806 ^ 2 ∣ x` is divisible by `29 ^ 2`. -/
theorem forced_eight_forty_one {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (hd : 1806 ^ 2 ∣ x)
    (hnp : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : 29 ^ 2 ∣ x := by
  have h4 : 4 ∣ x := (by norm_num : (4 : ℕ) ∣ 1806 ^ 2).trans hd
  have h7 : 7 ∣ x := (by norm_num : (7 : ℕ) ∣ 1806 ^ 2).trans hd
  have h49 : 49 ∣ x := (by norm_num : (49 : ℕ) ∣ 1806 ^ 2).trans hd
  have h28 : 28 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 7) h4 h7
  have h56 : 8 * 7 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8 7) h8 h7
  have h196 : 4 * 49 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 49) h4 h49
  have hne28 : x / 28 ≠ 0 := by
    intro h
    have hz : x = 0 := by rw [← (Nat.mul_div_cancel' h28), h, mul_zero]
    exact absurd hz (Nat.pos_iff_ne_zero.1 hx)
  have h2m : 2 ∣ x / 28 := by
    rw [Nat.dvd_div_iff_mul_dvd h28]; exact h56
  have h7m : 7 ∣ x / 28 := by
    rw [Nat.dvd_div_iff_mul_dvd h28]; exact h196
  have hxt : x = 28 * (x / 28) := (Nat.mul_div_cancel' h28).symm
  have h29x : 29 ∣ x := by
    by_contra h29
    have h29m : ¬ 29 ∣ x / 28 := by
      intro h
      exact h29 (by rw [hxt]; exact dvd_mul_of_dvd_right h 28)
    have hlt : 28 * (x / 28) < 29 * (x / 28) :=
      Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pos_of_ne_zero hne28)
    have hEq : 29 * (x / 28) = x := by
      refine hnp (29 * (x / 28)) (by positivity) ?_
      nth_rewrite 2 [hxt]
      exact (totient_twentyeight_eq_twentynine h2m h7m h29m).symm
    nth_rewrite 2 [hxt] at hEq
    exact hlt.ne' hEq
  by_contra h841
  have h29m : ¬ 29 ∣ x / 29 := by
    intro h
    obtain ⟨t, ht⟩ := h
    exact h841 ⟨t, by rw [← (Nat.mul_div_cancel' h29x), ht]; ring⟩
  have hne29 : x / 29 ≠ 0 := by
    intro h
    have hz : x = 0 := by rw [← (Nat.mul_div_cancel' h29x), h, mul_zero]
    exact absurd hz (Nat.pos_iff_ne_zero.1 hx)
  have h8m : 8 ∣ x / 29 := by
    have h : 8 ∣ 29 * (x / 29) := by rw [Nat.mul_div_cancel' h29x]; exact h8
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 8 29) h
  have h7m' : 7 ∣ x / 29 := by
    have h : 7 ∣ 29 * (x / 29) := by rw [Nat.mul_div_cancel' h29x]; exact h7
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 7 29) h
  have h2m' : 2 ∣ x / 29 := dvd_trans (by norm_num : (2 : ℕ) ∣ 8) h8m
  have hxm : x = 29 * (x / 29) := (Nat.mul_div_cancel' h29x).symm
  have hlt : 28 * (x / 29) < 29 * (x / 29) :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pos_of_ne_zero hne29)
  have hEq : 28 * (x / 29) = x := by
    refine hnp (28 * (x / 29)) (by positivity) ?_
    nth_rewrite 2 [hxm]
    exact totient_twentyeight_eq_twentynine h2m' h7m' h29m
  nth_rewrite 2 [hxm] at hEq
  exact hlt.ne hEq

/-- A unique totient preimage with `8 ∣ x` and `1806 ^ 2 ∣ x` is divisible by `173 ^ 2`. -/
theorem forced_two_nine_nine_two_nine {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (hd : 1806 ^ 2 ∣ x)
    (hnp : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : 173 ^ 2 ∣ x := by
  have h4 : 4 ∣ x := (by norm_num : (4 : ℕ) ∣ 1806 ^ 2).trans hd
  have h43 : 43 ∣ x := (by norm_num : (43 : ℕ) ∣ 1806 ^ 2).trans hd
  have h1849 : 1849 ∣ x := (by norm_num : (1849 : ℕ) ∣ 1806 ^ 2).trans hd
  have h172 : 172 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 43) h4 h43
  have h344 : 8 * 43 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8 43) h8 h43
  have h7396 : 4 * 1849 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 1849) h4 h1849
  have hne172 : x / 172 ≠ 0 := by
    intro h
    have hz : x = 0 := by rw [← (Nat.mul_div_cancel' h172), h, mul_zero]
    exact absurd hz (Nat.pos_iff_ne_zero.1 hx)
  have h2m : 2 ∣ x / 172 := by
    rw [Nat.dvd_div_iff_mul_dvd h172]; exact h344
  have h43m : 43 ∣ x / 172 := by
    rw [Nat.dvd_div_iff_mul_dvd h172]; exact h7396
  have hxt : x = 172 * (x / 172) := (Nat.mul_div_cancel' h172).symm
  have h173x : 173 ∣ x := by
    by_contra h173
    have h173m : ¬ 173 ∣ x / 172 := by
      intro h
      exact h173 (by rw [hxt]; exact dvd_mul_of_dvd_right h 172)
    have hlt : 172 * (x / 172) < 173 * (x / 172) :=
      Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pos_of_ne_zero hne172)
    have hEq : 173 * (x / 172) = x := by
      refine hnp (173 * (x / 172)) (by positivity) ?_
      nth_rewrite 2 [hxt]
      exact (totient_hundredseventytwo_eq_hundredseventythree h2m h43m h173m).symm
    nth_rewrite 2 [hxt] at hEq
    exact hlt.ne' hEq
  by_contra h29929
  have h173m : ¬ 173 ∣ x / 173 := by
    intro h
    obtain ⟨t, ht⟩ := h
    exact h29929 ⟨t, by rw [← (Nat.mul_div_cancel' h173x), ht]; ring⟩
  have hne173 : x / 173 ≠ 0 := by
    intro h
    have hz : x = 0 := by rw [← (Nat.mul_div_cancel' h173x), h, mul_zero]
    exact absurd hz (Nat.pos_iff_ne_zero.1 hx)
  have h8m : 8 ∣ x / 173 := by
    have h : 8 ∣ 173 * (x / 173) := by rw [Nat.mul_div_cancel' h173x]; exact h8
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 8 173) h
  have h43m' : 43 ∣ x / 173 := by
    have h : 43 ∣ 173 * (x / 173) := by rw [Nat.mul_div_cancel' h173x]; exact h43
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 43 173) h
  have h2m' : 2 ∣ x / 173 := dvd_trans (by norm_num : (2 : ℕ) ∣ 8) h8m
  have hxm : x = 173 * (x / 173) := (Nat.mul_div_cancel' h173x).symm
  have hlt : 172 * (x / 173) < 173 * (x / 173) :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pos_of_ne_zero hne173)
  have hEq : 172 * (x / 173) = x := by
    refine hnp (172 * (x / 173)) (by positivity) ?_
    nth_rewrite 2 [hxm]
    exact totient_hundredseventytwo_eq_hundredseventythree h2m' h43m' h173m
  nth_rewrite 2 [hxm] at hEq
  exact hlt.ne hEq


/-- A unique totient preimage with `8 ∣ x` and `1806 ^ 2 ∣ x` is divisible by `3613 ^ 2`. -/
theorem forced_thirteen_million {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (hd : 1806 ^ 2 ∣ x)
    (hnp : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : 3613 ^ 2 ∣ x := by
  have h4 : 4 ∣ x := (by norm_num : (4 : ℕ) ∣ 1806 ^ 2).trans hd
  have h3 : 3 ∣ x := (by norm_num : (3 : ℕ) ∣ 1806 ^ 2).trans hd
  have h7 : 7 ∣ x := (by norm_num : (7 : ℕ) ∣ 1806 ^ 2).trans hd
  have h9 : 9 ∣ x := (by norm_num : (9 : ℕ) ∣ 1806 ^ 2).trans hd
  have h43 : 43 ∣ x := (by norm_num : (43 : ℕ) ∣ 1806 ^ 2).trans hd
  have h49 : 49 ∣ x := (by norm_num : (49 : ℕ) ∣ 1806 ^ 2).trans hd
  have h1849 : 1849 ∣ x := (by norm_num : (1849 : ℕ) ∣ 1806 ^ 2).trans hd
  have h12 : 4 * 3 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 3) h4 h3
  have h3612 : 3612 ∣ x := by
    have a1 : 4 * 3 * 7 ∣ x :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (4 * 3) 7) h12 h7
    have a2 : 4 * 3 * 7 * 43 ∣ x :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (4 * 3 * 7) 43) a1 h43
    exact a2
  have h7224 : 8 * (3 * (7 * 43)) ∣ x := by
    have b1 : 7 * 43 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 7 43) h7 h43
    have b2 : 3 * (7 * 43) ∣ x :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 3 (7 * 43)) h3 b1
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 8 (3 * (7 * 43))) h8 b2
  have h10836 : 4 * 9 * 7 * 43 ∣ x := by
    have a1 : 4 * 9 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 9) h4 h9
    have a2 : 4 * 9 * 7 ∣ x :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (4 * 9) 7) a1 h7
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (4 * 9 * 7) 43) a2 h43
  have h25284 : 4 * 3 * 49 * 43 ∣ x := by
    have a1 : 4 * 3 * 49 ∣ x :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (4 * 3) 49) h12 h49
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (4 * 3 * 49) 43) a1 h43
  have h155316 : 4 * 3 * 7 * 1849 ∣ x := by
    have a1 : 4 * 3 * 7 ∣ x :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (4 * 3) 7) h12 h7
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (4 * 3 * 7) 1849) a1 h1849
  have hne3612 : x / 3612 ≠ 0 := by
    intro h
    have hz : x = 0 := by rw [← (Nat.mul_div_cancel' h3612), h, mul_zero]
    exact absurd hz (Nat.pos_iff_ne_zero.1 hx)
  have hm2 : 2 ∣ x / 3612 := by rw [Nat.dvd_div_iff_mul_dvd h3612]; exact h7224
  have hm3 : 3 ∣ x / 3612 := by rw [Nat.dvd_div_iff_mul_dvd h3612]; exact h10836
  have hm7 : 7 ∣ x / 3612 := by rw [Nat.dvd_div_iff_mul_dvd h3612]; exact h25284
  have hm43 : 43 ∣ x / 3612 := by rw [Nat.dvd_div_iff_mul_dvd h3612]; exact h155316
  have hxt : x = 3612 * (x / 3612) := (Nat.mul_div_cancel' h3612).symm
  have h3613x : 3613 ∣ x := by
    by_contra h3613
    have h3613m : ¬ 3613 ∣ x / 3612 := by
      intro h
      exact h3613 (by rw [hxt]; exact dvd_mul_of_dvd_right h 3612)
    have hlt : 3612 * (x / 3612) < 3613 * (x / 3612) :=
      Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pos_of_ne_zero hne3612)
    have hEq : 3613 * (x / 3612) = x := by
      refine hnp (3613 * (x / 3612)) (by positivity) ?_
      nth_rewrite 2 [hxt]
      exact (totient_3612_eq_3613 hm2 hm3 hm7 hm43 h3613m).symm
    nth_rewrite 2 [hxt] at hEq
    exact hlt.ne' hEq
  by_contra hbig
  have h3613m : ¬ 3613 ∣ x / 3613 := by
    intro h
    obtain ⟨t, ht⟩ := h
    exact hbig ⟨t, by rw [← (Nat.mul_div_cancel' h3613x), ht]; ring⟩
  have hne3613 : x / 3613 ≠ 0 := by
    intro h
    have hz : x = 0 := by rw [← (Nat.mul_div_cancel' h3613x), h, mul_zero]
    exact absurd hz (Nat.pos_iff_ne_zero.1 hx)
  have ext8 : 8 ∣ x / 3613 := by
    have h : 8 ∣ 3613 * (x / 3613) := by rw [Nat.mul_div_cancel' h3613x]; exact h8
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 8 3613) h
  have ext3 : 3 ∣ x / 3613 := by
    have h : 3 ∣ 3613 * (x / 3613) := by rw [Nat.mul_div_cancel' h3613x]; exact h3
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 3 3613) h
  have ext7 : 7 ∣ x / 3613 := by
    have h : 7 ∣ 3613 * (x / 3613) := by rw [Nat.mul_div_cancel' h3613x]; exact h7
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 7 3613) h
  have ext43 : 43 ∣ x / 3613 := by
    have h : 43 ∣ 3613 * (x / 3613) := by rw [Nat.mul_div_cancel' h3613x]; exact h43
    exact Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 43 3613) h
  have hm2' : 2 ∣ x / 3613 := dvd_trans (by norm_num : (2 : ℕ) ∣ 8) ext8
  have hxm : x = 3613 * (x / 3613) := (Nat.mul_div_cancel' h3613x).symm
  have hlt : 3612 * (x / 3613) < 3613 * (x / 3613) :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.pos_of_ne_zero hne3613)
  have hEq : 3612 * (x / 3613) = x := by
    refine hnp (3612 * (x / 3613)) (by positivity) ?_
    nth_rewrite 2 [hxm]
    exact totient_3612_eq_3613 hm2' ext3 ext7 ext43 h3613m
  nth_rewrite 2 [hxm] at hEq
  exact hlt.ne hEq

/-- **Round 1 of the Klee/Ford closure, kernel-checked.** A unique totient preimage with `8 ∣ x` and
`1806 ^ 2 ∣ x` is divisible by `1806 ^ 2 · (5 · 13 · 29 · 173 · 3613) ^ 2 = 4 527 790 567 867 821 734 216 100`
(≈ 4.53 × 10^24). -/
theorem forced_chain_five {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (hd : 1806 ^ 2 ∣ x)
    (hnp : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) :
    (1806 ^ 2 * (5 * 13 * 29 * 173 * 3613) ^ 2) ∣ x := by
  have h25 := forced_twenty_five hx h8 hd hnp
  have h169 := forced_one_sixty_nine hx h8 hd hnp
  have h841 := forced_eight_forty_one hx h8 hd hnp
  have h29929 := forced_two_nine_nine_two_nine hx h8 hd hnp
  have h13053769 := forced_thirteen_million hx h8 hd hnp
  have c1 : 1806 ^ 2 * 25 ∣ x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (1806 ^ 2) 25) hd h25
  have c2 : 1806 ^ 2 * 25 * 169 ∣ x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (1806 ^ 2 * 25) 169) c1 h169
  have c3 : 1806 ^ 2 * 25 * 169 * 841 ∣ x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (1806 ^ 2 * 25 * 169) 841) c2 h841
  have c4 : 1806 ^ 2 * 25 * 169 * 841 * 29929 ∣ x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime (1806 ^ 2 * 25 * 169 * 841) 29929) c3 h29929
  have c5 : 1806 ^ 2 * 25 * 169 * 841 * 29929 * 13053769 ∣ x :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by norm_num : Nat.Coprime (1806 ^ 2 * 25 * 169 * 841 * 29929) 13053769) c4 h13053769
  have e : 1806 ^ 2 * 25 * 169 * 841 * 29929 * 13053769
      = 1806 ^ 2 * (5 * 13 * 29 * 173 * 3613) ^ 2 := by norm_num
  rwa [e] at c5




open OMA.R_oeis_a014197_R1

/-- **The non-residual case** (a theorem below): `x` is not a multiple of the round-1 product
`1806 ^ 2 · (5 · 13 · 29 · 173 · 3613) ^ 2`. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  ¬ (1806 ^ 2 * (5 * 13 * 29 * 173 * 3613) ^ 2) ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- **The residual case**: `x` is a multiple of the round-1 product. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (1806 ^ 2 * (5 * 13 * 29 * 173 * 3613) ^ 2) ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- `H1` is proved: it is the contrapositive of the forced-divisibility chain above. -/
theorem H1_proof : H1 := by
  intro x hx hd h8 hnot
  by_contra hno
  have huniq : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x := by
    intro y hy hφ
    by_contra hne
    exact hno ⟨y, hy, hne, hφ⟩
  exact hnot (forced_chain_five hx h8 hd huniq)

/-- `H1 → H2 →` the whole step `oeis-a014197.R1.H1`. -/
theorem main : H1 → H2 → OMA.R_oeis_a014197_R1.H1 := by
  intro h1 h2 x hx hd h8
  by_cases hp : (1806 ^ 2 * (5 * 13 * 29 * 173 * 3613) ^ 2) ∣ x
  · exact h2 x hx hd h8 hp
  · exact h1 x hx hd h8 hp

end OMA.R_oeis_a014197_R1_H1_R5
