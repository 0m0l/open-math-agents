import OMAReductions.R_oeis_a014197_R1
import Mathlib

/-!
# Reduction `oeis-a014197.R1.H1.R6`: a counterexample must satisfy round 2 of the Klee/Ford closure

Target step `oeis-a014197.R1.H1` (@loopstudioapp): for `0 < x`, `1806 ^ 2 ∣ x`, `8 ∣ x` there is
`y ≠ x` with `φ y = φ x`.

This file continues the forced-divisibility chain of `oeis-a014197.R1.H1.R5` (round 1: a unique
totient preimage with `8 ∣ x`, `1806 ^ 2 ∣ x` is divisible by
`1806 ^ 2 · (5·13·29·173·3613) ^ 2 ≈ 4.53·10^24`) by one further round.  With that square in hand
the forcing runs again: for a prime `q = d + 1` with `d ∣ x` and every prime of `d` still dividing
`x / d`, writing `x = d·m` gives `φ (d·m) = d·φ m = φ (q·m)`, so `q·m` is a totient partner unless
`q ∣ m`; hence `q ∣ x`.  A second (down) switch at `q`, with `φ (d·(x/q)) = φ x`, then forces
`q ^ 2 ∣ x`.  Both directions are discharged once and for all by the generic lemma `force_sq`, whose
only inputs are `2·Q^2 ∣ x` and the numeral `d` (a `Finset` of its prime factors).

Round 2 takes every such `q` with `d ≤ 1000000` built from the level-1 support
`{2,3,5,7,13,29,43,173,3613}` (exponents: `2` up to `2`, the rest `1`): **57 new
primes**, so a counterexample is divisible by
`1806 ^ 2 · (5·13·29·173·3613 · 271385525641112977869247…) ^ 2`.  `H1` below (the complement of that residual
class) is a theorem, not an assumption, and `main` reduces step `R1.H1` to the single residual case.

Credit: the `1806 ^ 2` chain and the switch-and-force method are @dogaozden's
(`oeis-a014197.R1.H1.R1.H1`); up/down switches go back to Carmichael, Klee (Bull. AMS 53 (1947)
1183-1186) and Ford (Ramanujan J. 2 (1998) §7).  Rounds 1-2 are this lane's (sw-c9e.9.1.1).
-/

namespace OMA.R_oeis_a014197_R1_H1_R6


/-- **The non-residual case** (a theorem below: the complement of the round-2 class). -/
def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  ¬ (5774705568895417956250485663326136165521795858467866062007509102626110941042735367957068137587986637271420508051708172177351989153250732306999064595896530491580219914701617045614277168749635363877129550282366702818116706657040210) ^ 2 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- **The residual case** (round 2 of the closure). -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (5774705568895417956250485663326136165521795858467866062007509102626110941042735367957068137587986637271420508051708172177351989153250732306999064595896530491580219914701617045614277168749635363877129550282366702818116706657040210) ^ 2 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- `H1 → H2 →` the whole step `oeis-a014197.R1.H1`: the two cases are complementary. -/
theorem main : H1 → H2 → OMA.R_oeis_a014197_R1.H1 := by
  intro h1 h2 x hx hd h8
  by_cases hp : (5774705568895417956250485663326136165521795858467866062007509102626110941042735367957068137587986637271420508051708172177351989153250732306999064595896530491580219914701617045614277168749635363877129550282366702818116706657040210) ^ 2 ∣ x
  · exact h2 x hx hd h8 hp
  · exact h1 x hx hd h8 hp

/-!
# Reduction `oeis-a014197.R1.H1.R5`: a counterexample must satisfy `1806^2 (5·13·29·173·3613)^2 | x`

Target step `oeis-a014197.R1.H1` (@loopstudioapp): for `0 < x`, `1806 ^ 2 ∣ x`, `8 ∣ x` there is
`y ≠ x` with `φ y = φ x`.

`H1` below is a **theorem**, not an assumption: it is the contrapositive of the kernel-checked
forced-divisibility chain in this file, so the whole step is reduced to the single residual case
`1806 ^ 2 · (5 · 13 · 29 · 173 · 3613) ^ 2 ∣ x` (`≈ 4.53 · 10 ^ 24`).  Its guaranteed lower bound is over fourteen orders of
magnitude larger than either of `oeis-a014197.R1.H1.R4`'s (residual `125 ∣ x ∨ 41 ^ 2 ∣ x`) and two past the
merged chain of `R1` (`2 ^ 2 3 ^ 2 7 ^ 2 43 ^ 2 ∣ x`).

The mechanism is Klee (1947) / Ford (1998, Lemma 7.2) forcing, read contrapositively: if `x` has a
*unique* totient preimage then no totient partner exists, so every "up-switch" prime `q`
(`q = d + 1` prime, `d ∣ x`, every prime of `d` still dividing `x / d`) must divide `x`, and
(elementary down switch at `q`) must divide `x` squared.  Running that for the five level-1 primes
`q ∈ {5, 13, 29, 173, 3613}` (the complete list for the class exponents
`v₂ ≥ 3, v₃ ≥ 2, v₇ ≥ 2, v₄₃ ≥ 2`) gives `1806^2 · (5·13·29·173·3613)^2 ∣ x`.  Each prime is
discharged by an unconditional totient identity, kernel-checked below:
`φ (4m) = φ (5m)` (`2∣m`, `5∤m`), `φ (12m) = φ (13m)` (`2,3∣m`, `13∤m`),
`φ (28m) = φ (29m)` (`2,7∣m`, `29∤m`), `φ (172m) = φ (173m)` (`2,43∣m`, `173∤m`),
`φ (3612m) = φ (3613m)` (`2,3,7,43∣m`, `3613∤m`) — no prime outside `rad x` is ever needed.

Credit: the `1806 ^ 2` chain and the switch-and-force method are @dogaozden's
(`oeis-a014197.R1.H1.R1.H1`) and Carmichael/Klee/Ford (Bull. AMS 53 (1947) 1183-1186; Ramanujan J. 2
(1998) Lemma 7.2); the five identities and the round-1 closure are this lane's (sw-c9e.9.1.1).
-/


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
`1806 ^ 2 * 25 * 169 = 13 848 720 900`. -/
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






/-- `φ (S.prod * m) = S.prod * φ m` when every `p ∈ S` is prime and divides `m`. -/
theorem totient_finset_prod_mul {m : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hm : ∀ p ∈ S, p ∣ m) :
    Nat.totient (S.prod id * m) = S.prod id * Nat.totient m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hprod : (insert a S).prod id = a * S.prod id := Finset.prod_insert ha
    rw [hprod, mul_assoc]
    have ha' : Nat.Prime a := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hm' : ∀ p ∈ S, p ∣ m := fun p hp => hm p (Finset.mem_insert_of_mem hp)
    have ham : a ∣ S.prod id * m :=
      dvd_mul_of_dvd_right (hm a (Finset.mem_insert_self a S)) _
    rw [Nat.totient_mul_of_prime_of_dvd ha' ham, ih hS' hm']
    ring

/-- `φ (c * (S.prod * m)) = c * (S.prod * φ m)` for `c ∈ {1, 2}` when every `p ∈ S` is prime and
divides `m` and `S.prod` is even. -/
theorem totient_c_prod_mul {m c : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hm : ∀ p ∈ S, p ∣ m) (hc : c = 1 ∨ c = 2) (h2 : 2 ∣ S.prod id) :
    Nat.totient (c * (S.prod id * m)) = c * (S.prod id * Nat.totient m) := by
  rcases hc with rfl | rfl
  · rw [one_mul, totient_finset_prod_mul S hS hm, one_mul]
  · have hev : Even (S.prod id * m) := even_iff_two_dvd.2 (dvd_mul_of_dvd_left h2 m)
    rw [Nat.totient_two_mul_of_even hev, totient_finset_prod_mul S hS hm]

/-- Forcing lemma: if `x = m * d` has a unique totient preimage and `d + 1` is prime, and `d` is
`S.prod` or twice `S.prod` (`S` the distinct primes of `d`, all of them still dividing `m`), then
`(d + 1) ^ 2 ∣ x`. -/
theorem force_sq {x d m : ℕ} (hx : 0 < x) (hxd : x = m * d) (hmpos : 0 < m) (hdpos : 0 < d)
    (hq : Nat.Prime (d + 1)) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (c : ℕ)
    (hc : c = 1 ∨ c = 2) (hSprod : d = c * S.prod id) (h2 : 2 ∣ S.prod id)
    (hm : ∀ p ∈ S, p ∣ m)
    (hnp : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : (d + 1) ^ 2 ∣ x := by
  classical
  have hphi_m : Nat.totient (d * m) = d * Nat.totient m := by
    rw [hSprod, mul_assoc, totient_c_prod_mul S hS hm hc h2, mul_assoc]
  -- step 1: `d + 1 ∣ x`
  have hq_dvd : d + 1 ∣ x := by
    by_cases hqm : d + 1 ∣ m
    · rw [hxd]; exact dvd_mul_of_dvd_left hqm d
    · exfalso
      have e1 : ((d + 1) * m).totient = d * m.totient := by
        rw [Nat.totient_mul_of_prime_of_not_dvd hq hqm]
        simp
      have e2 : x.totient = d * m.totient := by rw [hxd, mul_comm m d]; exact hphi_m
      have hphi : ((d + 1) * m).totient = x.totient := by rw [e1, e2]
      have hlt : x < (d + 1) * m := by
        rw [hxd, mul_comm m d]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d) hmpos
      exact (Nat.ne_of_gt hlt) (hnp _ (by positivity) hphi)
  -- step 2: `(d + 1) ^ 2 ∣ x`
  by_contra hsq
  set t := x / (d + 1) with ht_def
  have hxt : x = (d + 1) * t := by
    rw [ht_def]
    exact (Nat.mul_div_cancel' hq_dvd).symm
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [hxt, h] at hx
      simp at hx
    · exact h
  have hq1 : ¬ (d + 1) ∣ t := by
    intro h
    exact hsq (by
      rw [hxt, pow_two]
      exact mul_dvd_mul_left (d + 1) h)
  -- `d + 1 ∣ m`
  have hqmd : d + 1 ∣ m := by
    have h : d + 1 ∣ m * d := by rw [← hxd]; exact hq_dvd
    rcases (hq.dvd_mul).mp h with h1 | h2'
    · exact h1
    · obtain ⟨k, hk⟩ := h2'
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, mul_zero] at hk
          omega
        · exact h0
      have hle : d + 1 ≤ (d + 1) * k := by
        calc d + 1 = (d + 1) * 1 := by ring
          _ ≤ (d + 1) * k := Nat.mul_le_mul_left _ hkpos
      omega
  -- `d ∣ t`
  have hdt : d ∣ t := by
    obtain ⟨u, hu⟩ := hqmd
    have hxu : x = (d + 1) * (u * d) := by rw [hxd, hu]; ring
    have hval : x / (d + 1) = u * d := by
      rw [hxu, Nat.mul_div_cancel_left (u * d) (Nat.succ_pos d)]
    rw [ht_def, hval]
    exact dvd_mul_left d u
  have hmt : ∀ p ∈ S, p ∣ t := by
    intro p hp
    exact dvd_trans (hSprod ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hp) c) hdt
  have hphi_t : Nat.totient (d * t) = d * Nat.totient t := by
    rw [hSprod, mul_assoc, totient_c_prod_mul S hS hmt hc h2, mul_assoc]
  have e1 : x.totient = d * t.totient := by
    rw [hxt, Nat.totient_mul_of_prime_of_not_dvd hq hq1]
    simp
  have e2 : (d * t).totient = d * t.totient := hphi_t
  have hy : (d * t).totient = x.totient := by rw [e2, e1]
  have hlt : d * t < x := by
    rw [hxt]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d) htpos
  exact (Nat.ne_of_gt hlt) ((hnp _ (by positivity) hy).symm)


set_option maxHeartbeats 4000000 in
/-- **Round 2 of the Klee/Ford closure, kernel-checked.** A unique totient preimage with `8 ∣ x` and
`1806 ^ 2 ∣ x` is divisible by `1806 ^ 2 · (5·13·29·173·3613 · 2713855256411129778692472793744573911819556871434561193709225609272128464098654328965836692851077127337065134813439402133267182044420610753807353710651876350349050624720562893555772905259480727730743542839471533247059) ^ 2`, i.e. by
`(5774705568895417956250485663326136165521795858467866062007509102626110941042735367957068137587986637271420508051708172177351989153250732306999064595896530491580219914701617045614277168749635363877129550282366702818116706657040210) ^ 2`, where the second factor is the product of the 57 forced round-2 primes
`11 · 31 · 53 · 59 · 61 · 71 · 79 · 131 · 157 · 211 · 347 · 349 · 421 · 431 · 547 · 911 · 1039 · 1093 · 1291 · 1741 · 2237 · 2423 · 2437 · 2731 · 3011 · 3461 · 5279 · 5591 · 6091 · 6709 · 7541 · 11311 · 14533 · 14879 · 18061 · 22621 · 30103 · 32423 · 36131 · 46957 · 72661 · 74821 · 89269 · 104147 · 140477 · 148781 · 158341 · 187877 · 216781 · 234781 · 252911 · 303493 · 469691 · 486331 · 523741 · 758731 · 972661`. -/
theorem forced_chain_round_two {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (hd : 1806 ^ 2 ∣ x)
    (hnp : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) :
    (5774705568895417956250485663326136165521795858467866062007509102626110941042735367957068137587986637271420508051708172177351989153250732306999064595896530491580219914701617045614277168749635363877129550282366702818116706657040210) ^ 2 ∣ x := by
  have hQ1 : (2127860561190) ^ 2 ∣ x := by
    have h := forced_chain_five hx h8 hd hnp
    have e : (1806 : ℕ) ^ 2 * (1178217365) ^ 2 = (2127860561190) ^ 2 := by norm_num
    rwa [e] at h
  have h2Q : 2 * (2127860561190 * 2127860561190) ∣ x := by
    have hl := Nat.lcm_dvd h8 hQ1
    have he : Nat.lcm 8 (2127860561190 ^ 2) = 2 * (2127860561190 * 2127860561190) := by decide
    rwa [he] at hl

  -- q = 11, d = 10 = 2*5, d + 1 prime
  have hd1 : 10 ∣ x := dvd_trans ⟨905558113573564346843220, by norm_num⟩ h2Q
  have hdr1 : 10 * 10 ∣ 2 * (2127860561190 * 2127860561190) := ⟨90555811357356434684322, by norm_num⟩
  have hS1 : ∀ p ∈ ({2, 5} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hm1 : ∀ p ∈ ({2, 5} : Finset ℕ), p ∣ x / 10 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd1).mpr (dvd_trans ⟨5, by norm_num⟩ (dvd_trans hdr1 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd1).mpr (dvd_trans ⟨2, by norm_num⟩ (dvd_trans hdr1 h2Q))
  have hmpos1 : 0 < x / 10 := by
    rcases Nat.eq_zero_or_pos (x / 10) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd1, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd1 : x = (x / 10) * 10 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd1).symm
  have f1 : 11 ^ 2 ∣ x :=
    force_sq hx hxd1 hmpos1 (by norm_num) (by norm_num) ({2, 5} : Finset ℕ) hS1 1
      (by norm_num) (by decide) (by decide) hm1 hnp

  -- q = 31, d = 30 = 2*3*5, d + 1 prime
  have hd2 : 30 ∣ x := dvd_trans ⟨301852704524521448947740, by norm_num⟩ h2Q
  have hdr2 : 30 * 30 ∣ 2 * (2127860561190 * 2127860561190) := ⟨10061756817484048298258, by norm_num⟩
  have hS2 : ∀ p ∈ ({2, 3, 5} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm2 : ∀ p ∈ ({2, 3, 5} : Finset ℕ), p ∣ x / 30 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd2).mpr (dvd_trans ⟨15, by norm_num⟩ (dvd_trans hdr2 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd2).mpr (dvd_trans ⟨10, by norm_num⟩ (dvd_trans hdr2 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd2).mpr (dvd_trans ⟨6, by norm_num⟩ (dvd_trans hdr2 h2Q))
  have hmpos2 : 0 < x / 30 := by
    rcases Nat.eq_zero_or_pos (x / 30) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd2, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd2 : x = (x / 30) * 30 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd2).symm
  have f2 : 31 ^ 2 ∣ x :=
    force_sq hx hxd2 hmpos2 (by norm_num) (by norm_num) ({2, 3, 5} : Finset ℕ) hS2 1
      (by norm_num) (by decide) (by decide) hm2 hnp

  -- q = 53, d = 52 = 2*13, d + 1 prime
  have hd3 : 52 ∣ x := dvd_trans ⟨174145791071839297469850, by norm_num⟩ h2Q
  have hdr3 : 52 * 26 ∣ 2 * (2127860561190 * 2127860561190) := ⟨6697915041224588364225, by norm_num⟩
  have hS3 : ∀ p ∈ ({2, 13} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hm3 : ∀ p ∈ ({2, 13} : Finset ℕ), p ∣ x / 52 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd3).mpr (dvd_trans ⟨13, by norm_num⟩ (dvd_trans hdr3 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd3).mpr (dvd_trans ⟨2, by norm_num⟩ (dvd_trans hdr3 h2Q))
  have hmpos3 : 0 < x / 52 := by
    rcases Nat.eq_zero_or_pos (x / 52) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd3, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd3 : x = (x / 52) * 52 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd3).symm
  have f3 : 53 ^ 2 ∣ x :=
    force_sq hx hxd3 hmpos3 (by norm_num) (by norm_num) ({2, 13} : Finset ℕ) hS3 2
      (by norm_num) (by decide) (by decide) hm3 hnp

  -- q = 59, d = 58 = 2*29, d + 1 prime
  have hd4 : 58 ∣ x := dvd_trans ⟨156130709236821439110900, by norm_num⟩ h2Q
  have hdr4 : 58 * 58 ∣ 2 * (2127860561190 * 2127860561190) := ⟨2691908779945197226050, by norm_num⟩
  have hS4 : ∀ p ∈ ({2, 29} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hm4 : ∀ p ∈ ({2, 29} : Finset ℕ), p ∣ x / 58 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd4).mpr (dvd_trans ⟨29, by norm_num⟩ (dvd_trans hdr4 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd4).mpr (dvd_trans ⟨2, by norm_num⟩ (dvd_trans hdr4 h2Q))
  have hmpos4 : 0 < x / 58 := by
    rcases Nat.eq_zero_or_pos (x / 58) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd4, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd4 : x = (x / 58) * 58 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd4).symm
  have f4 : 59 ^ 2 ∣ x :=
    force_sq hx hxd4 hmpos4 (by norm_num) (by norm_num) ({2, 29} : Finset ℕ) hS4 1
      (by norm_num) (by decide) (by decide) hm4 hnp

  -- q = 61, d = 60 = 2*3*5, d + 1 prime
  have hd5 : 60 ∣ x := dvd_trans ⟨150926352262260724473870, by norm_num⟩ h2Q
  have hdr5 : 60 * 30 ∣ 2 * (2127860561190 * 2127860561190) := ⟨5030878408742024149129, by norm_num⟩
  have hS5 : ∀ p ∈ ({2, 3, 5} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm5 : ∀ p ∈ ({2, 3, 5} : Finset ℕ), p ∣ x / 60 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd5).mpr (dvd_trans ⟨15, by norm_num⟩ (dvd_trans hdr5 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd5).mpr (dvd_trans ⟨10, by norm_num⟩ (dvd_trans hdr5 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd5).mpr (dvd_trans ⟨6, by norm_num⟩ (dvd_trans hdr5 h2Q))
  have hmpos5 : 0 < x / 60 := by
    rcases Nat.eq_zero_or_pos (x / 60) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd5, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd5 : x = (x / 60) * 60 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd5).symm
  have f5 : 61 ^ 2 ∣ x :=
    force_sq hx hxd5 hmpos5 (by norm_num) (by norm_num) ({2, 3, 5} : Finset ℕ) hS5 2
      (by norm_num) (by decide) (by decide) hm5 hnp

  -- q = 71, d = 70 = 2*5*7, d + 1 prime
  have hd6 : 70 ∣ x := dvd_trans ⟨129365444796223478120460, by norm_num⟩ h2Q
  have hdr6 : 70 * 70 ∣ 2 * (2127860561190 * 2127860561190) := ⟨1848077782803192544578, by norm_num⟩
  have hS6 : ∀ p ∈ ({2, 5, 7} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm6 : ∀ p ∈ ({2, 5, 7} : Finset ℕ), p ∣ x / 70 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd6).mpr (dvd_trans ⟨35, by norm_num⟩ (dvd_trans hdr6 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd6).mpr (dvd_trans ⟨14, by norm_num⟩ (dvd_trans hdr6 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd6).mpr (dvd_trans ⟨10, by norm_num⟩ (dvd_trans hdr6 h2Q))
  have hmpos6 : 0 < x / 70 := by
    rcases Nat.eq_zero_or_pos (x / 70) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd6, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd6 : x = (x / 70) * 70 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd6).symm
  have f6 : 71 ^ 2 ∣ x :=
    force_sq hx hxd6 hmpos6 (by norm_num) (by norm_num) ({2, 5, 7} : Finset ℕ) hS6 1
      (by norm_num) (by decide) (by decide) hm6 hnp

  -- q = 79, d = 78 = 2*3*13, d + 1 prime
  have hd7 : 78 ∣ x := dvd_trans ⟨116097194047892864979900, by norm_num⟩ h2Q
  have hdr7 : 78 * 78 ∣ 2 * (2127860561190 * 2127860561190) := ⟨1488425564716575192050, by norm_num⟩
  have hS7 : ∀ p ∈ ({2, 3, 13} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm7 : ∀ p ∈ ({2, 3, 13} : Finset ℕ), p ∣ x / 78 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd7).mpr (dvd_trans ⟨39, by norm_num⟩ (dvd_trans hdr7 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd7).mpr (dvd_trans ⟨26, by norm_num⟩ (dvd_trans hdr7 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd7).mpr (dvd_trans ⟨6, by norm_num⟩ (dvd_trans hdr7 h2Q))
  have hmpos7 : 0 < x / 78 := by
    rcases Nat.eq_zero_or_pos (x / 78) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd7, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd7 : x = (x / 78) * 78 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd7).symm
  have f7 : 79 ^ 2 ∣ x :=
    force_sq hx hxd7 hmpos7 (by norm_num) (by norm_num) ({2, 3, 13} : Finset ℕ) hS7 1
      (by norm_num) (by decide) (by decide) hm7 hnp

  -- q = 131, d = 130 = 2*5*13, d + 1 prime
  have hd8 : 130 ∣ x := dvd_trans ⟨69658316428735718987940, by norm_num⟩ h2Q
  have hdr8 : 130 * 130 ∣ 2 * (2127860561190 * 2127860561190) := ⟨535833203297967069138, by norm_num⟩
  have hS8 : ∀ p ∈ ({2, 5, 13} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm8 : ∀ p ∈ ({2, 5, 13} : Finset ℕ), p ∣ x / 130 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd8).mpr (dvd_trans ⟨65, by norm_num⟩ (dvd_trans hdr8 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd8).mpr (dvd_trans ⟨26, by norm_num⟩ (dvd_trans hdr8 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd8).mpr (dvd_trans ⟨10, by norm_num⟩ (dvd_trans hdr8 h2Q))
  have hmpos8 : 0 < x / 130 := by
    rcases Nat.eq_zero_or_pos (x / 130) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd8, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd8 : x = (x / 130) * 130 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd8).symm
  have f8 : 131 ^ 2 ∣ x :=
    force_sq hx hxd8 hmpos8 (by norm_num) (by norm_num) ({2, 5, 13} : Finset ℕ) hS8 1
      (by norm_num) (by decide) (by decide) hm8 hnp

  -- q = 157, d = 156 = 2*3*13, d + 1 prime
  have hd9 : 156 ∣ x := dvd_trans ⟨58048597023946432489950, by norm_num⟩ h2Q
  have hdr9 : 156 * 78 ∣ 2 * (2127860561190 * 2127860561190) := ⟨744212782358287596025, by norm_num⟩
  have hS9 : ∀ p ∈ ({2, 3, 13} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm9 : ∀ p ∈ ({2, 3, 13} : Finset ℕ), p ∣ x / 156 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd9).mpr (dvd_trans ⟨39, by norm_num⟩ (dvd_trans hdr9 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd9).mpr (dvd_trans ⟨26, by norm_num⟩ (dvd_trans hdr9 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd9).mpr (dvd_trans ⟨6, by norm_num⟩ (dvd_trans hdr9 h2Q))
  have hmpos9 : 0 < x / 156 := by
    rcases Nat.eq_zero_or_pos (x / 156) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd9, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd9 : x = (x / 156) * 156 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd9).symm
  have f9 : 157 ^ 2 ∣ x :=
    force_sq hx hxd9 hmpos9 (by norm_num) (by norm_num) ({2, 3, 13} : Finset ℕ) hS9 2
      (by norm_num) (by decide) (by decide) hm9 hnp

  -- q = 211, d = 210 = 2*3*5*7, d + 1 prime
  have hd10 : 210 ∣ x := dvd_trans ⟨43121814932074492706820, by norm_num⟩ h2Q
  have hdr10 : 210 * 210 ∣ 2 * (2127860561190 * 2127860561190) := ⟨205341975867021393842, by norm_num⟩
  have hS10 : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm10 : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), p ∣ x / 210 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd10).mpr (dvd_trans ⟨105, by norm_num⟩ (dvd_trans hdr10 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd10).mpr (dvd_trans ⟨70, by norm_num⟩ (dvd_trans hdr10 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd10).mpr (dvd_trans ⟨42, by norm_num⟩ (dvd_trans hdr10 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd10).mpr (dvd_trans ⟨30, by norm_num⟩ (dvd_trans hdr10 h2Q))
  have hmpos10 : 0 < x / 210 := by
    rcases Nat.eq_zero_or_pos (x / 210) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd10, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd10 : x = (x / 210) * 210 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd10).symm
  have f10 : 211 ^ 2 ∣ x :=
    force_sq hx hxd10 hmpos10 (by norm_num) (by norm_num) ({2, 3, 5, 7} : Finset ℕ) hS10 1
      (by norm_num) (by decide) (by decide) hm10 hnp

  -- q = 347, d = 346 = 2*173, d + 1 prime
  have hd11 : 346 ∣ x := dvd_trans ⟨26172199814264865515700, by norm_num⟩ h2Q
  have hdr11 : 346 * 346 ∣ 2 * (2127860561190 * 2127860561190) := ⟨75642195994985160450, by norm_num⟩
  have hS11 : ∀ p ∈ ({2, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hm11 : ∀ p ∈ ({2, 173} : Finset ℕ), p ∣ x / 346 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd11).mpr (dvd_trans ⟨173, by norm_num⟩ (dvd_trans hdr11 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd11).mpr (dvd_trans ⟨2, by norm_num⟩ (dvd_trans hdr11 h2Q))
  have hmpos11 : 0 < x / 346 := by
    rcases Nat.eq_zero_or_pos (x / 346) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd11, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd11 : x = (x / 346) * 346 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd11).symm
  have f11 : 347 ^ 2 ∣ x :=
    force_sq hx hxd11 hmpos11 (by norm_num) (by norm_num) ({2, 173} : Finset ℕ) hS11 1
      (by norm_num) (by decide) (by decide) hm11 hnp

  -- q = 349, d = 348 = 2*3*29, d + 1 prime
  have hd12 : 348 ∣ x := dvd_trans ⟨26021784872803573185150, by norm_num⟩ h2Q
  have hdr12 : 348 * 174 ∣ 2 * (2127860561190 * 2127860561190) := ⟨149550487774733179225, by norm_num⟩
  have hS12 : ∀ p ∈ ({2, 3, 29} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm12 : ∀ p ∈ ({2, 3, 29} : Finset ℕ), p ∣ x / 348 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd12).mpr (dvd_trans ⟨87, by norm_num⟩ (dvd_trans hdr12 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd12).mpr (dvd_trans ⟨58, by norm_num⟩ (dvd_trans hdr12 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd12).mpr (dvd_trans ⟨6, by norm_num⟩ (dvd_trans hdr12 h2Q))
  have hmpos12 : 0 < x / 348 := by
    rcases Nat.eq_zero_or_pos (x / 348) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd12, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd12 : x = (x / 348) * 348 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd12).symm
  have f12 : 349 ^ 2 ∣ x :=
    force_sq hx hxd12 hmpos12 (by norm_num) (by norm_num) ({2, 3, 29} : Finset ℕ) hS12 2
      (by norm_num) (by decide) (by decide) hm12 hnp

  -- q = 421, d = 420 = 2*3*5*7, d + 1 prime
  have hd13 : 420 ∣ x := dvd_trans ⟨21560907466037246353410, by norm_num⟩ h2Q
  have hdr13 : 420 * 210 ∣ 2 * (2127860561190 * 2127860561190) := ⟨102670987933510696921, by norm_num⟩
  have hS13 : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm13 : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), p ∣ x / 420 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd13).mpr (dvd_trans ⟨105, by norm_num⟩ (dvd_trans hdr13 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd13).mpr (dvd_trans ⟨70, by norm_num⟩ (dvd_trans hdr13 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd13).mpr (dvd_trans ⟨42, by norm_num⟩ (dvd_trans hdr13 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd13).mpr (dvd_trans ⟨30, by norm_num⟩ (dvd_trans hdr13 h2Q))
  have hmpos13 : 0 < x / 420 := by
    rcases Nat.eq_zero_or_pos (x / 420) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd13, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd13 : x = (x / 420) * 420 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd13).symm
  have f13 : 421 ^ 2 ∣ x :=
    force_sq hx hxd13 hmpos13 (by norm_num) (by norm_num) ({2, 3, 5, 7} : Finset ℕ) hS13 2
      (by norm_num) (by decide) (by decide) hm13 hnp

  -- q = 431, d = 430 = 2*5*43, d + 1 prime
  have hd14 : 430 ∣ x := dvd_trans ⟨21059491013338705740540, by norm_num⟩ h2Q
  have hdr14 : 430 * 430 ∣ 2 * (2127860561190 * 2127860561190) := ⟨48975560496136524978, by norm_num⟩
  have hS14 : ∀ p ∈ ({2, 5, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm14 : ∀ p ∈ ({2, 5, 43} : Finset ℕ), p ∣ x / 430 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd14).mpr (dvd_trans ⟨215, by norm_num⟩ (dvd_trans hdr14 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd14).mpr (dvd_trans ⟨86, by norm_num⟩ (dvd_trans hdr14 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd14).mpr (dvd_trans ⟨10, by norm_num⟩ (dvd_trans hdr14 h2Q))
  have hmpos14 : 0 < x / 430 := by
    rcases Nat.eq_zero_or_pos (x / 430) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd14, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd14 : x = (x / 430) * 430 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd14).symm
  have f14 : 431 ^ 2 ∣ x :=
    force_sq hx hxd14 hmpos14 (by norm_num) (by norm_num) ({2, 5, 43} : Finset ℕ) hS14 1
      (by norm_num) (by decide) (by decide) hm14 hnp

  -- q = 547, d = 546 = 2*3*7*13, d + 1 prime
  have hd15 : 546 ∣ x := dvd_trans ⟨16585313435413266425700, by norm_num⟩ h2Q
  have hdr15 : 546 * 546 ∣ 2 * (2127860561190 * 2127860561190) := ⟨30376031932991330450, by norm_num⟩
  have hS15 : ∀ p ∈ ({2, 3, 7, 13} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm15 : ∀ p ∈ ({2, 3, 7, 13} : Finset ℕ), p ∣ x / 546 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd15).mpr (dvd_trans ⟨273, by norm_num⟩ (dvd_trans hdr15 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd15).mpr (dvd_trans ⟨182, by norm_num⟩ (dvd_trans hdr15 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd15).mpr (dvd_trans ⟨78, by norm_num⟩ (dvd_trans hdr15 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd15).mpr (dvd_trans ⟨42, by norm_num⟩ (dvd_trans hdr15 h2Q))
  have hmpos15 : 0 < x / 546 := by
    rcases Nat.eq_zero_or_pos (x / 546) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd15, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd15 : x = (x / 546) * 546 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd15).symm
  have f15 : 547 ^ 2 ∣ x :=
    force_sq hx hxd15 hmpos15 (by norm_num) (by norm_num) ({2, 3, 7, 13} : Finset ℕ) hS15 1
      (by norm_num) (by decide) (by decide) hm15 hnp

  -- q = 911, d = 910 = 2*5*7*13, d + 1 prime
  have hd16 : 910 ∣ x := dvd_trans ⟨9951188061247959855420, by norm_num⟩ h2Q
  have hdr16 : 910 * 910 ∣ 2 * (2127860561190 * 2127860561190) := ⟨10935371495876878962, by norm_num⟩
  have hS16 : ∀ p ∈ ({2, 5, 7, 13} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm16 : ∀ p ∈ ({2, 5, 7, 13} : Finset ℕ), p ∣ x / 910 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd16).mpr (dvd_trans ⟨455, by norm_num⟩ (dvd_trans hdr16 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd16).mpr (dvd_trans ⟨182, by norm_num⟩ (dvd_trans hdr16 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd16).mpr (dvd_trans ⟨130, by norm_num⟩ (dvd_trans hdr16 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd16).mpr (dvd_trans ⟨70, by norm_num⟩ (dvd_trans hdr16 h2Q))
  have hmpos16 : 0 < x / 910 := by
    rcases Nat.eq_zero_or_pos (x / 910) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd16, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd16 : x = (x / 910) * 910 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd16).symm
  have f16 : 911 ^ 2 ∣ x :=
    force_sq hx hxd16 hmpos16 (by norm_num) (by norm_num) ({2, 5, 7, 13} : Finset ℕ) hS16 1
      (by norm_num) (by decide) (by decide) hm16 hnp

  -- q = 1039, d = 1038 = 2*3*173, d + 1 prime
  have hd17 : 1038 ∣ x := dvd_trans ⟨8724066604754955171900, by norm_num⟩ h2Q
  have hdr17 : 1038 * 1038 ∣ 2 * (2127860561190 * 2127860561190) := ⟨8404688443887240050, by norm_num⟩
  have hS17 : ∀ p ∈ ({2, 3, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm17 : ∀ p ∈ ({2, 3, 173} : Finset ℕ), p ∣ x / 1038 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd17).mpr (dvd_trans ⟨519, by norm_num⟩ (dvd_trans hdr17 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd17).mpr (dvd_trans ⟨346, by norm_num⟩ (dvd_trans hdr17 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd17).mpr (dvd_trans ⟨6, by norm_num⟩ (dvd_trans hdr17 h2Q))
  have hmpos17 : 0 < x / 1038 := by
    rcases Nat.eq_zero_or_pos (x / 1038) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd17, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd17 : x = (x / 1038) * 1038 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd17).symm
  have f17 : 1039 ^ 2 ∣ x :=
    force_sq hx hxd17 hmpos17 (by norm_num) (by norm_num) ({2, 3, 173} : Finset ℕ) hS17 1
      (by norm_num) (by decide) (by decide) hm17 hnp

  -- q = 1093, d = 1092 = 2*3*7*13, d + 1 prime
  have hd18 : 1092 ∣ x := dvd_trans ⟨8292656717706633212850, by norm_num⟩ h2Q
  have hdr18 : 1092 * 546 ∣ 2 * (2127860561190 * 2127860561190) := ⟨15188015966495665225, by norm_num⟩
  have hS18 : ∀ p ∈ ({2, 3, 7, 13} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm18 : ∀ p ∈ ({2, 3, 7, 13} : Finset ℕ), p ∣ x / 1092 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd18).mpr (dvd_trans ⟨273, by norm_num⟩ (dvd_trans hdr18 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd18).mpr (dvd_trans ⟨182, by norm_num⟩ (dvd_trans hdr18 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd18).mpr (dvd_trans ⟨78, by norm_num⟩ (dvd_trans hdr18 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd18).mpr (dvd_trans ⟨42, by norm_num⟩ (dvd_trans hdr18 h2Q))
  have hmpos18 : 0 < x / 1092 := by
    rcases Nat.eq_zero_or_pos (x / 1092) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd18, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd18 : x = (x / 1092) * 1092 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd18).symm
  have f18 : 1093 ^ 2 ∣ x :=
    force_sq hx hxd18 hmpos18 (by norm_num) (by norm_num) ({2, 3, 7, 13} : Finset ℕ) hS18 2
      (by norm_num) (by decide) (by decide) hm18 hnp

  -- q = 1291, d = 1290 = 2*3*5*43, d + 1 prime
  have hd19 : 1290 ∣ x := dvd_trans ⟨7019830337779568580180, by norm_num⟩ h2Q
  have hdr19 : 1290 * 1290 ∣ 2 * (2127860561190 * 2127860561190) := ⟨5441728944015169442, by norm_num⟩
  have hS19 : ∀ p ∈ ({2, 3, 5, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm19 : ∀ p ∈ ({2, 3, 5, 43} : Finset ℕ), p ∣ x / 1290 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd19).mpr (dvd_trans ⟨645, by norm_num⟩ (dvd_trans hdr19 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd19).mpr (dvd_trans ⟨430, by norm_num⟩ (dvd_trans hdr19 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd19).mpr (dvd_trans ⟨258, by norm_num⟩ (dvd_trans hdr19 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd19).mpr (dvd_trans ⟨30, by norm_num⟩ (dvd_trans hdr19 h2Q))
  have hmpos19 : 0 < x / 1290 := by
    rcases Nat.eq_zero_or_pos (x / 1290) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd19, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd19 : x = (x / 1290) * 1290 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd19).symm
  have f19 : 1291 ^ 2 ∣ x :=
    force_sq hx hxd19 hmpos19 (by norm_num) (by norm_num) ({2, 3, 5, 43} : Finset ℕ) hS19 1
      (by norm_num) (by decide) (by decide) hm19 hnp

  -- q = 1741, d = 1740 = 2*3*5*29, d + 1 prime
  have hd20 : 1740 ∣ x := dvd_trans ⟨5204356974560714637030, by norm_num⟩ h2Q
  have hdr20 : 1740 * 870 ∣ 2 * (2127860561190 * 2127860561190) := ⟨5982019510989327169, by norm_num⟩
  have hS20 : ∀ p ∈ ({2, 3, 5, 29} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm20 : ∀ p ∈ ({2, 3, 5, 29} : Finset ℕ), p ∣ x / 1740 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd20).mpr (dvd_trans ⟨435, by norm_num⟩ (dvd_trans hdr20 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd20).mpr (dvd_trans ⟨290, by norm_num⟩ (dvd_trans hdr20 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd20).mpr (dvd_trans ⟨174, by norm_num⟩ (dvd_trans hdr20 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd20).mpr (dvd_trans ⟨30, by norm_num⟩ (dvd_trans hdr20 h2Q))
  have hmpos20 : 0 < x / 1740 := by
    rcases Nat.eq_zero_or_pos (x / 1740) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd20, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd20 : x = (x / 1740) * 1740 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd20).symm
  have f20 : 1741 ^ 2 ∣ x :=
    force_sq hx hxd20 hmpos20 (by norm_num) (by norm_num) ({2, 3, 5, 29} : Finset ℕ) hS20 2
      (by norm_num) (by decide) (by decide) hm20 hnp

  -- q = 2237, d = 2236 = 2*13*43, d + 1 prime
  have hd21 : 2236 ∣ x := dvd_trans ⟨4049902117949751103950, by norm_num⟩ h2Q
  have hdr21 : 2236 * 1118 ∣ 2 * (2127860561190 * 2127860561190) := ⟨3622452699418382025, by norm_num⟩
  have hS21 : ∀ p ∈ ({2, 13, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm21 : ∀ p ∈ ({2, 13, 43} : Finset ℕ), p ∣ x / 2236 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd21).mpr (dvd_trans ⟨559, by norm_num⟩ (dvd_trans hdr21 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd21).mpr (dvd_trans ⟨86, by norm_num⟩ (dvd_trans hdr21 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd21).mpr (dvd_trans ⟨26, by norm_num⟩ (dvd_trans hdr21 h2Q))
  have hmpos21 : 0 < x / 2236 := by
    rcases Nat.eq_zero_or_pos (x / 2236) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd21, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd21 : x = (x / 2236) * 2236 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd21).symm
  have f21 : 2237 ^ 2 ∣ x :=
    force_sq hx hxd21 hmpos21 (by norm_num) (by norm_num) ({2, 13, 43} : Finset ℕ) hS21 2
      (by norm_num) (by decide) (by decide) hm21 hnp

  -- q = 2423, d = 2422 = 2*7*173, d + 1 prime
  have hd22 : 2422 ∣ x := dvd_trans ⟨3738885687752123645100, by norm_num⟩ h2Q
  have hdr22 : 2422 * 2422 ∣ 2 * (2127860561190 * 2127860561190) := ⟨1543718285611942050, by norm_num⟩
  have hS22 : ∀ p ∈ ({2, 7, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm22 : ∀ p ∈ ({2, 7, 173} : Finset ℕ), p ∣ x / 2422 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd22).mpr (dvd_trans ⟨1211, by norm_num⟩ (dvd_trans hdr22 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd22).mpr (dvd_trans ⟨346, by norm_num⟩ (dvd_trans hdr22 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd22).mpr (dvd_trans ⟨14, by norm_num⟩ (dvd_trans hdr22 h2Q))
  have hmpos22 : 0 < x / 2422 := by
    rcases Nat.eq_zero_or_pos (x / 2422) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd22, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd22 : x = (x / 2422) * 2422 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd22).symm
  have f22 : 2423 ^ 2 ∣ x :=
    force_sq hx hxd22 hmpos22 (by norm_num) (by norm_num) ({2, 7, 173} : Finset ℕ) hS22 1
      (by norm_num) (by decide) (by decide) hm22 hnp

  -- q = 2437, d = 2436 = 2*3*7*29, d + 1 prime
  have hd23 : 2436 ∣ x := dvd_trans ⟨3717397838971939026450, by norm_num⟩ h2Q
  have hdr23 : 2436 * 1218 ∣ 2 * (2127860561190 * 2127860561190) := ⟨3052050770912922025, by norm_num⟩
  have hS23 : ∀ p ∈ ({2, 3, 7, 29} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm23 : ∀ p ∈ ({2, 3, 7, 29} : Finset ℕ), p ∣ x / 2436 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd23).mpr (dvd_trans ⟨609, by norm_num⟩ (dvd_trans hdr23 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd23).mpr (dvd_trans ⟨406, by norm_num⟩ (dvd_trans hdr23 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd23).mpr (dvd_trans ⟨174, by norm_num⟩ (dvd_trans hdr23 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd23).mpr (dvd_trans ⟨42, by norm_num⟩ (dvd_trans hdr23 h2Q))
  have hmpos23 : 0 < x / 2436 := by
    rcases Nat.eq_zero_or_pos (x / 2436) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd23, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd23 : x = (x / 2436) * 2436 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd23).symm
  have f23 : 2437 ^ 2 ∣ x :=
    force_sq hx hxd23 hmpos23 (by norm_num) (by norm_num) ({2, 3, 7, 29} : Finset ℕ) hS23 2
      (by norm_num) (by decide) (by decide) hm23 hnp

  -- q = 2731, d = 2730 = 2*3*5*7*13, d + 1 prime
  have hd24 : 2730 ∣ x := dvd_trans ⟨3317062687082653285140, by norm_num⟩ h2Q
  have hdr24 : 2730 * 2730 ∣ 2 * (2127860561190 * 2127860561190) := ⟨1215041277319653218, by norm_num⟩
  have hS24 : ∀ p ∈ ({2, 3, 5, 7, 13} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm24 : ∀ p ∈ ({2, 3, 5, 7, 13} : Finset ℕ), p ∣ x / 2730 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd24).mpr (dvd_trans ⟨1365, by norm_num⟩ (dvd_trans hdr24 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd24).mpr (dvd_trans ⟨910, by norm_num⟩ (dvd_trans hdr24 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd24).mpr (dvd_trans ⟨546, by norm_num⟩ (dvd_trans hdr24 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd24).mpr (dvd_trans ⟨390, by norm_num⟩ (dvd_trans hdr24 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd24).mpr (dvd_trans ⟨210, by norm_num⟩ (dvd_trans hdr24 h2Q))
  have hmpos24 : 0 < x / 2730 := by
    rcases Nat.eq_zero_or_pos (x / 2730) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd24, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd24 : x = (x / 2730) * 2730 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd24).symm
  have f24 : 2731 ^ 2 ∣ x :=
    force_sq hx hxd24 hmpos24 (by norm_num) (by norm_num) ({2, 3, 5, 7, 13} : Finset ℕ) hS24 1
      (by norm_num) (by decide) (by decide) hm24 hnp

  -- q = 3011, d = 3010 = 2*5*7*43, d + 1 prime
  have hd25 : 3010 ∣ x := dvd_trans ⟨3008498716191243677220, by norm_num⟩ h2Q
  have hdr25 : 3010 * 3010 ∣ 2 * (2127860561190 * 2127860561190) := ⟨999501234615031122, by norm_num⟩
  have hS25 : ∀ p ∈ ({2, 5, 7, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm25 : ∀ p ∈ ({2, 5, 7, 43} : Finset ℕ), p ∣ x / 3010 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd25).mpr (dvd_trans ⟨1505, by norm_num⟩ (dvd_trans hdr25 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd25).mpr (dvd_trans ⟨602, by norm_num⟩ (dvd_trans hdr25 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd25).mpr (dvd_trans ⟨430, by norm_num⟩ (dvd_trans hdr25 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd25).mpr (dvd_trans ⟨70, by norm_num⟩ (dvd_trans hdr25 h2Q))
  have hmpos25 : 0 < x / 3010 := by
    rcases Nat.eq_zero_or_pos (x / 3010) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd25, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd25 : x = (x / 3010) * 3010 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd25).symm
  have f25 : 3011 ^ 2 ∣ x :=
    force_sq hx hxd25 hmpos25 (by norm_num) (by norm_num) ({2, 5, 7, 43} : Finset ℕ) hS25 1
      (by norm_num) (by decide) (by decide) hm25 hnp

  -- q = 3461, d = 3460 = 2*5*173, d + 1 prime
  have hd26 : 3460 ∣ x := dvd_trans ⟨2617219981426486551570, by norm_num⟩ h2Q
  have hdr26 : 3460 * 1730 ∣ 2 * (2127860561190 * 2127860561190) := ⟨1512843919899703209, by norm_num⟩
  have hS26 : ∀ p ∈ ({2, 5, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm26 : ∀ p ∈ ({2, 5, 173} : Finset ℕ), p ∣ x / 3460 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd26).mpr (dvd_trans ⟨865, by norm_num⟩ (dvd_trans hdr26 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd26).mpr (dvd_trans ⟨346, by norm_num⟩ (dvd_trans hdr26 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd26).mpr (dvd_trans ⟨10, by norm_num⟩ (dvd_trans hdr26 h2Q))
  have hmpos26 : 0 < x / 3460 := by
    rcases Nat.eq_zero_or_pos (x / 3460) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd26, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd26 : x = (x / 3460) * 3460 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd26).symm
  have f26 : 3461 ^ 2 ∣ x :=
    force_sq hx hxd26 hmpos26 (by norm_num) (by norm_num) ({2, 5, 173} : Finset ℕ) hS26 2
      (by norm_num) (by decide) (by decide) hm26 hnp

  -- q = 5279, d = 5278 = 2*7*13*29, d + 1 prime
  have hd27 : 5278 ∣ x := dvd_trans ⟨1715722079525510319900, by norm_num⟩ h2Q
  have hdr27 : 5278 * 5278 ∣ 2 * (2127860561190 * 2127860561190) := ⟨325070496310252050, by norm_num⟩
  have hS27 : ∀ p ∈ ({2, 7, 13, 29} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm27 : ∀ p ∈ ({2, 7, 13, 29} : Finset ℕ), p ∣ x / 5278 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd27).mpr (dvd_trans ⟨2639, by norm_num⟩ (dvd_trans hdr27 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd27).mpr (dvd_trans ⟨754, by norm_num⟩ (dvd_trans hdr27 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd27).mpr (dvd_trans ⟨406, by norm_num⟩ (dvd_trans hdr27 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd27).mpr (dvd_trans ⟨182, by norm_num⟩ (dvd_trans hdr27 h2Q))
  have hmpos27 : 0 < x / 5278 := by
    rcases Nat.eq_zero_or_pos (x / 5278) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd27, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd27 : x = (x / 5278) * 5278 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd27).symm
  have f27 : 5279 ^ 2 ∣ x :=
    force_sq hx hxd27 hmpos27 (by norm_num) (by norm_num) ({2, 7, 13, 29} : Finset ℕ) hS27 1
      (by norm_num) (by decide) (by decide) hm27 hnp

  -- q = 5591, d = 5590 = 2*5*13*43, d + 1 prime
  have hd28 : 5590 ∣ x := dvd_trans ⟨1619960847179900441580, by norm_num⟩ h2Q
  have hdr28 : 5590 * 5590 ∣ 2 * (2127860561190 * 2127860561190) := ⟨289796215953470562, by norm_num⟩
  have hS28 : ∀ p ∈ ({2, 5, 13, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm28 : ∀ p ∈ ({2, 5, 13, 43} : Finset ℕ), p ∣ x / 5590 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd28).mpr (dvd_trans ⟨2795, by norm_num⟩ (dvd_trans hdr28 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd28).mpr (dvd_trans ⟨1118, by norm_num⟩ (dvd_trans hdr28 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd28).mpr (dvd_trans ⟨430, by norm_num⟩ (dvd_trans hdr28 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd28).mpr (dvd_trans ⟨130, by norm_num⟩ (dvd_trans hdr28 h2Q))
  have hmpos28 : 0 < x / 5590 := by
    rcases Nat.eq_zero_or_pos (x / 5590) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd28, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd28 : x = (x / 5590) * 5590 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd28).symm
  have f28 : 5591 ^ 2 ∣ x :=
    force_sq hx hxd28 hmpos28 (by norm_num) (by norm_num) ({2, 5, 13, 43} : Finset ℕ) hS28 1
      (by norm_num) (by decide) (by decide) hm28 hnp

  -- q = 6091, d = 6090 = 2*3*5*7*29, d + 1 prime
  have hd29 : 6090 ∣ x := dvd_trans ⟨1486959135588775610580, by norm_num⟩ h2Q
  have hdr29 : 6090 * 6090 ∣ 2 * (2127860561190 * 2127860561190) := ⟨244164061673033762, by norm_num⟩
  have hS29 : ∀ p ∈ ({2, 3, 5, 7, 29} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm29 : ∀ p ∈ ({2, 3, 5, 7, 29} : Finset ℕ), p ∣ x / 6090 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd29).mpr (dvd_trans ⟨3045, by norm_num⟩ (dvd_trans hdr29 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd29).mpr (dvd_trans ⟨2030, by norm_num⟩ (dvd_trans hdr29 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd29).mpr (dvd_trans ⟨1218, by norm_num⟩ (dvd_trans hdr29 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd29).mpr (dvd_trans ⟨870, by norm_num⟩ (dvd_trans hdr29 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd29).mpr (dvd_trans ⟨210, by norm_num⟩ (dvd_trans hdr29 h2Q))
  have hmpos29 : 0 < x / 6090 := by
    rcases Nat.eq_zero_or_pos (x / 6090) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd29, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd29 : x = (x / 6090) * 6090 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd29).symm
  have f29 : 6091 ^ 2 ∣ x :=
    force_sq hx hxd29 hmpos29 (by norm_num) (by norm_num) ({2, 3, 5, 7, 29} : Finset ℕ) hS29 1
      (by norm_num) (by decide) (by decide) hm29 hnp

  -- q = 6709, d = 6708 = 2*3*13*43, d + 1 prime
  have hd30 : 6708 ∣ x := dvd_trans ⟨1349967372649917034650, by norm_num⟩ h2Q
  have hdr30 : 6708 * 3354 ∣ 2 * (2127860561190 * 2127860561190) := ⟨402494744379820225, by norm_num⟩
  have hS30 : ∀ p ∈ ({2, 3, 13, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm30 : ∀ p ∈ ({2, 3, 13, 43} : Finset ℕ), p ∣ x / 6708 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd30).mpr (dvd_trans ⟨1677, by norm_num⟩ (dvd_trans hdr30 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd30).mpr (dvd_trans ⟨1118, by norm_num⟩ (dvd_trans hdr30 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd30).mpr (dvd_trans ⟨258, by norm_num⟩ (dvd_trans hdr30 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd30).mpr (dvd_trans ⟨78, by norm_num⟩ (dvd_trans hdr30 h2Q))
  have hmpos30 : 0 < x / 6708 := by
    rcases Nat.eq_zero_or_pos (x / 6708) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd30, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd30 : x = (x / 6708) * 6708 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd30).symm
  have f30 : 6709 ^ 2 ∣ x :=
    force_sq hx hxd30 hmpos30 (by norm_num) (by norm_num) ({2, 3, 13, 43} : Finset ℕ) hS30 2
      (by norm_num) (by decide) (by decide) hm30 hnp

  -- q = 7541, d = 7540 = 2*5*13*29, d + 1 prime
  have hd31 : 7540 ∣ x := dvd_trans ⟨1201005455667857223930, by norm_num⟩ h2Q
  have hdr31 : 7540 * 3770 ∣ 2 * (2127860561190 * 2127860561190) := ⟨318569086384047009, by norm_num⟩
  have hS31 : ∀ p ∈ ({2, 5, 13, 29} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm31 : ∀ p ∈ ({2, 5, 13, 29} : Finset ℕ), p ∣ x / 7540 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd31).mpr (dvd_trans ⟨1885, by norm_num⟩ (dvd_trans hdr31 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd31).mpr (dvd_trans ⟨754, by norm_num⟩ (dvd_trans hdr31 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd31).mpr (dvd_trans ⟨290, by norm_num⟩ (dvd_trans hdr31 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd31).mpr (dvd_trans ⟨130, by norm_num⟩ (dvd_trans hdr31 h2Q))
  have hmpos31 : 0 < x / 7540 := by
    rcases Nat.eq_zero_or_pos (x / 7540) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd31, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd31 : x = (x / 7540) * 7540 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd31).symm
  have f31 : 7541 ^ 2 ∣ x :=
    force_sq hx hxd31 hmpos31 (by norm_num) (by norm_num) ({2, 5, 13, 29} : Finset ℕ) hS31 2
      (by norm_num) (by decide) (by decide) hm31 hnp

  -- q = 11311, d = 11310 = 2*3*5*13*29, d + 1 prime
  have hd32 : 11310 ∣ x := dvd_trans ⟨800670303778571482620, by norm_num⟩ h2Q
  have hdr32 : 11310 * 11310 ∣ 2 * (2127860561190 * 2127860561190) := ⟨70793130307566002, by norm_num⟩
  have hS32 : ∀ p ∈ ({2, 3, 5, 13, 29} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm32 : ∀ p ∈ ({2, 3, 5, 13, 29} : Finset ℕ), p ∣ x / 11310 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd32).mpr (dvd_trans ⟨5655, by norm_num⟩ (dvd_trans hdr32 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd32).mpr (dvd_trans ⟨3770, by norm_num⟩ (dvd_trans hdr32 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd32).mpr (dvd_trans ⟨2262, by norm_num⟩ (dvd_trans hdr32 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd32).mpr (dvd_trans ⟨870, by norm_num⟩ (dvd_trans hdr32 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd32).mpr (dvd_trans ⟨390, by norm_num⟩ (dvd_trans hdr32 h2Q))
  have hmpos32 : 0 < x / 11310 := by
    rcases Nat.eq_zero_or_pos (x / 11310) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd32, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd32 : x = (x / 11310) * 11310 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd32).symm
  have f32 : 11311 ^ 2 ∣ x :=
    force_sq hx hxd32 hmpos32 (by norm_num) (by norm_num) ({2, 3, 5, 13, 29} : Finset ℕ) hS32 1
      (by norm_num) (by decide) (by decide) hm32 hnp

  -- q = 14533, d = 14532 = 2*3*7*173, d + 1 prime
  have hd33 : 14532 ∣ x := dvd_trans ⟨623147614625353940850, by norm_num⟩ h2Q
  have hdr33 : 14532 * 7266 ∣ 2 * (2127860561190 * 2127860561190) := ⟨85762126978441225, by norm_num⟩
  have hS33 : ∀ p ∈ ({2, 3, 7, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm33 : ∀ p ∈ ({2, 3, 7, 173} : Finset ℕ), p ∣ x / 14532 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd33).mpr (dvd_trans ⟨3633, by norm_num⟩ (dvd_trans hdr33 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd33).mpr (dvd_trans ⟨2422, by norm_num⟩ (dvd_trans hdr33 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd33).mpr (dvd_trans ⟨1038, by norm_num⟩ (dvd_trans hdr33 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd33).mpr (dvd_trans ⟨42, by norm_num⟩ (dvd_trans hdr33 h2Q))
  have hmpos33 : 0 < x / 14532 := by
    rcases Nat.eq_zero_or_pos (x / 14532) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd33, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd33 : x = (x / 14532) * 14532 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd33).symm
  have f33 : 14533 ^ 2 ∣ x :=
    force_sq hx hxd33 hmpos33 (by norm_num) (by norm_num) ({2, 3, 7, 173} : Finset ℕ) hS33 2
      (by norm_num) (by decide) (by decide) hm33 hnp

  -- q = 14879, d = 14878 = 2*43*173, d + 1 prime
  have hd34 : 14878 ∣ x := dvd_trans ⟨608655809634066639900, by norm_num⟩ h2Q
  have hdr34 : 14878 * 14878 ∣ 2 * (2127860561190 * 2127860561190) := ⟨40909786909132050, by norm_num⟩
  have hS34 : ∀ p ∈ ({2, 43, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm34 : ∀ p ∈ ({2, 43, 173} : Finset ℕ), p ∣ x / 14878 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd34).mpr (dvd_trans ⟨7439, by norm_num⟩ (dvd_trans hdr34 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd34).mpr (dvd_trans ⟨346, by norm_num⟩ (dvd_trans hdr34 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd34).mpr (dvd_trans ⟨86, by norm_num⟩ (dvd_trans hdr34 h2Q))
  have hmpos34 : 0 < x / 14878 := by
    rcases Nat.eq_zero_or_pos (x / 14878) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd34, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd34 : x = (x / 14878) * 14878 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd34).symm
  have f34 : 14879 ^ 2 ∣ x :=
    force_sq hx hxd34 hmpos34 (by norm_num) (by norm_num) ({2, 43, 173} : Finset ℕ) hS34 1
      (by norm_num) (by decide) (by decide) hm34 hnp

  -- q = 18061, d = 18060 = 2*3*5*7*43, d + 1 prime
  have hd35 : 18060 ∣ x := dvd_trans ⟨501416452698540612870, by norm_num⟩ h2Q
  have hdr35 : 18060 * 9030 ∣ 2 * (2127860561190 * 2127860561190) := ⟨55527846367501729, by norm_num⟩
  have hS35 : ∀ p ∈ ({2, 3, 5, 7, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm35 : ∀ p ∈ ({2, 3, 5, 7, 43} : Finset ℕ), p ∣ x / 18060 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd35).mpr (dvd_trans ⟨4515, by norm_num⟩ (dvd_trans hdr35 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd35).mpr (dvd_trans ⟨3010, by norm_num⟩ (dvd_trans hdr35 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd35).mpr (dvd_trans ⟨1806, by norm_num⟩ (dvd_trans hdr35 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd35).mpr (dvd_trans ⟨1290, by norm_num⟩ (dvd_trans hdr35 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd35).mpr (dvd_trans ⟨210, by norm_num⟩ (dvd_trans hdr35 h2Q))
  have hmpos35 : 0 < x / 18060 := by
    rcases Nat.eq_zero_or_pos (x / 18060) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd35, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd35 : x = (x / 18060) * 18060 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd35).symm
  have f35 : 18061 ^ 2 ∣ x :=
    force_sq hx hxd35 hmpos35 (by norm_num) (by norm_num) ({2, 3, 5, 7, 43} : Finset ℕ) hS35 2
      (by norm_num) (by decide) (by decide) hm35 hnp

  -- q = 22621, d = 22620 = 2*3*5*13*29, d + 1 prime
  have hd36 : 22620 ∣ x := dvd_trans ⟨400335151889285741310, by norm_num⟩ h2Q
  have hdr36 : 22620 * 11310 ∣ 2 * (2127860561190 * 2127860561190) := ⟨35396565153783001, by norm_num⟩
  have hS36 : ∀ p ∈ ({2, 3, 5, 13, 29} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm36 : ∀ p ∈ ({2, 3, 5, 13, 29} : Finset ℕ), p ∣ x / 22620 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd36).mpr (dvd_trans ⟨5655, by norm_num⟩ (dvd_trans hdr36 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd36).mpr (dvd_trans ⟨3770, by norm_num⟩ (dvd_trans hdr36 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd36).mpr (dvd_trans ⟨2262, by norm_num⟩ (dvd_trans hdr36 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd36).mpr (dvd_trans ⟨870, by norm_num⟩ (dvd_trans hdr36 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd36).mpr (dvd_trans ⟨390, by norm_num⟩ (dvd_trans hdr36 h2Q))
  have hmpos36 : 0 < x / 22620 := by
    rcases Nat.eq_zero_or_pos (x / 22620) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd36, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd36 : x = (x / 22620) * 22620 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd36).symm
  have f36 : 22621 ^ 2 ∣ x :=
    force_sq hx hxd36 hmpos36 (by norm_num) (by norm_num) ({2, 3, 5, 13, 29} : Finset ℕ) hS36 2
      (by norm_num) (by decide) (by decide) hm36 hnp

  -- q = 30103, d = 30102 = 2*3*29*173, d + 1 prime
  have hd37 : 30102 ∣ x := dvd_trans ⟨300829882922584661100, by norm_num⟩ h2Q
  have hdr37 : 30102 * 30102 ∣ 2 * (2127860561190 * 2127860561190) := ⟨9993684237678050, by norm_num⟩
  have hS37 : ∀ p ∈ ({2, 3, 29, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm37 : ∀ p ∈ ({2, 3, 29, 173} : Finset ℕ), p ∣ x / 30102 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd37).mpr (dvd_trans ⟨15051, by norm_num⟩ (dvd_trans hdr37 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd37).mpr (dvd_trans ⟨10034, by norm_num⟩ (dvd_trans hdr37 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd37).mpr (dvd_trans ⟨1038, by norm_num⟩ (dvd_trans hdr37 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd37).mpr (dvd_trans ⟨174, by norm_num⟩ (dvd_trans hdr37 h2Q))
  have hmpos37 : 0 < x / 30102 := by
    rcases Nat.eq_zero_or_pos (x / 30102) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd37, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd37 : x = (x / 30102) * 30102 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd37).symm
  have f37 : 30103 ^ 2 ∣ x :=
    force_sq hx hxd37 hmpos37 (by norm_num) (by norm_num) ({2, 3, 29, 173} : Finset ℕ) hS37 1
      (by norm_num) (by decide) (by decide) hm37 hnp

  -- q = 32423, d = 32422 = 2*13*29*43, d + 1 prime
  have hd38 : 32422 ∣ x := dvd_trans ⟨279303594341362145100, by norm_num⟩ h2Q
  have hdr38 : 32422 * 32422 ∣ 2 * (2127860561190 * 2127860561190) := ⟨8614631865442050, by norm_num⟩
  have hS38 : ∀ p ∈ ({2, 13, 29, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm38 : ∀ p ∈ ({2, 13, 29, 43} : Finset ℕ), p ∣ x / 32422 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd38).mpr (dvd_trans ⟨16211, by norm_num⟩ (dvd_trans hdr38 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd38).mpr (dvd_trans ⟨2494, by norm_num⟩ (dvd_trans hdr38 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd38).mpr (dvd_trans ⟨1118, by norm_num⟩ (dvd_trans hdr38 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd38).mpr (dvd_trans ⟨754, by norm_num⟩ (dvd_trans hdr38 h2Q))
  have hmpos38 : 0 < x / 32422 := by
    rcases Nat.eq_zero_or_pos (x / 32422) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd38, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd38 : x = (x / 32422) * 32422 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd38).symm
  have f38 : 32423 ^ 2 ∣ x :=
    force_sq hx hxd38 hmpos38 (by norm_num) (by norm_num) ({2, 13, 29, 43} : Finset ℕ) hS38 1
      (by norm_num) (by decide) (by decide) hm38 hnp

  -- q = 36131, d = 36130 = 2*5*3613, d + 1 prime
  have hd39 : 36130 ∣ x := dvd_trans ⟨250638835752439619940, by norm_num⟩ h2Q
  have hdr39 : 36130 * 36130 ∣ 2 * (2127860561190 * 2127860561190) := ⟨6937139101921938, by norm_num⟩
  have hS39 : ∀ p ∈ ({2, 5, 3613} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm39 : ∀ p ∈ ({2, 5, 3613} : Finset ℕ), p ∣ x / 36130 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd39).mpr (dvd_trans ⟨18065, by norm_num⟩ (dvd_trans hdr39 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd39).mpr (dvd_trans ⟨7226, by norm_num⟩ (dvd_trans hdr39 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd39).mpr (dvd_trans ⟨10, by norm_num⟩ (dvd_trans hdr39 h2Q))
  have hmpos39 : 0 < x / 36130 := by
    rcases Nat.eq_zero_or_pos (x / 36130) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd39, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd39 : x = (x / 36130) * 36130 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd39).symm
  have f39 : 36131 ^ 2 ∣ x :=
    force_sq hx hxd39 hmpos39 (by norm_num) (by norm_num) ({2, 5, 3613} : Finset ℕ) hS39 1
      (by norm_num) (by decide) (by decide) hm39 hnp

  -- q = 46957, d = 46956 = 2*3*7*13*43, d + 1 prime
  have hd40 : 46956 ∣ x := dvd_trans ⟨192852481807131004950, by norm_num⟩ h2Q
  have hdr40 : 46956 * 23478 ∣ 2 * (2127860561190 * 2127860561190) := ⟨8214178456731025, by norm_num⟩
  have hS40 : ∀ p ∈ ({2, 3, 7, 13, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm40 : ∀ p ∈ ({2, 3, 7, 13, 43} : Finset ℕ), p ∣ x / 46956 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd40).mpr (dvd_trans ⟨11739, by norm_num⟩ (dvd_trans hdr40 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd40).mpr (dvd_trans ⟨7826, by norm_num⟩ (dvd_trans hdr40 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd40).mpr (dvd_trans ⟨3354, by norm_num⟩ (dvd_trans hdr40 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd40).mpr (dvd_trans ⟨1806, by norm_num⟩ (dvd_trans hdr40 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd40).mpr (dvd_trans ⟨546, by norm_num⟩ (dvd_trans hdr40 h2Q))
  have hmpos40 : 0 < x / 46956 := by
    rcases Nat.eq_zero_or_pos (x / 46956) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd40, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd40 : x = (x / 46956) * 46956 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd40).symm
  have f40 : 46957 ^ 2 ∣ x :=
    force_sq hx hxd40 hmpos40 (by norm_num) (by norm_num) ({2, 3, 7, 13, 43} : Finset ℕ) hS40 2
      (by norm_num) (by decide) (by decide) hm40 hnp

  -- q = 72661, d = 72660 = 2*3*5*7*173, d + 1 prime
  have hd41 : 72660 ∣ x := dvd_trans ⟨124629522925070788170, by norm_num⟩ h2Q
  have hdr41 : 72660 * 36330 ∣ 2 * (2127860561190 * 2127860561190) := ⟨3430485079137649, by norm_num⟩
  have hS41 : ∀ p ∈ ({2, 3, 5, 7, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm41 : ∀ p ∈ ({2, 3, 5, 7, 173} : Finset ℕ), p ∣ x / 72660 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd41).mpr (dvd_trans ⟨18165, by norm_num⟩ (dvd_trans hdr41 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd41).mpr (dvd_trans ⟨12110, by norm_num⟩ (dvd_trans hdr41 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd41).mpr (dvd_trans ⟨7266, by norm_num⟩ (dvd_trans hdr41 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd41).mpr (dvd_trans ⟨5190, by norm_num⟩ (dvd_trans hdr41 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd41).mpr (dvd_trans ⟨210, by norm_num⟩ (dvd_trans hdr41 h2Q))
  have hmpos41 : 0 < x / 72660 := by
    rcases Nat.eq_zero_or_pos (x / 72660) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd41, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd41 : x = (x / 72660) * 72660 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd41).symm
  have f41 : 72661 ^ 2 ∣ x :=
    force_sq hx hxd41 hmpos41 (by norm_num) (by norm_num) ({2, 3, 5, 7, 173} : Finset ℕ) hS41 2
      (by norm_num) (by decide) (by decide) hm41 hnp

  -- q = 74821, d = 74820 = 2*3*5*29*43, d + 1 prime
  have hd42 : 74820 ∣ x := dvd_trans ⟨121031557547923596210, by norm_num⟩ h2Q
  have hdr42 : 74820 * 37410 ∣ 2 * (2127860561190 * 2127860561190) := ⟨3235272856132681, by norm_num⟩
  have hS42 : ∀ p ∈ ({2, 3, 5, 29, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm42 : ∀ p ∈ ({2, 3, 5, 29, 43} : Finset ℕ), p ∣ x / 74820 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd42).mpr (dvd_trans ⟨18705, by norm_num⟩ (dvd_trans hdr42 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd42).mpr (dvd_trans ⟨12470, by norm_num⟩ (dvd_trans hdr42 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd42).mpr (dvd_trans ⟨7482, by norm_num⟩ (dvd_trans hdr42 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd42).mpr (dvd_trans ⟨1290, by norm_num⟩ (dvd_trans hdr42 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd42).mpr (dvd_trans ⟨870, by norm_num⟩ (dvd_trans hdr42 h2Q))
  have hmpos42 : 0 < x / 74820 := by
    rcases Nat.eq_zero_or_pos (x / 74820) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd42, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd42 : x = (x / 74820) * 74820 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd42).symm
  have f42 : 74821 ^ 2 ∣ x :=
    force_sq hx hxd42 hmpos42 (by norm_num) (by norm_num) ({2, 3, 5, 29, 43} : Finset ℕ) hS42 2
      (by norm_num) (by decide) (by decide) hm42 hnp

  -- q = 89269, d = 89268 = 2*3*43*173, d + 1 prime
  have hd43 : 89268 ∣ x := dvd_trans ⟨101442634939011106650, by norm_num⟩ h2Q
  have hdr43 : 89268 * 44634 ∣ 2 * (2127860561190 * 2127860561190) := ⟨2272765939396225, by norm_num⟩
  have hS43 : ∀ p ∈ ({2, 3, 43, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm43 : ∀ p ∈ ({2, 3, 43, 173} : Finset ℕ), p ∣ x / 89268 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd43).mpr (dvd_trans ⟨22317, by norm_num⟩ (dvd_trans hdr43 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd43).mpr (dvd_trans ⟨14878, by norm_num⟩ (dvd_trans hdr43 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd43).mpr (dvd_trans ⟨1038, by norm_num⟩ (dvd_trans hdr43 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd43).mpr (dvd_trans ⟨258, by norm_num⟩ (dvd_trans hdr43 h2Q))
  have hmpos43 : 0 < x / 89268 := by
    rcases Nat.eq_zero_or_pos (x / 89268) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd43, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd43 : x = (x / 89268) * 89268 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd43).symm
  have f43 : 89269 ^ 2 ∣ x :=
    force_sq hx hxd43 hmpos43 (by norm_num) (by norm_num) ({2, 3, 43, 173} : Finset ℕ) hS43 2
      (by norm_num) (by decide) (by decide) hm43 hnp

  -- q = 104147, d = 104146 = 2*7*43*173, d + 1 prime
  have hd44 : 104146 ∣ x := dvd_trans ⟨86950829947723805700, by norm_num⟩ h2Q
  have hdr44 : 104146 * 104146 ∣ 2 * (2127860561190 * 2127860561190) := ⟨834893610390450, by norm_num⟩
  have hS44 : ∀ p ∈ ({2, 7, 43, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm44 : ∀ p ∈ ({2, 7, 43, 173} : Finset ℕ), p ∣ x / 104146 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd44).mpr (dvd_trans ⟨52073, by norm_num⟩ (dvd_trans hdr44 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd44).mpr (dvd_trans ⟨14878, by norm_num⟩ (dvd_trans hdr44 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd44).mpr (dvd_trans ⟨2422, by norm_num⟩ (dvd_trans hdr44 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd44).mpr (dvd_trans ⟨602, by norm_num⟩ (dvd_trans hdr44 h2Q))
  have hmpos44 : 0 < x / 104146 := by
    rcases Nat.eq_zero_or_pos (x / 104146) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd44, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd44 : x = (x / 104146) * 104146 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd44).symm
  have f44 : 104147 ^ 2 ∣ x :=
    force_sq hx hxd44 hmpos44 (by norm_num) (by norm_num) ({2, 7, 43, 173} : Finset ℕ) hS44 1
      (by norm_num) (by decide) (by decide) hm44 hnp

  -- q = 140477, d = 140476 = 2*7*29*173, d + 1 prime
  have hd45 : 140476 ∣ x := dvd_trans ⟨64463546340553855950, by norm_num⟩ h2Q
  have hdr45 : 140476 * 70238 ∣ 2 * (2127860561190 * 2127860561190) := ⟨917787327950025, by norm_num⟩
  have hS45 : ∀ p ∈ ({2, 7, 29, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm45 : ∀ p ∈ ({2, 7, 29, 173} : Finset ℕ), p ∣ x / 140476 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd45).mpr (dvd_trans ⟨35119, by norm_num⟩ (dvd_trans hdr45 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd45).mpr (dvd_trans ⟨10034, by norm_num⟩ (dvd_trans hdr45 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd45).mpr (dvd_trans ⟨2422, by norm_num⟩ (dvd_trans hdr45 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd45).mpr (dvd_trans ⟨406, by norm_num⟩ (dvd_trans hdr45 h2Q))
  have hmpos45 : 0 < x / 140476 := by
    rcases Nat.eq_zero_or_pos (x / 140476) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd45, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd45 : x = (x / 140476) * 140476 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd45).symm
  have f45 : 140477 ^ 2 ∣ x :=
    force_sq hx hxd45 hmpos45 (by norm_num) (by norm_num) ({2, 7, 29, 173} : Finset ℕ) hS45 2
      (by norm_num) (by decide) (by decide) hm45 hnp

  -- q = 148781, d = 148780 = 2*5*43*173, d + 1 prime
  have hd46 : 148780 ∣ x := dvd_trans ⟨60865580963406663990, by norm_num⟩ h2Q
  have hdr46 : 148780 * 74390 ∣ 2 * (2127860561190 * 2127860561190) := ⟨818195738182641, by norm_num⟩
  have hS46 : ∀ p ∈ ({2, 5, 43, 173} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm46 : ∀ p ∈ ({2, 5, 43, 173} : Finset ℕ), p ∣ x / 148780 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd46).mpr (dvd_trans ⟨37195, by norm_num⟩ (dvd_trans hdr46 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd46).mpr (dvd_trans ⟨14878, by norm_num⟩ (dvd_trans hdr46 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd46).mpr (dvd_trans ⟨1730, by norm_num⟩ (dvd_trans hdr46 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd46).mpr (dvd_trans ⟨430, by norm_num⟩ (dvd_trans hdr46 h2Q))
  have hmpos46 : 0 < x / 148780 := by
    rcases Nat.eq_zero_or_pos (x / 148780) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd46, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd46 : x = (x / 148780) * 148780 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd46).symm
  have f46 : 148781 ^ 2 ∣ x :=
    force_sq hx hxd46 hmpos46 (by norm_num) (by norm_num) ({2, 5, 43, 173} : Finset ℕ) hS46 2
      (by norm_num) (by decide) (by decide) hm46 hnp

  -- q = 158341, d = 158340 = 2*3*5*7*13*29, d + 1 prime
  have hd47 : 158340 ∣ x := dvd_trans ⟨57190735984183677330, by norm_num⟩ h2Q
  have hdr47 : 158340 * 79170 ∣ 2 * (2127860561190 * 2127860561190) := ⟨722378880689449, by norm_num⟩
  have hS47 : ∀ p ∈ ({2, 3, 5, 7, 13, 29} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm47 : ∀ p ∈ ({2, 3, 5, 7, 13, 29} : Finset ℕ), p ∣ x / 158340 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd47).mpr (dvd_trans ⟨39585, by norm_num⟩ (dvd_trans hdr47 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd47).mpr (dvd_trans ⟨26390, by norm_num⟩ (dvd_trans hdr47 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd47).mpr (dvd_trans ⟨15834, by norm_num⟩ (dvd_trans hdr47 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd47).mpr (dvd_trans ⟨11310, by norm_num⟩ (dvd_trans hdr47 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd47).mpr (dvd_trans ⟨6090, by norm_num⟩ (dvd_trans hdr47 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd47).mpr (dvd_trans ⟨2730, by norm_num⟩ (dvd_trans hdr47 h2Q))
  have hmpos47 : 0 < x / 158340 := by
    rcases Nat.eq_zero_or_pos (x / 158340) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd47, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd47 : x = (x / 158340) * 158340 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd47).symm
  have f47 : 158341 ^ 2 ∣ x :=
    force_sq hx hxd47 hmpos47 (by norm_num) (by norm_num) ({2, 3, 5, 7, 13, 29} : Finset ℕ) hS47 2
      (by norm_num) (by decide) (by decide) hm47 hnp

  -- q = 187877, d = 187876 = 2*13*3613, d + 1 prime
  have hd48 : 187876 ∣ x := dvd_trans ⟨48199776106238388450, by norm_num⟩ h2Q
  have hdr48 : 187876 * 93938 ∣ 2 * (2127860561190 * 2127860561190) := ⟨513102004580025, by norm_num⟩
  have hS48 : ∀ p ∈ ({2, 13, 3613} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hm48 : ∀ p ∈ ({2, 13, 3613} : Finset ℕ), p ∣ x / 187876 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd48).mpr (dvd_trans ⟨46969, by norm_num⟩ (dvd_trans hdr48 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd48).mpr (dvd_trans ⟨7226, by norm_num⟩ (dvd_trans hdr48 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd48).mpr (dvd_trans ⟨26, by norm_num⟩ (dvd_trans hdr48 h2Q))
  have hmpos48 : 0 < x / 187876 := by
    rcases Nat.eq_zero_or_pos (x / 187876) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd48, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd48 : x = (x / 187876) * 187876 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd48).symm
  have f48 : 187877 ^ 2 ∣ x :=
    force_sq hx hxd48 hmpos48 (by norm_num) (by norm_num) ({2, 13, 3613} : Finset ℕ) hS48 2
      (by norm_num) (by decide) (by decide) hm48 hnp

  -- q = 216781, d = 216780 = 2*3*5*3613, d + 1 prime
  have hd49 : 216780 ∣ x := dvd_trans ⟨41773139292073269990, by norm_num⟩ h2Q
  have hdr49 : 216780 * 108390 ∣ 2 * (2127860561190 * 2127860561190) := ⟨385396616773441, by norm_num⟩
  have hS49 : ∀ p ∈ ({2, 3, 5, 3613} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm49 : ∀ p ∈ ({2, 3, 5, 3613} : Finset ℕ), p ∣ x / 216780 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd49).mpr (dvd_trans ⟨54195, by norm_num⟩ (dvd_trans hdr49 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd49).mpr (dvd_trans ⟨36130, by norm_num⟩ (dvd_trans hdr49 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd49).mpr (dvd_trans ⟨21678, by norm_num⟩ (dvd_trans hdr49 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd49).mpr (dvd_trans ⟨30, by norm_num⟩ (dvd_trans hdr49 h2Q))
  have hmpos49 : 0 < x / 216780 := by
    rcases Nat.eq_zero_or_pos (x / 216780) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd49, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd49 : x = (x / 216780) * 216780 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd49).symm
  have f49 : 216781 ^ 2 ∣ x :=
    force_sq hx hxd49 hmpos49 (by norm_num) (by norm_num) ({2, 3, 5, 3613} : Finset ℕ) hS49 2
      (by norm_num) (by decide) (by decide) hm49 hnp

  -- q = 234781, d = 234780 = 2*3*5*7*13*43, d + 1 prime
  have hd50 : 234780 ∣ x := dvd_trans ⟨38570496361426200990, by norm_num⟩ h2Q
  have hdr50 : 234780 * 117390 ∣ 2 * (2127860561190 * 2127860561190) := ⟨328567138269241, by norm_num⟩
  have hS50 : ∀ p ∈ ({2, 3, 5, 7, 13, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm50 : ∀ p ∈ ({2, 3, 5, 7, 13, 43} : Finset ℕ), p ∣ x / 234780 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd50).mpr (dvd_trans ⟨58695, by norm_num⟩ (dvd_trans hdr50 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd50).mpr (dvd_trans ⟨39130, by norm_num⟩ (dvd_trans hdr50 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd50).mpr (dvd_trans ⟨23478, by norm_num⟩ (dvd_trans hdr50 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd50).mpr (dvd_trans ⟨16770, by norm_num⟩ (dvd_trans hdr50 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd50).mpr (dvd_trans ⟨9030, by norm_num⟩ (dvd_trans hdr50 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd50).mpr (dvd_trans ⟨2730, by norm_num⟩ (dvd_trans hdr50 h2Q))
  have hmpos50 : 0 < x / 234780 := by
    rcases Nat.eq_zero_or_pos (x / 234780) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd50, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd50 : x = (x / 234780) * 234780 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd50).symm
  have f50 : 234781 ^ 2 ∣ x :=
    force_sq hx hxd50 hmpos50 (by norm_num) (by norm_num) ({2, 3, 5, 7, 13, 43} : Finset ℕ) hS50 2
      (by norm_num) (by decide) (by decide) hm50 hnp

  -- q = 252911, d = 252910 = 2*5*7*3613, d + 1 prime
  have hd51 : 252910 ∣ x := dvd_trans ⟨35805547964634231420, by norm_num⟩ h2Q
  have hdr51 : 252910 * 252910 ∣ 2 * (2127860561190 * 2127860561190) := ⟨141574267386162, by norm_num⟩
  have hS51 : ∀ p ∈ ({2, 5, 7, 3613} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm51 : ∀ p ∈ ({2, 5, 7, 3613} : Finset ℕ), p ∣ x / 252910 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd51).mpr (dvd_trans ⟨126455, by norm_num⟩ (dvd_trans hdr51 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd51).mpr (dvd_trans ⟨50582, by norm_num⟩ (dvd_trans hdr51 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd51).mpr (dvd_trans ⟨36130, by norm_num⟩ (dvd_trans hdr51 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd51).mpr (dvd_trans ⟨70, by norm_num⟩ (dvd_trans hdr51 h2Q))
  have hmpos51 : 0 < x / 252910 := by
    rcases Nat.eq_zero_or_pos (x / 252910) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd51, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd51 : x = (x / 252910) * 252910 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd51).symm
  have f51 : 252911 ^ 2 ∣ x :=
    force_sq hx hxd51 hmpos51 (by norm_num) (by norm_num) ({2, 5, 7, 3613} : Finset ℕ) hS51 1
      (by norm_num) (by decide) (by decide) hm51 hnp

  -- q = 303493, d = 303492 = 2*3*7*3613, d + 1 prime
  have hd52 : 303492 ∣ x := dvd_trans ⟨29837956637195192850, by norm_num⟩ h2Q
  have hdr52 : 303492 * 151746 ∣ 2 * (2127860561190 * 2127860561190) := ⟨196630926925225, by norm_num⟩
  have hS52 : ∀ p ∈ ({2, 3, 7, 3613} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm52 : ∀ p ∈ ({2, 3, 7, 3613} : Finset ℕ), p ∣ x / 303492 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd52).mpr (dvd_trans ⟨75873, by norm_num⟩ (dvd_trans hdr52 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd52).mpr (dvd_trans ⟨50582, by norm_num⟩ (dvd_trans hdr52 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd52).mpr (dvd_trans ⟨21678, by norm_num⟩ (dvd_trans hdr52 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd52).mpr (dvd_trans ⟨42, by norm_num⟩ (dvd_trans hdr52 h2Q))
  have hmpos52 : 0 < x / 303492 := by
    rcases Nat.eq_zero_or_pos (x / 303492) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd52, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd52 : x = (x / 303492) * 303492 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd52).symm
  have f52 : 303493 ^ 2 ∣ x :=
    force_sq hx hxd52 hmpos52 (by norm_num) (by norm_num) ({2, 3, 7, 3613} : Finset ℕ) hS52 2
      (by norm_num) (by decide) (by decide) hm52 hnp

  -- q = 469691, d = 469690 = 2*5*13*3613, d + 1 prime
  have hd53 : 469690 ∣ x := dvd_trans ⟨19279910442495355380, by norm_num⟩ h2Q
  have hdr53 : 469690 * 469690 ∣ 2 * (2127860561190 * 2127860561190) := ⟨41048160366402, by norm_num⟩
  have hS53 : ∀ p ∈ ({2, 5, 13, 3613} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hm53 : ∀ p ∈ ({2, 5, 13, 3613} : Finset ℕ), p ∣ x / 469690 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd53).mpr (dvd_trans ⟨234845, by norm_num⟩ (dvd_trans hdr53 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd53).mpr (dvd_trans ⟨93938, by norm_num⟩ (dvd_trans hdr53 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd53).mpr (dvd_trans ⟨36130, by norm_num⟩ (dvd_trans hdr53 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd53).mpr (dvd_trans ⟨130, by norm_num⟩ (dvd_trans hdr53 h2Q))
  have hmpos53 : 0 < x / 469690 := by
    rcases Nat.eq_zero_or_pos (x / 469690) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd53, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd53 : x = (x / 469690) * 469690 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd53).symm
  have f53 : 469691 ^ 2 ∣ x :=
    force_sq hx hxd53 hmpos53 (by norm_num) (by norm_num) ({2, 5, 13, 3613} : Finset ℕ) hS53 1
      (by norm_num) (by decide) (by decide) hm53 hnp

  -- q = 486331, d = 486330 = 2*3*5*13*29*43, d + 1 prime
  have hd54 : 486330 ∣ x := dvd_trans ⟨18620239622757476340, by norm_num⟩ h2Q
  have hdr54 : 486330 * 486330 ∣ 2 * (2127860561190 * 2127860561190) := ⟨38287252735298, by norm_num⟩
  have hS54 : ∀ p ∈ ({2, 3, 5, 13, 29, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm54 : ∀ p ∈ ({2, 3, 5, 13, 29, 43} : Finset ℕ), p ∣ x / 486330 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd54).mpr (dvd_trans ⟨243165, by norm_num⟩ (dvd_trans hdr54 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd54).mpr (dvd_trans ⟨162110, by norm_num⟩ (dvd_trans hdr54 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd54).mpr (dvd_trans ⟨97266, by norm_num⟩ (dvd_trans hdr54 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd54).mpr (dvd_trans ⟨37410, by norm_num⟩ (dvd_trans hdr54 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd54).mpr (dvd_trans ⟨16770, by norm_num⟩ (dvd_trans hdr54 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd54).mpr (dvd_trans ⟨11310, by norm_num⟩ (dvd_trans hdr54 h2Q))
  have hmpos54 : 0 < x / 486330 := by
    rcases Nat.eq_zero_or_pos (x / 486330) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd54, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd54 : x = (x / 486330) * 486330 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd54).symm
  have f54 : 486331 ^ 2 ∣ x :=
    force_sq hx hxd54 hmpos54 (by norm_num) (by norm_num) ({2, 3, 5, 13, 29, 43} : Finset ℕ) hS54 1
      (by norm_num) (by decide) (by decide) hm54 hnp

  -- q = 523741, d = 523740 = 2*3*5*7*29*43, d + 1 prime
  have hd55 : 523740 ∣ x := dvd_trans ⟨17290222506846228030, by norm_num⟩ h2Q
  have hdr55 : 523740 * 261870 ∣ 2 * (2127860561190 * 2127860561190) := ⟨66025976655769, by norm_num⟩
  have hS55 : ∀ p ∈ ({2, 3, 5, 7, 29, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm55 : ∀ p ∈ ({2, 3, 5, 7, 29, 43} : Finset ℕ), p ∣ x / 523740 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd55).mpr (dvd_trans ⟨130935, by norm_num⟩ (dvd_trans hdr55 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd55).mpr (dvd_trans ⟨87290, by norm_num⟩ (dvd_trans hdr55 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd55).mpr (dvd_trans ⟨52374, by norm_num⟩ (dvd_trans hdr55 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd55).mpr (dvd_trans ⟨37410, by norm_num⟩ (dvd_trans hdr55 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd55).mpr (dvd_trans ⟨9030, by norm_num⟩ (dvd_trans hdr55 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd55).mpr (dvd_trans ⟨6090, by norm_num⟩ (dvd_trans hdr55 h2Q))
  have hmpos55 : 0 < x / 523740 := by
    rcases Nat.eq_zero_or_pos (x / 523740) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd55, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd55 : x = (x / 523740) * 523740 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd55).symm
  have f55 : 523741 ^ 2 ∣ x :=
    force_sq hx hxd55 hmpos55 (by norm_num) (by norm_num) ({2, 3, 5, 7, 29, 43} : Finset ℕ) hS55 2
      (by norm_num) (by decide) (by decide) hm55 hnp

  -- q = 758731, d = 758730 = 2*3*5*7*3613, d + 1 prime
  have hd56 : 758730 ∣ x := dvd_trans ⟨11935182654878077140, by norm_num⟩ h2Q
  have hdr56 : 758730 * 758730 ∣ 2 * (2127860561190 * 2127860561190) := ⟨15730474154018, by norm_num⟩
  have hS56 : ∀ p ∈ ({2, 3, 5, 7, 3613} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm56 : ∀ p ∈ ({2, 3, 5, 7, 3613} : Finset ℕ), p ∣ x / 758730 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd56).mpr (dvd_trans ⟨379365, by norm_num⟩ (dvd_trans hdr56 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd56).mpr (dvd_trans ⟨252910, by norm_num⟩ (dvd_trans hdr56 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd56).mpr (dvd_trans ⟨151746, by norm_num⟩ (dvd_trans hdr56 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd56).mpr (dvd_trans ⟨108390, by norm_num⟩ (dvd_trans hdr56 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd56).mpr (dvd_trans ⟨210, by norm_num⟩ (dvd_trans hdr56 h2Q))
  have hmpos56 : 0 < x / 758730 := by
    rcases Nat.eq_zero_or_pos (x / 758730) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd56, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd56 : x = (x / 758730) * 758730 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd56).symm
  have f56 : 758731 ^ 2 ∣ x :=
    force_sq hx hxd56 hmpos56 (by norm_num) (by norm_num) ({2, 3, 5, 7, 3613} : Finset ℕ) hS56 1
      (by norm_num) (by decide) (by decide) hm56 hnp

  -- q = 972661, d = 972660 = 2*3*5*13*29*43, d + 1 prime
  have hd57 : 972660 ∣ x := dvd_trans ⟨9310119811378738170, by norm_num⟩ h2Q
  have hdr57 : 972660 * 486330 ∣ 2 * (2127860561190 * 2127860561190) := ⟨19143626367649, by norm_num⟩
  have hS57 : ∀ p ∈ ({2, 3, 5, 13, 29, 43} : Finset ℕ), Nat.Prime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm57 : ∀ p ∈ ({2, 3, 5, 13, 29, 43} : Finset ℕ), p ∣ x / 972660 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Nat.dvd_div_iff_mul_dvd hd57).mpr (dvd_trans ⟨243165, by norm_num⟩ (dvd_trans hdr57 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd57).mpr (dvd_trans ⟨162110, by norm_num⟩ (dvd_trans hdr57 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd57).mpr (dvd_trans ⟨97266, by norm_num⟩ (dvd_trans hdr57 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd57).mpr (dvd_trans ⟨37410, by norm_num⟩ (dvd_trans hdr57 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd57).mpr (dvd_trans ⟨16770, by norm_num⟩ (dvd_trans hdr57 h2Q))
    · exact (Nat.dvd_div_iff_mul_dvd hd57).mpr (dvd_trans ⟨11310, by norm_num⟩ (dvd_trans hdr57 h2Q))
  have hmpos57 : 0 < x / 972660 := by
    rcases Nat.eq_zero_or_pos (x / 972660) with h0 | h0
    · exfalso
      have hz : x = 0 := by rw [← Nat.mul_div_cancel' hd57, h0, mul_zero]
      exact (Nat.pos_iff_ne_zero.1 hx) hz
    · exact h0
  have hxd57 : x = (x / 972660) * 972660 := by
    rw [mul_comm]
    exact (Nat.mul_div_cancel' hd57).symm
  have f57 : 972661 ^ 2 ∣ x :=
    force_sq hx hxd57 hmpos57 (by norm_num) (by norm_num) ({2, 3, 5, 13, 29, 43} : Finset ℕ) hS57 2
      (by norm_num) (by decide) (by decide) hm57 hnp
  have c1 : (23406466173090) ^ 2 ∣ x := by
    have hc : Nat.Coprime (2127860561190 * 2127860561190) (11 * 11) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc hQ1 f1
    have e : (2127860561190 * 2127860561190) * (11 * 11) = (23406466173090) ^ 2 := by norm_num
    rwa [e] at h
  have c2 : (725600451365790) ^ 2 ∣ x := by
    have hc : Nat.Coprime (23406466173090 * 23406466173090) (31 * 31) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c1 f2
    have e : (23406466173090 * 23406466173090) * (31 * 31) = (725600451365790) ^ 2 := by norm_num
    rwa [e] at h
  have c3 : (38456823922386870) ^ 2 ∣ x := by
    have hc : Nat.Coprime (725600451365790 * 725600451365790) (53 * 53) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c2 f3
    have e : (725600451365790 * 725600451365790) * (53 * 53) = (38456823922386870) ^ 2 := by norm_num
    rwa [e] at h
  have c4 : (2268952611420825330) ^ 2 ∣ x := by
    have hc : Nat.Coprime (38456823922386870 * 38456823922386870) (59 * 59) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c3 f4
    have e : (38456823922386870 * 38456823922386870) * (59 * 59) = (2268952611420825330) ^ 2 := by norm_num
    rwa [e] at h
  have c5 : (138406109296670345130) ^ 2 ∣ x := by
    have hc : Nat.Coprime (2268952611420825330 * 2268952611420825330) (61 * 61) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c4 f5
    have e : (2268952611420825330 * 2268952611420825330) * (61 * 61) = (138406109296670345130) ^ 2 := by norm_num
    rwa [e] at h
  have c6 : (9826833760063594504230) ^ 2 ∣ x := by
    have hc : Nat.Coprime (138406109296670345130 * 138406109296670345130) (71 * 71) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c5 f6
    have e : (138406109296670345130 * 138406109296670345130) * (71 * 71) = (9826833760063594504230) ^ 2 := by norm_num
    rwa [e] at h
  have c7 : (776319867045023965834170) ^ 2 ∣ x := by
    have hc : Nat.Coprime (9826833760063594504230 * 9826833760063594504230) (79 * 79) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c6 f7
    have e : (9826833760063594504230 * 9826833760063594504230) * (79 * 79) = (776319867045023965834170) ^ 2 := by norm_num
    rwa [e] at h
  have c8 : (101697902582898139524276270) ^ 2 ∣ x := by
    have hc : Nat.Coprime (776319867045023965834170 * 776319867045023965834170) (131 * 131) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c7 f8
    have e : (776319867045023965834170 * 776319867045023965834170) * (131 * 131) = (101697902582898139524276270) ^ 2 := by norm_num
    rwa [e] at h
  have c9 : (15966570705515007905311374390) ^ 2 ∣ x := by
    have hc : Nat.Coprime (101697902582898139524276270 * 101697902582898139524276270) (157 * 157) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c8 f9
    have e : (101697902582898139524276270 * 101697902582898139524276270) * (157 * 157) = (15966570705515007905311374390) ^ 2 := by norm_num
    rwa [e] at h
  have c10 : (3368946418863666668020699996290) ^ 2 ∣ x := by
    have hc : Nat.Coprime (15966570705515007905311374390 * 15966570705515007905311374390) (211 * 211) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c9 f10
    have e : (15966570705515007905311374390 * 15966570705515007905311374390) * (211 * 211) = (3368946418863666668020699996290) ^ 2 := by norm_num
    rwa [e] at h
  have c11 : (1169024407345692333803182898712630) ^ 2 ∣ x := by
    have hc : Nat.Coprime (3368946418863666668020699996290 * 3368946418863666668020699996290) (347 * 347) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c10 f11
    have e : (3368946418863666668020699996290 * 3368946418863666668020699996290) * (347 * 347) = (1169024407345692333803182898712630) ^ 2 := by norm_num
    rwa [e] at h
  have c12 : (407989518163646624497310831650707870) ^ 2 ∣ x := by
    have hc : Nat.Coprime (1169024407345692333803182898712630 * 1169024407345692333803182898712630) (349 * 349) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c11 f12
    have e : (1169024407345692333803182898712630 * 1169024407345692333803182898712630) * (349 * 349) = (407989518163646624497310831650707870) ^ 2 := by norm_num
    rwa [e] at h
  have c13 : (171763587146895228913367860124948013270) ^ 2 ∣ x := by
    have hc : Nat.Coprime (407989518163646624497310831650707870 * 407989518163646624497310831650707870) (421 * 421) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c12 f13
    have e : (407989518163646624497310831650707870 * 407989518163646624497310831650707870) * (421 * 421) = (171763587146895228913367860124948013270) ^ 2 := by norm_num
    rwa [e] at h
  have c14 : (74030106060311843661661547713852593719370) ^ 2 ∣ x := by
    have hc : Nat.Coprime (171763587146895228913367860124948013270 * 171763587146895228913367860124948013270) (431 * 431) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c13 f14
    have e : (171763587146895228913367860124948013270 * 171763587146895228913367860124948013270) * (431 * 431) = (74030106060311843661661547713852593719370) ^ 2 := by norm_num
    rwa [e] at h
  have c15 : (40494468014990578482928866599477368764495390) ^ 2 ∣ x := by
    have hc : Nat.Coprime (74030106060311843661661547713852593719370 * 74030106060311843661661547713852593719370) (547 * 547) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c14 f15
    have e : (74030106060311843661661547713852593719370 * 74030106060311843661661547713852593719370) * (547 * 547) = (40494468014990578482928866599477368764495390) ^ 2 := by norm_num
    rwa [e] at h
  have c16 : (36890460361656416997948197472123882944455300290) ^ 2 ∣ x := by
    have hc : Nat.Coprime (40494468014990578482928866599477368764495390 * 40494468014990578482928866599477368764495390) (911 * 911) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c15 f16
    have e : (40494468014990578482928866599477368764495390 * 40494468014990578482928866599477368764495390) * (911 * 911) = (36890460361656416997948197472123882944455300290) ^ 2 := by norm_num
    rwa [e] at h
  have c17 : (38329188315761017260868177173536714379289057001310) ^ 2 ∣ x := by
    have hc : Nat.Coprime (36890460361656416997948197472123882944455300290 * 36890460361656416997948197472123882944455300290) (1039 * 1039) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c16 f17
    have e : (36890460361656416997948197472123882944455300290 * 36890460361656416997948197472123882944455300290) * (1039 * 1039) = (38329188315761017260868177173536714379289057001310) ^ 2 := by norm_num
    rwa [e] at h
  have c18 : (41893802829126791866128917650675628816562939302431830) ^ 2 ∣ x := by
    have hc : Nat.Coprime (38329188315761017260868177173536714379289057001310 * 38329188315761017260868177173536714379289057001310) (1093 * 1093) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c17 f18
    have e : (38329188315761017260868177173536714379289057001310 * 38329188315761017260868177173536714379289057001310) * (1093 * 1093) = (41893802829126791866128917650675628816562939302431830) ^ 2 := by norm_num
    rwa [e] at h
  have c19 : (54084899452402688299172432687022236802182754639439492530) ^ 2 ∣ x := by
    have hc : Nat.Coprime (41893802829126791866128917650675628816562939302431830 * 41893802829126791866128917650675628816562939302431830) (1291 * 1291) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c18 f19
    have e : (41893802829126791866128917650675628816562939302431830 * 41893802829126791866128917650675628816562939302431830) * (1291 * 1291) = (54084899452402688299172432687022236802182754639439492530) ^ 2 := by norm_num
    rwa [e] at h
  have c20 : (94161809946633080328859205308105714272600175827264156494730) ^ 2 ∣ x := by
    have hc : Nat.Coprime (54084899452402688299172432687022236802182754639439492530 * 54084899452402688299172432687022236802182754639439492530) (1741 * 1741) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c19 f20
    have e : (54084899452402688299172432687022236802182754639439492530 * 54084899452402688299172432687022236802182754639439492530) * (1741 * 1741) = (94161809946633080328859205308105714272600175827264156494730) ^ 2 := by norm_num
    rwa [e] at h
  have c21 : (210639968850618200695658042274232482827806593325589918078711010) ^ 2 ∣ x := by
    have hc : Nat.Coprime (94161809946633080328859205308105714272600175827264156494730 * 94161809946633080328859205308105714272600175827264156494730) (2237 * 2237) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c20 f21
    have e : (94161809946633080328859205308105714272600175827264156494730 * 94161809946633080328859205308105714272600175827264156494730) * (2237 * 2237) = (210639968850618200695658042274232482827806593325589918078711010) ^ 2 := by norm_num
    rwa [e] at h
  have c22 : (510380644525047900285579436430465305891775375627904371504716777230) ^ 2 ∣ x := by
    have hc : Nat.Coprime (210639968850618200695658042274232482827806593325589918078711010 * 210639968850618200695658042274232482827806593325589918078711010) (2423 * 2423) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c21 f22
    have e : (210639968850618200695658042274232482827806593325589918078711010 * 210639968850618200695658042274232482827806593325589918078711010) * (2423 * 2423) = (510380644525047900285579436430465305891775375627904371504716777230) ^ 2 := by norm_num
    rwa [e] at h
  have c23 : (1243797630707541732995957086581043950458256590405202953356994786109510) ^ 2 ∣ x := by
    have hc : Nat.Coprime (510380644525047900285579436430465305891775375627904371504716777230 * 510380644525047900285579436430465305891775375627904371504716777230) (2437 * 2437) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c22 f23
    have e : (510380644525047900285579436430465305891775375627904371504716777230 * 510380644525047900285579436430465305891775375627904371504716777230) * (2437 * 2437) = (1243797630707541732995957086581043950458256590405202953356994786109510) ^ 2 := by norm_num
    rwa [e] at h
  have c24 : (3396811329462296472811958803452831028701498748396609265617952760865071810) ^ 2 ∣ x := by
    have hc : Nat.Coprime (1243797630707541732995957086581043950458256590405202953356994786109510 * 1243797630707541732995957086581043950458256590405202953356994786109510) (2731 * 2731) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c23 f24
    have e : (1243797630707541732995957086581043950458256590405202953356994786109510 * 1243797630707541732995957086581043950458256590405202953356994786109510) * (2731 * 2731) = (3396811329462296472811958803452831028701498748396609265617952760865071810) ^ 2 := by norm_num
    rwa [e] at h
  have c25 : (10227798913010974679636807957196474227420212731422190498775655762964731219910) ^ 2 ∣ x := by
    have hc : Nat.Coprime (3396811329462296472811958803452831028701498748396609265617952760865071810 * 3396811329462296472811958803452831028701498748396609265617952760865071810) (3011 * 3011) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c24 f25
    have e : (3396811329462296472811958803452831028701498748396609265617952760865071810 * 3396811329462296472811958803452831028701498748396609265617952760865071810) * (3011 * 3011) = (10227798913010974679636807957196474227420212731422190498775655762964731219910) ^ 2 := by norm_num
    rwa [e] at h
  have c26 : (35398412037930983366222992339856997301101356263452201316262544595620934752108510) ^ 2 ∣ x := by
    have hc : Nat.Coprime (10227798913010974679636807957196474227420212731422190498775655762964731219910 * 10227798913010974679636807957196474227420212731422190498775655762964731219910) (3461 * 3461) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c25 f26
    have e : (10227798913010974679636807957196474227420212731422190498775655762964731219910 * 10227798913010974679636807957196474227420212731422190498775655762964731219910) * (3461 * 3461) = (35398412037930983366222992339856997301101356263452201316262544595620934752108510) ^ 2 := by norm_num
    rwa [e] at h
  have c27 : (186868217148237661190291176562105088752514059714764170748549972920282914556380824290) ^ 2 ∣ x := by
    have hc : Nat.Coprime (35398412037930983366222992339856997301101356263452201316262544595620934752108510 * 35398412037930983366222992339856997301101356263452201316262544595620934752108510) (5279 * 5279) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c26 f27
    have e : (35398412037930983366222992339856997301101356263452201316262544595620934752108510 * 35398412037930983366222992339856997301101356263452201316262544595620934752108510) * (5279 * 5279) = (186868217148237661190291176562105088752514059714764170748549972920282914556380824290) ^ 2 := by norm_num
    rwa [e] at h
  have c28 : (1044780202075796763714917968158729551215306107865246478655142898597301775284725188605390) ^ 2 ∣ x := by
    have hc : Nat.Coprime (186868217148237661190291176562105088752514059714764170748549972920282914556380824290 * 186868217148237661190291176562105088752514059714764170748549972920282914556380824290) (5591 * 5591) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c27 f28
    have e : (186868217148237661190291176562105088752514059714764170748549972920282914556380824290 * 186868217148237661190291176562105088752514059714764170748549972920282914556380824290) * (5591 * 5591) = (1044780202075796763714917968158729551215306107865246478655142898597301775284725188605390) ^ 2 := by norm_num
    rwa [e] at h
  have c29 : (6363756210843678087787565344054821696452429503007216301488475395356165113259261123795430490) ^ 2 ∣ x := by
    have hc : Nat.Coprime (1044780202075796763714917968158729551215306107865246478655142898597301775284725188605390 * 1044780202075796763714917968158729551215306107865246478655142898597301775284725188605390) (6091 * 6091) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c28 f29
    have e : (1044780202075796763714917968158729551215306107865246478655142898597301775284725188605390 * 1044780202075796763714917968158729551215306107865246478655142898597301775284725188605390) * (6091 * 6091) = (6363756210843678087787565344054821696452429503007216301488475395356165113259261123795430490) ^ 2 := by norm_num
    rwa [e] at h
  have c30 : (42694440418550236290966775893263798761499349535675414166686181427444511744856382879543543157410) ^ 2 ∣ x := by
    have hc : Nat.Coprime (6363756210843678087787565344054821696452429503007216301488475395356165113259261123795430490 * 6363756210843678087787565344054821696452429503007216301488475395356165113259261123795430490) (6709 * 6709) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c29 f30
    have e : (6363756210843678087787565344054821696452429503007216301488475395356165113259261123795430490 * 6363756210843678087787565344054821696452429503007216301488475395356165113259261123795430490) * (6709 * 6709) = (42694440418550236290966775893263798761499349535675414166686181427444511744856382879543543157410) ^ 2 := by norm_num
    rwa [e] at h
  have c31 : (321958775196287331870180457011102306460466594848528298230980494144359063067961983294637858950028810) ^ 2 ∣ x := by
    have hc : Nat.Coprime (42694440418550236290966775893263798761499349535675414166686181427444511744856382879543543157410 * 42694440418550236290966775893263798761499349535675414166686181427444511744856382879543543157410) (7541 * 7541) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c30 f31
    have e : (42694440418550236290966775893263798761499349535675414166686181427444511744856382879543543157410 * 42694440418550236290966775893263798761499349535675414166686181427444511744856382879543543157410) * (7541 * 7541) = (321958775196287331870180457011102306460466594848528298230980494144359063067961983294637858950028810) ^ 2 := by norm_num
    rwa [e] at h
  have c32 : (3641675706245206010783611149252578188374337654331703581290620369266845362361717993045648822583775869910) ^ 2 ∣ x := by
    have hc : Nat.Coprime (321958775196287331870180457011102306460466594848528298230980494144359063067961983294637858950028810 * 321958775196287331870180457011102306460466594848528298230980494144359063067961983294637858950028810) (11311 * 11311) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c31 f32
    have e : (321958775196287331870180457011102306460466594848528298230980494144359063067961983294637858950028810 * 321958775196287331870180457011102306460466594848528298230980494144359063067961983294637858950028810) * (11311 * 11311) = (3641675706245206010783611149252578188374337654331703581290620369266845362361717993045648822583775869910) ^ 2 := by norm_num
    rwa [e] at h
  have c33 : (52924473038861578954718220832087718811644249130402648146896585826555063651202847592932414338610014717402030) ^ 2 ∣ x := by
    have hc : Nat.Coprime (3641675706245206010783611149252578188374337654331703581290620369266845362361717993045648822583775869910 * 3641675706245206010783611149252578188374337654331703581290620369266845362361717993045648822583775869910) (14533 * 14533) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c32 f33
    have e : (3641675706245206010783611149252578188374337654331703581290620369266845362361717993045648822583775869910 * 3641675706245206010783611149252578188374337654331703581290620369266845362361717993045648822583775869910) * (14533 * 14533) = (52924473038861578954718220832087718811644249130402648146896585826555063651202847592932414338610014717402030) ^ 2 := by norm_num
    rwa [e] at h
  have c34 : (787463234345221433267252407760633168198454782811261001777674300513312792066247169335241392944178408980224804370) ^ 2 ∣ x := by
    have hc : Nat.Coprime (52924473038861578954718220832087718811644249130402648146896585826555063651202847592932414338610014717402030 * 52924473038861578954718220832087718811644249130402648146896585826555063651202847592932414338610014717402030) (14879 * 14879) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c33 f34
    have e : (52924473038861578954718220832087718811644249130402648146896585826555063651202847592932414338610014717402030 * 52924473038861578954718220832087718811644249130402648146896585826555063651202847592932414338610014717402030) * (14879 * 14879) = (787463234345221433267252407760633168198454782811261001777674300513312792066247169335241392944178408980224804370) ^ 2 := by norm_num
    rwa [e] at h
  have c35 : (14222373475509044306239845736564795650832291832354184953106575541570942337508490125363794797964806244591840191726570) ^ 2 ∣ x := by
    have hc : Nat.Coprime (787463234345221433267252407760633168198454782811261001777674300513312792066247169335241392944178408980224804370 * 787463234345221433267252407760633168198454782811261001777674300513312792066247169335241392944178408980224804370) (18061 * 18061) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c34 f35
    have e : (787463234345221433267252407760633168198454782811261001777674300513312792066247169335241392944178408980224804370 * 787463234345221433267252407760633168198454782811261001777674300513312792066247169335241392944178408980224804370) * (18061 * 18061) = (14222373475509044306239845736564795650832291832354184953106575541570942337508490125363794797964806244591840191726570) ^ 2 := by norm_num
    rwa [e] at h
  have c36 : (321724310389490091251451550406832242417477273539684017824223845325876286616779555125854402124761882058912016977046739970) ^ 2 ∣ x := by
    have hc : Nat.Coprime (14222373475509044306239845736564795650832291832354184953106575541570942337508490125363794797964806244591840191726570 * 14222373475509044306239845736564795650832291832354184953106575541570942337508490125363794797964806244591840191726570) (22621 * 22621) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c35 f36
    have e : (14222373475509044306239845736564795650832291832354184953106575541570942337508490125363794797964806244591840191726570 * 14222373475509044306239845736564795650832291832354184953106575541570942337508490125363794797964806244591840191726570) * (22621 * 22621) = (321724310389490091251451550406832242417477273539684017824223845325876286616779555125854402124761882058912016977046739970) ^ 2 := by norm_num
    rwa [e] at h
  have c37 : (9684866915654820216942446021896870993493318365365107988562610415844853856024914947953595067161706935619428447060038013316910) ^ 2 ∣ x := by
    have hc : Nat.Coprime (321724310389490091251451550406832242417477273539684017824223845325876286616779555125854402124761882058912016977046739970 * 321724310389490091251451550406832242417477273539684017824223845325876286616779555125854402124761882058912016977046739970) (30103 * 30103) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c36 f37
    have e : (321724310389490091251451550406832242417477273539684017824223845325876286616779555125854402124761882058912016977046739970 * 321724310389490091251451550406832242417477273539684017824223845325876286616779555125854402124761882058912016977046739970) * (30103 * 30103) = (9684866915654820216942446021896870993493318365365107988562610415844853856024914947953595067161706935619428447060038013316910) ^ 2 := by norm_num
    rwa [e] at h
  have c38 : (314012440006276235893924927367962248222033861360232896313165517512937696573895817357499412862584023973588728539027612505774172930) ^ 2 ∣ x := by
    have hc : Nat.Coprime (9684866915654820216942446021896870993493318365365107988562610415844853856024914947953595067161706935619428447060038013316910 * 9684866915654820216942446021896870993493318365365107988562610415844853856024914947953595067161706935619428447060038013316910) (32423 * 32423) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c37 f38
    have e : (9684866915654820216942446021896870993493318365365107988562610415844853856024914947953595067161706935619428447060038013316910 * 9684866915654820216942446021896870993493318365365107988562610415844853856024914947953595067161706935619428447060038013316910) * (32423 * 32423) = (314012440006276235893924927367962248222033861360232896313165517512937696573895817357499412862584023973588728539027612505774172930) ^ 2 := by norm_num
    rwa [e] at h
  have c39 : (11345583469866766679083401550731843990510305444806574776690983313259951914911429776943811286138023370189734350843606667446126642133830) ^ 2 ∣ x := by
    have hc : Nat.Coprime (314012440006276235893924927367962248222033861360232896313165517512937696573895817357499412862584023973588728539027612505774172930 * 314012440006276235893924927367962248222033861360232896313165517512937696573895817357499412862584023973588728539027612505774172930) (36131 * 36131) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c38 f39
    have e : (314012440006276235893924927367962248222033861360232896313165517512937696573895817357499412862584023973588728539027612505774172930 * 314012440006276235893924927367962248222033861360232896313165517512937696573895817357499412862584023973588728539027612505774172930) * (36131 * 36131) = (11345583469866766679083401550731843990510305444806574776690983313259951914911429776943811286138023370189734350843606667446126642133830) ^ 2 := by norm_num
    rwa [e] at h
  have c40 : (532754562994533762949719286617715198262392412771782331789078503440747562068496008035950546563183163393999355912563238283267768734678255310) ^ 2 ∣ x := by
    have hc : Nat.Coprime (11345583469866766679083401550731843990510305444806574776690983313259951914911429776943811286138023370189734350843606667446126642133830 * 11345583469866766679083401550731843990510305444806574776690983313259951914911429776943811286138023370189734350843606667446126642133830) (46957 * 46957) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c39 f40
    have e : (11345583469866766679083401550731843990510305444806574776690983313259951914911429776943811286138023370189734350843606667446126642133830 * 11345583469866766679083401550731843990510305444806574776690983313259951914911429776943811286138023370189734350843606667446126642133830) * (46957 * 46957) = (532754562994533762949719286617715198262392412771782331789078503440747562068496008035950546563183163393999355912563238283267768734678255310) ^ 2 := by norm_num
    rwa [e] at h
  have c41 : (38710479301745817749689553084929804020943695104410476010126233138508158607458988439900202663827451835371387199962757456900519344030456709079910) ^ 2 ∣ x := by
    have hc : Nat.Coprime (532754562994533762949719286617715198262392412771782331789078503440747562068496008035950546563183163393999355912563238283267768734678255310 * 532754562994533762949719286617715198262392412771782331789078503440747562068496008035950546563183163393999355912563238283267768734678255310) (72661 * 72661) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c40 f41
    have e : (532754562994533762949719286617715198262392412771782331789078503440747562068496008035950546563183163393999355912563238283267768734678255310 * 532754562994533762949719286617715198262392412771782331789078503440747562068496008035950546563183163393999355912563238283267768734678255310) * (72661 * 72661) = (38710479301745817749689553084929804020943695104410476010126233138508158607458988439900202663827451835371387199962757456900519344030456709079910) ^ 2 := by norm_num
    rwa [e] at h
  have c42 : (2896356771835923829849522051367532866651028211407096225553654889656318935168688974061773063510233773774322561688413475682753757839702801430067946110) ^ 2 ∣ x := by
    have hc : Nat.Coprime (38710479301745817749689553084929804020943695104410476010126233138508158607458988439900202663827451835371387199962757456900519344030456709079910 * 38710479301745817749689553084929804020943695104410476010126233138508158607458988439900202663827451835371387199962757456900519344030456709079910) (74821 * 74821) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c41 f42
    have e : (38710479301745817749689553084929804020943695104410476010126233138508158607458988439900202663827451835371387199962757456900519344030456709079910 * 38710479301745817749689553084929804020943695104410476010126233138508158607458988439900202663827451835371387199962757456900519344030456709079910) * (74821 * 74821) = (2896356771835923829849522051367532866651028211407096225553654889656318935168688974061773063510233773774322561688413475682753757839702801430067946110) ^ 2 := by norm_num
    rwa [e] at h
  have c43 : (258554872665021084366836984003528291473070637404100072958949218344729935023573696025520419606495058751060000759362982560723745208592429380860735481293590) ^ 2 ∣ x := by
    have hc : Nat.Coprime (2896356771835923829849522051367532866651028211407096225553654889656318935168688974061773063510233773774322561688413475682753757839702801430067946110 * 2896356771835923829849522051367532866651028211407096225553654889656318935168688974061773063510233773774322561688413475682753757839702801430067946110) (89269 * 89269) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c42 f43
    have e : (2896356771835923829849522051367532866651028211407096225553654889656318935168688974061773063510233773774322561688413475682753757839702801430067946110 * 2896356771835923829849522051367532866651028211407096225553654889656318935168688974061773063510233773774322561688413475682753757839702801430067946110) * (89269 * 89269) = (258554872665021084366836984003528291473070637404100072958949218344729935023573696025520419606495058751060000759362982560723745208592429380860735481293590) ^ 2 := by norm_num
    rwa [e] at h
  have c44 : (26927714323443950873552971373015460972045887673724810298455684242948588542900129719969875140757640883746645899085376544751695892239275742728503018170283517730) ^ 2 ∣ x := by
    have hc : Nat.Coprime (258554872665021084366836984003528291473070637404100072958949218344729935023573696025520419606495058751060000759362982560723745208592429380860735481293590 * 258554872665021084366836984003528291473070637404100072958949218344729935023573696025520419606495058751060000759362982560723745208592429380860735481293590) (104147 * 104147) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c43 f44
    have e : (258554872665021084366836984003528291473070637404100072958949218344729935023573696025520419606495058751060000759362982560723745208592429380860735481293590 * 258554872665021084366836984003528291473070637404100072958949218344729935023573696025520419606495058751060000759362982560723745208592429380860735481293590) * (104147 * 104147) = (26927714323443950873552971373015460972045887673724810298455684242948588542900129719969875140757640883746645899085376544751695892239275742728503018170283517730) ^ 2 := by norm_num
    rwa [e] at h
  have c45 : (3782724525014435886864100759567092910970090162741840176296159155396688872740981522672208150148211118426077575965816440877083983854096738511271918483506917720157210) ^ 2 ∣ x := by
    have hc : Nat.Coprime (26927714323443950873552971373015460972045887673724810298455684242948588542900129719969875140757640883746645899085376544751695892239275742728503018170283517730 * 26927714323443950873552971373015460972045887673724810298455684242948588542900129719969875140757640883746645899085376544751695892239275742728503018170283517730) (140477 * 140477) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c44 f45
    have e : (26927714323443950873552971373015460972045887673724810298455684242948588542900129719969875140757640883746645899085376544751695892239275742728503018170283517730 * 26927714323443950873552971373015460972045887673724810298455684242948588542900129719969875140757640883746645899085376544751695892239275742728503018170283517730) * (140477 * 140477) = (3782724525014435886864100759567092910970090162741840176296159155396688872740981522672208150148211118426077575965816440877083983854096738511271918483506917720157210) ^ 2 := by norm_num
    rwa [e] at h
  have c46 : (562797537556172785683527775109151650387040984502893723269518855299074767175275971924693800787200998410550247829770135890133432201796366852445547303894642725322709861010) ^ 2 ∣ x := by
    have hc : Nat.Coprime (3782724525014435886864100759567092910970090162741840176296159155396688872740981522672208150148211118426077575965816440877083983854096738511271918483506917720157210 * 3782724525014435886864100759567092910970090162741840176296159155396688872740981522672208150148211118426077575965816440877083983854096738511271918483506917720157210) (148781 * 148781) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c45 f46
    have e : (3782724525014435886864100759567092910970090162741840176296159155396688872740981522672208150148211118426077575965816440877083983854096738511271918483506917720157210 * 3782724525014435886864100759567092910970090162741840176296159155396688872740981522672208150148211118426077575965816440877083983854096738511271918483506917720157210) * (148781 * 148781) = (562797537556172785683527775109151650387040984502893723269518855299074767175275971924693800787200998410550247829770135890133432201796366852445547303894642725322709861010) ^ 2 := by norm_num
    rwa [e] at h
  have c47 : (89113924894181955057915471438558181473934456527172695036218885066910797709300372670527941110446193289324936791613633086979617788264638523783080405645981623770323202102184410) ^ 2 ∣ x := by
    have hc : Nat.Coprime (562797537556172785683527775109151650387040984502893723269518855299074767175275971924693800787200998410550247829770135890133432201796366852445547303894642725322709861010 * 562797537556172785683527775109151650387040984502893723269518855299074767175275971924693800787200998410550247829770135890133432201796366852445547303894642725322709861010) (158341 * 158341) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c46 f47
    have e : (562797537556172785683527775109151650387040984502893723269518855299074767175275971924693800787200998410550247829770135890133432201796366852445547303894642725322709861010 * 562797537556172785683527775109151650387040984502893723269518855299074767175275971924693800787200998410550247829770135890133432201796366852445547303894642725322709861010) * (158341 * 158341) = (89113924894181955057915471438558181473934456527172695036218885066910797709300372670527941110446193289324936791613633086979617788264638523783080405645981623770323202102184410) ^ 2 := by norm_num
    rwa [e] at h
  have c48 : (16742456867344223170415985027461995460778383888955624425319695469715999941230226116220777992007299456618501149597994543482469651205795491932793797371550089529097012241352100397570) ^ 2 ∣ x := by
    have hc : Nat.Coprime (89113924894181955057915471438558181473934456527172695036218885066910797709300372670527941110446193289324936791613633086979617788264638523783080405645981623770323202102184410 * 89113924894181955057915471438558181473934456527172695036218885066910797709300372670527941110446193289324936791613633086979617788264638523783080405645981623770323202102184410) (187877 * 187877) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c47 f48
    have e : (89113924894181955057915471438558181473934456527172695036218885066910797709300372670527941110446193289324936791613633086979617788264638523783080405645981623770323202102184410 * 89113924894181955057915471438558181473934456527172695036218885066910797709300372670527941110446193289324936791613633086979617788264638523783080405645981623770323202102184410) * (187877 * 187877) = (16742456867344223170415985027461995460778383888955624425319695469715999941230226116220777992007299456618501149597994543482469651205795491932793797371550089529097012241352100397570) ^ 2 := by norm_num
    rwa [e] at h
  have c49 : (3629446542159748043105947650238238837982998837831689218545228903620504183259829647700456473885334383505215297711002855130673253458043552536682972188001999958207179410692549676285622170) ^ 2 ∣ x := by
    have hc : Nat.Coprime (16742456867344223170415985027461995460778383888955624425319695469715999941230226116220777992007299456618501149597994543482469651205795491932793797371550089529097012241352100397570 * 16742456867344223170415985027461995460778383888955624425319695469715999941230226116220777992007299456618501149597994543482469651205795491932793797371550089529097012241352100397570) (216781 * 216781) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c48 f49
    have e : (16742456867344223170415985027461995460778383888955624425319695469715999941230226116220777992007299456618501149597994543482469651205795491932793797371550089529097012241352100397570 * 16742456867344223170415985027461995460778383888955624425319695469715999941230226116220777992007299456618501149597994543482469651205795491932793797371550089529097012241352100397570) * (216781 * 216781) = (3629446542159748043105947650238238837982998837831689218545228903620504183259829647700456473885334383505215297711002855130673253458043552536682972188001999958207179410692549676285622170) ^ 2 := by norm_num
    rwa [e] at h
  have c50 : (852125088614807805308457495270583952620486450144961826419267387220925592649926064516760871395272691893737952811886961330434597120132923308114964893271297552187839789221807505548014658694770) ^ 2 ∣ x := by
    have hc : Nat.Coprime (3629446542159748043105947650238238837982998837831689218545228903620504183259829647700456473885334383505215297711002855130673253458043552536682972188001999958207179410692549676285622170 * 3629446542159748043105947650238238837982998837831689218545228903620504183259829647700456473885334383505215297711002855130673253458043552536682972188001999958207179410692549676285622170) (234781 * 234781) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c49 f50
    have e : (3629446542159748043105947650238238837982998837831689218545228903620504183259829647700456473885334383505215297711002855130673253458043552536682972188001999958207179410692549676285622170 * 3629446542159748043105947650238238837982998837831689218545228903620504183259829647700456473885334383505215297711002855130673253458043552536682972188001999958207179410692549676285622170) * (234781 * 234781) = (852125088614807805308457495270583952620486450144961826419267387220925592649926064516760871395272691893737952811886961330434597120132923308114964893271297552187839789221807505548014658694770) ^ 2 := by norm_num
    rwa [e] at h
  have c51 : (215511808286659656848367293586378658041199848592612440481523334169431512562685450902998508745449811779537159383607143277041544392249937766778663886122137135221378748931876558035653935345152975470) ^ 2 ∣ x := by
    have hc : Nat.Coprime (852125088614807805308457495270583952620486450144961826419267387220925592649926064516760871395272691893737952811886961330434597120132923308114964893271297552187839789221807505548014658694770 * 852125088614807805308457495270583952620486450144961826419267387220925592649926064516760871395272691893737952811886961330434597120132923308114964893271297552187839789221807505548014658694770) (252911 * 252911) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c50 f51
    have e : (852125088614807805308457495270583952620486450144961826419267387220925592649926064516760871395272691893737952811886961330434597120132923308114964893271297552187839789221807505548014658694770 * 852125088614807805308457495270583952620486450144961826419267387220925592649926064516760871395272691893737952811886961330434597120132923308114964893271297552187839789221807505548014658694770) * (252911 * 252911) = (215511808286659656848367293586378658041199848592612440481523334169431512562685450902998508745449811779537159383607143277041544392249937766778663886122137135221378748931876558035653935345152975470) ^ 2 := by norm_num
    rwa [e] at h
  have c52 : (65406325232343199235881535032410818064897865648917727399058961257083278042187095550903726414682799726407071112809082734579169432237110362652957038790865765579741900649582012227914719799706511984316710) ^ 2 ∣ x := by
    have hc : Nat.Coprime (215511808286659656848367293586378658041199848592612440481523334169431512562685450902998508745449811779537159383607143277041544392249937766778663886122137135221378748931876558035653935345152975470 * 215511808286659656848367293586378658041199848592612440481523334169431512562685450902998508745449811779537159383607143277041544392249937766778663886122137135221378748931876558035653935345152975470) (303493 * 303493) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c51 f52
    have e : (215511808286659656848367293586378658041199848592612440481523334169431512562685450902998508745449811779537159383607143277041544392249937766778663886122137135221378748931876558035653935345152975470 * 215511808286659656848367293586378658041199848592612440481523334169431512562685450902998508745449811779537159383607143277041544392249937766778663886122137135221378748931876558035653935345152975470) * (303493 * 303493) = (65406325232343199235881535032410818064897865648917727399058961257083278042187095550903726414682799726407071112809082734579169432237110362652957038790865765579741900649582012227914719799706511984316710) ^ 2 := by norm_num
    rwa [e] at h
  have c53 : (30720762304704509592300434070908069547719943414505816299791402571800701946912899096399522163438778886295863638046410878687224669796880603344830044506720532300914553058002824905341492657443951320425699836610) ^ 2 ∣ x := by
    have hc : Nat.Coprime (65406325232343199235881535032410818064897865648917727399058961257083278042187095550903726414682799726407071112809082734579169432237110362652957038790865765579741900649582012227914719799706511984316710 * 65406325232343199235881535032410818064897865648917727399058961257083278042187095550903726414682799726407071112809082734579169432237110362652957038790865765579741900649582012227914719799706511984316710) (469691 * 469691) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c52 f53
    have e : (65406325232343199235881535032410818064897865648917727399058961257083278042187095550903726414682799726407071112809082734579169432237110362652957038790865765579741900649582012227914719799706511984316710 * 65406325232343199235881535032410818064897865648917727399058961257083278042187095550903726414682799726407071112809082734579169432237110362652957038790865765579741900649582012227914719799706511984316710) * (469691 * 469691) = (30720762304704509592300434070908069547719943414505816299791402571800701946912899096399522163438778886295863638046410878687224669796880603344830044506720532300914553058002824905341492657443951320425699836610) ^ 2 := by norm_num
    rwa [e] at h
  have c54 : (14940459052409248854533062402138792371212187800720028146893852604146407178544097130451076013267344774551153658954749049042836660886986740705294540374997903194436075503251571839039633465587374289613951027238377910) ^ 2 ∣ x := by
    have hc : Nat.Coprime (30720762304704509592300434070908069547719943414505816299791402571800701946912899096399522163438778886295863638046410878687224669796880603344830044506720532300914553058002824905341492657443951320425699836610 * 30720762304704509592300434070908069547719943414505816299791402571800701946912899096399522163438778886295863638046410878687224669796880603344830044506720532300914553058002824905341492657443951320425699836610) (486331 * 486331) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c53 f54
    have e : (30720762304704509592300434070908069547719943414505816299791402571800701946912899096399522163438778886295863638046410878687224669796880603344830044506720532300914553058002824905341492657443951320425699836610 * 30720762304704509592300434070908069547719943414505816299791402571800701946912899096399522163438778886295863638046410878687224669796880603344830044506720532300914553058002824905341492657443951320425699836610) * (486331 * 486331) = (14940459052409248854533062402138792371212187800720028146893852604146407178544097130451076013267344774551153658954749049042836660886986740705294540374997903194436075503251571839039633465587374289613951027238377910) ^ 2 := by norm_num
    rwa [e] at h
  have c55 : (7824930964567872404322000635558573255291042450936908261682333256748243442097863975199577002264652419568195768494619221694744315609611322563731667870541776816957144620148481486550456670900196997816700324956855284961310) ^ 2 ∣ x := by
    have hc : Nat.Coprime (14940459052409248854533062402138792371212187800720028146893852604146407178544097130451076013267344774551153658954749049042836660886986740705294540374997903194436075503251571839039633465587374289613951027238377910 * 14940459052409248854533062402138792371212187800720028146893852604146407178544097130451076013267344774551153658954749049042836660886986740705294540374997903194436075503251571839039633465587374289613951027238377910) (523741 * 523741) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c54 f55
    have e : (14940459052409248854533062402138792371212187800720028146893852604146407178544097130451076013267344774551153658954749049042836660886986740705294540374997903194436075503251571839039633465587374289613951027238377910 * 14940459052409248854533062402138792371212187800720028146893852604146407178544097130451076013267344774551153658954749049042836660886986740705294540374997903194436075503251571839039633465587374289613951027238377910) * (523741 * 523741) = (7824930964567872404322000635558573255291042450936908261682333256748243442097863975199577002264652419568195768494619221694744315609611322563731667870541776816957144620148481486550456670900196997816700324956855284961310) ^ 2 := by norm_num
    rwa [e] at h
  have c56 : (5937017695677546397203635864217991844560227929841811342294498394225851495066354431767150258505261994951396743625690936695675049326796008380102692095084032866106711294789877506771914540368777368350462854254839767213979697610) ^ 2 ∣ x := by
    have hc : Nat.Coprime (7824930964567872404322000635558573255291042450936908261682333256748243442097863975199577002264652419568195768494619221694744315609611322563731667870541776816957144620148481486550456670900196997816700324956855284961310 * 7824930964567872404322000635558573255291042450936908261682333256748243442097863975199577002264652419568195768494619221694744315609611322563731667870541776816957144620148481486550456670900196997816700324956855284961310) (758731 * 758731) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c55 f56
    have e : (7824930964567872404322000635558573255291042450936908261682333256748243442097863975199577002264652419568195768494619221694744315609611322563731667870541776816957144620148481486550456670900196997816700324956855284961310 * 7824930964567872404322000635558573255291042450936908261682333256748243442097863975199577002264652419568195768494619221694744315609611322563731667870541776816957144620148481486550456670900196997816700324956855284961310) * (758731 * 758731) = (5937017695677546397203635864217991844560227929841811342294498394225851495066354431767150258505261994951396743625690936695675049326796008380102692095084032866106711294789877506771914540368777368350462854254839767213979697610) ^ 2 := by norm_num
    rwa [e] at h
  have c57 : (5774705568895417956250485663326136165521795858467866062007509102626110941042735367957068137587986637271420508051708172177351989153250732306999064595896530491580219914701617045614277168749635363877129550282366702818116706657040210) ^ 2 ∣ x := by
    have hc : Nat.Coprime (5937017695677546397203635864217991844560227929841811342294498394225851495066354431767150258505261994951396743625690936695675049326796008380102692095084032866106711294789877506771914540368777368350462854254839767213979697610 * 5937017695677546397203635864217991844560227929841811342294498394225851495066354431767150258505261994951396743625690936695675049326796008380102692095084032866106711294789877506771914540368777368350462854254839767213979697610) (972661 * 972661) := by norm_num
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc c56 f57
    have e : (5937017695677546397203635864217991844560227929841811342294498394225851495066354431767150258505261994951396743625690936695675049326796008380102692095084032866106711294789877506771914540368777368350462854254839767213979697610 * 5937017695677546397203635864217991844560227929841811342294498394225851495066354431767150258505261994951396743625690936695675049326796008380102692095084032866106711294789877506771914540368777368350462854254839767213979697610) * (972661 * 972661) = (5774705568895417956250485663326136165521795858467866062007509102626110941042735367957068137587986637271420508051708172177351989153250732306999064595896530491580219914701617045614277168749635363877129550282366702818116706657040210) ^ 2 := by norm_num
    rwa [e] at h

  exact c57

/-- `H1` is proved: it is the contrapositive of the round-2 forced-divisibility chain. -/
theorem H1_proof : H1 := by
  intro x hx hd h8 hnot
  by_contra hno
  have huniq : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x := by
    intro y hy hφ
    by_contra hne
    exact hno ⟨y, hy, hne, hφ⟩
  exact hnot (forced_chain_round_two hx h8 hd huniq)

end OMA.R_oeis_a014197_R1_H1_R6
