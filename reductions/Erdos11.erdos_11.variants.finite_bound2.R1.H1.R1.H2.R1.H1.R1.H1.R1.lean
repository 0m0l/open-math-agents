import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1

/-
Reduction `Erdos11.erdos_11.variants.finite_bound2.R1.H1.R1.H2.R1.H1.R1.H1.R1`
of step `Erdos11.erdos_11.variants.finite_bound2.R1.H1.R1.H2.R1.H1.R1.H1`.
Credit: `@ywb10150011`.

References:
- C. Hercher, "On the Sum of Squarefree Integers and a Power of Two", arXiv:2411.01964, Theorem 5.
- Segmented square-divisor sieve structure adapted from `@lettucrisp`'s parent reduction.

This reduction proves two substantive results on `[2^30 + 2^21, 2^35)`:
1. No odd multiple of `3` in `[2^30 + 2^21, 2^35)` can have two distinct primes `p_a, p_b ≥ 2^16`
   with `p_a^2 ∣ n - 2^(a+1)` and `p_b^2 ∣ n - 2^(b+1)` (for `a ≠ b` in `Fin 13`). Thus at least
   12 of the 13 primes satisfy `p_i < 2^16` throughout the entire range.
2. The next `2^20`-wide band `[2^30 + 2^21, 2^30 + 2^21 + 2^20)` is completely eliminated by the
   segmented square-divisor sieve on the first 6 shifts.

The remaining interval `[2^30 + 2^21 + 2^20, 2^35)` with the stronger bound (at most one prime
`≥ 2^16`) is split at `2^33` into `H1` and `H2`.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/- ### Part A: Elimination of two large primes `p a ≥ 2 ^ 16`, `p b ≥ 2 ^ 16` on `[2^30 + 2^21, 2^35)` -/

private def isPow2 (x : Nat) : Bool :=
  x == 2 || x == 4 || x == 8 || x == 16 || x == 32 || x == 64 || x == 128 ||
  x == 256 || x == 512 || x == 1024 || x == 2048 || x == 4096 || x == 8192

private def isPow2Diff (d : Nat) : Bool :=
  [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096].any fun y => isPow2 (d + y)

private def okPair (v up2 q : Nat) : Bool :=
  let vq2 := v * (q * q)
  if Nat.ble (up2 + 8192) vq2 then true
  else if Nat.ble (vq2 + 8192) up2 then true
  else
    let d := if Nat.ble vq2 up2 then up2 - vq2 else vq2 - up2
    q % 2 == 0 || q % 3 == 0 || q % 5 == 0 || !isPow2Diff d

private def okP (u v A B p : Nat) : Bool :=
  let up2 := u * (p * p)
  let q0 := (p * A) / B
  okPair v up2 q0 && okPair v up2 (q0 + 1)

private def okWheel30 (u v A B base : Nat) : Bool :=
  okP u v A B (base + 1) && okP u v A B (base + 7) &&
  okP u v A B (base + 11) && okP u v A B (base + 13) &&
  okP u v A B (base + 17) && okP u v A B (base + 19) &&
  okP u v A B (base + 23) && okP u v A B (base + 29)

private def okWheels (u v A B base : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => okWheel30 u v A B base && okWheels u v A B (base + 30) n

set_option maxHeartbeats 0 in
private theorem noCol_5_1_0 : okWheels 5 1 223606798 100000000 65520 150 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem noCol_5_1_1 : okWheels 5 1 223606798 100000000 70020 150 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem noCol_5_1_2 : okWheels 5 1 223606798 100000000 74520 150 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem noCol_5_1_3 : okWheels 5 1 223606798 100000000 79020 135 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem noCol_7_1 : okWheels 7 1 264575131 100000000 65520 155 = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem noCol_7_5 : okWheels 7 5 118321596 100000000 65520 155 = true := by decide +kernel

private theorem isPow2_pow {a : Nat} (ha : a < 13) : isPow2 (2 ^ (a + 1)) = true := by
  interval_cases a <;> decide

private theorem pow2_mem_list {b : Nat} (hb : b < 12) :
    2 ^ (b + 1) ∈ ([2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] : List Nat) := by
  interval_cases b <;> decide

private theorem isPow2Diff_sub {a b : Nat} (ha : a < 13) (hba : b < a) :
    isPow2Diff (2 ^ (a + 1) - 2 ^ (b + 1)) = true := by
  unfold isPow2Diff
  rw [List.any_eq_true]
  refine ⟨2 ^ (b + 1), pow2_mem_list (by omega), ?_⟩
  have hle : 2 ^ (b + 1) ≤ 2 ^ (a + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  rw [Nat.sub_add_cancel hle]
  exact isPow2_pow ha

private theorem okPair_sound {v up2 q a b : Nat}
    (hok : okPair v up2 q = true)
    (ha : a < 13) (hb : b < 13) (hab : a ≠ b)
    (heq : up2 + 2 ^ (a + 1) = v * (q * q) + 2 ^ (b + 1))
    (hq2 : q % 2 ≠ 0) (hq3 : q % 3 ≠ 0) (hq5 : q % 5 ≠ 0) : False := by
  have hpa_le : 2 ^ (a + 1) ≤ 8192 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a + 1 ≤ 13)).trans (by decide)
  have hpb_le : 2 ^ (b + 1) ≤ 8192 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b + 1 ≤ 13)).trans (by decide)
  have hpa_ge : 2 ≤ 2 ^ (a + 1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ a + 1)
    simpa using this
  have hpb_ge : 2 ≤ 2 ^ (b + 1) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ b + 1)
    simpa using this
  have hble1 : Nat.ble (up2 + 8192) (v * (q * q)) = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  have hble2 : Nat.ble (v * (q * q) + 8192) up2 = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  unfold okPair at hok
  dsimp only at hok
  rw [hble1, hble2] at hok
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
  have hfalse : isPow2Diff (if Nat.ble (v * (q * q)) up2 = true then up2 - v * (q * q) else v * (q * q) - up2) = false := by
    rcases hok with ((h | h) | h) | h
    · exact (hq2 h).elim
    · exact (hq3 h).elim
    · exact (hq5 h).elim
    · exact h
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have hpow_lt : 2 ^ (a + 1) < 2 ^ (b + 1) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hble3 : Nat.ble (v * (q * q)) up2 = true := by
      rw [Nat.ble_eq]; omega
    rw [hble3, if_pos rfl] at hfalse
    have hd : up2 - v * (q * q) = 2 ^ (b + 1) - 2 ^ (a + 1) := by omega
    rw [hd, isPow2Diff_sub hb hlt] at hfalse
    exact Bool.noConfusion hfalse
  · have hpow_lt : 2 ^ (b + 1) < 2 ^ (a + 1) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hble3 : Nat.ble (v * (q * q)) up2 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    rw [hble3, if_neg Bool.false_ne_true] at hfalse
    have hd : v * (q * q) - up2 = 2 ^ (a + 1) - 2 ^ (b + 1) := by omega
    rw [hd, isPow2Diff_sub ha hgt] at hfalse
    exact Bool.noConfusion hfalse

private theorem okP_sound {u v A B p q a b : Nat}
    (hok : okP u v A B p = true)
    (hq_eq : q = (p * A) / B ∨ q = (p * A) / B + 1)
    (ha : a < 13) (hb : b < 13) (hab : a ≠ b)
    (heq : u * (p * p) + 2 ^ (a + 1) = v * (q * q) + 2 ^ (b + 1))
    (hq2 : q % 2 ≠ 0) (hq3 : q % 3 ≠ 0) (hq5 : q % 5 ≠ 0) : False := by
  unfold okP at hok
  rw [Bool.and_eq_true] at hok
  rcases hq_eq with rfl | rfl
  · exact okPair_sound hok.1 ha hb hab heq hq2 hq3 hq5
  · exact okPair_sound hok.2 ha hb hab heq hq2 hq3 hq5

private theorem okWheel30_get {u v A B base p : Nat}
    (hok : okWheel30 u v A B base = true)
    (hbase30 : base % 30 = 0) (hlo : base ≤ p) (hhi : p < base + 30)
    (hp2 : p % 2 ≠ 0) (hp3 : p % 3 ≠ 0) (hp5 : p % 5 ≠ 0) :
    okP u v A B p = true := by
  unfold okWheel30 at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨h1, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩, h29⟩
  set k := p - base
  have hk : k < 30 := by omega
  have hp' : p = base + k := by omega
  rw [hp'] at hp2 hp3 hp5 ⊢
  interval_cases k <;> first | assumption | omega

private theorem okWheels_get {u v A B : Nat} : ∀ (n base p : Nat),
    okWheels u v A B base n = true →
    base % 30 = 0 → base ≤ p → p < base + 30 * n →
    p % 2 ≠ 0 → p % 3 ≠ 0 → p % 5 ≠ 0 →
    okP u v A B p = true
  | 0, _, _, _, _, hlo, hhi, _, _, _ => by omega
  | n + 1, base, p, hok, hbase30, hlo, hhi, hp2, hp3, hp5 => by
    unfold okWheels at hok
    rw [Bool.and_eq_true] at hok
    by_cases hlt : p < base + 30
    · exact okWheel30_get hok.1 hbase30 hlo hlt hp2 hp3 hp5
    · exact okWheels_get n (base + 30) p hok.2 (by omega) (by omega) (by omega) hp2 hp3 hp5

private theorem cofactor_options {n p i u : Nat}
    (hodd : Odd n) (hlo : 2 ^ 30 + 2 ^ 21 ≤ n) (hhi : n < 2 ^ 35) (h3 : 3 ∣ n)
    (hi : i < 13) (hp : 2 ^ 16 ≤ p) (heq : n - 2 ^ (i + 1) = p ^ 2 * u) :
    u = 1 ∨ u = 5 ∨ u = 7 := by
  have hpow : 2 ^ (i + 1) ≤ 8192 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i + 1 ≤ 13)).trans (by decide)
  have hsub_pos : 0 < n - 2 ^ (i + 1) := by omega
  have hp2 : 2 ^ 32 ≤ p ^ 2 := by
    have := Nat.pow_le_pow_left hp 2
    simpa using this
  have hu_pos : 0 < u := by
    by_contra h0
    have : u = 0 := by omega
    rw [this, mul_zero] at heq
    omega
  have hu_lt : u < 8 := by
    by_contra hge
    have h1 : 2 ^ 32 * 8 ≤ p ^ 2 * u := Nat.mul_le_mul hp2 (by omega)
    have hle : 2 ^ 32 * 8 ≤ n := h1.trans (heq ▸ Nat.sub_le n _)
    linarith [hle, hhi]
  have hsub_odd : Odd (n - 2 ^ (i + 1)) := by
    obtain ⟨k, hk⟩ := hodd
    have heven : 2 ∣ 2 ^ (i + 1) := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := heven
    refine ⟨k - m, ?_⟩
    omega
  have hu_odd : Odd u := by
    rw [heq] at hsub_odd
    exact (Nat.odd_mul.mp hsub_odd).2
  have hu_not3 : ¬ 3 ∣ u := by
    intro h3u
    have h3sub : 3 ∣ n - 2 ^ (i + 1) := by
      rw [heq]
      exact dvd_mul_of_dvd_right h3u _
    have hrestore : n - 2 ^ (i + 1) + 2 ^ (i + 1) = n := Nat.sub_add_cancel (by omega)
    have h3pow : 3 ∣ 2 ^ (i + 1) := (Nat.dvd_add_iff_right h3sub).mpr (hrestore.symm ▸ h3)
    exact (by decide : ¬ (3 : Nat) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3pow)
  obtain ⟨r, hr⟩ := hu_odd
  omega

private theorem prime_mod_235 {p : Nat} (hprime : p.Prime) (hge : 65536 ≤ p) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp hd
    omega
  · intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp hd
    omega
  · intro h
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hprime).mp hd
    omega

private theorem no_collision_gt {n p q a b u v : Nat}
    (hlo : 2 ^ 30 + 2 ^ 21 ≤ n) (hhi : n < 2 ^ 35)
    (hp_prime : p.Prime) (hq_prime : q.Prime) (hp : 65536 ≤ p) (hq : 65536 ≤ q)
    (ha : a < 13) (hb : b < 13) (hab : a ≠ b)
    (huv : (u = 5 ∧ v = 1) ∨ (u = 7 ∧ v = 1) ∨ (u = 7 ∧ v = 5))
    (heqa : n - 2 ^ (a + 1) = p ^ 2 * u) (heqb : n - 2 ^ (b + 1) = q ^ 2 * v) :
    False := by
  have hpow_a : 2 ^ (a + 1) ≤ 8192 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a + 1 ≤ 13)).trans (by decide)
  have hpow_b : 2 ^ (b + 1) ≤ 8192 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b + 1 ≤ 13)).trans (by decide)
  have heq : u * (p * p) + 2 ^ (a + 1) = v * (q * q) + 2 ^ (b + 1) := by
    have h1 : n - 2 ^ (a + 1) + 2 ^ (a + 1) = n := Nat.sub_add_cancel (by omega)
    have h2 : n - 2 ^ (b + 1) + 2 ^ (b + 1) = n := Nat.sub_add_cancel (by omega)
    rw [heqa, pow_two] at h1
    rw [heqb, pow_two] at h2
    linarith
  have ⟨hp2, hp3, hp5⟩ := prime_mod_235 hp_prime hp
  have ⟨hq2, hq3, hq5⟩ := prime_mod_235 hq_prime hq
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hp_ub : p < 83070 := by
      by_contra! hge
      have hmul := (Nat.mul_le_mul_right 5 (Nat.pow_le_pow_left hge 2)).trans (heqa ▸ Nat.sub_le n _)
      linarith [hmul, hhi]
    have hp2_ub : p * p ≤ 83070 * 83070 := Nat.mul_le_mul hp_ub.le hp_ub.le
    have hq_approx : q = (p * 223606798) / 100000000 ∨ q = (p * 223606798) / 100000000 + 1 := by
      have h1 : p * 223606798 < (q + 1) * 100000000 := by
        by_contra! hle
        have hsq : ((q + 1) * 100000000) * ((q + 1) * 100000000) ≤ (p * 223606798) * (p * 223606798) :=
          Nat.mul_le_mul hle hle
        have hL : ((q + 1) * 100000000) * ((q + 1) * 100000000) =
            10000000000000000 * (1 * (q * q)) + 20000000000000000 * q + 10000000000000000 := by ring
        have hR : (p * 223606798) * (p * 223606798) = 50000000111812804 * (p * p) := by ring
        linarith [hsq, hL, hR, heq, hpow_a, hpow_b, hq, hp2_ub,
          Nat.zero_le (2 ^ (a + 1)), Nat.zero_le (2 ^ (b + 1))]
      have h2 : q * 100000000 < p * 223606798 + 100000000 := by
        by_contra! hle
        have hsq : (p * 223606798 + 100000000) * (p * 223606798 + 100000000) ≤
            (q * 100000000) * (q * 100000000) := Nat.mul_le_mul hle hle
        have hL : (p * 223606798 + 100000000) * (p * 223606798 + 100000000) =
            50000000111812804 * (p * p) + 44721359600000000 * p + 10000000000000000 := by ring
        have hR : (q * 100000000) * (q * 100000000) = 10000000000000000 * (1 * (q * q)) := by ring
        linarith [hsq, hL, hR, heq, hpow_a, hpow_b, hp, Nat.zero_le (p * p),
          Nat.zero_le (2 ^ (a + 1)), Nat.zero_le (2 ^ (b + 1))]
      omega
    have hok : okP 5 1 223606798 100000000 p = true := by
      by_cases h1 : p < 70020
      · exact okWheels_get 150 65520 p noCol_5_1_0 (by decide) (by omega) (by omega) hp2 hp3 hp5
      · by_cases h2 : p < 74520
        · exact okWheels_get 150 70020 p noCol_5_1_1 (by decide) (by omega) (by omega) hp2 hp3 hp5
        · by_cases h3 : p < 79020
          · exact okWheels_get 150 74520 p noCol_5_1_2 (by decide) (by omega) (by omega) hp2 hp3 hp5
          · exact okWheels_get 135 79020 p noCol_5_1_3 (by decide) (by omega) (by omega) hp2 hp3 hp5
    exact okP_sound hok hq_approx ha hb hab heq hq2 hq3 hq5
  · have hp_ub : p < 70170 := by
      by_contra! hge
      have hmul := (Nat.mul_le_mul_right 7 (Nat.pow_le_pow_left hge 2)).trans (heqa ▸ Nat.sub_le n _)
      linarith [hmul, hhi]
    have hp2_ub : p * p ≤ 70170 * 70170 := Nat.mul_le_mul hp_ub.le hp_ub.le
    have hq_approx : q = (p * 264575131) / 100000000 ∨ q = (p * 264575131) / 100000000 + 1 := by
      have h1 : p * 264575131 < (q + 1) * 100000000 := by
        by_contra! hle
        have hsq : ((q + 1) * 100000000) * ((q + 1) * 100000000) ≤ (p * 264575131) * (p * 264575131) :=
          Nat.mul_le_mul hle hle
        have hL : ((q + 1) * 100000000) * ((q + 1) * 100000000) =
            10000000000000000 * (1 * (q * q)) + 20000000000000000 * q + 10000000000000000 := by ring
        have hR : (p * 264575131) * (p * 264575131) = 69999999943667161 * (p * p) := by ring
        linarith [hsq, hL, hR, heq, hpow_a, hpow_b, hq, Nat.zero_le (p * p),
          Nat.zero_le (2 ^ (a + 1)), Nat.zero_le (2 ^ (b + 1))]
      have h2 : q * 100000000 < p * 264575131 + 100000000 := by
        by_contra! hle
        have hsq : (p * 264575131 + 100000000) * (p * 264575131 + 100000000) ≤
            (q * 100000000) * (q * 100000000) := Nat.mul_le_mul hle hle
        have hL : (p * 264575131 + 100000000) * (p * 264575131 + 100000000) =
            69999999943667161 * (p * p) + 52915026200000000 * p + 10000000000000000 := by ring
        have hR : (q * 100000000) * (q * 100000000) = 10000000000000000 * (1 * (q * q)) := by ring
        linarith [hsq, hL, hR, heq, hpow_a, hpow_b, hp, hp2_ub,
          Nat.zero_le (2 ^ (a + 1)), Nat.zero_le (2 ^ (b + 1))]
      omega
    have hok : okP 7 1 264575131 100000000 p = true :=
      okWheels_get 155 65520 p noCol_7_1 (by decide) (by omega) (by omega) hp2 hp3 hp5
    exact okP_sound hok hq_approx ha hb hab heq hq2 hq3 hq5
  · have hp_ub : p < 70170 := by
      by_contra! hge
      have hmul := (Nat.mul_le_mul_right 7 (Nat.pow_le_pow_left hge 2)).trans (heqa ▸ Nat.sub_le n _)
      linarith [hmul, hhi]
    have hp2_ub : p * p ≤ 70170 * 70170 := Nat.mul_le_mul hp_ub.le hp_ub.le
    have hq_approx : q = (p * 118321596) / 100000000 ∨ q = (p * 118321596) / 100000000 + 1 := by
      have h1 : p * 118321596 < (q + 1) * 100000000 := by
        by_contra! hle
        have hsq : 5 * (((q + 1) * 100000000) * ((q + 1) * 100000000)) ≤
            5 * ((p * 118321596) * (p * 118321596)) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul hle hle)
        have hL : 5 * (((q + 1) * 100000000) * ((q + 1) * 100000000)) =
            10000000000000000 * (5 * (q * q)) + 100000000000000000 * q + 50000000000000000 := by ring
        have hR : 5 * ((p * 118321596) * (p * 118321596)) = 70000000399936080 * (p * p) := by ring
        linarith [hsq, hL, hR, heq, hpow_a, hpow_b, hq, hp2_ub,
          Nat.zero_le (2 ^ (a + 1)), Nat.zero_le (2 ^ (b + 1))]
      have h2 : q * 100000000 < p * 118321596 + 100000000 := by
        by_contra! hle
        have hsq : 5 * ((p * 118321596 + 100000000) * (p * 118321596 + 100000000)) ≤
            5 * ((q * 100000000) * (q * 100000000)) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul hle hle)
        have hL : 5 * ((p * 118321596 + 100000000) * (p * 118321596 + 100000000)) =
            70000000399936080 * (p * p) + 118321596000000000 * p + 50000000000000000 := by ring
        have hR : 5 * ((q * 100000000) * (q * 100000000)) = 10000000000000000 * (5 * (q * q)) := by ring
        linarith [hsq, hL, hR, heq, hpow_a, hpow_b, hp, Nat.zero_le (p * p),
          Nat.zero_le (2 ^ (a + 1)), Nat.zero_le (2 ^ (b + 1))]
      omega
    have hok : okP 7 5 118321596 100000000 p = true :=
      okWheels_get 155 65520 p noCol_7_5 (by decide) (by omega) (by omega) hp2 hp3 hp5
    exact okP_sound hok hq_approx ha hb hab heq hq2 hq3 hq5

private theorem no_two_large_primes {n : Nat} (hodd : Odd n) (hlo : 2 ^ 30 + 2 ^ 21 ≤ n)
    (hhi : n < 2 ^ 35) (h3 : 3 ∣ n)
    {p : Fin 13 → Nat} (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1))
    {a b : Fin 13} (hab : a ≠ b) (ha : 2 ^ 16 ≤ p a) (hb : 2 ^ 16 ≤ p b) : False := by
  obtain ⟨u, hu⟩ := (hp a).2.2.2
  obtain ⟨v, hv⟩ := (hp b).2.2.2
  have hu_opt := cofactor_options hodd hlo hhi h3 a.isLt ha hu
  have hv_opt := cofactor_options hodd hlo hhi h3 b.isLt hb hv
  have hpa_ne_pb : p a ≠ p b := fun h => hab (hinj h)
  have huv_ne : u ≠ v := by
    intro hEq
    subst hEq
    have hpow_a : 2 ^ (a.val + 1) ≤ 8192 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a.val + 1 ≤ 13)).trans (by decide)
    have hpow_b : 2 ^ (b.val + 1) ≤ 8192 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b.val + 1 ≤ 13)).trans (by decide)
    have h1 : n = p a ^ 2 * u + 2 ^ (a.val + 1) := by
      have := Nat.sub_add_cancel (show 2 ^ (a.val + 1) ≤ n by omega); omega
    have h2 : n = p b ^ 2 * u + 2 ^ (b.val + 1) := by
      have := Nat.sub_add_cancel (show 2 ^ (b.val + 1) ≤ n by omega); omega
    have hu1 : 1 ≤ u := by omega
    rcases Nat.lt_or_gt_of_ne hpa_ne_pb with hlt | hgt
    · have hgap : p a ^ 2 + 131073 ≤ p b ^ 2 := by nlinarith
      have hgapu : p a ^ 2 * u + 131073 ≤ p b ^ 2 * u := by nlinarith
      linarith [Nat.zero_le (2 ^ (b.val + 1))]
    · have hgap : p b ^ 2 + 131073 ≤ p a ^ 2 := by nlinarith
      have hgapu : p b ^ 2 * u + 131073 ≤ p a ^ 2 * u := by nlinarith
      linarith [Nat.zero_le (2 ^ (a.val + 1))]
  have hab_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases hu_opt with rfl | rfl | rfl <;> rcases hv_opt with rfl | rfl | rfl
  · exact huv_ne rfl
  · exact no_collision_gt hlo hhi (hp b).1 (hp a).1 hb ha b.isLt a.isLt hab_val.symm (Or.inl ⟨rfl, rfl⟩) hv hu
  · exact no_collision_gt hlo hhi (hp b).1 (hp a).1 hb ha b.isLt a.isLt hab_val.symm (Or.inr (Or.inl ⟨rfl, rfl⟩)) hv hu
  · exact no_collision_gt hlo hhi (hp a).1 (hp b).1 ha hb a.isLt b.isLt hab_val (Or.inl ⟨rfl, rfl⟩) hu hv
  · exact huv_ne rfl
  · exact no_collision_gt hlo hhi (hp b).1 (hp a).1 hb ha b.isLt a.isLt hab_val.symm (Or.inr (Or.inr ⟨rfl, rfl⟩)) hv hu
  · exact no_collision_gt hlo hhi (hp a).1 (hp b).1 ha hb a.isLt b.isLt hab_val (Or.inr (Or.inl ⟨rfl, rfl⟩)) hu hv
  · exact no_collision_gt hlo hhi (hp a).1 (hp b).1 ha hb a.isLt b.isLt hab_val (Or.inr (Or.inr ⟨rfl, rfl⟩)) hu hv
  · exact huv_ne rfl

private lemma exists_at_most_one_large {n : Nat} (hodd : Odd n) (hlo : 2 ^ 30 + 2 ^ 21 ≤ n)
    (hhi : n < 2 ^ 35) (h3 : 3 ∣ n)
    {p : Fin 13 → Nat} (hinj : Function.Injective p)
    (hp : ∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) :
    ∃ excl : Fin 13, ∀ i : Fin 13, i ≠ excl → p i < 2 ^ 16 := by
  by_cases h : ∃ e : Fin 13, 2 ^ 16 ≤ p e
  · obtain ⟨e, he⟩ := h
    refine ⟨e, fun i hie => ?_⟩
    by_contra! hge
    exact no_two_large_primes hodd hlo hhi h3 hinj hp hie hge he
  · push Not at h
    exact ⟨⟨0, by decide⟩, fun i _ => h i⟩

/- ### Part B: Segmented square-divisor sieve on `[2^30 + 2^21, 2^30 + 2^21 + 2^20)` -/

private def first (base d : Nat) : Nat :=
  (d / 2 + d - base % d) % d

private def progression (base width p : Nat) : List Nat :=
  let d := p * p
  (List.range (width / d + 1)).filterMap fun k =>
    let j := first base d + k * d
    if j < width then some j else none

private theorem first_spec {base d j : Nat} (hd : 0 < d) (odd : d % 2 = 1)
    (divides : d ∣ 2 * (base + j) + 1) : j % d = first base d := by
  have remBound := Nat.mod_lt (base + j) hd
  have baseBound := Nat.mod_lt base hd
  have remDiv : d ∣ 2 * ((base + j) % d) + 1 := by
    have decomp := Nat.mod_add_div (base + j) d
    have h : d ∣ 2 * (d * ((base + j) / d)) := by
      rw [Nat.mul_left_comm]
      exact dvd_mul_right _ _
    have eq : (2 * (base + j) + 1) - 2 * (d * ((base + j) / d)) =
        2 * ((base + j) % d) + 1 := by omega
    rw [← eq]
    exact Nat.dvd_sub divides h
  obtain ⟨q, hq⟩ := remDiv
  have two : 2 * ((base + j) % d) + 1 < 2 * d := by omega
  have qpos : 0 < q := by by_contra! h; simp [show q = 0 by omega] at hq
  have qlt : q < 2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left d h
    omega
  have rem : (base + j) % d = d / 2 := by
    rw [show q = 1 by omega, Nat.mul_one] at hq
    omega
  have firstRem : (base + first base d) % d = d / 2 := by
    unfold first
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show base % d + (d / 2 + d - base % d) = d / 2 + d by omega]
    simp [Nat.mod_eq_of_lt (show d / 2 < d by omega)]
  exact Nat.ModEq.add_left_cancel' base (show (base + j) % d = (base + first base d) % d by
    rw [rem, firstRem]) |>.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hd))

private theorem mem_progression {base width p j : Nat}
    (odd : Odd p) (ltWidth : j < width) (divides : p ^ 2 ∣ 2 * (base + j) + 1) :
    j ∈ progression base width p := by
  let d := p * p
  have dh : 0 < d := Nat.mul_pos (by obtain ⟨k, h⟩ := odd; omega)
    (by obtain ⟨k, h⟩ := odd; omega)
  have dodd : d % 2 = 1 := by
    change (p * p) % 2 = 1
    rw [Nat.mul_mod, Nat.odd_iff.mp odd]
  have rem := first_spec dh dodd (by simpa only [pow_two] using divides)
  have jval : first base d + j / d * d = j := by
    rw [← rem, Nat.mul_comm (j / d)]
    exact Nat.mod_add_div _ _
  unfold progression
  apply List.mem_filterMap.mpr
  refine ⟨j / d, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ltWidth.le)), ?_⟩
  change (if first base d + j / d * d < width then some (first base d + j / d * d) else none) = some j
  simp [jval, ltWidth]

private def addBit (mask j : Nat) : Nat := mask ||| (1 <<< j)

private def sieve (base width limit : Nat) : Nat :=
  (List.range limit).foldl
    (fun mask k => (progression base width (2 * k + 5)).foldl addBit mask) 0

private theorem keepOrMem (l : List Nat) (acc j : Nat)
    (covered : acc.testBit j = true ∨ j ∈ l) : (l.foldl addBit acc).testBit j = true := by
  induction l generalizing acc with
  | nil => exact covered.resolve_right (by simp)
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases covered with h | h
    · left; simp [addBit, Nat.testBit_or, h]
    · rcases List.mem_cons.mp h with rfl | h
      · left; simp [addBit, Nat.testBit_or, Nat.testBit_shiftLeft]
      · exact Or.inr h

private theorem sieve_cover {base width limit p j : Nat}
    (hp : Odd p) (pmin : 5 ≤ p) (pmax : p < 2 * limit + 5) (hj : j < width)
    (hdiv : p ^ 2 ∣ 2 * (base + j) + 1) : (sieve base width limit).testBit j = true := by
  let target := (p - 5) / 2
  have pval : 2 * target + 5 = p := by
    obtain ⟨k, hk⟩ := hp
    dsimp [target]
    omega
  have targetBound : target < limit := by omega
  have generalized (l : List Nat) (acc : Nat)
      (condition : acc.testBit j = true ∨ target ∈ l) :
      (l.foldl (fun m k => (progression base width (2 * k + 5)).foldl addBit m) acc).testBit j = true := by
    induction l generalizing acc with
    | nil => exact condition.resolve_right (by simp)
    | cons x xs ih =>
      simp only [List.foldl_cons]
      apply ih
      rcases condition with prev | member
      · exact Or.inl (keepOrMem _ _ _ (Or.inl prev))
      · rcases List.mem_cons.mp member with rfl | later
        · left
          apply keepOrMem
          right
          rw [pval]
          exact mem_progression hp hj hdiv
        · exact Or.inr later
  exact generalized _ _ (Or.inr (List.mem_range.mpr targetBound))

private def shift (i : Nat) : Nat := 32 - 2 ^ i

private def intersect (width mask : Nat) : Nat :=
  (List.range 6).foldl (fun m i => m &&& (mask >>> shift i)) (2 ^ width - 1)

private theorem intersect_cover {width mask j : Nat} (hj : j < width)
    (hits : ∀ i : Fin 6, mask.testBit (j + shift i.val) = true) :
    (intersect width mask).testBit j = true := by
  have keep (l : List Nat) (acc : Nat) (ok : acc.testBit j = true)
      (bounded : ∀ k ∈ l, k < 6) :
      (l.foldl (fun m k => m &&& (mask >>> shift k)) acc).testBit j = true := by
    induction l generalizing acc with
    | nil => exact ok
    | cons k ks ih =>
      apply ih
      · simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
        exact ⟨ok, by simpa only [Nat.add_comm] using hits ⟨k, bounded k (by simp)⟩⟩
      · exact fun k hk => bounded k (by simp [hk])
  apply keep
  · simp [hj]
  · exact fun k hk => List.mem_range.mp hk

private def width : Nat := 65536
private def start (b : Nat) : Nat := (2 ^ 29 + 2 ^ 20) + b * width - 32
private def rejected (b : Nat) : Nat :=
  intersect width (sieve (start b) (width + 32) 16406)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checked (b : Fin 8) : rejected b.val = 0 := by
  fin_cases b <;> decide +kernel

private theorem block {n b : Nat} (odd : Odd n) (lo : (2 ^ 29 + 2 ^ 20) + b * width ≤ n / 2)
    (hi : n / 2 < (2 ^ 29 + 2 ^ 20) + (b + 1) * width)
    (bound : n < 2 ^ 30 + 2 ^ 21 + 2 ^ 20)
    (cert : rejected b = 0) (p : Fin 6 → Nat)
    (hp : ∀ i, (p i).Prime ∧ 3 < p i ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) :
    False := by
  let j := n / 2 - ((2 ^ 29 + 2 ^ 20) + b * width)
  have hj : j < width := by dsimp [j]; rw [Nat.add_mul, one_mul] at hi; omega
  have nval : n = 2 * ((2 ^ 29 + 2 ^ 20) + b * width + j) + 1 := by
    obtain ⟨k, hk⟩ := odd
    dsimp [j]
    omega
  have hit (i : Fin 6) :
      (sieve (start b) (width + 32) 16406).testBit (j + shift i.val) = true := by
    obtain ⟨prime, min, divides⟩ := hp i
    have notTwo : p i ≠ 2 := by omega
    have oddp := prime.odd_of_ne_two notTwo
    have lowP : 5 ≤ p i := by obtain ⟨k, h⟩ := oddp; omega
    have iBound : (2 : Nat) ^ i.val ≤ 32 :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show i.val ≤ 5 from by omega)).trans (by decide)
    have hshift : 2 ^ (i.val + 1) ≤ 64 := by rw [pow_succ]; omega
    have pc : p i < 2 * 16406 + 5 := by
      have sq := Nat.le_of_dvd (show 0 < n - 2 ^ (i.val + 1) by omega) divides
      have sqN := sq.trans (Nat.sub_le _ _)
      by_contra! nh
      have hs := Nat.pow_le_pow_left nh 2
      omega
    have equiv : 2 * (start b + (j + shift i.val)) + 1 = n - 2 ^ (i.val + 1) := by
      unfold start shift
      rw [pow_succ]
      omega
    have fits : j + shift i.val < width + 32 :=
      Nat.add_lt_add_of_lt_of_le hj (Nat.sub_le _ _)
    exact sieve_cover oddp lowP pc fits (equiv.symm ▸ divides)
  have h := intersect_cover hj hit
  change (rejected b).testBit j = true at h
  simp [cert] at h

/- ### Part C: Reduced hypotheses `H1` and `H2` -/

/-- Lower remaining band `[2^30 + 2^21 + 2^20, 2^33)` with at most one prime `≥ 2^16`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 30 + 2 ^ 21 + 2 ^ 20 ≤ n → n < 2 ^ 33 → 3 ∣ n →
    ∀ p : Fin 13 → ℕ, Function.Injective p →
      (∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      (∃ excl : Fin 13, ∀ i : Fin 13, i ≠ excl → p i < 2 ^ 16) →
      False

/-- Upper remaining band `[2^33, 2^35)` with at most one prime `≥ 2^16`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 33 ≤ n → n < 2 ^ 35 → 3 ∣ n →
    ∀ p : Fin 13 → ℕ, Function.Injective p →
      (∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      (∃ excl : Fin 13, ∀ i : Fin 13, i ≠ excl → p i < 2 ^ 16) →
      False

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro low high n odd hn hu h3 p inj hp
  by_cases hband : n < 2 ^ 30 + 2 ^ 21 + 2 ^ 20
  · let base := 2 ^ 29 + 2 ^ 20
    let b := (n / 2 - base) / width
    have left := Nat.div_mul_le_self (n / 2 - base) width
    have right := Nat.mod_add_div (n / 2 - base) width
    have rem := Nat.mod_lt (n / 2 - base) (show 0 < width by decide)
    rw [Nat.mul_comm width] at right
    have hb : b < 8 := by dsimp [b, base, width]; omega
    have bLeft : 2 ^ 29 + 2 ^ 20 + b * width ≤ n / 2 := by
      dsimp [b, base, width] at *
      omega
    have bRight : n / 2 < 2 ^ 29 + 2 ^ 20 + (b + 1) * width := by
      rw [Nat.add_mul, one_mul]
      dsimp [b, base, width] at *
      omega
    let embed (i : Fin 6) : Fin 13 := ⟨i.val, by omega⟩
    apply block odd bLeft bRight hband (checked ⟨b, hb⟩) (fun i => p (embed i))
    intro i
    exact ⟨(hp (embed i)).1, (hp (embed i)).2.1, (hp (embed i)).2.2.2⟩
  · have hsmall := exists_at_most_one_large odd hn hu h3 inj hp
    by_cases hsplit : n < 2 ^ 33
    · exact low n odd (by omega) hsplit h3 p inj hp hsmall
    · exact high n odd (by omega) hu h3 p inj hp hsmall

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1_H1_R1
