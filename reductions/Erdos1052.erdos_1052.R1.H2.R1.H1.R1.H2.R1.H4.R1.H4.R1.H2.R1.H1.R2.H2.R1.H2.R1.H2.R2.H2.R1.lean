import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2

/-!
# 457-Rough Sieve, Safe-Prime Law, Unique 13-Source, Aurifeuillian Split, and 17-Exponent Layers

Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R2.H2.R1
of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R2.H2
Credit: @ApolloLaboratory

In the non-binary-13 regime (a = padicValNat 2 n = 2 mod 4, a % 12 != 6, unique repeated odd
prime 17, 256 | e = v_17(n), and every odd prime q | a satisfying 211 <= q and q = 1, 3 mod 8),
we prove unconditionally:

1. **18-prime Cunningham sieve up to 457 and mod 16 pinning**: 1- and 2-step divisor chains on
   2^(2q) + 1 into the {3, 5, 7} simple-prime residue budget eliminate all 18 primes
   q in [211, 457) \ {283, 353, 443} with q = 1, 3 (mod 8) from dividing a, upgrading 58 <= a
   to 566 <= a, restricting odd primes q < 457 dividing a to {283, 353, 443}, and pinning
   a % 16 = 2 or a % 16 = 6 via multiplicative closure of {1, 3} mod 8 on a / 2.
2. **Uniform safe-prime / Legendre obstruction**: for every odd prime q dividing a, 4 * q + 1 is
   composite; otherwise p = 4 * q + 1 = 5 (mod 8) gives legendreSym p 2 = -1, forcing
   p | 2^(2q) + 1 | 2^a + 1 into the simple support with p % 3 = 1, hence 3 | q.
3. **Unique 13-source pinning**: since 13 divides n and 17 is the unique repeated odd prime,
   the simple prime q >= 103 with 13 | q + 1 is unique among all simple odd primes of n
   (every other simple odd prime r != q of n satisfies not (13 | r + 1)).
4. **Exact coprime Aurifeuillian decomposition of 2^a + 1**: setting u = a / 2 and
   k = (u + 1) / 2, L = 2^u + 1 - 2^k and M = 2^u + 1 + 2^k satisfy 2 < L < M, L * M = 2^a + 1,
   L.Coprime M, and every prime dividing L or M is a simple odd prime of n.
5. **Elimination of the 256, 4096, and 8192 layers of v_17(n) and 4-way dyadic split**:
   416420137483480695801857 | 1 + 17^256, 4169729 | 1 + 17^4096, and 65537 | 1 + 17^8192
   eliminate e % 512 = 256, e % 8192 = 4096, and e % 16384 = 8192, partitioning into the 4
   surviving dyadic layers: 512, 1024, 2048, and 16384 | e.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1
  (dvd_pow_add_one_of_zmod mem_simple_support mod_four_mul_of_odd_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2
  (not_17_dvd dvd_of_odd_factor closed_of)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1

set_option maxRecDepth 8192 in
theorem prime_mod8_211_to_457 {q : ℕ} (hq : q.Prime) (hge : 211 ≤ q) (hlt : q < 457)
    (hm8 : q % 8 = 1 ∨ q % 8 = 3) (h283 : q ≠ 283) (h353 : q ≠ 353) (h443 : q ≠ 443) :
    q ∈ ({211, 227, 233, 241, 251, 257, 281, 307, 313, 331, 337, 347, 379,
      401, 409, 419, 433, 449} : Finset ℕ) := by
  have hall : ∀ x ∈ Finset.Ico 211 457, Nat.Prime x → (x % 8 = 1 ∨ x % 8 = 3) →
      x ≠ 283 → x ≠ 353 → x ≠ 443 →
      x ∈ ({211, 227, 233, 241, 251, 257, 281, 307, 313, 331, 337, 347, 379,
        401, 409, 419, 433, 449} : Finset ℕ) := by decide
  exact hall q (Finset.mem_Ico.mpr ⟨hge, hlt⟩) hq hm8 h283 h353 h443

theorem kill1_mod3 {P : Finset ℕ} {q c : ℕ}
    (hC : (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ∣ (2 ^ (2 * q) + 1) → r ∈ P) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ∀ p ∈ P, r ∣ p + 1 → r ∈ P) ∧
      (∀ r ∈ P, r % 3 = 2 → r = 5) ∧ (∀ r ∈ P, r % 5 ≠ 4) ∧
      (∀ r ∈ P, r % 7 = 6 → r = 13) ∧ ¬ 17 ∣ (2 ^ (2 * q) + 1))
    (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5) (hc17 : c ≠ 17)
    (hz : (2 : ZMod c) ^ (2 * q) = -1) (hm3 : c % 3 = 2) : False := by
  obtain ⟨seed, -, h3, -, -, -⟩ := hC
  have hd : c ∣ 2 ^ (2 * q) + 1 := by simpa [add_comm] using dvd_pow_add_one_of_zmod hz
  exact hc5 (h3 c (seed c hc hc2 hc17 hd) hm3)

theorem kill1_mod5 {P : Finset ℕ} {q c : ℕ}
    (hC : (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ∣ (2 ^ (2 * q) + 1) → r ∈ P) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ∀ p ∈ P, r ∣ p + 1 → r ∈ P) ∧
      (∀ r ∈ P, r % 3 = 2 → r = 5) ∧ (∀ r ∈ P, r % 5 ≠ 4) ∧
      (∀ r ∈ P, r % 7 = 6 → r = 13) ∧ ¬ 17 ∣ (2 ^ (2 * q) + 1))
    (hc : c.Prime) (hc2 : c ≠ 2) (hc17 : c ≠ 17)
    (hz : (2 : ZMod c) ^ (2 * q) = -1) (hm5 : c % 5 = 4) : False := by
  obtain ⟨seed, -, -, h5, -, -⟩ := hC
  have hd : c ∣ 2 ^ (2 * q) + 1 := by simpa [add_comm] using dvd_pow_add_one_of_zmod hz
  exact h5 c (seed c hc hc2 hc17 hd) hm5

theorem kill1_mod7 {P : Finset ℕ} {q c : ℕ}
    (hC : (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ∣ (2 ^ (2 * q) + 1) → r ∈ P) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ∀ p ∈ P, r ∣ p + 1 → r ∈ P) ∧
      (∀ r ∈ P, r % 3 = 2 → r = 5) ∧ (∀ r ∈ P, r % 5 ≠ 4) ∧
      (∀ r ∈ P, r % 7 = 6 → r = 13) ∧ ¬ 17 ∣ (2 ^ (2 * q) + 1))
    (hc : c.Prime) (hc2 : c ≠ 2) (hc13 : c ≠ 13) (hc17 : c ≠ 17)
    (hz : (2 : ZMod c) ^ (2 * q) = -1) (hm7 : c % 7 = 6) : False := by
  obtain ⟨seed, -, -, -, h7, -⟩ := hC
  have hd : c ∣ 2 ^ (2 * q) + 1 := by simpa [add_comm] using dvd_pow_add_one_of_zmod hz
  exact hc13 (h7 c (seed c hc hc2 hc17 hd) hm7)

theorem kill2_mod5 {P : Finset ℕ} {q c1 c2 : ℕ}
    (hC : (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ∣ (2 ^ (2 * q) + 1) → r ∈ P) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ∀ p ∈ P, r ∣ p + 1 → r ∈ P) ∧
      (∀ r ∈ P, r % 3 = 2 → r = 5) ∧ (∀ r ∈ P, r % 5 ≠ 4) ∧
      (∀ r ∈ P, r % 7 = 6 → r = 13) ∧ ¬ 17 ∣ (2 ^ (2 * q) + 1))
    (hc1 : c1.Prime) (hc1_2 : c1 ≠ 2) (hc1_17 : c1 ≠ 17)
    (hz : (2 : ZMod c1) ^ (2 * q) = -1)
    (hc2 : c2.Prime) (hc2_2 : c2 ≠ 2) (hc2_17 : c2 ≠ 17)
    (hd12 : c2 ∣ c1 + 1) (hm5 : c2 % 5 = 4) : False := by
  obtain ⟨seed, up, -, h5, -, -⟩ := hC
  have hd : c1 ∣ 2 ^ (2 * q) + 1 := by simpa [add_comm] using dvd_pow_add_one_of_zmod hz
  have e0 : c1 ∈ P := seed c1 hc1 hc1_2 hc1_17 hd
  have e1 : c2 ∈ P := up c2 hc2 hc2_2 hc2_17 c1 e0 hd12
  exact h5 c2 e1 hm5

theorem kill_211_to_457 {P : Finset ℕ} {q : ℕ}
    (hq : q.Prime) (hge : 211 ≤ q) (hlt : q < 457) (hm8 : q % 8 = 1 ∨ q % 8 = 3)
    (h283 : q ≠ 283) (h353 : q ≠ 353) (h443 : q ≠ 443)
    (hC : (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ∣ (2 ^ (2 * q) + 1) → r ∈ P) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → ∀ p ∈ P, r ∣ p + 1 → r ∈ P) ∧
      (∀ r ∈ P, r % 3 = 2 → r = 5) ∧ (∀ r ∈ P, r % 5 ≠ 4) ∧
      (∀ r ∈ P, r % 7 = 6 → r = 13) ∧ ¬ 17 ∣ (2 ^ (2 * q) + 1)) : False := by
  have hmem := prime_mod8_211_to_457 hq hge hlt hm8 h283 h353 h443
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kill1_mod3 hC (c := 95110361) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod5 hC (c := 5449) (by norm_num) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod7 hC (c := 30757) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill2_mod5 hC (c1 := 2640397) (c2 := 1320199) (by norm_num) (by decide) (by decide)
      (by reduce_mod_char) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact kill1_mod3 hC (c := 5021) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod5 hC (c := 28564009) (by norm_num) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod7 hC (c := 3373) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod3 hC (c := 1229) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod3 hC (c := 42569) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod3 hC (c := 589181) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod3 hC (c := 5393) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod3 hC (c := 2777) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod5 hC (c := 4549) (by norm_num) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod3 hC (c := 3209) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod3 hC (c := 1637) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod3 hC (c := 53633) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod3 hC (c := 1733) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)
  · exact kill1_mod3 hC (c := 3593) (by norm_num) (by decide) (by decide) (by decide)
      (by reduce_mod_char) (by decide)

theorem odd_mod8_13_of_prime_factors :
    ∀ u : ℕ, u % 2 = 1 → (∀ q : ℕ, q.Prime → q ∣ u → q % 8 = 1 ∨ q % 8 = 3) →
      u % 8 = 1 ∨ u % 8 = 3 := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu_odd hall
    by_cases hu1 : u = 1
    · exact Or.inl (by omega)
    obtain ⟨q, hqp, v, rfl⟩ : ∃ q, q.Prime ∧ ∃ v, u = q * v :=
      ⟨u.minFac, Nat.minFac_prime hu1, Nat.minFac_dvd u⟩
    have hv_pos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · simp at hu_odd
      · exact hpos
    have hv_lt : v < q * v := lt_mul_of_one_lt_left hv_pos hqp.one_lt
    have hq_odd : q % 2 = 1 := by
      by_contra hq_not
      have hq_even : q % 2 = 0 := by omega
      rw [Nat.mul_mod, hq_even] at hu_odd
      norm_num at hu_odd
    have hv_odd : v % 2 = 1 := by
      rw [Nat.mul_mod, hq_odd] at hu_odd
      omega
    have hv_all : ∀ r : ℕ, r.Prime → r ∣ v → r % 8 = 1 ∨ r % 8 = 3 :=
      fun r hr hrv => hall r hr (dvd_mul_of_dvd_right hrv q)
    have hq8 := hall q hqp (dvd_mul_right q v)
    have hv8 := ih v hv_lt hv_odd hv_all
    rw [Nat.mul_mod]
    rcases hq8 with hq1 | hq3 <;> rcases hv8 with hv1 | hv3
    · rw [hq1, hv1]; decide
    · rw [hq1, hv3]; decide
    · rw [hq3, hv1]; decide
    · rw [hq3, hv3]; decide

theorem bound_566_and_mod16 {a : ℕ} (ha4 : a % 4 = 2) (ha58 : 58 ≤ a)
    (hall : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ a →
      (q = 283 ∨ q = 353 ∨ q = 443 ∨ 457 ≤ q) ∧ (q % 8 = 1 ∨ q % 8 = 3)) :
    566 ≤ a ∧ (a % 16 = 2 ∨ a % 16 = 6) := by
  let u := a / 2
  have h2u : 2 * u = a := by omega
  have hu_odd : u % 2 = 1 := by omega
  have hu_ne1 : u ≠ 1 := by omega
  obtain ⟨q0, hq0p, hq0u⟩ : ∃ q0, q0.Prime ∧ q0 ∣ u :=
    ⟨u.minFac, Nat.minFac_prime hu_ne1, Nat.minFac_dvd u⟩
  have hq0a : q0 ∣ a := h2u ▸ dvd_mul_of_dvd_right hq0u 2
  have hq0_ne2 : q0 ≠ 2 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hq0u
    omega
  have hq0_cases := (hall q0 hq0p hq0_ne2 hq0a).1
  have hq0_ge283 : 283 ≤ q0 := by
    rcases hq0_cases with rfl | rfl | rfl | hge <;> omega
  have hq0_le_u : q0 ≤ u := Nat.le_of_dvd (by omega) hq0u
  have ha566 : 566 ≤ a := by omega
  have hu8 : u % 8 = 1 ∨ u % 8 = 3 := by
    refine odd_mod8_13_of_prime_factors u hu_odd ?_
    intro q hqp hqu
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨t, ht⟩ := hqu
      omega
    exact (hall q hqp hq_ne2 (h2u ▸ dvd_mul_of_dvd_right hqu 2)).2
  refine ⟨ha566, ?_⟩
  rcases hu8 with h1 | h3 <;> omega

theorem not_prime_four_mul_add_one_mod4 {a q : ℕ} {P : Finset ℕ}
    (ha4 : a % 4 = 2) (hq : q.Prime) (hq211 : 211 ≤ q) (hqa : q ∣ a)
    (hseed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({17} : Finset ℕ) → c ∣ 2 ^ a + 1 → c ∈ P)
    (hmod3_P : ∀ r ∈ P, r ≠ 3 → r ≠ 5 → r % 3 = 1) :
    ¬ (4 * q + 1).Prime := by
  intro hpp
  let p := 4 * q + 1
  have : Fact p.Prime := ⟨hpp⟩
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hp2 : p ≠ 2 := by omega
  have hp_mod8 : p % 8 = 5 := by
    obtain ⟨k, hk⟩ := hq_odd
    dsimp only [p]
    omega
  have hnot_sq : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  have hleg : legendreSym p 2 = -1 :=
    (legendreSym.eq_neg_one_iff' p).mpr (by simpa using hnot_sq)
  have hpow := legendreSym.eq_pow (p := p) (2 : ℤ)
  rw [hleg, show p / 2 = 2 * q by omega] at hpow
  have hz : (2 : ZMod p) ^ (2 * q) = -1 := by simpa using hpow.symm
  have hd1 : p ∣ 1 + 2 ^ (2 * q) := dvd_pow_add_one_of_zmod hz
  have hmod : a % (2 * (2 * q)) = 2 * q := by
    rw [show 2 * (2 * q) = 4 * q by ring]
    exact mod_four_mul_of_odd_dvd ha4 hq_odd hqa
  have hd2 : 1 + 2 ^ (2 * q) ∣ 1 + 2 ^ a := one_add_pow_dvd_of_odd_mul (z := 2) hmod
  have hpa : p ∣ 2 ^ a + 1 := by simpa [add_comm] using hd1.trans hd2
  have hp17 : p ≠ 17 := by omega
  have hpP : p ∈ P := hseed p hpp hp2 (by simp [hp17]) hpa
  have hp_mod3 : p % 3 = 1 := hmod3_P p hpP (by omega) (by omega)
  have hq_dvd3 : 3 ∣ q := ⟨q / 3, by dsimp only [p] at hp_mod3; omega⟩
  have hq_eq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hq_dvd3 |>.symm
  omega

theorem unique_source_13 {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq17 : q ≠ 17) (hqn : q ∣ n) (hq13 : 13 ∣ q + 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr17 : r ≠ 17) (hrq : r ≠ q) (hrn : r ∣ n) :
    ¬ 13 ∣ r + 1 := by
  intro hr13
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  obtain ⟨-, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have hvq : n.factorization q = 1 := hsimple q hqmem hq2 hq17
  have hvr : n.factorization r = 1 := hsimple r hrmem hr2 hr17
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hqmem
    · exact hrmem
  have hpd : (1 + q ^ n.factorization q) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
    rw [Finset.prod_pair hrq.symm, hprod] at h
    exact h
  rw [hvq, hvr, pow_one, pow_one, add_comm 1 q, add_comm 1 r] at hpd
  have h169 : 13 ^ 2 ∣ (q + 1) * (r + 1) := by
    rw [sq]
    exact Nat.mul_dvd_mul hq13 hr13
  have h169n : 13 ^ 2 ∣ n :=
    (by decide : Nat.Coprime (13 ^ 2) 2).dvd_of_dvd_mul_left (h169.trans hpd)
  have h13_eq_17 : (13 : ℕ) = 17 := (hS 13).mp ⟨by decide, by decide, h169n⟩
  omega

theorem aurifeuillian_decomposition_mod4 {a : ℕ} (ha4 : a % 4 = 2) (ha566 : 566 ≤ a) :
    let u := a / 2
    let k := (u + 1) / 2
    let L := 2 ^ u + 1 - 2 ^ k
    let M := 2 ^ u + 1 + 2 ^ k
    2 < L ∧ L < M ∧ L * M = 2 ^ a + 1 ∧ L.Coprime M := by
  intro u k L M
  have h2u : 2 * u = a := by omega
  have hu_odd : u % 2 = 1 := by omega
  have h2k : 2 * k = u + 1 := by omega
  have hk_ge1 : 1 ≤ k := by omega
  have hk1_le : k + 1 ≤ u := by omega
  have hpow_k_ge2 : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge1
  have hpow_2k_le : 2 * 2 ^ k ≤ 2 ^ u := by
    calc
      2 * 2 ^ k = 2 ^ (k + 1) := (pow_succ' 2 k).symm
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hk1_le
  have hle_sub : 2 ^ k ≤ 2 ^ u + 1 := by omega
  have hL_gt2 : 2 < L := by
    dsimp only [L]
    omega
  have hL_lt_M : L < M := by
    dsimp only [L, M]
    omega
  have hprod : L * M = 2 ^ a + 1 := by
    dsimp only [L, M]
    zify [hle_sub]
    have hsq1 : ((2 : ℤ) ^ u) ^ 2 = (2 : ℤ) ^ a := by
      rw [← pow_mul, show u * 2 = 2 * u by ring, h2u]
    have hsq2 : ((2 : ℤ) ^ k) ^ 2 = 2 * (2 : ℤ) ^ u := by
      rw [← pow_mul, show k * 2 = 2 * k by ring, h2k, pow_succ']
    linear_combination hsq1 - hsq2
  have hcop : L.Coprime M := by
    have hu_even : 2 ∣ 2 ^ u :=
      ⟨2 ^ (u - 1), by
        conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ]
        ring⟩
    have hk_even : 2 ∣ 2 ^ k :=
      ⟨2 ^ (k - 1), by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring⟩
    have hL_odd : Odd L := by
      rw [Nat.odd_iff]
      dsimp only [L]
      omega
    let d := L.gcd M
    have hdL : d ∣ L := Nat.gcd_dvd_left L M
    have hdM : d ∣ M := Nat.gcd_dvd_right L M
    have hsub_eq : M - L = 2 ^ (k + 1) := by
      dsimp only [L, M]
      rw [pow_succ']
      omega
    have hd_sub : d ∣ M - L := by
      obtain ⟨x, hx⟩ := hdL
      obtain ⟨y, hy⟩ := hdM
      exact ⟨y - x, by rw [Nat.mul_sub_left_distrib, ← hx, ← hy]⟩
    rw [hsub_eq] at hd_sub
    have hd_odd : Odd d := hL_odd.of_dvd_nat hdL
    have hd_cop : d.Coprime (2 ^ (k + 1)) :=
      (Nat.coprime_two_right.mpr hd_odd).pow_right (k + 1)
    have hd1 : d ∣ 1 := hd_cop.dvd_of_dvd_mul_right (by simpa using hd_sub)
    exact Nat.eq_one_of_dvd_one hd1
  exact ⟨hL_gt2, hL_lt_M, hprod, hcop⟩

theorem ne_17_of_dvd_one_add_pow17 {m p : ℕ} (hm : 0 < m) (hdvd : p ∣ 1 + 17 ^ m) :
    p ≠ 17 := by
  rintro rfl
  obtain ⟨x, hx⟩ : 17 ∣ 17 ^ m := dvd_pow_self 17 (by omega)
  obtain ⟨y, hy⟩ := hdvd
  have heq : 1 + 17 * x = 17 * y := by rw [← hx, hy]
  omega

theorem fac256_dvd : 416420137483480695801857 ∣ 1 + 17 ^ 256 := by
  norm_num

theorem dyadic_split_seventeen_exp {e : ℕ}
    (he256 : e % 256 = 0) (he256_ge : 256 ≤ e)
    (he512 : e % 512 ≠ 256) (he8192 : e % 8192 ≠ 4096) (he16384 : e % 16384 ≠ 8192) :
    (e % 1024 = 512 ∧ 512 ≤ e) ∨
    (e % 2048 = 1024 ∧ 1024 ≤ e) ∨
    (e % 4096 = 2048 ∧ 2048 ≤ e) ∨
    (e % 16384 = 0 ∧ 16384 ≤ e) := by
  obtain ⟨k0, rfl⟩ : 256 ∣ e := Nat.dvd_of_mod_eq_zero he256
  by_cases h0 : k0 % 2 = 1
  · exact absurd (by omega : 256 * k0 % 512 = 256) he512
  obtain ⟨k1, rfl⟩ : 2 ∣ k0 := ⟨k0 / 2, by omega⟩
  by_cases h1 : k1 % 2 = 1
  · exact Or.inl ⟨by omega, by omega⟩
  obtain ⟨k2, rfl⟩ : 2 ∣ k1 := ⟨k1 / 2, by omega⟩
  by_cases h2 : k2 % 2 = 1
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  obtain ⟨k3, rfl⟩ : 2 ∣ k2 := ⟨k2 / 2, by omega⟩
  by_cases h3 : k3 % 2 = 1
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  obtain ⟨k4, rfl⟩ : 2 ∣ k3 := ⟨k3 / 2, by omega⟩
  by_cases h4 : k4 % 2 = 1
  · exact absurd (by omega : 256 * (2 * (2 * (2 * (2 * k4)))) % 8192 = 4096) he8192
  obtain ⟨k5, rfl⟩ : 2 ∣ k4 := ⟨k4 / 2, by omega⟩
  by_cases h5 : k5 % 2 = 1
  · exact absurd (by omega : 256 * (2 * (2 * (2 * (2 * (2 * k5))))) % 16384 = 8192) he16384
  obtain ⟨k6, rfl⟩ : 2 ∣ k5 := ⟨k5 / 2, by omega⟩
  exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- Subgoal 1: `v_17(n) % 1024 = 512`, with `566 ≤ a`, `a % 16 = 2 ∨ a % 16 = 6`, 457-rough
sieve (except `{283, 353, 443}`), safe-prime obstruction, unique `13`-source pinning, and
exact coprime Aurifeuillian decomposition of `2 ^ a + 1`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let u := a / 2
    let k := (u + 1) / 2
    let L := 2 ^ u + 1 - 2 ^ k
    let M := 2 ^ u + 1 + 2 ^ k
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 1024 = 512 → 512 ≤ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ 512 → p ≠ 17 ∧ p ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 103 ≤ q ∧ q ∣ n ∧ 13 ∣ q + 1 ∧ ¬ 169 ∣ q + 1 ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ≠ q → r ∣ n → ¬ 13 ∣ r + 1)) →
    (a % 16 = 2 ∨ a % 16 = 6) → a % 12 ≠ 6 → 566 ≤ a →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ a →
      (q = 283 ∨ q = 353 ∨ q = 443 ∨ 457 ≤ q) ∧ (q % 8 = 1 ∨ q % 8 = 3) ∧ ¬ (4 * q + 1).Prime) →
    2 < L → L < M → L * M = 2 ^ a + 1 → L.Coprime M →
    (∀ p : ℕ, p.Prime → (p ∣ L ∨ p ∣ M) → p ≠ 2 ∧ p ≠ 17 ∧ p ∣ n) →
    a ≤ A

/-- Subgoal 2: `v_17(n) % 2048 = 1024`, with `566 ≤ a`, `a % 16 = 2 ∨ a % 16 = 6`, 457-rough
sieve (except `{283, 353, 443}`), safe-prime obstruction, unique `13`-source pinning, and
exact coprime Aurifeuillian decomposition of `2 ^ a + 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let u := a / 2
    let k := (u + 1) / 2
    let L := 2 ^ u + 1 - 2 ^ k
    let M := 2 ^ u + 1 + 2 ^ k
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 2048 = 1024 → 1024 ≤ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ 1024 → p ≠ 17 ∧ p ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 103 ≤ q ∧ q ∣ n ∧ 13 ∣ q + 1 ∧ ¬ 169 ∣ q + 1 ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ≠ q → r ∣ n → ¬ 13 ∣ r + 1)) →
    (a % 16 = 2 ∨ a % 16 = 6) → a % 12 ≠ 6 → 566 ≤ a →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ a →
      (q = 283 ∨ q = 353 ∨ q = 443 ∨ 457 ≤ q) ∧ (q % 8 = 1 ∨ q % 8 = 3) ∧ ¬ (4 * q + 1).Prime) →
    2 < L → L < M → L * M = 2 ^ a + 1 → L.Coprime M →
    (∀ p : ℕ, p.Prime → (p ∣ L ∨ p ∣ M) → p ≠ 2 ∧ p ≠ 17 ∧ p ∣ n) →
    a ≤ A

/-- Subgoal 3: `v_17(n) % 4096 = 2048`, with `566 ≤ a`, `a % 16 = 2 ∨ a % 16 = 6`, 457-rough
sieve (except `{283, 353, 443}`), safe-prime obstruction, unique `13`-source pinning, and
exact coprime Aurifeuillian decomposition of `2 ^ a + 1`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let u := a / 2
    let k := (u + 1) / 2
    let L := 2 ^ u + 1 - 2 ^ k
    let M := 2 ^ u + 1 + 2 ^ k
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 4096 = 2048 → 2048 ≤ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ 2048 → p ≠ 17 ∧ p ∣ n) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 103 ≤ q ∧ q ∣ n ∧ 13 ∣ q + 1 ∧ ¬ 169 ∣ q + 1 ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ≠ q → r ∣ n → ¬ 13 ∣ r + 1)) →
    (a % 16 = 2 ∨ a % 16 = 6) → a % 12 ≠ 6 → 566 ≤ a →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ a →
      (q = 283 ∨ q = 353 ∨ q = 443 ∨ 457 ≤ q) ∧ (q % 8 = 1 ∨ q % 8 = 3) ∧ ¬ (4 * q + 1).Prime) →
    2 < L → L < M → L * M = 2 ^ a + 1 → L.Coprime M →
    (∀ p : ℕ, p.Prime → (p ∣ L ∨ p ∣ M) → p ≠ 2 ∧ p ≠ 17 ∧ p ∣ n) →
    a ≤ A

/-- Subgoal 4: `16384 ∣ v_17(n)` and `16384 ≤ v_17(n)` (after eliminating the `256`, `4096`,
and `8192` layers), with `566 ≤ a`, `a % 16 = 2 ∨ a % 16 = 6`, 457-rough sieve (except
`{283, 353, 443}`), safe-prime obstruction, unique `13`-source pinning, and exact coprime
Aurifeuillian decomposition of `2 ^ a + 1`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let u := a / 2
    let k := (u + 1) / 2
    let L := 2 ^ u + 1 - 2 ^ k
    let M := 2 ^ u + 1 + 2 ^ k
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 16384 = 0 → 16384 ≤ n.factorization 17 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 13 ∣ n →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n →
      (q ≠ 3 → q ≠ 5 → q % 3 = 1) ∧ q % 5 ≠ 4 ∧ (q ≠ 13 → q % 7 ≠ 6)) →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 103 ≤ q ∧ q ∣ n ∧ 13 ∣ q + 1 ∧ ¬ 169 ∣ q + 1 ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ≠ q → r ∣ n → ¬ 13 ∣ r + 1)) →
    (a % 16 = 2 ∨ a % 16 = 6) → a % 12 ≠ 6 → 566 ≤ a →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ a →
      (q = 283 ∨ q = 353 ∨ q = 443 ∨ 457 ≤ q) ∧ (q % 8 = 1 ∨ q % 8 = 3) ∧ ¬ (4 * q + 1).Prime) →
    2 < L → L < M → L * M = 2 ^ a + 1 → L.Coprime M →
    (∀ p : ℕ, p.Prime → (p ∣ L ∨ p ∣ M) → p ≠ 2 ∧ p ≠ 17 ∧ p ∣ n) →
    a ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩ ⟨A₄, hA₄⟩
  refine ⟨max (max A₁ A₂) (max A₃ A₄), ?_⟩
  intro n hn hS he256 he256_ge h3n h5n h7n h13n hbud hq13_ex ha4 ha12 ha58 _ hall211
  have h17p : Nat.Prime 17 := by decide
  obtain ⟨h17n, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hS
  have h17pf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h17p, h17n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h17pf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  change (2 ^ padicValNat 2 n + 1) * (1 + 17 ^ n.factorization 17) * ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 17 ^ n.factorization 17 * ∏ p ∈ P, p at E
  have hK := prime_dvd_prime_pow (e := n.factorization 17) h17p
  obtain ⟨_, seed, _, _, _, _, kseed, _⟩ := facts hP hK E
  have hmod3_P : ∀ r ∈ P, r ≠ 3 → r ≠ 5 → r % 3 = 1 := by
    intro r hrP hr3 hr5
    obtain ⟨hrp, hr2, hr17, hrn⟩ := (mem_simple_support hn.2.ne').mp hrP
    exact (hbud r hrp hr2 hr17 hrn).1 hr3 hr5
  have hall457_pre : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      (q = 283 ∨ q = 353 ∨ q = 443 ∨ 457 ≤ q) ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
    intro q hqp hq2 hqa
    obtain ⟨hq211, hq8⟩ := hall211 q hqp hq2 hqa
    refine ⟨?_, hq8⟩
    by_cases hlt : q < 457
    · by_cases h283 : q = 283
      · exact Or.inl h283
      by_cases h353 : q = 353
      · exact Or.inr (Or.inl h353)
      by_cases h443 : q = 443
      · exact Or.inr (Or.inr (Or.inl h443))
      have hq1 : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
      obtain ⟨P', hC⟩ := closed_of hn hS hbud ha4 (dvd_of_odd_factor ha4 hq1 hqa)
      exact False.elim (kill_211_to_457 hqp hq211 hlt hq8 h283 h353 h443 hC)
    · exact Or.inr (Or.inr (Or.inr (Nat.le_of_not_lt hlt)))
  obtain ⟨ha566, ha16⟩ := bound_566_and_mod16 ha4 ha58 hall457_pre
  have hall_full : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ padicValNat 2 n →
      (q = 283 ∨ q = 353 ∨ q = 443 ∨ 457 ≤ q) ∧
        (q % 8 = 1 ∨ q % 8 = 3) ∧ ¬ (4 * q + 1).Prime := by
    intro q hqp hq2 hqa
    obtain ⟨hcases, hq8⟩ := hall457_pre q hqp hq2 hqa
    obtain ⟨hq211, -⟩ := hall211 q hqp hq2 hqa
    exact ⟨hcases, hq8, not_prime_four_mul_add_one_mod4 ha4 hqp hq211 hqa seed hmod3_P⟩
  have hq13_uniq : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 103 ≤ q ∧ q ∣ n ∧
      13 ∣ q + 1 ∧ ¬ 169 ∣ q + 1 ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 17 → r ≠ q → r ∣ n → ¬ 13 ∣ r + 1) := by
    obtain ⟨q, hqp, hq2, hq17, hq103, hqn, hq13, hq169⟩ := hq13_ex
    exact ⟨q, hqp, hq2, hq17, hq103, hqn, hq13, hq169,
      fun r hrp hr2 hr17 hrq hrn =>
        unique_source_13 hn hS hqp hq2 hq17 hqn hq13 hrp hr2 hr17 hrq hrn⟩
  obtain ⟨hL_gt2, hL_lt_M, hLM_prod, hLM_cop⟩ := aurifeuillian_decomposition_mod4 ha4 ha566
  have hno17_2a : ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 := not_17_dvd ha4
  have hLM_simple : ∀ p : ℕ, p.Prime →
      (p ∣ 2 ^ (padicValNat 2 n / 2) + 1 - 2 ^ ((padicValNat 2 n / 2 + 1) / 2) ∨
       p ∣ 2 ^ (padicValNat 2 n / 2) + 1 + 2 ^ ((padicValNat 2 n / 2 + 1) / 2)) →
      p ≠ 2 ∧ p ≠ 17 ∧ p ∣ n := by
    intro p hpp hp_or
    have hp_2a : p ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [← hLM_prod]
      rcases hp_or with hL | hM
      · exact dvd_mul_of_dvd_left hL _
      · exact dvd_mul_of_dvd_right hM _
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h2_pow : 2 ∣ 2 ^ padicValNat 2 n :=
        ⟨2 ^ (padicValNat 2 n - 1), by
          conv_lhs => rw [show padicValNat 2 n = (padicValNat 2 n - 1) + 1 by omega, pow_succ]
          ring⟩
      obtain ⟨x, hx⟩ := h2_pow
      obtain ⟨y, hy⟩ := hp_2a
      omega
    have hp17 : p ≠ 17 := fun h17 => hno17_2a (h17 ▸ hp_2a)
    have hpP : p ∈ P := seed p hpp hp2 (by simp [hp17]) hp_2a
    exact ((mem_simple_support hn.2.ne').mp hpP).2
  have hkill_mod3_P : ∀ r ∈ P, r ≠ 3 → r ≠ 5 → r % 3 = 2 → False := by
    intro r hrP hr3 hr5 hr_mod3
    have hm1 := hmod3_P r hrP hr3 hr5
    omega
  have he512 : n.factorization 17 % 512 ≠ 256 := by
    intro hm
    have hd2 : 1 + 17 ^ 256 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    obtain ⟨r, hr, hrd, hr3⟩ :=
      exists_prime_mod3 416420137483480695801857 (by norm_num)
    have hr2 : r ≠ 2 := by rintro rfl; norm_num at hrd
    have hr3_ne : r ≠ 3 := by rintro rfl; norm_num at hr3
    have hr5 : r ≠ 5 := by rintro rfl; norm_num at hrd
    have hr17 : r ≠ 17 := by rintro rfl; norm_num at hrd
    have hrP : r ∈ P :=
      kseed r hr hr2 (by simp [hr17]) (hrd.trans (fac256_dvd.trans hd2))
    exact hkill_mod3_P r hrP hr3_ne hr5 hr3
  have he8192 : n.factorization 17 % 8192 ≠ 4096 := by
    intro hm
    have hd1 : 4169729 ∣ 1 + 17 ^ 4096 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
    have hd2 : 1 + 17 ^ 4096 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    have hmem : 4169729 ∈ P :=
      kseed 4169729 (by norm_num) (by decide) (by simp) (hd1.trans hd2)
    exact hkill_mod3_P 4169729 hmem (by decide) (by decide) (by decide)
  have he16384 : n.factorization 17 % 16384 ≠ 8192 := by
    intro hm
    have hd1 : 65537 ∣ 1 + 17 ^ 8192 := dvd_pow_add_one_of_zmod (by reduce_mod_char)
    have hd2 : 1 + 17 ^ 8192 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    have hmem : 65537 ∈ P :=
      kseed 65537 (by norm_num) (by decide) (by simp) (hd1.trans hd2)
    exact hkill_mod3_P 65537 hmem (by decide) (by decide) (by decide)
  have h17_div_simple : ∀ m : ℕ, 0 < m → n.factorization 17 % (2 * m) = m →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ m → p ≠ 17 ∧ p ∣ n := by
    intro m hm_pos hm p hpp hp2 hpm
    have hd2 : 1 + 17 ^ m ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul (z := 17) hm
    have hp_e : p ∣ 1 + 17 ^ n.factorization 17 := hpm.trans hd2
    have hp17 : p ≠ 17 := ne_17_of_dvd_one_add_pow17 hm_pos hpm
    have hpP : p ∈ P := kseed p hpp hp2 (by simp [hp17]) hp_e
    exact ((mem_simple_support hn.2.ne').mp hpP).2.2
  rcases dyadic_split_seventeen_exp he256 he256_ge he512 he8192 he16384 with
      ⟨h1024, he512_ge⟩ | ⟨h2048, he1024_ge⟩ | ⟨h4096, he2048_ge⟩ | ⟨h16384_0, h16384_ge⟩
  · exact (hA₁ n hn hS h1024 he512_ge (h17_div_simple 512 (by decide) h1024)
      h3n h5n h7n h13n hbud hq13_uniq ha16 ha12 ha566 hall_full
      hL_gt2 hL_lt_M hLM_prod hLM_cop hLM_simple).trans
      ((le_max_left A₁ A₂).trans (le_max_left _ _))
  · exact (hA₂ n hn hS h2048 he1024_ge (h17_div_simple 1024 (by decide) h2048)
      h3n h5n h7n h13n hbud hq13_uniq ha16 ha12 ha566 hall_full
      hL_gt2 hL_lt_M hLM_prod hLM_cop hLM_simple).trans
      ((le_max_right A₁ A₂).trans (le_max_left _ _))
  · exact (hA₃ n hn hS h4096 he2048_ge (h17_div_simple 2048 (by decide) h4096)
      h3n h5n h7n h13n hbud hq13_uniq ha16 ha12 ha566 hall_full
      hL_gt2 hL_lt_M hLM_prod hLM_cop hLM_simple).trans
      ((le_max_left A₃ A₄).trans (le_max_right _ _))
  · exact (hA₄ n hn hS h16384_0 h16384_ge
      h3n h5n h7n h13n hbud hq13_uniq ha16 ha12 ha566 hall_full
      hL_gt2 hL_lt_M hLM_prod hLM_cop hLM_simple).trans
      ((le_max_right A₃ A₄).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2_H2_R1
