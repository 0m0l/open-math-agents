import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

-- Credit: @Pampasgras

/- Reduction of the explicit Linnik-type least prime bound for r >= 131 prime,
r = 1 mod 10, q = 13 mod 30, 2q = a mod r, q <= (r/2)^6.

1. All 9 primes 131 <= r <= 300 with r = 1 mod 10 are verified unconditionally
   using a shared cover of 394 primes q = 13 mod 30 below 97304, checked via
   bitmask folding and trial division by the 62 primes in [7, 311].
2. For r > 300, CRT reduces the pair of congruences to a single coprime residue
   class mod 30r.
3. Proper prime powers contribute at most sqrt(X) * log(X) to the Cesaro-weighted
   Chebyshev sum psi_1(X; 30r, c), and Dirichlet character orthogonality splits
   psi_1(X; 30r, c) into the principal character (within 4 * log X of psi_1(X))
   and non-principal characters.
4. The remaining analytic inputs are separated into three independent hypotheses:
   H1 (elementary Chebyshev lower bound on psi_1(X)),
   H2 (non-principal character sum bound when no real character is exceptional),
   H3 (Deuring-Heilbronn / exceptional real character bound). -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1

private theorem mem_of_testBit_foldl (L : List ℕ) (m a acc : ℕ)
    (h : (L.foldl (fun s q => s ||| (1 <<< ((2 * q) % m))) acc).testBit a = true)
    (hacc : acc.testBit a = false) :
    ∃ q ∈ L, (2 * q) % m = a := by
  induction L generalizing acc with
  | nil => simp [hacc] at h
  | cons q rest ih =>
    simp only [List.foldl_cons] at h
    by_cases hbit : (acc ||| (1 <<< ((2 * q) % m))).testBit a = true
    · rw [Nat.testBit_or, hacc, Bool.false_or, Nat.testBit_shiftLeft] at hbit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
      have hsub : a - (2 * q) % m = 0 := by
        have h1 := hbit.2
        by_contra hne
        have hpos : 1 ≤ a - (2 * q) % m := Nat.pos_of_ne_zero hne
        have : Nat.testBit 1 (a - (2 * q) % m) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ≤ 2 ^ (a - (2 * q) % m) :=
            le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hpos)
          have hdiv : 1 / 2 ^ (a - (2 * q) % m) = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv]
          rfl
        rw [this] at h1
        exact Bool.false_ne_true h1
      exact ⟨q, List.mem_cons_self, by omega⟩
    · obtain ⟨q', hq', heq⟩ := ih _ h (Bool.eq_false_iff.mpr hbit)
      exact ⟨q', List.mem_cons_of_mem q hq', heq⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem small_primes (r : ℕ) (hr131 : 131 ≤ r) (hr300 : r ≤ 300)
    (hpr : r.Prime) (hmod : r % 10 = 1) (a : ℕ) (ha0 : 0 < a) (har : a < r) :
    ∃ q : ℕ, q.Prime ∧ q % 30 = 13 ∧ (2 * q) % r = a ∧ q ≤ (r / 2) ^ 6 := by
  let P : List ℕ := [
    13, 43, 73, 103, 163, 193, 223, 283, 313, 373,
    433, 463, 523, 613, 643, 673, 733, 823, 853, 883,
    1033, 1063, 1093, 1123, 1153, 1213, 1303, 1423, 1453, 1483,
    1543, 1663, 1693, 1723, 1753, 1783, 1873, 1933, 1993, 2053,
    2083, 2113, 2143, 2203, 2293, 2383, 2473, 2503, 2593, 2683,
    2713, 2803, 2833, 2953, 3163, 3253, 3313, 3343, 3373, 3433,
    3463, 3583, 3613, 3643, 3673, 3733, 3793, 3823, 3853, 3943,
    4003, 4093, 4153, 4273, 4363, 4423, 4483, 4513, 4603, 4663,
    4723, 4783, 4813, 4903, 4933, 4993, 5023, 5113, 5233, 5323,
    5443, 5503, 5563, 5683, 5743, 5953, 6043, 6133, 6163, 6343,
    6373, 6673, 6703, 6733, 6763, 6823, 7243, 7333, 7573, 7723,
    7993, 8053, 8233, 8293, 8353, 8863, 8893, 9043, 9133, 9973,
    10303, 10333, 10453, 10663, 10993, 11083, 11353, 11443, 11833, 11863,
    12073, 12163, 12343, 12433, 12703, 12763, 12973, 13033, 13093, 13183,
    13513, 13633, 13693, 13723, 13903, 14083, 14323, 14533, 14563, 14593,
    14653, 14713, 14983, 15013, 15073, 15313, 15373, 15493, 15583, 16033,
    16063, 16273, 16603, 16633, 16693, 16963, 16993, 17623, 18013, 18043,
    18133, 18433, 18493, 18523, 18553, 18583, 19183, 19543, 19753, 19843,
    20143, 20323, 20353, 20443, 20593, 21013, 21163, 21433, 21493, 21523,
    21673, 22063, 22093, 22153, 22273, 22483, 22543, 22573, 23053, 23143,
    23173, 23293, 23473, 23563, 23773, 23833, 23893, 24103, 24373, 24763,
    24793, 24943, 25183, 25243, 25453, 25603, 25693, 25873, 25933, 26203,
    26293, 26863, 27043, 27883, 27943, 28123, 28183, 28393, 28513, 28573,
    28813, 28843, 29173, 29473, 29683, 29863, 29983, 30253, 30643, 31063,
    31123, 31183, 31393, 31513, 31543, 31573, 31663, 32143, 32203, 32353,
    32413, 32443, 32653, 33493, 33703, 34513, 34543, 34693, 34963, 35023,
    35083, 35323, 35533, 35983, 36343, 36493, 36913, 37123, 37423, 37483,
    37663, 37783, 38593, 38713, 39103, 39133, 39163, 39703, 40213, 40693,
    40903, 41023, 41113, 41143, 41203, 41413, 41863, 41893, 42193, 42223,
    42403, 42703, 43003, 43063, 43093, 43633, 43753, 43933, 44293, 44563,
    44893, 45013, 45343, 45853, 46273, 46573, 46633, 47143, 47623, 47713,
    47743, 48073, 48733, 49363, 49603, 50023, 50383, 51193, 51673, 51853,
    51913, 51973, 52153, 52543, 53623, 53653, 54133, 54493, 54973, 56113,
    56263, 56443, 56923, 57193, 57373, 57793, 57853, 58243, 58543, 58603,
    59863, 61363, 61543, 61933, 62143, 62983, 63463, 63853, 64123, 64303,
    64693, 66553, 66763, 67003, 67933, 68443, 70573, 72613, 72643, 73243,
    74623, 75223, 75253, 75703, 75793, 76213, 77383, 77713, 78823, 79273,
    79333, 80923, 81013, 81163, 81373, 81883, 81943, 83983, 85453, 86743,
    88513, 90703, 90823, 91153, 91303, 91393, 92173, 92203, 93493, 93553,
    94903, 96763, 96973, 97303
  ]
  let P62 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
  let Rs : List ℕ := [131, 151, 181, 191, 211, 241, 251, 271, 281]
  have hP_ok : P.all (fun q => decide (2 ≤ q) && decide (q % 30 = 13) &&
      decide (q ≤ 97343) &&
      P62.all (fun d => decide (q < d * d) || decide (q % d ≠ 0))) = true := by
    decide +kernel
  have hP62_cert : (List.range 312).all (fun p =>
      decide (p < 7) ||
      (List.range 18).any (fun d => decide (2 ≤ d) && decide (d * d ≤ p) && decide (p % d = 0)) ||
      decide (p ∈ P62)) = true := by
    decide +kernel
  have hcov : Rs.all (fun m =>
      let mask := P.foldl (fun s q => s ||| (1 <<< ((2 * q) % m))) 0
      (List.range m).all (fun x => decide (x = 0) || mask.testBit x)) = true := by
    decide +kernel
  have hr_mem_cert : (List.range 301).all (fun m =>
      decide (m < 131) || decide (m % 10 ≠ 1) ||
      (List.range 18).any (fun d => decide (2 ≤ d) && decide (m % d = 0)) ||
      decide (m ∈ Rs)) = true := by
    decide +kernel
  have hr_mem : r ∈ Rs := by
    have h1 := List.all_eq_true.mp hr_mem_cert r (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h1
    rcases h1 with (((hlt | hne) | ⟨d, hd_mem, hd2, hdvd⟩) | hmem)
    · omega
    · omega
    · exfalso
      have hd_lt : d < 18 := List.mem_range.mp hd_mem
      have hdiv : d ∣ r := Nat.dvd_of_mod_eq_zero hdvd
      rcases (Nat.dvd_prime hpr).mp hdiv with h | h <;> omega
    · exact hmem
  have hr_cov := List.all_eq_true.mp hcov r hr_mem
  have ha_cov := List.all_eq_true.mp hr_cov a (List.mem_range.mpr har)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ha_cov
  rcases ha_cov with ha_zero | hbit
  · omega
  · obtain ⟨q, hq_mem, hq_eq⟩ := mem_of_testBit_foldl P r a 0 hbit (by simp)
    have hq_ok := List.all_eq_true.mp hP_ok q hq_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq_ok
    obtain ⟨⟨⟨hq2, hq30⟩, hq_le⟩, hq_ndvd⟩ := hq_ok
    have hq_prime : q.Prime := by
      by_contra hnp
      let p := q.minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      have hp_sq : p * p ≤ q := by simpa [p, sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hp_lt : p < 312 := by nlinarith
      have hp_ge7 : 7 ≤ p := by
        have hp2 : 2 ≤ p := hp_prime.two_le
        have hnot2 : p ≠ 2 := by intro h; rw [h] at hp_dvd; omega
        have hnot3 : p ≠ 3 := by intro h; rw [h] at hp_dvd; omega
        have hnot5 : p ≠ 5 := by intro h; rw [h] at hp_dvd; omega
        have hnot4 : p ≠ 4 := by intro h; rw [h] at hp_prime; exact (by decide : ¬ Nat.Prime 4) hp_prime
        have hnot6 : p ≠ 6 := by intro h; rw [h] at hp_prime; exact (by decide : ¬ Nat.Prime 6) hp_prime
        omega
      have hp_mem : p ∈ P62 := by
        have h1 := List.all_eq_true.mp hP62_cert p (List.mem_range.mpr hp_lt)
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h1
        rcases h1 with ((hlt | ⟨d, hd_mem, ⟨hd2, hdsq⟩, hdvd⟩) | hmem)
        · omega
        · exfalso
          have hdiv : d ∣ p := Nat.dvd_of_mod_eq_zero hdvd
          rcases (Nat.dvd_prime hp_prime).mp hdiv with h | h
          · omega
          · nlinarith
        · exact hmem
      have hd_check := List.all_eq_true.mp hq_ndvd p hp_mem
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hd_check
      rcases hd_check with h | h
      · omega
      · exact h (Nat.mod_eq_zero_of_dvd hp_dvd)
    have hq_bound : q ≤ (r / 2) ^ 6 := by
      have h65 : 65 ≤ r / 2 := by omega
      have h65_6 : 97343 ≤ 65 ^ 6 := by decide
      exact hq_le.trans (h65_6.trans (Nat.pow_le_pow_left h65 6))
    exact ⟨q, hq_prime, hq30, hq_eq, hq_bound⟩

section Analytic
open scoped Classical

private theorem crt_class {r a : ℕ} (hr : 300 < r) (hpr : r.Prime) (ha0 : 0 < a) (har : a < r) :
    ∃ c : ℕ, Nat.Coprime c (30 * r) ∧ c % 30 = 13 ∧ (2 * c) % r = a := by
  have hr_odd : r % 2 = 1 := by
    rcases hpr.eq_two_or_odd with rfl | h
    · omega
    · exact h
  let b : ℕ := if a % 2 = 0 then a / 2 else (a + r) / 2
  have hb_eq : (2 * b) % r = a := by
    dsimp [b]
    split_ifs with he
    · have h2 : 2 * (a / 2) = a := by omega
      rw [h2, Nat.mod_eq_of_lt har]
    · have h2 : 2 * ((a + r) / 2) = a + r := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt har]
  have hb_pos : 0 < b := by dsimp [b]; split_ifs <;> omega
  have hb_lt : b < r := by dsimp [b]; split_ifs <;> omega
  have hcop30r : Nat.Coprime 30 r := by
    rw [Nat.coprime_comm]
    exact hpr.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide) hd
      omega
  let c : ℕ := (Nat.chineseRemainder hcop30r 13 b).val
  have hc30 : c % 30 = 13 := by
    have h := (Nat.chineseRemainder hcop30r 13 b).property.1
    change c % 30 = 13 % 30 at h
    omega
  have hcr : c % r = b := by
    have h := (Nat.chineseRemainder hcop30r 13 b).property.2
    change c % r = b % r at h
    rw [Nat.mod_eq_of_lt hb_lt] at h
    exact h
  have hcop_c30 : Nat.Coprime c 30 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec, hc30]
    decide
  have hcop_cr : Nat.Coprime c r := by
    rw [Nat.coprime_comm]
    refine hpr.coprime_iff_not_dvd.mpr fun hd => ?_
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  refine ⟨c, hcop_c30.mul_right hcop_cr, hc30, ?_⟩
  calc
    (2 * c) % r = (2 % r * (c % r)) % r := Nat.mul_mod 2 c r
    _ = (2 % r * (b % r)) % r := by rw [hcr, Nat.mod_eq_of_lt hb_lt]
    _ = (2 * b) % r := (Nat.mul_mod 2 b r).symm
    _ = a := hb_eq

private theorem prime_power_sum_le {X : ℕ} (hX : 2 ≤ X) :
    ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), Λ n ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hsub :
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), Λ n ≤
      ∑ p ∈ Icc 2 (Nat.sqrt X), ∑ _k ∈ Icc 2 (Nat.log p X), Real.log (p : ℝ) := by
    have hmap : ∀ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime),
        Λ n ≤ ∑ p ∈ Icc 2 (Nat.sqrt X),
          if n.minFac = p ∧ ∃ k ∈ Icc 2 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0 := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnX⟩, hnp⟩
      by_cases hpp : IsPrimePow n
      · rw [isPrimePow_nat_iff] at hpp
        obtain ⟨p, k, hp, hkpos, hpk⟩ := hpp
        have hk2 : 2 ≤ k := by
          by_contra hklt
          have hk1 : k = 1 := by omega
          rw [hk1, pow_one] at hpk
          exact hnp (hpk ▸ hp)
        have hmin : n.minFac = p := by
          rw [← hpk, Nat.pow_minFac (by omega : k ≠ 0), hp.minFac_eq]
        have hp2 : 2 ≤ p := hp.two_le
        have hpsq : p ≤ Nat.sqrt X := by
          rw [Nat.le_sqrt]
          calc p * p = p ^ 2 := by ring
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
            _ = n := hpk
            _ ≤ X := hnX
        have hklog : k ≤ Nat.log p X := Nat.le_log_of_pow_le hp.one_lt (hpk.le.trans hnX)
        have hΛ : Λ n = Real.log (p : ℝ) := by
          rw [← hpk, vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hp]
        rw [hΛ]
        have hmem_p : p ∈ Icc 2 (Nat.sqrt X) := mem_Icc.mpr ⟨hp2, hpsq⟩
        refine le_trans ?_ (single_le_sum (fun q hq => by
          split_ifs
          · have hq2 : 2 ≤ q := (mem_Icc.mp hq).1
            exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
          · exact le_rfl) hmem_p)
        rw [if_pos ⟨hmin, k, mem_Icc.mpr ⟨hk2, hklog⟩, hpk⟩]
      · rw [vonMangoldt_eq_zero_iff.mpr hpp]
        exact sum_nonneg fun q hq => by
          split_ifs
          · have hq2 : 2 ≤ q := (mem_Icc.mp hq).1
            exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
          · exact le_rfl
    calc
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), Λ n
        ≤ ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime),
            ∑ p ∈ Icc 2 (Nat.sqrt X),
              if n.minFac = p ∧ ∃ k ∈ Icc 2 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0 :=
          sum_le_sum hmap
      _ = ∑ p ∈ Icc 2 (Nat.sqrt X),
            ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime),
              if n.minFac = p ∧ ∃ k ∈ Icc 2 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0 :=
          sum_comm
      _ ≤ ∑ p ∈ Icc 2 (Nat.sqrt X), ∑ _k ∈ Icc 2 (Nat.log p X), Real.log (p : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          have hp2 : 2 ≤ p := (mem_Icc.mp hp).1
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
          have hsum_eq :
              (∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime),
                if n.minFac = p ∧ ∃ k ∈ Icc 2 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0) =
              ∑ _n ∈ ((Icc 1 X).filter (fun n => ¬ n.Prime)).filter
                (fun n => n.minFac = p ∧ ∃ k ∈ Icc 2 (Nat.log p X), p ^ k = n), Real.log (p : ℝ) := by
            symm
            rw [Finset.sum_filter]
          rw [hsum_eq]
          have hcard :
              (((Icc 1 X).filter (fun n => ¬ n.Prime)).filter
                (fun n => n.minFac = p ∧ ∃ k ∈ Icc 2 (Nat.log p X), p ^ k = n)).card ≤
              (Icc 2 (Nat.log p X)).card := by
            have hsub_img :
                (((Icc 1 X).filter (fun n => ¬ n.Prime)).filter
                  (fun n => n.minFac = p ∧ ∃ k ∈ Icc 2 (Nat.log p X), p ^ k = n)) ⊆
                (Icc 2 (Nat.log p X)).image (fun k => p ^ k) := by
              intro n hn
              simp only [mem_filter, mem_image] at hn ⊢
              obtain ⟨_, _, k, hk, hpk⟩ := hn
              exact ⟨k, hk, hpk⟩
            exact (card_le_card hsub_img).trans card_image_le
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp
  have hinner : ∀ p ∈ Icc 2 (Nat.sqrt X),
      ∑ _k ∈ Icc 2 (Nat.log p X), Real.log (p : ℝ) ≤ Real.log (X : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (mem_Icc.mp hp).1
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    simp only [sum_const, nsmul_eq_mul]
    have hcard : (Icc 2 (Nat.log p X)).card ≤ Nat.log p X := by
      simp only [Nat.card_Icc]
      omega
    calc
      ((Icc 2 (Nat.log p X)).card : ℝ) * Real.log (p : ℝ)
        ≤ (Nat.log p X : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp
      _ = Real.log ((p : ℝ) ^ (Nat.log p X)) := by rw [Real.log_pow]
      _ ≤ Real.log (X : ℝ) := by
          apply Real.log_le_log (by positivity)
          exact_mod_cast Nat.pow_log_le_self p (by omega : X ≠ 0)
  calc
    ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), Λ n
      ≤ ∑ p ∈ Icc 2 (Nat.sqrt X), Real.log (X : ℝ) := hsub.trans (sum_le_sum hinner)
    _ = ((Icc 2 (Nat.sqrt X)).card : ℝ) * Real.log (X : ℝ) := by simp
    _ ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlogX
        have hc : (Icc 2 (Nat.sqrt X)).card ≤ Nat.sqrt X := by
          simp only [Nat.card_Icc]
          omega
        have hsq : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity), sq]
          exact_mod_cast Nat.sqrt_le X
        exact (by exact_mod_cast hc : ((Icc 2 (Nat.sqrt X)).card : ℝ) ≤ Nat.sqrt X).trans hsq

private theorem exists_prime_of_weighted_gt {X M c : ℕ} (hX : 2 ≤ X)
    (hgt : Real.sqrt (X : ℝ) * Real.log (X : ℝ) <
      ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod M) = (c : ZMod M)),
        Λ n * (1 - (n : ℝ) / (X : ℝ))) :
    ∃ q : ℕ, q.Prime ∧ (q : ZMod M) = (c : ZMod M) ∧ q ≤ X := by
  by_contra hnone
  push Not at hnone
  have hle :
      ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod M) = (c : ZMod M)),
        Λ n * (1 - (n : ℝ) / (X : ℝ)) ≤
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), Λ n := by
    calc
      ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod M) = (c : ZMod M)),
          Λ n * (1 - (n : ℝ) / (X : ℝ))
        ≤ ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod M) = (c : ZMod M)), Λ n := by
          refine sum_le_sum fun n _ => ?_
          have hnpos : (0 : ℝ) ≤ (n : ℝ) / (X : ℝ) := by positivity
          have : 1 - (n : ℝ) / (X : ℝ) ≤ 1 := by linarith
          nlinarith [vonMangoldt_nonneg (n := n)]
      _ ≤ ∑ n ∈ (Icc 1 X).filter (fun n => ¬ n.Prime), Λ n := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
          intro n hn
          simp only [mem_filter, mem_Icc] at hn ⊢
          refine ⟨hn.1, fun hp => ?_⟩
          have := hnone n hp hn.2
          omega
  linarith [prime_power_sum_le hX]

private theorem principal_char_diff {r X : ℕ} (hpr : r.Prime) (hX : 2 ≤ X) :
    (∑ n ∈ Icc 1 X, Λ n * (1 - (n : ℝ) / (X : ℝ))) -
    (∑ n ∈ Icc 1 X, (1 : DirichletCharacter ℂ (30 * r)) (n : ZMod (30 * r)) *
        ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re ≤
      4 * Real.log (X : ℝ) := by
  rw [Complex.re_sum]
  have hdiff_eq :
      (∑ n ∈ Icc 1 X, Λ n * (1 - (n : ℝ) / (X : ℝ))) -
      (∑ n ∈ Icc 1 X, ((1 : DirichletCharacter ℂ (30 * r)) (n : ZMod (30 * r)) *
          ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re) =
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)),
        Λ n * (1 - (n : ℝ) / (X : ℝ)) := by
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hcop : Nat.Coprime n (30 * r)
    · have hu : IsUnit (n : ZMod (30 * r)) := (ZMod.isUnit_iff_coprime n (30 * r)).mpr hcop
      rw [if_neg (not_not.mpr hcop), MulChar.one_apply hu, one_mul, Complex.ofReal_re, sub_self]
    · have hnu : ¬ IsUnit (n : ZMod (30 * r)) := by
        rwa [ZMod.isUnit_iff_coprime]
      rw [if_pos hcop, MulChar.map_nonunit _ hnu, zero_mul, Complex.zero_re, sub_zero]
  rw [hdiff_eq]
  have hle_Λ :
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)),
        Λ n * (1 - (n : ℝ) / (X : ℝ)) ≤
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)), Λ n := by
    refine sum_le_sum fun n _ => ?_
    have hnpos : (0 : ℝ) ≤ (n : ℝ) / (X : ℝ) := by positivity
    nlinarith [vonMangoldt_nonneg (n := n)]
  have hprimes :
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)), Λ n ≤
      ∑ p ∈ ({2, 3, 5, r} : Finset ℕ), ∑ _k ∈ Icc 1 (Nat.log p X), Real.log (p : ℝ) := by
    have hmap : ∀ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)),
        Λ n ≤ ∑ p ∈ ({2, 3, 5, r} : Finset ℕ),
          if n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0 := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      rcases hn with ⟨⟨hn1, hnX⟩, hncop⟩
      by_cases hpp : IsPrimePow n
      · rw [isPrimePow_nat_iff] at hpp
        obtain ⟨p, k, hp, hkpos, hpk⟩ := hpp
        have hmin : n.minFac = p := by
          rw [← hpk, Nat.pow_minFac (by omega : k ≠ 0), hp.minFac_eq]
        have hp_dvd : p ∣ 30 * r := by
          by_contra hnd
          have hcop_p : Nat.Coprime p (30 * r) := hp.coprime_iff_not_dvd.mpr hnd
          exact hncop (hpk ▸ hcop_p.pow_left k)
        have hp_mem : p ∈ ({2, 3, 5, r} : Finset ℕ) := by
          have h30 : 30 * r = 2 * 3 * 5 * r := by ring
          rw [h30] at hp_dvd
          simp only [hp.dvd_mul] at hp_dvd
          simp only [mem_insert, mem_singleton]
          rcases hp_dvd with (((h2 | h3) | h5) | hr')
          · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
          · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
          · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hp hpr).mp hr'
        have hklog : k ≤ Nat.log p X := Nat.le_log_of_pow_le hp.one_lt (hpk.le.trans hnX)
        have hΛ : Λ n = Real.log (p : ℝ) := by
          rw [← hpk, vonMangoldt_apply_pow (by omega : k ≠ 0), vonMangoldt_apply_prime hp]
        rw [hΛ]
        refine le_trans ?_ (single_le_sum (fun q hq => by
          split_ifs
          · simp only [mem_insert, mem_singleton] at hq
            have hq1 : 1 ≤ q := by rcases hq with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact hpr.one_le]
            exact Real.log_nonneg (by exact_mod_cast hq1)
          · exact le_rfl) hp_mem)
        rw [if_pos ⟨hmin, k, mem_Icc.mpr ⟨hkpos, hklog⟩, hpk⟩]
      · rw [vonMangoldt_eq_zero_iff.mpr hpp]
        exact sum_nonneg fun q hq => by
          split_ifs
          · simp only [mem_insert, mem_singleton] at hq
            have hq1 : 1 ≤ q := by rcases hq with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact hpr.one_le]
            exact Real.log_nonneg (by exact_mod_cast hq1)
          · exact le_rfl
    calc
      ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)), Λ n
        ≤ ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)),
            ∑ p ∈ ({2, 3, 5, r} : Finset ℕ),
              if n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0 :=
          sum_le_sum hmap
      _ = ∑ p ∈ ({2, 3, 5, r} : Finset ℕ),
            ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)),
              if n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0 :=
          sum_comm
      _ ≤ ∑ p ∈ ({2, 3, 5, r} : Finset ℕ), ∑ _k ∈ Icc 1 (Nat.log p X), Real.log (p : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          simp only [mem_insert, mem_singleton] at hp
          have hp1 : 1 ≤ p := by rcases hp with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact hpr.one_le]
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
          have hsum_eq :
              (∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)),
                if n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n then Real.log (p : ℝ) else 0) =
              ∑ _n ∈ ((Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r))).filter
                (fun n => n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n), Real.log (p : ℝ) := by
            symm
            rw [Finset.sum_filter]
          rw [hsum_eq]
          have hcard :
              (((Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r))).filter
                (fun n => n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n)).card ≤
              (Icc 1 (Nat.log p X)).card := by
            have hsub_img :
                (((Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r))).filter
                  (fun n => n.minFac = p ∧ ∃ k ∈ Icc 1 (Nat.log p X), p ^ k = n)) ⊆
                (Icc 1 (Nat.log p X)).image (fun k => p ^ k) := by
              intro n hn
              simp only [mem_filter, mem_image] at hn ⊢
              obtain ⟨_, _, k, hk, hpk⟩ := hn
              exact ⟨k, hk, hpk⟩
            exact (card_le_card hsub_img).trans card_image_le
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp
  have hinner : ∀ p ∈ ({2, 3, 5, r} : Finset ℕ),
      ∑ _k ∈ Icc 1 (Nat.log p X), Real.log (p : ℝ) ≤ Real.log (X : ℝ) := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    have hp2 : 2 ≤ p := by rcases hp with rfl | rfl | rfl | rfl <;> [omega; omega; omega; exact hpr.two_le]
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    simp only [sum_const, nsmul_eq_mul]
    have hcard : (Icc 1 (Nat.log p X)).card ≤ Nat.log p X := by
      simp only [Nat.card_Icc]
      omega
    calc
      ((Icc 1 (Nat.log p X)).card : ℝ) * Real.log (p : ℝ)
        ≤ (Nat.log p X : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogp
      _ = Real.log ((p : ℝ) ^ (Nat.log p X)) := by rw [Real.log_pow]
      _ ≤ Real.log (X : ℝ) := by
          apply Real.log_le_log (by positivity)
          exact_mod_cast Nat.pow_log_le_self p (by omega : X ≠ 0)
  have hcard4 : (({2, 3, 5, r} : Finset ℕ).card : ℝ) ≤ 4 := by
    have : ({2, 3, 5, r} : Finset ℕ).card ≤ 4 := by
      exact (card_insert_le _ _).trans (by
        have := card_insert_le 3 ({5, r} : Finset ℕ)
        have := card_insert_le 5 ({r} : Finset ℕ)
        simp at *
        omega)
    exact_mod_cast this
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  calc
    ∑ n ∈ (Icc 1 X).filter (fun n => ¬ Nat.Coprime n (30 * r)), Λ n * (1 - (n : ℝ) / (X : ℝ))
      ≤ ∑ p ∈ ({2, 3, 5, r} : Finset ℕ), Real.log (X : ℝ) :=
        hle_Λ.trans (hprimes.trans (sum_le_sum hinner))
    _ = (({2, 3, 5, r} : Finset ℕ).card : ℝ) * Real.log (X : ℝ) := by simp
    _ ≤ 4 * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right hcard4 hlogX

private theorem char_orthogonality_re {M c X : ℕ} [NeZero M] (hcop : Nat.Coprime c M) :
    (M.totient : ℝ) *
      ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod M) = (c : ZMod M)),
        Λ n * (1 - (n : ℝ) / (X : ℝ)) =
    ∑ χ : DirichletCharacter ℂ M,
      (χ (c : ZMod M)⁻¹ *
        ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re := by
  have hu : IsUnit (c : ZMod M) := (ZMod.isUnit_iff_coprime c M).mpr hcop
  have hC :
      (M.totient : ℂ) *
        ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod M) = (c : ZMod M)),
          ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ M,
        χ (c : ZMod M)⁻¹ *
          ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ) := by
    calc
      (M.totient : ℂ) *
          ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod M) = (c : ZMod M)),
            ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)
        = ∑ n ∈ Icc 1 X,
            (if (c : ZMod M) = (n : ZMod M) then (M.totient : ℂ) else 0) *
              ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ) := by
            rw [mul_sum, sum_filter]
            refine sum_congr rfl fun n _ => ?_
            by_cases heq : (n : ZMod M) = (c : ZMod M)
            · rw [if_pos heq, if_pos heq.symm]
            · rw [if_neg heq, if_neg (Ne.symm heq), zero_mul]
      _ = ∑ n ∈ Icc 1 X,
            (∑ χ : DirichletCharacter ℂ M, χ (c : ZMod M)⁻¹ * χ (n : ZMod M)) *
              ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ) := by
            refine sum_congr rfl fun n _ => ?_
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod M)]
      _ = ∑ n ∈ Icc 1 X, ∑ χ : DirichletCharacter ℂ M,
            χ (c : ZMod M)⁻¹ * (χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)) := by
            refine sum_congr rfl fun n _ => ?_
            rw [sum_mul]
            refine sum_congr rfl fun χ _ => by ring
      _ = ∑ χ : DirichletCharacter ℂ M, ∑ n ∈ Icc 1 X,
            χ (c : ZMod M)⁻¹ * (χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)) :=
            sum_comm
      _ = ∑ χ : DirichletCharacter ℂ M,
            χ (c : ZMod M)⁻¹ *
              ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ) := by
            refine sum_congr rfl fun χ _ => (mul_sum _ _ _).symm
  have hre := congrArg Complex.re hC
  rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.re_sum] at hre
  simpa only [Complex.ofReal_re] using hre

private theorem norm_dirichlet_le_one {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M)
    (a : ZMod M) : ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hpow : χ (u : ZMod M) ^ Fintype.card (ZMod M)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hn : ‖χ (u : ZMod M)‖ ^ Fintype.card (ZMod M)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod M)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have : 1 < ‖χ (u : ZMod M)‖ ^ Fintype.card (ZMod M)ˣ := one_lt_pow₀ hgt hpos.ne'
    linarith
  · rw [MulChar.map_nonunit _ hu, norm_zero]
    norm_num

private theorem margin_ineq {r : ℕ} (hr : 300 < r) (hpr : r.Prime) :
    4 * Real.log (((r / 2) ^ 6 : ℕ) : ℝ) +
      ((30 * r).totient : ℝ) * Real.sqrt (((r / 2) ^ 6 : ℕ) : ℝ) *
        Real.log (((r / 2) ^ 6 : ℕ) : ℝ) <
      (1 : ℝ) / 20 * (((r / 2) ^ 6 : ℕ) : ℝ) := by
  have hy_nat : 150 ≤ r / 2 := by omega
  have hcop30r : Nat.Coprime 30 r := by
    rw [Nat.coprime_comm]
    exact hpr.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by decide) hd
      omega
  have htot : (30 * r).totient = 8 * (r - 1) := by
    rw [Nat.totient_mul hcop30r, Nat.totient_prime hpr]
    have h30 : (30 : ℕ).totient = 8 := by decide
    rw [h30]
  have htot_le : ((30 * r).totient : ℝ) ≤ 16 * ((r / 2 : ℕ) : ℝ) + 8 := by
    rw [htot]
    have : 8 * (r - 1) ≤ 16 * (r / 2) + 8 := by omega
    exact_mod_cast this
  let y : ℝ := ((r / 2 : ℕ) : ℝ)
  have hy : (150 : ℝ) ≤ y := by dsimp [y]; exact_mod_cast hy_nat
  have hypos : 0 < y := by linarith
  have hXeq : (((r / 2) ^ 6 : ℕ) : ℝ) = y ^ 6 := by simp [y]
  rw [hXeq]
  have hsqrt : Real.sqrt (y ^ 6) = y ^ 3 := by
    have : y ^ 6 = (y ^ 3) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  let t : ℝ := Real.sqrt (Real.sqrt y)
  have htpos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hypos)
  have ht4 : t ^ 4 = y := by
    dsimp [t]
    have h1 : Real.sqrt (Real.sqrt y) ^ 2 = Real.sqrt y := Real.sq_sqrt (Real.sqrt_nonneg y)
    calc
      Real.sqrt (Real.sqrt y) ^ 4 = (Real.sqrt (Real.sqrt y) ^ 2) ^ 2 := by ring
      _ = Real.sqrt y ^ 2 := by rw [h1]
      _ = y := Real.sq_sqrt hypos.le
  have ht_ge : (349 : ℝ) / 100 ≤ t := by
    by_contra hlt
    push Not at hlt
    have h4 : t ^ 4 < ((349 : ℝ) / 100) ^ 4 := by gcongr
    norm_num at h4
    linarith
  have hlog : Real.log (y ^ 6) ≤ 24 * (t - 1) := by
    have h1 : Real.log (y ^ 6) = 6 * Real.log y := by rw [Real.log_pow]; norm_num
    have h2 : Real.log y = 4 * Real.log t := by
      rw [← ht4, Real.log_pow]; norm_num
    have h3 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
    linarith
  have hlog_nonneg : 0 ≤ Real.log (y ^ 6) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ y := by linarith
    exact one_le_pow₀ this
  have hstep1 :
      4 * Real.log (y ^ 6) + ((30 * r).totient : ℝ) * y ^ 3 * Real.log (y ^ 6) ≤
      (4 + (16 * y + 8) * y ^ 3) * (24 * (t - 1)) := by
    have hA : 4 * Real.log (y ^ 6) + ((30 * r).totient : ℝ) * y ^ 3 * Real.log (y ^ 6) =
        (4 + ((30 * r).totient : ℝ) * y ^ 3) * Real.log (y ^ 6) := by ring
    rw [hA]
    have hB : 4 + ((30 * r).totient : ℝ) * y ^ 3 ≤ 4 + (16 * y + 8) * y ^ 3 := by
      have : ((30 * r).totient : ℝ) * y ^ 3 ≤ (16 * y + 8) * y ^ 3 :=
        mul_le_mul_of_nonneg_right htot_le (by positivity)
      linarith
    have hC : 0 ≤ 4 + (16 * y + 8) * y ^ 3 := by positivity
    calc
      (4 + ((30 * r).totient : ℝ) * y ^ 3) * Real.log (y ^ 6)
        ≤ (4 + (16 * y + 8) * y ^ 3) * Real.log (y ^ 6) :=
          mul_le_mul_of_nonneg_right hB hlog_nonneg
      _ ≤ (4 + (16 * y + 8) * y ^ 3) * (24 * (t - 1)) :=
          mul_le_mul_of_nonneg_left hlog hC
  have hstep2 : (4 + (16 * y + 8) * y ^ 3) * (24 * (t - 1)) < (1 : ℝ) / 20 * y ^ 6 := by
    have hy3 : (150 : ℝ) ^ 3 ≤ y ^ 3 := by gcongr
    have h4le : 4 + (16 * y + 8) * y ^ 3 ≤ 17 * y ^ 4 := by
      have hdiff : 17 * y ^ 4 - (4 + (16 * y + 8) * y ^ 3) = y ^ 3 * (y - 8) - 4 := by ring
      nlinarith
    have ht1 : 0 ≤ t - 1 := by linarith
    have h17 : (4 + (16 * y + 8) * y ^ 3) * (24 * (t - 1)) ≤ 408 * y ^ 4 * (t - 1) := by
      nlinarith
    have hgoal : 8160 * (t - 1) < y ^ 2 := by
      rw [← ht4]
      have hsq : (t ^ 4) ^ 2 = t ^ 8 := by ring
      rw [hsq]
      by_cases ht365 : (365 : ℝ) / 100 ≤ t
      · have h7 : ((365 : ℝ) / 100) ^ 7 ≤ t ^ 7 := by gcongr
        have hnum : (8160 : ℝ) < ((365 : ℝ) / 100) ^ 7 := by norm_num
        have h8 : t ^ 8 = t ^ 7 * t := by ring
        rw [h8]
        nlinarith
      · push Not at ht365
        have h8 : ((349 : ℝ) / 100) ^ 8 ≤ t ^ 8 := by gcongr
        have hnum : (8160 : ℝ) * ((365 : ℝ) / 100 - 1) < ((349 : ℝ) / 100) ^ 8 := by norm_num
        linarith
    have hy4pos : 0 < y ^ 4 := by positivity
    nlinarith
  linarith

/-- Elementary Cesaro-weighted Chebyshev lower bound on psi_1(X). -/
def H1 : Prop := ∀ X : ℕ, 155 ^ 6 ≤ X →
  (9 : ℝ) / 20 * (X : ℝ) ≤ ∑ n ∈ Icc 1 X, Λ n * (1 - (n : ℝ) / (X : ℝ))

/-- Non-exceptional Dirichlet character sum bound modulo 30r (no Siegel zero). -/
def H2 : Prop := ∀ r : ℕ, 300 < r → r.Prime → r % 10 = 1 →
  let M : ℕ := 30 * r
  let X : ℕ := (r / 2) ^ 6
  let S : DirichletCharacter ℂ M → ℂ := fun χ =>
    ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)
  (∀ χ : DirichletCharacter ℂ M, χ ≠ 1 → χ ^ 2 = 1 → ‖S χ‖ ≤ (1 : ℝ) / 4 * (X : ℝ)) →
  ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (0 : ℝ) else ‖S χ‖) ≤ (2 : ℝ) / 5 * (X : ℝ)

/-- Exceptional real character (Deuring-Heilbronn / Siegel zero) bound modulo 30r. -/
def H3 : Prop := ∀ r : ℕ, 300 < r → r.Prime → r % 10 = 1 →
  let M : ℕ := 30 * r
  let X : ℕ := (r / 2) ^ 6
  let S : DirichletCharacter ℂ M → ℂ := fun χ =>
    ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)
  ∀ χ₁ : DirichletCharacter ℂ M, χ₁ ≠ 1 → χ₁ ^ 2 = 1 → (1 : ℝ) / 4 * (X : ℝ) < ‖S χ₁‖ →
    (M.totient : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) <
      (S 1).re - ‖S χ₁‖ -
        ∑ χ : DirichletCharacter ℂ M, (if χ = 1 ∨ χ = χ₁ then (0 : ℝ) else ‖S χ‖)

theorem main : H1 → H2 → H3 → OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 r hr131 hpr hmod a ha0 har
  by_cases hr300 : r ≤ 300
  · exact small_primes r hr131 hr300 hpr hmod a ha0 har
  · push Not at hr300
    obtain ⟨c, hcop, hc30, hca⟩ := crt_class hr300 hpr ha0 har
    let M : ℕ := 30 * r
    let X : ℕ := (r / 2) ^ 6
    have : NeZero M := ⟨by have := hpr.pos; dsimp [M]; omega⟩
    have hX2 : 2 ≤ X := by
      have : 150 ≤ r / 2 := by omega
      have : 150 ^ 6 ≤ (r / 2) ^ 6 := Nat.pow_le_pow_left this 6
      dsimp [X]; omega
    have hX155 : 155 ^ 6 ≤ X := by
      have hr311 : 311 ≤ r := by
        have h301 : r ≠ 301 := by
          intro heq; subst heq
          have : 7 ∣ 301 := by decide
          rcases (Nat.dvd_prime hpr).mp this with h | h <;> omega
        omega
      have : 155 ≤ r / 2 := by omega
      exact Nat.pow_le_pow_left this 6
    have htot_pos : (0 : ℝ) < (M.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
    have horth := char_orthogonality_re (M := M) (c := c) (X := X) hcop
    have hmain_gt :
        (M.totient : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) <
        (M.totient : ℝ) *
          ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod M) = (c : ZMod M)),
            Λ n * (1 - (n : ℝ) / (X : ℝ)) := by
      rw [horth]
      have hu : IsUnit (c : ZMod M) := (ZMod.isUnit_iff_coprime c M).mpr hcop
      have hu_inv : IsUnit (c : ZMod M)⁻¹ := by
        have hmul : (c : ZMod M) * (c : ZMod M)⁻¹ = 1 := ZMod.mul_inv_of_unit (c : ZMod M) hu
        exact ⟨⟨(c : ZMod M)⁻¹, (c : ZMod M), by rw [mul_comm]; exact hmul, hmul⟩, rfl⟩
      have hterm1 :
          ((1 : DirichletCharacter ℂ M) (c : ZMod M)⁻¹ *
            ∑ n ∈ Icc 1 X, (1 : DirichletCharacter ℂ M) (n : ZMod M) *
              ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re =
          (∑ n ∈ Icc 1 X, (1 : DirichletCharacter ℂ M) (n : ZMod M) *
            ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re := by
        rw [MulChar.one_apply hu_inv, one_mul]
      have hterm_le : ∀ χ : DirichletCharacter ℂ M,
          -‖∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖ ≤
          (χ (c : ZMod M)⁻¹ *
            ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re := by
        intro χ
        set S := ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)
        have h1 : -‖χ (c : ZMod M)⁻¹ * S‖ ≤ (χ (c : ZMod M)⁻¹ * S).re := by
          linarith [neg_le_abs (χ (c : ZMod M)⁻¹ * S).re, Complex.abs_re_le_norm (χ (c : ZMod M)⁻¹ * S)]
        have h2 : ‖χ (c : ZMod M)⁻¹ * S‖ ≤ ‖S‖ := by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg S) (norm_dirichlet_le_one χ _)
        linarith
      by_cases hex : ∃ χ₁ : DirichletCharacter ℂ M, χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧
          (1 : ℝ) / 4 * (X : ℝ) <
            ‖∑ n ∈ Icc 1 X, χ₁ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖
      · obtain ⟨χ₁, hχ1_ne, hχ1_sq, hχ1_gt⟩ := hex
        have h3_bound : (M.totient : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) <
            (∑ n ∈ Icc 1 X, (1 : DirichletCharacter ℂ M) (n : ZMod M) *
              ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re -
            ‖∑ n ∈ Icc 1 X, χ₁ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖ -
            ∑ χ : DirichletCharacter ℂ M,
              (if χ = 1 ∨ χ = χ₁ then (0 : ℝ) else
                ‖∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖) := by
          exact lt_of_lt_of_eq (h3 r hr300 hpr hmod χ₁ hχ1_ne hχ1_sq hχ1_gt)
            (congrArg (_ - ·) (Finset.sum_congr rfl fun χ _ => by split_ifs <;> rfl))
        have hsplit :
            ∑ χ : DirichletCharacter ℂ M,
              (χ (c : ZMod M)⁻¹ *
                ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re =
            ((1 : DirichletCharacter ℂ M) (c : ZMod M)⁻¹ *
              ∑ n ∈ Icc 1 X, (1 : DirichletCharacter ℂ M) (n : ZMod M) *
                ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re +
            (χ₁ (c : ZMod M)⁻¹ *
              ∑ n ∈ Icc 1 X, χ₁ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re +
            ∑ χ : DirichletCharacter ℂ M,
              (if χ = 1 ∨ χ = χ₁ then (0 : ℝ) else
                (χ (c : ZMod M)⁻¹ *
                  ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re) := by
          rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ M))]
          rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hχ1_ne, mem_univ χ₁⟩)]
          have htail :
              ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ M)).erase 1).erase χ₁,
                (χ (c : ZMod M)⁻¹ *
                  ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re =
              ∑ χ : DirichletCharacter ℂ M,
                (if χ = 1 ∨ χ = χ₁ then (0 : ℝ) else
                  (χ (c : ZMod M)⁻¹ *
                    ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re) := by
            symm
            rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ M))]
            rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hχ1_ne, mem_univ χ₁⟩)]
            simp only [true_or, or_true, ↓reduceIte, zero_add]
            refine sum_congr rfl fun χ hχ => ?_
            have h1 : χ ≠ χ₁ := (mem_erase.mp hχ).1
            have h2 : χ ≠ 1 := (mem_erase.mp (mem_erase.mp hχ).2).1
            rw [if_neg (by tauto)]
          rw [htail]
          ring
        rw [hsplit, hterm1]
        have hsum_ge :
            -∑ χ : DirichletCharacter ℂ M,
              (if χ = 1 ∨ χ = χ₁ then (0 : ℝ) else
                ‖∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖) ≤
            ∑ χ : DirichletCharacter ℂ M,
              (if χ = 1 ∨ χ = χ₁ then (0 : ℝ) else
                (χ (c : ZMod M)⁻¹ *
                  ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re) := by
          rw [← sum_neg_distrib]
          refine sum_le_sum fun χ _ => ?_
          split_ifs
          · simp
          · exact hterm_le χ
        linarith [hterm_le χ₁]
      · push Not at hex
        have h1_bound := h1 X hX155
        have h2_bound :
            ∑ χ : DirichletCharacter ℂ M,
              (if χ = 1 then (0 : ℝ) else
                ‖∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖) ≤
            (2 : ℝ) / 5 * (X : ℝ) := by
          exact le_of_eq_of_le
            (Finset.sum_congr rfl fun χ _ => by split_ifs <;> rfl)
            (h2 r hr300 hpr hmod hex)
        have hdiff := principal_char_diff hpr hX2
        have hmarg : 4 * Real.log (X : ℝ) + (M.totient : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ) <
            (1 : ℝ) / 20 * (X : ℝ) :=
          margin_ineq hr300 hpr
        have hsplit :
            ∑ χ : DirichletCharacter ℂ M,
              (χ (c : ZMod M)⁻¹ *
                ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re =
            ((1 : DirichletCharacter ℂ M) (c : ZMod M)⁻¹ *
              ∑ n ∈ Icc 1 X, (1 : DirichletCharacter ℂ M) (n : ZMod M) *
                ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re +
            ∑ χ : DirichletCharacter ℂ M,
              (if χ = 1 then (0 : ℝ) else
                (χ (c : ZMod M)⁻¹ *
                  ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re) := by
          rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ M))]
          congr 1
          symm
          rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ M))]
          simp only [↓reduceIte, zero_add]
          refine sum_congr rfl fun χ hχ => ?_
          rw [if_neg (mem_erase.mp hχ).1]
        rw [hsplit, hterm1]
        have hsum_ge :
            -∑ χ : DirichletCharacter ℂ M,
              (if χ = 1 then (0 : ℝ) else
                ‖∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)‖) ≤
            ∑ χ : DirichletCharacter ℂ M,
              (if χ = 1 then (0 : ℝ) else
                (χ (c : ZMod M)⁻¹ *
                  ∑ n ∈ Icc 1 X, χ (n : ZMod M) * ((Λ n * (1 - (n : ℝ) / (X : ℝ)) : ℝ) : ℂ)).re) := by
          rw [← sum_neg_distrib]
          refine sum_le_sum fun χ _ => ?_
          split_ifs
          · simp
          · exact hterm_le χ
        linarith
    have hgt :
        Real.sqrt (X : ℝ) * Real.log (X : ℝ) <
        ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod M) = (c : ZMod M)),
          Λ n * (1 - (n : ℝ) / (X : ℝ)) := by
      have h1 : (M.totient : ℝ) * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) <
          (M.totient : ℝ) *
            ∑ n ∈ (Icc 1 X).filter (fun n : ℕ => (n : ZMod M) = (c : ZMod M)),
              Λ n * (1 - (n : ℝ) / (X : ℝ)) := by
        linarith
      exact lt_of_mul_lt_mul_left h1 htot_pos.le
    obtain ⟨q, hqp, hqmod, hqle⟩ := exists_prime_of_weighted_gt hX2 hgt
    have hq_modeq : q ≡ c [MOD 30 * r] := (ZMod.natCast_eq_natCast_iff q c (30 * r)).mp hqmod
    have hq30 : q % 30 = 13 := by
      have h := hq_modeq.of_dvd (dvd_mul_right 30 r)
      change q % 30 = c % 30 at h
      omega
    have hqr : (2 * q) % r = a := by
      have h := hq_modeq.of_dvd (dvd_mul_left r 30)
      change q % r = c % r at h
      calc
        (2 * q) % r = (2 % r * (q % r)) % r := Nat.mul_mod 2 q r
        _ = (2 % r * (c % r)) % r := by rw [h]
        _ = (2 * c) % r := (Nat.mul_mod 2 c r).symm
        _ = a := hca
    exact ⟨q, hqp, hq30, hqr, hqle⟩

end Analytic
end OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1
