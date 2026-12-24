import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1

/-!
# Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R3.H2.R1.H2.R1.H4`

In the `64 | a`, `z0 >= 2097153`, simple `63487` branch (89 candidate primes `w`):
1. The forced prime chain `3967^4 + 1 -> 123827985096961 -> 61913992548481 -> 5471`
   rules out `v(3967) % 8 = 4`, forcing `v(3967) % 1024 = 512` or `2048 | v(3967)`
   (hence `512 | v(3967)`).
2. From `64 | a` and `z0 | 2^a + 1`, multiplicative order forces `128 | z0 - 1`,
   i.e. `z0 % 128 = 1`.
3. Multiplicative order bounds (`v2(ord_w(2)) <= 6` and `v2(ord_w(3967)) <= 9`)
   eliminate `2^a + 1` and `3967^(v 3967) + 1` as suppliers of `w` across all 89 rows.
4. Finite Lucas-certified obstruction chains using occupied simple primes
   `{3, 5, 7, 19, 31, 607, 8191}`, small-prime exclusions `< 2224`, and `mod 3 = 2`
   exclusions (`q < 2097153` or `q % 128 != 1`) establish explicit 2-adic valuation
   floors `2^k | v(w)` with `3 <= k <= 10` (`8 | v(w)` uniformly, up to `1024 | v(w)`).
5. All 43 primes with `w % 4 = 3` cannot be supplied by `1 + z0^(v z0)` because `Even (v z0)`.
   For the 46 primes with `w % 4 = 1`, splitting on `w | 1 + z0^(v z0)` yields three
   children:
   - `H1`: pure simple-prime payment across all 89 rows with a square shift `w^2 | p + 1`.
   - `H2`: pure simple-prime payment across all 89 rows with no square shift, forcing
     `v(w) <= card` distinct simple shifts `p = -1 (mod w)`.
   - `H3`: seed-assisted payment across the 46 `w % 4 = 1` rows with `w | 1 + z0^(v z0)`
     and forced upper 2-adic bound `not 2^(v2(w-1)) | v(z0)`.

Built collaboratively via The HOMIES BOARD (Kevin, Neon, Codex, Fable, KimiK),
building on Adam McCarter's unitary product identity, jjbaloo2023 and npnelson's
3967 prime pair, Codex's H3 reduction architecture, and Neon's parent reduction #85586.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1_H4_R1

open Finset OMA.R_Erdos1052_erdos_1052_R1

private theorem cast_minus_one {p e q : ℕ} :
    q ∣ 1 + p ^ e ↔ (p : ZMod q) ^ e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination h

private def mpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, b, e =>
    let t := mpow m k (b * b % m) (e / 2)
    if e % 2 = 0 then t else b * t % m

private theorem mpow_cast {m : ℕ} (k b e : ℕ) (bound : e < 2 ^ k) :
    ((mpow m k b e : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction k generalizing b e with
  | zero => simp_all [mpow]
  | succ k ih =>
    rw [pow_succ] at bound
    simp only [mpow]
    split_ifs with hev
    · rw [ih _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul, ← pow_two, ← pow_mul]
      congr 1; omega
    · rw [ZMod.natCast_mod, Nat.cast_mul, ih _ _ (by omega), ZMod.natCast_mod, Nat.cast_mul,
          ← pow_two, ← pow_mul, ← pow_succ']
      congr 1; omega

private theorem component {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r ∈ n.primeFactors) : (1 + r ^ n.factorization r) ∣ 2 * n :=
  (prod_eq_two_mul hn) ▸ Finset.dvd_prod_of_mem (fun i : ℕ => 1 + i ^ n.factorization i) hr

private theorem distinct_source {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (q2 : q ≠ 2) (eq1 : n.factorization q = 1) (ne : p ≠ r)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (pays : q ∣ 1 + r ^ n.factorization r) : ¬ q ∣ 1 + p ^ n.factorization p := by
  intro div
  have sub : ({p, r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1 + i ^ n.factorization i) sub
  rw [Finset.prod_pair ne, prod_eq_two_mul hn] at both
  have square : q ^ 2 ∣ 2 * n := (pow_two q ▸ Nat.mul_dvd_mul div pays).trans both
  have paid := (((Nat.coprime_primes hq Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left square
  have := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp paid
  omega

private theorem two_pow_succ_dvd_of_dvd_two_mul {d e k : ℕ}
    (hd : d ≠ 0) (h2k : 2 ^ k ∣ e) (hdiv : d ∣ 2 * e) (hndiv : ¬ d ∣ e) :
    2 ^ (k + 1) ∣ d := by
  obtain ⟨s, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd
  have ht2 : Nat.Coprime t 2 := (Nat.coprime_two_right).mpr ht
  have ht_dvd : t ∣ e := ht2.dvd_of_dvd_mul_left ((dvd_mul_left t (2 ^ s)).trans hdiv)
  have hlt : k < s := by
    by_contra hle
    push Not at hle
    have h2s : 2 ^ s ∣ e := (Nat.pow_dvd_pow 2 hle).trans h2k
    exact hndiv (((Nat.coprime_two_left.mpr ht).pow_left s).mul_dvd_of_dvd_of_dvd h2s ht_dvd)
  exact (Nat.pow_dvd_pow 2 hlt).trans (dvd_mul_right (2 ^ s) t)

private theorem not_dvd_one_add_pow_of_pow_eq_one {p b e k u : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 2 ^ k ∣ e)
    (hu : ¬ 2 ^ (k + 1) ∣ u) (hpow : (b : ZMod p) ^ u = 1) :
    ¬ p ∣ 1 + b ^ e := by
  intro hd
  have : Fact p.Prime := ⟨hp⟩
  have hneg : (b : ZMod p) ^ e = -1 := cast_minus_one.mp hd
  have hne1 : (-1 : ZMod p) ≠ 1 := by
    intro heq
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -heq
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2)
  have hbe_ne1 : (b : ZMod p) ^ e ≠ 1 := by rw [hneg]; exact hne1
  have hbe2 : (b : ZMod p) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hneg]; norm_num
  have hd_dvd_u : orderOf (b : ZMod p) ∣ u := orderOf_dvd_of_pow_eq_one hpow
  have hd_dvd_2e : orderOf (b : ZMod p) ∣ 2 * e := orderOf_dvd_of_pow_eq_one hbe2
  have hd_ndvd_e : ¬ orderOf (b : ZMod p) ∣ e := fun h => hbe_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hd_ne0 : orderOf (b : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hd_dvd_2e
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at hbe_ne1
    exact hbe_ne1 rfl
  exact hu ((two_pow_succ_dvd_of_dvd_two_mul hd_ne0 hk hd_dvd_2e hd_ndvd_e).trans hd_dvd_u)

private theorem two_pow_dvd_sub_one_of_dvd_one_add_pow {p b e k : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hk : 2 ^ k ∣ e) (hd : p ∣ 1 + b ^ e) :
    2 ^ (k + 1) ∣ p - 1 := by
  by_contra hndiv
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h0
    have hneg : (b : ZMod p) ^ e = -1 := cast_minus_one.mp hd
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · have : p ∣ 2 := by simpa using hd
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    · rw [h0, zero_pow hpos.ne'] at hneg
      have h10 : (1 : ZMod p) = 0 := by linear_combination hneg
      exact one_ne_zero h10
  exact not_dvd_one_add_pow_of_pow_eq_one hp hp2 hk hndiv (ZMod.pow_card_sub_one_eq_one hb0) hd

private theorem dvd_one_add_pow_of_odd_mul {q w e m : ℕ} (hm : Odd m)
    (hd : q ∣ 1 + w ^ e) : q ∣ 1 + w ^ (e * m) := by
  rw [cast_minus_one] at hd ⊢
  rw [pow_mul, hd, hm.neg_one_pow]

private def allowed : List ℕ := [
    15319, 15331, 15349, 15391, 15427, 15541, 15619, 15661, 15667, 15679,
    15739, 15787, 15937, 15991, 16087, 16189, 16249, 16253, 16267, 16417,
    16519, 16651, 16729, 16747, 16879, 16981, 17029, 17107, 17137, 17191,
    17257, 17449, 17491, 17659, 17761, 17839, 17989, 18049, 18121, 18217,
    18229, 18233, 18397, 18451, 18661, 18679, 18787, 18859, 18979, 19141,
    19231, 19417, 19477, 19687, 20089, 20347, 20509, 20641, 20809, 21031,
    21169, 21589, 21601, 21859, 22027, 22111, 22129, 22447, 22531, 22741,
    23011, 23071, 23509, 23581, 23929, 24391, 25411, 25609, 25621, 26029,
    26041, 26119, 26479, 26701, 27361, 29671, 30781, 33301, 35311]

private def primeTable : List (ℕ × ℕ × List ℕ) := [
    (2,0,[]), (3,0,[]), (5,0,[]), (7,0,[]),
    (11,0,[]), (13,0,[]), (17,0,[]), (19,0,[]),
    (23,0,[]), (29,0,[]), (31,0,[]), (37,0,[]),
    (41,0,[]), (43,0,[]), (47,0,[]), (53,0,[]),
    (59,0,[]), (61,0,[]), (67,0,[]), (71,0,[]),
    (73,0,[]), (79,0,[]), (83,0,[]), (89,0,[]),
    (97,0,[]), (101,2,[2,2,5,5]), (103,5,[2,3,17]), (107,2,[2,53]),
    (109,6,[2,2,3,3,3]), (113,3,[2,2,2,2,7]), (127,3,[2,3,3,7]), (131,2,[2,5,13]),
    (137,3,[2,2,2,17]), (139,2,[2,3,23]), (149,2,[2,2,37]), (151,6,[2,3,5,5]),
    (157,5,[2,2,3,13]), (163,2,[2,3,3,3,3]), (167,5,[2,83]), (179,2,[2,89]),
    (181,2,[2,2,3,3,5]), (191,19,[2,5,19]), (193,5,[2,2,2,2,2,2,3]), (199,3,[2,3,3,11]),
    (223,3,[2,3,37]), (229,6,[2,2,3,19]), (233,3,[2,2,2,29]), (239,7,[2,7,17]),
    (241,7,[2,2,2,2,3,5]), (257,3,[2,2,2,2,2,2,2,2]), (269,2,[2,2,67]), (281,3,[2,2,2,5,7]),
    (283,3,[2,3,47]), (293,2,[2,2,73]), (337,10,[2,2,2,2,3,7]), (349,2,[2,2,3,29]),
    (353,3,[2,2,2,2,2,11]), (359,7,[2,179]), (367,6,[2,3,61]), (373,2,[2,2,3,31]),
    (379,2,[2,3,3,3,7]), (397,5,[2,2,3,3,11]), (401,3,[2,2,2,2,5,5]), (409,21,[2,2,2,3,17]),
    (419,2,[2,11,19]), (433,5,[2,2,2,2,3,3,3]), (449,3,[2,2,2,2,2,2,7]), (457,13,[2,2,2,3,19]),
    (461,2,[2,2,5,23]), (463,3,[2,3,7,11]), (479,13,[2,239]), (509,2,[2,2,127]),
    (523,2,[2,3,3,29]), (541,2,[2,2,3,3,3,5]), (547,2,[2,3,7,13]), (557,2,[2,2,139]),
    (577,5,[2,2,2,2,2,2,3,3]), (593,3,[2,2,2,2,37]), (601,7,[2,2,2,3,5,5]), (617,3,[2,2,2,7,11]),
    (631,3,[2,3,3,5,7]), (641,3,[2,2,2,2,2,2,2,5]), (659,2,[2,7,47]), (661,2,[2,2,3,5,11]),
    (673,5,[2,2,2,2,2,3,7]), (691,3,[2,3,5,23]), (709,2,[2,2,3,59]), (719,11,[2,359]),
    (727,5,[2,3,11,11]), (739,3,[2,3,3,41]), (769,11,[2,2,2,2,2,2,2,2,3]), (787,2,[2,3,131]),
    (797,2,[2,2,199]), (821,2,[2,2,5,41]), (829,2,[2,2,3,3,23]), (839,11,[2,419]),
    (877,2,[2,2,3,73]), (881,3,[2,2,2,2,5,11]), (911,17,[2,5,7,13]), (929,3,[2,2,2,2,2,29]),
    (991,6,[2,3,3,5,11]), (997,7,[2,2,3,83]), (1013,3,[2,2,11,23]), (1019,2,[2,509]),
    (1031,14,[2,5,103]), (1061,2,[2,2,5,53]), (1069,6,[2,2,3,89]), (1093,5,[2,2,3,7,13]),
    (1103,5,[2,19,29]), (1193,3,[2,2,2,149]), (1213,2,[2,2,3,101]), (1217,3,[2,2,2,2,2,2,19]),
    (1249,7,[2,2,2,2,2,3,13]), (1297,10,[2,2,2,2,3,3,3,3]), (1301,2,[2,2,5,5,13]), (1321,13,[2,2,2,3,5,11]),
    (1327,3,[2,3,13,17]), (1409,3,[2,2,2,2,2,2,2,11]), (1423,3,[2,3,3,79]), (1439,7,[2,719]),
    (1493,2,[2,2,373]), (1499,2,[2,7,107]), (1601,3,[2,2,2,2,2,2,5,5]), (1657,11,[2,2,2,3,3,23]),
    (1697,3,[2,2,2,2,2,53]), (1889,3,[2,2,2,2,2,59]), (1973,2,[2,2,17,29]), (1999,3,[2,3,3,3,37]),
    (2011,3,[2,3,5,67]), (2017,5,[2,2,2,2,2,3,3,7]), (2089,7,[2,2,2,3,3,29]), (2113,5,[2,2,2,2,2,2,3,11]),
    (2161,23,[2,2,2,2,3,3,3,5]), (2207,5,[2,1103]), (2287,19,[2,3,3,127]), (2293,2,[2,2,3,191]),
    (2297,5,[2,2,2,7,41]), (2339,2,[2,7,167]), (2381,3,[2,2,5,7,17]), (2393,3,[2,2,2,13,23]),
    (2543,5,[2,31,41]), (2591,7,[2,5,7,37]), (2593,7,[2,2,2,2,2,3,3,3,3]), (2609,3,[2,2,2,2,163]),
    (2671,7,[2,3,5,89]), (2689,19,[2,2,2,2,2,2,2,3,7]), (2753,3,[2,2,2,2,2,2,43]), (2819,2,[2,1409]),
    (2953,13,[2,2,2,3,3,41]), (2957,2,[2,2,739]), (3049,11,[2,2,2,3,127]), (3089,3,[2,2,2,2,193]),
    (3181,7,[2,2,3,5,53]), (3329,3,[2,2,2,2,2,2,2,2,13]), (3331,3,[2,3,3,5,37]), (3541,7,[2,2,3,5,59]),
    (3671,13,[2,5,367]), (3697,5,[2,2,2,2,3,7,11]), (3709,2,[2,2,3,3,103]), (3769,7,[2,2,2,3,157]),
    (3793,5,[2,2,2,2,3,79]), (3833,3,[2,2,2,479]), (3917,2,[2,2,11,89]), (3947,2,[2,1973]),
    (4129,13,[2,2,2,2,2,3,43]), (4339,10,[2,3,3,241]), (4373,2,[2,2,1093]), (4481,3,[2,2,2,2,2,2,2,5,7]),
    (4657,15,[2,2,2,2,3,97]), (4673,3,[2,2,2,2,2,2,73]), (5087,5,[2,2543]), (5471,7,[2,5,547]),
    (5507,2,[2,2753]), (5557,2,[2,2,3,463]), (5591,11,[2,5,13,43]), (5953,7,[2,2,2,2,2,2,3,31]),
    (6353,3,[2,2,2,2,397]), (6361,19,[2,2,2,3,5,53]), (6367,3,[2,3,1061]), (6397,2,[2,2,3,13,41]),
    (6529,7,[2,2,2,2,2,2,2,3,17]), (6661,6,[2,2,3,3,5,37]), (6679,7,[2,3,3,7,53]), (6841,22,[2,2,2,3,3,5,19]),
    (7393,5,[2,2,2,2,2,3,7,11]), (7457,3,[2,2,2,2,2,233]), (7573,2,[2,2,3,631]), (7681,17,[2,2,2,2,2,2,2,2,2,3,5]),
    (8081,3,[2,2,2,2,5,101]), (8209,7,[2,2,2,2,3,3,3,19]), (8629,6,[2,2,3,719]), (8689,13,[2,2,2,2,3,181]),
    (8941,6,[2,2,3,5,149]), (8951,13,[2,5,5,179]), (9109,10,[2,2,3,3,11,23]), (9199,3,[2,3,3,7,73]),
    (9413,3,[2,2,13,181]), (9473,3,[2,2,2,2,2,2,2,2,37]), (9697,10,[2,2,2,2,2,3,101]), (9739,3,[2,3,3,541]),
    (9857,5,[2,2,2,2,2,2,2,7,11]), (10301,2,[2,2,5,5,103]), (10321,7,[2,2,2,2,3,5,43]), (11113,13,[2,2,2,3,463]),
    (11777,3,[2,2,2,2,2,2,2,2,2,23]), (11969,3,[2,2,2,2,2,2,11,17]), (12097,5,[2,2,2,2,2,2,3,3,3,7]), (12721,13,[2,2,2,2,3,5,53]),
    (12809,3,[2,2,2,1601]), (12829,2,[2,2,3,1069]), (13381,10,[2,2,3,5,223]), (13681,22,[2,2,2,2,3,3,5,19]),
    (14753,3,[2,2,2,2,2,461]), (15361,7,[2,2,2,2,2,2,2,2,2,2,3,5]), (15391,12,[2,3,3,3,3,5,19]), (15923,2,[2,19,419]),
    (16651,2,[2,3,3,5,5,37]), (17377,7,[2,2,2,2,2,3,181]), (17569,11,[2,2,2,2,2,3,3,61]), (17881,7,[2,2,2,3,5,149]),
    (18329,3,[2,2,2,29,79]), (18433,5,[2,2,2,2,2,2,2,2,2,2,2,3,3]), (19457,3,[2,2,2,2,2,2,2,2,2,2,19]), (19841,3,[2,2,2,2,2,2,2,5,31]),
    (21121,19,[2,2,2,2,2,2,2,3,5,11]), (23041,11,[2,2,2,2,2,2,2,2,2,3,3,5]), (24001,14,[2,2,2,2,2,2,3,5,5,5]), (25121,3,[2,2,2,2,2,5,157]),
    (25601,3,[2,2,2,2,2,2,2,2,2,2,5,5]), (26849,3,[2,2,2,2,2,839]), (28069,7,[2,2,3,2339]), (30977,3,[2,2,2,2,2,2,2,2,11,11]),
    (32257,15,[2,2,2,2,2,2,2,2,2,3,3,7]), (32321,6,[2,2,2,2,2,2,5,101]), (36161,3,[2,2,2,2,2,2,5,113]), (36353,3,[2,2,2,2,2,2,2,2,2,71]),
    (40961,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,5]), (41203,3,[2,3,3,3,7,109]), (44729,3,[2,2,2,5591]), (45377,3,[2,2,2,2,2,2,709]),
    (45569,3,[2,2,2,2,2,2,2,2,2,89]), (46049,3,[2,2,2,2,2,1439]), (50951,23,[2,5,5,1019]), (53377,5,[2,2,2,2,2,2,2,3,139]),
    (56921,3,[2,2,2,5,1423]), (63361,37,[2,2,2,2,2,2,2,3,3,5,11]), (64513,5,[2,2,2,2,2,2,2,2,2,2,3,3,7]), (65537,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]),
    (66721,13,[2,2,2,2,2,3,5,139]), (68993,3,[2,2,2,2,2,2,2,7,7,11]), (81457,5,[2,2,2,2,3,1697]), (82913,3,[2,2,2,2,2,2591]),
    (93281,3,[2,2,2,2,2,5,11,53]), (96001,7,[2,2,2,2,2,2,2,2,3,5,5,5]), (106753,5,[2,2,2,2,2,2,2,2,3,139]), (121169,3,[2,2,2,2,7573]),
    (153529,7,[2,2,2,3,6397]), (172433,3,[2,2,2,2,13,829]), (177409,17,[2,2,2,2,2,2,2,2,3,3,7,11]), (185441,3,[2,2,2,2,2,5,19,61]),
    (249857,3,[2,2,2,2,2,2,2,2,2,2,2,2,61]), (427457,3,[2,2,2,2,2,2,6679]), (536749,6,[2,2,3,44729]), (859297,5,[2,2,2,2,2,3,8951]),
    (996857,3,[2,2,2,7,7,2543]), (1022209,7,[2,2,2,2,2,2,2,2,3,11,11,11]), (1240361,3,[2,2,2,5,11,2819]), (1306519,3,[2,3,17,12809]),
    (1432801,7,[2,2,2,2,2,3,3,5,5,199]), (1573709,2,[2,2,397,991]), (1718593,5,[2,2,2,2,2,2,3,8951]), (3732221,2,[2,2,5,181,1031]),
    (6181057,19,[2,2,2,2,2,2,3,3,3,7,7,73]), (7282577,3,[2,2,2,2,7,7,7,1327]), (8596807,47,[2,3,1432801]), (8789497,5,[2,2,2,3,23,15923]),
    (10595839,6,[2,3,11,37,4339]), (12641371,7,[2,3,5,7,17,3541]), (17578993,10,[2,2,2,2,3,23,15923]), (22361593,5,[2,2,2,3,11,71,1193]),
    (25766017,5,[2,2,2,2,2,2,2,3,17,3947]), (26951789,2,[2,2,29,283,821]), (33185909,2,[2,2,7,911,1301]), (37092329,3,[2,2,2,7,13,50951]),
    (61929031,3,[2,3,5,43,61,787]), (68219341,2,[2,2,3,5,7,59,2753]), (84766711,15,[2,3,5,7,29,31,449]), (116521231,3,[2,3,5,7,17,127,257]),
    (117519781,6,[2,2,3,5,7,73,3833]), (123858061,6,[2,2,3,5,43,61,787]), (136438681,26,[2,2,2,3,5,7,59,2753]), (139929721,22,[2,2,2,3,5,7,17,41,239]),
    (144177181,2,[2,2,3,5,7,283,1213]), (152233801,23,[2,2,2,3,5,5,349,727]), (155029513,10,[2,2,2,3,11,19,31,997]), (161802061,2,[2,2,3,5,7,257,1499]),
    (169533421,6,[2,2,3,5,7,29,31,449]), (177830941,13,[2,2,3,5,7,23,41,449]), (233042461,2,[2,2,3,5,7,17,127,257]), (266135521,26,[2,2,2,2,2,3,5,7,103,769]),
    (286298521,13,[2,2,2,3,5,997,2393]), (311716681,17,[2,2,2,3,5,11,107,2207]), (328217821,11,[2,2,3,5,7,23,61,557]), (338754421,6,[2,2,3,3,3,5,19,137,241]),
    (339066841,47,[2,2,2,3,5,7,29,31,449]), (343872281,3,[2,2,2,5,8596807]), (623433361,14,[2,2,2,2,3,5,11,107,2207]), (61913992548481,11,[2,2,2,2,2,2,2,3,5,31,661,1573709]),
    (123827985096961,7,[2,2,2,2,2,2,2,2,3,5,31,661,1573709]), (18159973122754081,13,[2,2,2,2,2,3,3,3,5,19,8209,26951789]), (30077931268410121,7,[2,2,2,3,3,3,5,17,29,41,191,257,28069]), (30216450359571841,11,[2,2,2,2,2,2,2,3,3,5,7,7,13,67,229,536749]),
    (31057639186069081,7,[2,2,2,3,3,5,13,13,89,877,1657,3947]), (32694334184675281,7,[2,2,2,2,3,5,13,29,41,1493,1999,2953]), (34890255177440041,26,[2,2,2,3,3,3,5,7,17,43,89,239,293,1013]), (36319946245508161,17,[2,2,2,2,2,2,3,3,3,5,19,8209,26951789]),
    (55065227475954961,13,[2,2,2,2,3,3,5,11,23,9109,33185909]), (57949492876619401,11,[2,2,2,3,3,5,5,7,41,659,12721,13381]), (68387617789556161,7,[2,2,2,2,2,2,3,5,17,433,601,641,25121]), (71954549982376921,17,[2,2,2,3,3,5,541,2957,9739,12829]),
    (81433533430131121,26,[2,2,2,2,3,3,3,3,5,7,7,31,41,101,109,18329]), (100408707336843361,41,[2,2,2,2,2,3,3,3,5,7,7,13,17,29,73,269,3769]), (108617576791788121,13,[2,2,2,3,5,7,17,127,257,233042461]), (117704051374317721,21,[2,2,2,3,5,13,3671,5507,3732221])]

private abbrev PrimeEntry := ℕ × ℕ × List ℕ
private def recordedPrimes := primeTable.map Prod.fst

private def primeEntryOK (row : PrimeEntry) : Prop :=
  let p := row.1
  let g := row.2.1
  let fs := row.2.2
  if p ≤ 100 then p.Prime else
    p - 1 < 2 ^ 58 ∧ fs.prod = p - 1 ∧ mpow p 58 g (p - 1) = 1 ∧
    ∀ f ∈ fs, f < p ∧ f ∈ recordedPrimes ∧ mpow p 58 g ((p - 1) / f) % p ≠ 1 % p

private instance (row : PrimeEntry) : Decidable (primeEntryOK row) := by
  unfold primeEntryOK; dsimp only; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem primes_checked : ∀ t ∈ primeTable, primeEntryOK t := by decide +kernel

private theorem prime_from_table (p : ℕ) (mem : p ∈ recordedPrimes) : p.Prime := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨⟨x, g, fs⟩, row, eq⟩ := List.mem_map.mp mem
    change x = p at eq
    subst x
    have valid := primes_checked _ row
    unfold primeEntryOK at valid
    dsimp only at valid
    split_ifs at valid with small
    · exact valid
    obtain ⟨lim, fac, one, less⟩ := valid
    apply lucas_primality p (g : ZMod p)
    · have calc₁ := mpow_cast (m := p) 58 g (p - 1) lim
      rw [one] at calc₁
      simpa using calc₁.symm
    · intro f hf hd eq
      rw [← fac] at hd
      obtain ⟨v, hv, fv⟩ := hf.prime.dvd_prod_iff.mp hd
      obtain ⟨lt, member, ne⟩ := less v hv
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hf (ih v lt member)).mp fv
      have le := Nat.div_le_self (p - 1) f
      have val := mpow_cast (m := p) 58 g ((p - 1) / f) (by omega)
      rw [eq] at val
      apply ne
      simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val val

private structure Facts (n z0 w : ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  rep : ∀ p : ℕ, p ∈ ({3967, z0, w} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n
  wm : w ∈ allowed
  z0_mod3 : z0 % 3 = 2
  z0_mod128 : z0 % 128 = 1
  z0_ge : 2097153 ≤ z0
  small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)
  mod3 : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ ({3967, z0, w} : Finset ℕ)
  known : ∀ p ∈ ([3, 5, 7, 19, 31, 223, 607, 8191, 16381, 19423, 63487] : List ℕ), p ∣ n

private def outside (w q : ℕ) : Prop :=
  q ≠ 3967 ∧ q ≠ w ∧ (q % 3 ≠ 2 ∨ q < 2097153 ∨ q % 128 ≠ 1)

private instance (w q : ℕ) : Decidable (outside w q) := by unfold outside; infer_instance

private theorem out {n z0 w q : ℕ} (h : Facts n z0 w) (ho : outside w q) :
    q ∉ ({3967, z0, w} : Finset ℕ) := by
  intro hm
  rcases (by simpa only [mem_insert, mem_singleton] using hm : q = 3967 ∨ q = z0 ∨ q = w) with rfl | rfl | rfl
  · exact ho.1 rfl
  · rcases ho.2.2 with h1 | h2 | h3
    · exact h1 h.z0_mod3
    · have := h.z0_ge; omega
    · exact h3 h.z0_mod128
  · exact ho.2.1 rfl

private theorem simple {n z0 w p : ℕ} (h : Facts n z0 w) (pr : p.Prime) (pn : p ∣ n)
    (p2 : p ≠ 2) (off : p ∉ ({3967, z0, w} : Finset ℕ)) : n.factorization p = 1 := by
  have pos := pr.factorization_pos_of_dvd h.perfect.2.ne' pn
  by_contra ne
  exact off ((h.rep p).mpr ⟨pr, p2, (pr.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr
    (by clear * - pos ne; omega)⟩)

private theorem prime_mem {n z0 w p : ℕ} (h : Facts n z0 w) (pr : p.Prime) (pn : p ∣ n) :
    p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨pr, pn, h.perfect.2.ne'⟩

private theorem repeated_mem {n z0 w p : ℕ} (h : Facts n z0 w)
    (pm : p ∈ ({3967, z0, w} : Finset ℕ)) : p ∈ n.primeFactors := by
  obtain ⟨pr, _, sq⟩ := (h.rep p).mp pm
  exact prime_mem h pr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans sq)

private theorem occupied {n z0 w p r s : ℕ} (h : Facts n z0 w) (rp : r.Prime) (r2 : r ≠ 2)
    (rn : r ∣ n) (ro : outside w r) (sp : s.Prime) (s2 : s ≠ 2)
    (sn : s ∣ n) (so : outside w s) (d : r ∣ 1 + s)
    (pm : p ∈ n.primeFactors) (ne : p ≠ s) : ¬ r ∣ 1 + p ^ n.factorization p :=
  distinct_source h.perfect rp r2 (simple h rp rn r2 (out h ro)) ne pm (prime_mem h sp sn)
    (by simpa only [simple h sp sn s2 (out h so), pow_one] using d)

private theorem w_bounds {n z0 w : ℕ} (h : Facts n z0 w) : 15319 ≤ w ∧ w ≤ 35311 :=
  (show ∀ p ∈ allowed, 15319 ≤ p ∧ p ≤ 35311 by decide +kernel) w h.wm

private def terminal (w x q : ℕ) : Prop :=
  (q < 2224 ∧ q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) ∨
  (q % 3 = 2 ∧ q ≠ 5 ∧ outside w q) ∨
  (q = 3 ∧ x ≠ 5) ∨ (q = 5 ∧ x ≠ 19) ∨ (q = 7 ∧ x ≠ 223) ∨
  (q = 19 ∧ x ≠ 607) ∨ (q = 31 ∧ x ≠ 63487) ∨ (q = 607 ∧ x ≠ 19423) ∨ (q = 8191 ∧ x ≠ 16381)

private instance (w x q : ℕ) : Decidable (terminal w x q) := by unfold terminal; infer_instance

private theorem terminal_excludes {n z0 w : ℕ} (h : Facts n z0 w) {x q : ℕ}
    (xm : x ∈ n.primeFactors) (pr : q.Prime) (q2 : 2 < q) (qn : q ∣ n)
    (stop : terminal w x q) : ¬ q ∣ 1 + x ^ n.factorization x := by
  have wb := w_bounds h
  rcases stop with hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exact (hh.2 (h.small q pr qn hh.1)).elim
  · obtain ⟨mod, q5, o⟩ := hh
    exact ((out h o) (h.mod3 q pr (by omega) q5 mod qn)).elim
  · obtain ⟨rfl, ne⟩ := hh
    exact occupied h (r := 3) (s := 5) (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inl (by decide)⟩ (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inr (Or.inl (by decide))⟩ (by decide) xm ne
  · obtain ⟨rfl, ne⟩ := hh
    exact occupied h (r := 5) (s := 19) (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inr (Or.inl (by decide))⟩ (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inl (by decide)⟩ (by decide) xm ne
  · obtain ⟨rfl, ne⟩ := hh
    exact occupied h (r := 7) (s := 223) (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inl (by decide)⟩ (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inl (by decide)⟩ (by decide) xm ne
  · obtain ⟨rfl, ne⟩ := hh
    exact occupied h (r := 19) (s := 607) (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inl (by decide)⟩ (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inl (by decide)⟩ (by decide) xm ne
  · obtain ⟨rfl, ne⟩ := hh
    exact occupied h (r := 31) (s := 63487) (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inl (by decide)⟩ (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inl (by decide)⟩ (by decide) xm ne
  · obtain ⟨rfl, ne⟩ := hh
    have h19423_ne : 19423 ≠ w := fun he => (by decide : 19423 ∉ allowed) (he ▸ h.wm)
    exact occupied h (r := 607) (s := 19423) (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inl (by decide)⟩ (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, h19423_ne, Or.inl (by decide)⟩ (by decide) xm ne
  · obtain ⟨rfl, ne⟩ := hh
    have h16381_ne : 16381 ≠ w := fun he => (by decide : 16381 ∉ allowed) (he ▸ h.wm)
    exact occupied h (r := 8191) (s := 16381) (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, by omega, Or.inl (by decide)⟩ (by norm_num) (by decide) (h.known _ (by decide))
      ⟨by decide, h16381_ne, Or.inl (by decide)⟩ (by decide) xm ne

private def pathOK (w x q : ℕ) : List ℕ → Bool
  | [] => decide (terminal w x q)
  | y :: ys => decide (outside w q ∧ y ∈ recordedPrimes ∧ 2 < y ∧ y ∣ 1 + q) && pathOK w q y ys

private theorem chain_contradiction {n z0 w : ℕ} (h : Facts n z0 w)
    {x q : ℕ} (xp : x ∈ n.primeFactors) (hq : q.Prime) (q2 : 2 < q)
    (div : q ∣ 1 + x ^ n.factorization x) (pa : List ℕ) (ok : pathOK w x q pa = true) : False := by
  have qn : q ∣ n := ((Nat.coprime_primes hq Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
    (div.trans (component h.perfect xp))
  induction pa generalizing x q with
  | nil =>
    exact terminal_excludes h xp hq q2 qn (of_decide_eq_true ok) div
  | cons r rs ih =>
    simp only [pathOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨ho, mem, r2, rd⟩, tailOK⟩ := ok
    have hr := prime_from_table r mem
    have qmem := Nat.mem_primeFactors.mpr ⟨hq, qn, h.perfect.2.ne'⟩
    have pays : r ∣ 1 + q ^ n.factorization q := by
      rw [simple h hq qn (by omega) (out h ho), pow_one]; exact rd
    have rn : r ∣ n := ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
      (pays.trans (component h.perfect qmem))
    exact ih qmem hr r2 pays tailOK rn

private theorem force_512_3967 {n z0 w : ℕ} (h : Facts n z0 w)
    (fork : n.factorization 3967 % 8 = 4 ∨ n.factorization 3967 % 1024 = 512 ∨ 2048 ∣ n.factorization 3967) :
    n.factorization 3967 % 1024 = 512 ∨ 2048 ∣ n.factorization 3967 := by
  rcases fork with h4 | hrest
  · exfalso
    have hm : n.factorization 3967 = 4 * (n.factorization 3967 / 4) := by omega
    have hodd : Odd (n.factorization 3967 / 4) := ⟨n.factorization 3967 / 8, by omega⟩
    have hd4 : 123827985096961 ∣ 1 + 3967 ^ 4 := by decide
    have hdv : 123827985096961 ∣ 1 + 3967 ^ n.factorization 3967 := by
      rw [hm]; exact dvd_one_add_pow_of_odd_mul hodd hd4
    have hp1 : Nat.Prime 123827985096961 := prime_from_table 123827985096961 (by decide)
    have hok : pathOK w 3967 123827985096961 [61913992548481, 5471] = true :=
      (show ∀ v ∈ allowed, pathOK v 3967 123827985096961 [61913992548481, 5471] = true by decide +kernel) w h.wm
    exact chain_contradiction h (repeated_mem h (by simp)) hp1 (by decide) hdv _ hok
  · exact hrest

private def obsTable : List (ℕ × ℕ × List (ℕ × List ℕ)) := [
    (15319,3,[(5,[]), (13,[]), (17,[])]),
    (15331,4,[(3833,[]), (117519781,[2287,11]), (41,[]), (17,[])]),
    (15349,4,[(5,[]), (37,[]), (17,[]), (427457,[])]),
    (15391,5,[(13,[]), (149,[]), (337,[]), (17,[]), (93281,[])]),
    (15427,4,[(7,[]), (5,[]), (17,[]), (21121,[59])]),
    (15541,5,[(19,[]), (89,[]), (401,[]), (17,[]), (257,[])]),
    (15619,3,[(5,[]), (17,[]), (593,[])]),
    (15661,3,[(41,[]), (17,[]), (30077931268410121,[379])]),
    (15667,5,[(3917,[]), (5,[]), (97,[]), (17,[]), (2017,[])]),
    (15679,5,[(5,[]), (229,[]), (30216450359571841,[523]), (17,[]), (185441,[])]),
    (15739,7,[(5,[]), (123858061,[61929031,11]), (4129,[5]), (17,[]), (769,[]), (193,[]), (257,[])]),
    (15787,4,[(3947,[]), (5,[]), (31057639186069081,[19]), (17,[])]),
    (15937,4,[(13,[]), (5,[]), (17,[]), (45377,[])]),
    (15991,7,[(1999,[]), (29,[]), (32694334184675281,[7]), (17,[]), (353,[]), (96001,[23]), (257,[])]),
    (16087,7,[(2011,[]), (5,[]), (1321,[]), (17,[]), (1889,[]), (193,[]), (257,[])]),
    (16189,6,[(5,[]), (7457,[]), (769,[]), (17,[]), (193,[]), (23041,[41])]),
    (16249,4,[(5,[]), (37,[]), (97,[]), (17,[])]),
    (16253,3,[(3,[]), (5,[]), (34890255177440041,[41203,10301])]),
    (16267,4,[(7,[]), (5,[]), (17,[]), (1601,[])]),
    (16417,4,[(8209,[5]), (5,[]), (36319946245508161,[18159973122754081,56921]), (17,[])]),
    (16519,5,[(5,[]), (136438681,[68219341,37]), (281,[]), (17,[]), (9857,[])]),
    (16651,4,[(23,[]), (2293,[31]), (17,[]), (113,[])]),
    (16729,3,[(5,[]), (139929721,[31]), (22361593,[19])]),
    (16747,3,[(53,[]), (5,[]), (17,[])]),
    (16879,6,[(5,[]), (13,[]), (17,[]), (113,[]), (7393,[3697,43]), (193,[])]),
    (16981,4,[(7,[]), (144177181,[157]), (17,[]), (193,[])]),
    (17029,6,[(5,[]), (269,[]), (41,[]), (17,[]), (45569,[]), (257,[])]),
    (17107,8,[(7,[]), (5,[]), (113,[]), (17,[]), (449,[]), (641,[]), (68993,[]), (257,[])]),
    (17137,4,[(11,[]), (5,[]), (617,[]), (433,[])]),
    (17191,3,[(7,[]), (13,[]), (1022209,[5])]),
    (17257,3,[(8629,[5]), (5,[]), (17,[])]),
    (17449,4,[(5,[]), (152233801,[7]), (25766017,[283]), (17,[])]),
    (17491,3,[(4373,[]), (10321,[13]), (17,[])]),
    (17659,6,[(5,[]), (13,[]), (89,[]), (673,[]), (4673,[]), (32321,[])]),
    (17761,3,[(83,[]), (17,[]), (73,[])]),
    (17839,4,[(5,[]), (73,[]), (881,[]), (17,[])]),
    (17989,4,[(5,[]), (161802061,[19]), (81457,[13]), (17,[])]),
    (18049,4,[(5,[]), (13,[]), (3793,[7]), (17,[])]),
    (18121,4,[(13,[]), (137,[]), (121169,[]), (97,[])]),
    (18217,9,[(9109,[5]), (5,[]), (55065227475954961,[7]), (17,[]), (97,[]), (106753,[53377,13]), (6529,[5]), (769,[]), (18433,[13])]),
    (18229,8,[(5,[]), (29,[]), (2089,[]), (17,[]), (24001,[11]), (193,[]), (257,[]), (3329,[])]),
    (18233,4,[(3,[]), (5,[]), (17,[]), (113,[])]),
    (18397,9,[(9199,[5]), (5,[]), (97,[]), (17,[]), (12097,[23]), (577,[]), (6529,[5]), (257,[]), (64513,[32257,127])]),
    (18451,8,[(7,[]), (12721,[6361,3181,37]), (57949492876619401,[19]), (17,[]), (1697,[]), (25601,[]), (769,[]), (257,[])]),
    (18661,7,[(7,[]), (73,[]), (82913,[]), (17,[]), (673,[]), (193,[]), (257,[])]),
    (18679,5,[(5,[]), (17,[]), (996857,[]), (14753,[]), (97,[])]),
    (18787,4,[(7,[]), (5,[]), (17,[]), (433,[])]),
    (18859,5,[(5,[]), (177830941,[31]), (17881,[8941,17]), (17,[]), (1889,[])]),
    (18979,6,[(5,[]), (2381,[]), (97,[]), (17,[]), (17569,[5]), (9473,[])]),
    (19141,3,[(17,[]), (13,[]), (113,[])]),
    (19231,6,[(601,[]), (17,[]), (68387617789556161,[12641371,409]), (66721,[73]), (193,[]), (257,[])]),
    (19417,6,[(7,[]), (5,[]), (153529,[5]), (17,[]), (46049,[]), (193,[])]),
    (19477,10,[(9739,[5]), (5,[]), (71954549982376921,[7]), (17,[]), (97,[]), (577,[]), (19841,[]), (257,[]), (65537,[]), (249857,[])]),
    (19687,6,[(23,[]), (5,[]), (137,[]), (2161,[]), (1409,[]), (1217,[])]),
    (20089,4,[(5,[]), (101,[]), (81433533430131121,[61]), (17,[])]),
    (20347,4,[(5087,[]), (5,[]), (17,[]), (3089,[])]),
    (20509,6,[(5,[]), (13,[]), (137,[]), (17,[]), (97,[]), (3329,[])]),
    (20641,6,[(10321,[13]), (6661,[3331,7]), (1718593,[859297,11]), (17,[]), (97,[]), (257,[])]),
    (20809,6,[(5,[]), (11969,[]), (337,[]), (257,[]), (97,[]), (193,[])]),
    (21031,4,[(11,[]), (241,[]), (17,[]), (97,[])]),
    (21169,6,[(5,[]), (13,[]), (100408707336843361,[151]), (641,[]), (1601,[]), (257,[])]),
    (21589,7,[(5,[]), (233042461,[116521231,7282577]), (108617576791788121,[1306519,5]), (193,[]), (97,[]), (449,[]), (19841,[])]),
    (21601,7,[(7,[]), (13,[]), (113,[]), (17,[]), (97,[]), (30977,[]), (257,[])]),
    (21859,8,[(5,[]), (53,[]), (26849,[]), (17,[]), (97,[]), (577,[]), (2689,[5]), (257,[])]),
    (22027,5,[(5507,[]), (5,[]), (117704051374317721,[127]), (17,[]), (929,[])]),
    (22111,8,[(691,[]), (373,[]), (1240361,[]), (17,[]), (9697,[13]), (769,[]), (257,[]), (36353,[])]),
    (22129,8,[(5,[]), (101,[]), (73,[]), (17,[]), (449,[]), (1409,[]), (641,[]), (257,[])]),
    (22447,4,[(23,[]), (5,[]), (6181057,[13]), (17,[])]),
    (22531,4,[(43,[]), (797,[]), (113,[]), (17,[])]),
    (22741,8,[(83,[]), (457,[]), (41,[]), (17,[]), (2593,[1297]), (193,[]), (641,[]), (257,[])]),
    (23011,4,[(11,[]), (97,[]), (617,[]), (17,[])]),
    (23071,3,[(7,[]), (266135521,[181]), (17,[])]),
    (23509,3,[(5,[]), (13,[]), (17,[])]),
    (23581,6,[(13,[]), (9413,[]), (17,[]), (4657,[17]), (5953,[13]), (193,[])]),
    (23929,6,[(5,[]), (286298521,[6367,199]), (89,[]), (17,[]), (97,[]), (769,[])]),
    (24391,3,[(3049,[5]), (17,[]), (457,[])]),
    (25411,8,[(6353,[]), (17,[]), (17578993,[8789497,37]), (257,[]), (17377,[8689,5]), (449,[]), (63361,[13]), (177409,[5])]),
    (25609,4,[(5,[]), (61,[]), (137,[]), (17,[])]),
    (25621,4,[(23,[]), (328217821,[2671,167]), (17,[]), (593,[])]),
    (26029,3,[(5,[]), (338754421,[31]), (17,[])]),
    (26041,8,[(29,[]), (339066841,[169533421,84766711,10595839,5]), (172433,[]), (17,[]), (97,[]), (19457,[]), (257,[]), (11777,[])]),
    (26119,4,[(5,[]), (61,[]), (8081,[]), (17,[])]),
    (26479,6,[(5,[]), (2609,[]), (37092329,[]), (17,[]), (36161,[]), (2113,[])]),
    (26701,5,[(13,[]), (11113,[5557,7]), (343872281,[]), (17,[]), (193,[])]),
    (27361,3,[(13681,[6841,11]), (101,[]), (17,[])]),
    (29671,7,[(3709,[5]), (13,[]), (155029513,[577]), (17,[]), (1249,[]), (449,[]), (257,[])]),
    (30781,7,[(15391,[13]), (29,[]), (353,[]), (17,[]), (2593,[1297]), (193,[]), (257,[])]),
    (33301,10,[(16651,[23]), (13,[]), (17,[]), (4481,[]), (97,[]), (193,[]), (641,[]), (257,[]), (15361,[7681,23]), (40961,[])]),
    (35311,5,[(2207,[]), (623433361,[311716681,2297]), (17,[]), (433,[]), (193,[])])]

private def stepsOK (w : ℕ) : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | j, (q, pa) :: rest =>
    decide (q ∈ recordedPrimes ∧ 2 < q ∧ 2 ^ j < 2 ^ 12 ∧
      (mpow q 12 w (2 ^ j) + 1) % q = 0) &&
    pathOK w w q pa && stepsOK w (j + 1) rest

private def obsRowOK (row : ℕ × ℕ × List (ℕ × List ℕ)) : Bool :=
  decide (row.2.2.length = row.2.1) && stepsOK row.1 0 row.2.2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem obs_checked : obsTable.all obsRowOK = true := by decide +kernel

private theorem floor_step {n z0 w : ℕ} (h : Facts n z0 w)
    (j : ℕ) (steps : List (ℕ × List ℕ))
    (hok : stepsOK w j steps = true) (hdiv : 2 ^ j ∣ n.factorization w) :
    2 ^ (j + steps.length) ∣ n.factorization w := by
  induction steps generalizing j with
  | nil => simpa using hdiv
  | cons st rest ih =>
    rcases st with ⟨q, pa⟩
    simp only [stepsOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hqmem, hq2, hlt, hmp⟩, hpa⟩, hrest⟩ := hok
    have hnext : 2 ^ (j + 1) ∣ n.factorization w := by
      by_contra hndiv
      obtain ⟨m, hm⟩ := hdiv
      have hodd : Odd m := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ho
        · exfalso; apply hndiv; refine ⟨t, ?_⟩; rw [hm, pow_succ]; ring
        · exact ho
      have hqp : q.Prime := prime_from_table q hqmem
      have hq_dvd_e : q ∣ 1 + w ^ (2 ^ j) := by
        rw [cast_minus_one]
        have hcast := mpow_cast (m := q) 12 w (2 ^ j) hlt
        have hzero : (((mpow q 12 w (2 ^ j) + 1 : ℕ) : ZMod q)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ q).mpr (Nat.dvd_of_mod_eq_zero hmp)
        push_cast at hzero
        rw [hcast] at hzero
        linear_combination hzero
      have hq_dvd_v : q ∣ 1 + w ^ n.factorization w := by
        rw [hm]; exact dvd_one_add_pow_of_odd_mul hodd hq_dvd_e
      exact chain_contradiction h (repeated_mem h (by simp)) hqp hq2 hq_dvd_v pa hpa
    have hres := ih (j + 1) hrest hnext
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

private def orderTable : List (ℕ × ℕ × ℕ × ℕ) := [
    (15319,15318,15318,1), (15331,15330,15330,1), (15349,15348,15348,2), (15391,15390,15390,1), (15427,15426,15426,1),
    (15541,15540,15540,2), (15619,15618,15618,1), (15661,15660,15660,2), (15667,15666,15666,1), (15679,15678,15678,1),
    (15739,15738,15738,1), (15787,15786,15786,1), (15937,15936,15936,6), (15991,15990,15990,1), (16087,16086,16086,1),
    (16189,16188,16188,2), (16249,16248,16248,3), (16253,16252,16252,2), (16267,16266,16266,1), (16417,16416,16416,5),
    (16519,16518,16518,1), (16651,16650,16650,1), (16729,16728,16728,3), (16747,16746,16746,1), (16879,16878,16878,1),
    (16981,16980,16980,2), (17029,17028,17028,2), (17107,17106,17106,1), (17137,17136,17136,4), (17191,17190,17190,1),
    (17257,17256,17256,3), (17449,17448,17448,3), (17491,17490,17490,1), (17659,17658,17658,1), (17761,17760,17760,5),
    (17839,17838,17838,1), (17989,17988,17988,2), (18049,9024,18048,7), (18121,18120,18120,3), (18217,18216,18216,3),
    (18229,18228,18228,2), (18233,18232,18232,3), (18397,18396,18396,2), (18451,18450,18450,1), (18661,18660,18660,2),
    (18679,18678,18678,1), (18787,18786,18786,1), (18859,18858,18858,1), (18979,18978,18978,1), (19141,19140,19140,2),
    (19231,19230,19230,1), (19417,19416,19416,3), (19477,19476,19476,2), (19687,19686,19686,1), (20089,20088,20088,3),
    (20347,20346,20346,1), (20509,20508,20508,2), (20641,20640,20640,5), (20809,20808,20808,3), (21031,21030,21030,1),
    (21169,21168,21168,4), (21589,21588,21588,2), (21601,21600,21600,5), (21859,21858,21858,1), (22027,22026,22026,1),
    (22111,22110,22110,1), (22129,22128,22128,4), (22447,22446,22446,1), (22531,22530,22530,1), (22741,22740,22740,2),
    (23011,23010,23010,1), (23071,23070,23070,1), (23509,23508,23508,2), (23581,23580,23580,2), (23929,23928,23928,3),
    (24391,24390,24390,1), (25411,25410,25410,1), (25609,25608,25608,3), (25621,25620,25620,2), (26029,26028,26028,2),
    (26041,26040,26040,3), (26119,26118,26118,1), (26479,26478,26478,1), (26701,26700,26700,2), (27361,27360,27360,5),
    (29671,29670,29670,1), (30781,30780,30780,2), (33301,33300,33300,2), (35311,35310,35310,1)]

private def orderRowOK (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let w := row.1; let u2 := row.2.1; let u39 := row.2.2.1; let s := row.2.2.2
  decide (u2 < 2 ^ 16 ∧ u2 % 128 ≠ 0 ∧ mpow w 16 2 u2 = 1 ∧
    u39 < 2 ^ 16 ∧ u39 % 1024 ≠ 0 ∧ mpow w 16 3967 u39 = 1 ∧
    ¬ 2 ^ (s + 1) ∣ w - 1 ∧ (w % 4 = 3 → s = 1))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem order_checked : orderTable.all orderRowOK = true := by decide +kernel

private theorem no_pay_2_3967 {n z0 w : ℕ} (h : Facts n z0 w)
    (ha64 : 64 ∣ padicValNat 2 n) (hv39 : 512 ∣ n.factorization 3967) :
    ¬ w ∣ 1 + 2 ^ n.factorization 2 ∧ ¬ w ∣ 1 + 3967 ^ n.factorization 3967 ∧
    ∃ s, ¬ 2 ^ (s + 1) ∣ w - 1 ∧ (w % 4 = 3 → s = 1) ∧
      (w % 4 = 1 → (w, (obsTable.find? (fun r => r.1 == w)).map (fun r => r.2.1) |>.getD 0, s) ∈
        ([(15349,4,2),(15541,5,2),(15661,3,2),(15937,4,6),(16189,6,2),(16249,4,3),(16253,3,2),(16417,4,5),(16729,3,3),(16981,4,2),(17029,6,2),(17137,4,4),(17257,3,3),(17449,4,3),(17761,3,5),(17989,4,2),(18049,4,7),(18121,4,3),(18217,9,3),(18229,8,2),(18233,4,3),(18397,9,2),(18661,7,2),(19141,3,2),(19417,6,3),(19477,10,2),(20089,4,3),(20509,6,2),(20641,6,5),(20809,6,3),(21169,6,4),(21589,7,2),(21601,7,5),(22129,8,4),(22741,8,2),(23509,3,2),(23581,6,2),(23929,6,3),(25609,4,3),(25621,4,2),(26029,3,2),(26041,8,3),(26701,5,2),(27361,3,5),(30781,7,2),(33301,10,2)] : List (ℕ × ℕ × ℕ))) := by
  have hex : ∃ row ∈ orderTable, row.1 = w ∧
      (w % 4 = 1 → (w, (obsTable.find? (fun r => r.1 == w)).map (fun r => r.2.1) |>.getD 0, row.2.2.2) ∈
        ([(15349,4,2),(15541,5,2),(15661,3,2),(15937,4,6),(16189,6,2),(16249,4,3),(16253,3,2),(16417,4,5),(16729,3,3),(16981,4,2),(17029,6,2),(17137,4,4),(17257,3,3),(17449,4,3),(17761,3,5),(17989,4,2),(18049,4,7),(18121,4,3),(18217,9,3),(18229,8,2),(18233,4,3),(18397,9,2),(18661,7,2),(19141,3,2),(19417,6,3),(19477,10,2),(20089,4,3),(20509,6,2),(20641,6,5),(20809,6,3),(21169,6,4),(21589,7,2),(21601,7,5),(22129,8,4),(22741,8,2),(23509,3,2),(23581,6,2),(23929,6,3),(25609,4,3),(25621,4,2),(26029,3,2),(26041,8,3),(26701,5,2),(27361,3,5),(30781,7,2),(33301,10,2)] : List (ℕ × ℕ × ℕ))) :=
    (show ∀ v ∈ allowed, ∃ row ∈ orderTable, row.1 = v ∧
      (v % 4 = 1 → (v, (obsTable.find? (fun r => r.1 == v)).map (fun r => r.2.1) |>.getD 0, row.2.2.2) ∈
        ([(15349,4,2),(15541,5,2),(15661,3,2),(15937,4,6),(16189,6,2),(16249,4,3),(16253,3,2),(16417,4,5),(16729,3,3),(16981,4,2),(17029,6,2),(17137,4,4),(17257,3,3),(17449,4,3),(17761,3,5),(17989,4,2),(18049,4,7),(18121,4,3),(18217,9,3),(18229,8,2),(18233,4,3),(18397,9,2),(18661,7,2),(19141,3,2),(19417,6,3),(19477,10,2),(20089,4,3),(20509,6,2),(20641,6,5),(20809,6,3),(21169,6,4),(21589,7,2),(21601,7,5),(22129,8,4),(22741,8,2),(23509,3,2),(23581,6,2),(23929,6,3),(25609,4,3),(25621,4,2),(26029,3,2),(26041,8,3),(26701,5,2),(27361,3,5),(30781,7,2),(33301,10,2)] : List (ℕ × ℕ × ℕ))) by decide +kernel) w h.wm
  obtain ⟨⟨v, u2, u39, s⟩, hrow, hvw, hmod41⟩ := hex
  change v = w at hvw
  subst v
  have hok := List.all_eq_true.mp order_checked _ hrow
  simp only [orderRowOK, decide_eq_true_eq] at hok
  obtain ⟨hu2lt, hu2m, hmp2, hu39lt, hu39m, hmp39, hndiv, hmod3⟩ := hok
  obtain ⟨hwp, hw2, _⟩ := (h.rep w).mp (by simp)
  have h2pow : (2 : ZMod w) ^ u2 = 1 := by
    have c := mpow_cast (m := w) 16 2 u2 hu2lt
    rw [hmp2] at c; simpa using c.symm
  have h39pow : (3967 : ZMod w) ^ u39 = 1 := by
    have c := mpow_cast (m := w) 16 3967 u39 hu39lt
    rw [hmp39] at c; simpa using c.symm
  have ha64' : 2 ^ 6 ∣ n.factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two]; exact ha64
  have hv39' : 2 ^ 9 ∣ n.factorization 3967 := hv39
  refine ⟨not_dvd_one_add_pow_of_pow_eq_one hwp hw2 ha64' (by clear * - hu2m; omega) h2pow,
          not_dvd_one_add_pow_of_pow_eq_one hwp hw2 hv39' (by clear * - hu39m; omega) h39pow,
          s, hndiv, hmod3, hmod41⟩

private theorem pow_dvd_prod_filter {p k : ℕ} (hp : p.Prime) {s : Finset ℕ}
    {f : ℕ → ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hdvd : p ^ k ∣ ∏ x ∈ s, f x) (hcop : ∀ x ∈ s, ¬ P x → ¬ p ∣ f x) :
    p ^ k ∣ ∏ x ∈ s.filter P, f x := by
  have hsplit : ∏ x ∈ s, f x = (∏ x ∈ s.filter P, f x) * (∏ x ∈ s.filter (fun x => ¬ P x), f x) :=
    (Finset.prod_filter_mul_prod_filter_not s P f).symm
  rw [hsplit] at hdvd
  have hcop_prod : Nat.Coprime (p ^ k) (∏ x ∈ s.filter (fun x => ¬ P x), f x) := by
    refine Nat.Coprime.prod_right fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    exact (hp.coprime_iff_not_dvd.mpr (hcop x hx.1 hx.2)).pow_left k
  exact hcop_prod.dvd_of_dvd_mul_right hdvd

private theorem payment_split {n z0 w : ℕ} (h : Facts n z0 w)
    (hno2 : ¬ w ∣ 1 + 2 ^ n.factorization 2)
    (hno39 : ¬ w ∣ 1 + 3967 ^ n.factorization 3967) :
    let P := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ w ∣ p + 1)
    (¬ w ∣ 1 + z0 ^ n.factorization z0 → w ^ n.factorization w ∣ ∏ p ∈ P, (p + 1)) ∧
    (w ∣ 1 + z0 ^ n.factorization z0 → w ^ n.factorization w ∣ (1 + z0 ^ n.factorization z0) * ∏ p ∈ P, (p + 1)) := by
  intro P
  obtain ⟨hwp, hw2, _⟩ := (h.rep w).mp (by simp)
  have hwdvd : w ^ n.factorization w ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [prod_eq_two_mul h.perfect]
    exact (Nat.ordProj_dvd n w).trans (dvd_mul_left n 2)
  have hnow : ¬ w ∣ 1 + w ^ n.factorization w := by
    intro hd
    have hvpos : 0 < n.factorization w := hwp.factorization_pos_of_dvd h.perfect.2.ne'
      ((dvd_pow_self w (by decide : 2 ≠ 0)).trans ((h.rep w).mp (by simp)).2.2)
    have hdw : w ∣ w ^ n.factorization w := dvd_pow_self w hvpos.ne'
    have hd1 : w ∣ 1 := (Nat.dvd_add_left hdw).mp hd
    exact hwp.not_dvd_one hd1
  have hP_eq : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (p + 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [P, Finset.mem_filter] at hp
    rw [hp.2.1, pow_one, add_comm]
  constructor
  · intro hnoz0
    have h1 := pow_dvd_prod_filter hwp (P := fun p => n.factorization p = 1 ∧ w ∣ p + 1) hwdvd (by
      intro p hp hnot
      by_cases hp2 : p = 2
      · subst hp2; exact hno2
      · by_cases hpS : p ∈ ({3967, z0, w} : Finset ℕ)
        · rcases (by simpa only [mem_insert, mem_singleton] using hpS : p = 3967 ∨ p = z0 ∨ p = w) with rfl | rfl | rfl
          · exact hno39
          · exact hnoz0
          · exact hnow
        · have hv1 : n.factorization p = 1 :=
            simple h (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hp2 hpS
          rw [hv1, pow_one, add_comm]
          exact fun hd => hnot ⟨hv1, hd⟩)
    rwa [hP_eq] at h1
  · intro hz0_pays
    have hz0_mem : z0 ∈ n.primeFactors := repeated_mem h (by simp)
    have hz0_ne1 : n.factorization z0 ≠ 1 := by
      obtain ⟨hzp, _, hzsq⟩ := (h.rep z0).mp (by simp)
      have := (hzp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp hzsq
      omega
    have hz0_nP : z0 ∉ P := by
      simp only [P, Finset.mem_filter]
      intro hc; exact hz0_ne1 hc.2.1
    have h1 := pow_dvd_prod_filter hwp (P := fun p => p = z0 ∨ (n.factorization p = 1 ∧ w ∣ p + 1)) hwdvd (by
      intro p hp hnot
      push Not at hnot
      by_cases hp2 : p = 2
      · subst hp2; exact hno2
      · by_cases hpS : p ∈ ({3967, z0, w} : Finset ℕ)
        · rcases (by simpa only [mem_insert, mem_singleton] using hpS : p = 3967 ∨ p = z0 ∨ p = w) with rfl | rfl | rfl
          · exact hno39
          · exact (hnot.1 rfl).elim
          · exact hnow
        · have hv1 : n.factorization p = 1 :=
            simple h (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hp2 hpS
          rw [hv1, pow_one, add_comm]
          exact fun hd => hnot.2 hv1 hd)
    have hfilt : n.primeFactors.filter (fun p => p = z0 ∨ (n.factorization p = 1 ∧ w ∣ p + 1)) =
        insert z0 P := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hp, rfl | h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hp, h2⟩
      · rintro (rfl | ⟨hp, h2⟩)
        · exact ⟨hz0_mem, Or.inl rfl⟩
        · exact ⟨hp, Or.inr h2⟩
    rw [hfilt, Finset.prod_insert hz0_nP, hP_eq] at h1
    exact h1

private theorem distinct_shifts_card {w v : ℕ} (hw : w.Prime) {P : Finset ℕ}
    (hdvd : w ^ v ∣ ∏ p ∈ P, (p + 1)) (hnosq : ∀ p ∈ P, ¬ w ^ 2 ∣ p + 1) :
    v ≤ P.card := by
  have hprod_ne0 : (∏ p ∈ P, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hv_le : v ≤ (∏ p ∈ P, (p + 1)).factorization w :=
    (hw.pow_dvd_iff_le_factorization hprod_ne0).mp hdvd
  have hfac_prod : (∏ p ∈ P, (p + 1)).factorization w = ∑ p ∈ P, (p + 1).factorization w := by
    rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p), Finsupp.finsetSum_apply]
  have hle1 : ∀ p ∈ P, (p + 1).factorization w ≤ 1 := by
    intro p hp
    by_contra hgt
    push Not at hgt
    exact hnosq p hp ((hw.pow_dvd_iff_le_factorization (show p + 1 ≠ 0 by omega)).mpr (by clear * - hgt; omega))
  calc v ≤ ∑ p ∈ P, (p + 1).factorization w := hfac_prod ▸ hv_le
    _ ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum hle1
    _ = P.card := by simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem mem_allowed_of_finset {w : ℕ}
    (hw : w ∈ ({15319, 15331, 15349, 15391, 15427, 15541, 15619, 15661, 15667, 15679, 15739, 15787, 15937, 15991, 16087, 16189, 16249, 16253, 16267, 16417, 16519, 16651, 16729, 16747, 16879, 16981, 17029, 17107, 17137, 17191, 17257, 17449, 17491, 17659, 17761, 17839, 17989, 18049, 18121, 18217, 18229, 18233, 18397, 18451, 18661, 18679, 18787, 18859, 18979, 19141, 19231, 19417, 19477, 19687, 20089, 20347, 20509, 20641, 20809, 21031, 21169, 21589, 21601, 21859, 22027, 22111, 22129, 22447, 22531, 22741, 23011, 23071, 23509, 23581, 23929, 24391, 25411, 25609, 25621, 26029, 26041, 26119, 26479, 26701, 27361, 29671, 30781, 33301, 35311} : Finset ℕ)) :
    w ∈ allowed := by
  apply List.mem_toFinset.mp
  convert hw using 1
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem obs_lookup {w : ℕ} (hwm : w ∈ allowed) :
    ∃ row ∈ obsTable, row.1 = w ∧
      (w, row.2.1) ∈ ([(15319,3),(15331,4),(15349,4),(15391,5),(15427,4),(15541,5),(15619,3),(15661,3),(15667,5),(15679,5),(15739,7),(15787,4),(15937,4),(15991,7),(16087,7),(16189,6),(16249,4),(16253,3),(16267,4),(16417,4),(16519,5),(16651,4),(16729,3),(16747,3),(16879,6),(16981,4),(17029,6),(17107,8),(17137,4),(17191,3),(17257,3),(17449,4),(17491,3),(17659,6),(17761,3),(17839,4),(17989,4),(18049,4),(18121,4),(18217,9),(18229,8),(18233,4),(18397,9),(18451,8),(18661,7),(18679,5),(18787,4),(18859,5),(18979,6),(19141,3),(19231,6),(19417,6),(19477,10),(19687,6),(20089,4),(20347,4),(20509,6),(20641,6),(20809,6),(21031,4),(21169,6),(21589,7),(21601,7),(21859,8),(22027,5),(22111,8),(22129,8),(22447,4),(22531,4),(22741,8),(23011,4),(23071,3),(23509,3),(23581,6),(23929,6),(24391,3),(25411,8),(25609,4),(25621,4),(26029,3),(26041,8),(26119,4),(26479,6),(26701,5),(27361,3),(29671,7),(30781,7),(33301,10),(35311,5)] : List (ℕ × ℕ)) ∧
      ((obsTable.find? (fun r => r.1 == w)).map (fun r => r.2.1)).getD 0 = row.2.1 :=
  (show ∀ v ∈ allowed, ∃ row ∈ obsTable, row.1 = v ∧
    (v, row.2.1) ∈ ([(15319,3),(15331,4),(15349,4),(15391,5),(15427,4),(15541,5),(15619,3),(15661,3),(15667,5),(15679,5),(15739,7),(15787,4),(15937,4),(15991,7),(16087,7),(16189,6),(16249,4),(16253,3),(16267,4),(16417,4),(16519,5),(16651,4),(16729,3),(16747,3),(16879,6),(16981,4),(17029,6),(17107,8),(17137,4),(17191,3),(17257,3),(17449,4),(17491,3),(17659,6),(17761,3),(17839,4),(17989,4),(18049,4),(18121,4),(18217,9),(18229,8),(18233,4),(18397,9),(18451,8),(18661,7),(18679,5),(18787,4),(18859,5),(18979,6),(19141,3),(19231,6),(19417,6),(19477,10),(19687,6),(20089,4),(20347,4),(20509,6),(20641,6),(20809,6),(21031,4),(21169,6),(21589,7),(21601,7),(21859,8),(22027,5),(22111,8),(22129,8),(22447,4),(22531,4),(22741,8),(23011,4),(23071,3),(23509,3),(23581,6),(23929,6),(24391,3),(25411,8),(25609,4),(25621,4),(26029,3),(26041,8),(26119,4),(26479,6),(26701,5),(27361,3),(29671,7),(30781,7),(33301,10),(35311,5)] : List (ℕ × ℕ)) ∧
    ((obsTable.find? (fun r => r.1 == v)).map (fun r => r.2.1)).getD 0 = row.2.1 by decide +kernel) w hwm

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
  (∀ p∈([3,5,7,19,31,223,607]:List ℕ),p∣n) → 3967∈S → S.card=3 →
  (∀ q : ℕ, q.Prime → q∣n → q<2224 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q∈S ∧ Even (n.factorization q) ∧ 15292≤q) →
  (n.factorization 3967%1024=512 ∨ 2048∣n.factorization 3967) →
  64∣padicValNat 2 n → padicValNat 2 n%4096≠2048 → padicValNat 2 n%8192≠4096 →
  (∀ p∈([7933,8191,16381,19423,63487]:List ℕ),p∣n ∧ n.factorization p=1) →
  ∀ z0 w k : ℕ, S={3967,z0,w} → z0%3=2 → z0%128=1 → z0∣2^padicValNat 2 n+1 →
  Even (n.factorization z0) → 2097153≤z0 →
  (w,k)∈([(15319,3),(15331,4),(15349,4),(15391,5),(15427,4),(15541,5),(15619,3),(15661,3),(15667,5),(15679,5),(15739,7),(15787,4),(15937,4),(15991,7),(16087,7),(16189,6),(16249,4),(16253,3),(16267,4),(16417,4),(16519,5),(16651,4),(16729,3),(16747,3),(16879,6),(16981,4),(17029,6),(17107,8),(17137,4),(17191,3),(17257,3),(17449,4),(17491,3),(17659,6),(17761,3),(17839,4),(17989,4),(18049,4),(18121,4),(18217,9),(18229,8),(18233,4),(18397,9),(18451,8),(18661,7),(18679,5),(18787,4),(18859,5),(18979,6),(19141,3),(19231,6),(19417,6),(19477,10),(19687,6),(20089,4),(20347,4),(20509,6),(20641,6),(20809,6),(21031,4),(21169,6),(21589,7),(21601,7),(21859,8),(22027,5),(22111,8),(22129,8),(22447,4),(22531,4),(22741,8),(23011,4),(23071,3),(23509,3),(23581,6),(23929,6),(24391,3),(25411,8),(25609,4),(25621,4),(26029,3),(26041,8),(26119,4),(26479,6),(26701,5),(27361,3),(29671,7),(30781,7),(33301,10),(35311,5)]:List (ℕ×ℕ)) → 2^k∣n.factorization w →
  ∀ P : Finset ℕ, P=n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1) →
  w^n.factorization w∣∏ p∈P,(p+1) → (∃ p∈P,w^2∣p+1) → padicValNat 2 n≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
  (∀ p∈([3,5,7,19,31,223,607]:List ℕ),p∣n) → 3967∈S → S.card=3 →
  (∀ q : ℕ, q.Prime → q∣n → q<2224 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q∈S ∧ Even (n.factorization q) ∧ 15292≤q) →
  (n.factorization 3967%1024=512 ∨ 2048∣n.factorization 3967) →
  64∣padicValNat 2 n → padicValNat 2 n%4096≠2048 → padicValNat 2 n%8192≠4096 →
  (∀ p∈([7933,8191,16381,19423,63487]:List ℕ),p∣n ∧ n.factorization p=1) →
  ∀ z0 w k : ℕ, S={3967,z0,w} → z0%3=2 → z0%128=1 → z0∣2^padicValNat 2 n+1 →
  Even (n.factorization z0) → 2097153≤z0 →
  (w,k)∈([(15319,3),(15331,4),(15349,4),(15391,5),(15427,4),(15541,5),(15619,3),(15661,3),(15667,5),(15679,5),(15739,7),(15787,4),(15937,4),(15991,7),(16087,7),(16189,6),(16249,4),(16253,3),(16267,4),(16417,4),(16519,5),(16651,4),(16729,3),(16747,3),(16879,6),(16981,4),(17029,6),(17107,8),(17137,4),(17191,3),(17257,3),(17449,4),(17491,3),(17659,6),(17761,3),(17839,4),(17989,4),(18049,4),(18121,4),(18217,9),(18229,8),(18233,4),(18397,9),(18451,8),(18661,7),(18679,5),(18787,4),(18859,5),(18979,6),(19141,3),(19231,6),(19417,6),(19477,10),(19687,6),(20089,4),(20347,4),(20509,6),(20641,6),(20809,6),(21031,4),(21169,6),(21589,7),(21601,7),(21859,8),(22027,5),(22111,8),(22129,8),(22447,4),(22531,4),(22741,8),(23011,4),(23071,3),(23509,3),(23581,6),(23929,6),(24391,3),(25411,8),(25609,4),(25621,4),(26029,3),(26041,8),(26119,4),(26479,6),(26701,5),(27361,3),(29671,7),(30781,7),(33301,10),(35311,5)]:List (ℕ×ℕ)) → 2^k∣n.factorization w →
  ∀ P : Finset ℕ, P=n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1) →
  w^n.factorization w∣∏ p∈P,(p+1) → (∀ p∈P,¬w^2∣p+1) → n.factorization w≤P.card →
  padicValNat 2 n≤A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
  (∀ p∈([3,5,7,19,31,223,607]:List ℕ),p∣n) → 3967∈S → S.card=3 →
  (∀ q : ℕ, q.Prime → q∣n → q<2224 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q∈S ∧ Even (n.factorization q) ∧ 15292≤q) →
  (n.factorization 3967%1024=512 ∨ 2048∣n.factorization 3967) →
  64∣padicValNat 2 n → padicValNat 2 n%4096≠2048 → padicValNat 2 n%8192≠4096 →
  (∀ p∈([7933,8191,16381,19423,63487]:List ℕ),p∣n ∧ n.factorization p=1) →
  ∀ z0 w k r : ℕ, S={3967,z0,w} → z0%3=2 → z0%128=1 → z0∣2^padicValNat 2 n+1 →
  Even (n.factorization z0) → 2097153≤z0 →
  (w,k,r)∈([(15349,4,2),(15541,5,2),(15661,3,2),(15937,4,6),(16189,6,2),(16249,4,3),(16253,3,2),(16417,4,5),(16729,3,3),(16981,4,2),(17029,6,2),(17137,4,4),(17257,3,3),(17449,4,3),(17761,3,5),(17989,4,2),(18049,4,7),(18121,4,3),(18217,9,3),(18229,8,2),(18233,4,3),(18397,9,2),(18661,7,2),(19141,3,2),(19417,6,3),(19477,10,2),(20089,4,3),(20509,6,2),(20641,6,5),(20809,6,3),(21169,6,4),(21589,7,2),(21601,7,5),(22129,8,4),(22741,8,2),(23509,3,2),(23581,6,2),(23929,6,3),(25609,4,3),(25621,4,2),(26029,3,2),(26041,8,3),(26701,5,2),(27361,3,5),(30781,7,2),(33301,10,2)]:List (ℕ×ℕ×ℕ)) → 2^k∣n.factorization w →
  w∣1+z0^n.factorization z0 → ¬2^r∣n.factorization z0 →
  w^n.factorization w∣(1+z0^n.factorization z0)*∏ p∈(n.primeFactors.filter (fun p => n.factorization p=1 ∧ w∣p+1)),(p+1) →
  padicValNat 2 n≤A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max (max A1 A2) A3, ?_⟩
  intro n hn S hS d3 d5 d7 d19 d31 d223 d607 h3967S hcard hsmall hmod3 hfork
    ha64 ha4096 ha8192 d7933 d8191 d16381 d19423 d63487 v7933 v8191 v16381 v19423 v63487 hwit
  obtain ⟨z0, w, hSeq, hz0m3, hz0_2a, hz0_ev, hz0_2M, hw_fin⟩ := hwit
  subst hSeq
  have hwm : w ∈ allowed := mem_allowed_of_finset hw_fin
  obtain ⟨hz0p, hz0_ne2, _⟩ := (hS z0).mp (by simp)
  have hz0_128_dvd : 2 ^ (6 + 1) ∣ z0 - 1 :=
    two_pow_dvd_sub_one_of_dvd_one_add_pow hz0p hz0_ne2 ha64 (by rwa [add_comm])
  have hz0_mod128 : z0 % 128 = 1 := by
    obtain ⟨t, ht⟩ := hz0_128_dvd
    have h2 := hz0p.two_le
    clear * - ht h2
    omega
  have hknown_small : ∀ p ∈ ([3, 5, 7, 19, 31, 223, 607] : List ℕ), p ∣ n := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact d3
    · exact d5
    · exact d7
    · exact d19
    · exact d31
    · exact d223
    · exact d607
  have hknown_big : ∀ p ∈ ([7933, 8191, 16381, 19423, 63487] : List ℕ), p ∣ n ∧ n.factorization p = 1 := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨d7933, v7933⟩
    · exact ⟨d8191, v8191⟩
    · exact ⟨d16381, v16381⟩
    · exact ⟨d19423, v19423⟩
    · exact ⟨d63487, v63487⟩
  have hknown_all : ∀ p ∈ ([3, 5, 7, 19, 31, 223, 607, 8191, 16381, 19423, 63487] : List ℕ), p ∣ n := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact d3
    · exact d5
    · exact d7
    · exact d19
    · exact d31
    · exact d223
    · exact d607
    · exact d8191
    · exact d16381
    · exact d19423
    · exact d63487
  have hf : Facts n z0 w :=
    ⟨hn, hS, hwm, hz0m3, hz0_mod128, hz0_2M, hsmall, fun q qp q2 q5 m qn => (hmod3 q qp q2 q5 m qn).1, hknown_all⟩
  have hv39_rest := force_512_3967 hf hfork
  have hv39_512 : 512 ∣ n.factorization 3967 := by clear * - hv39_rest; omega
  obtain ⟨hno2, hno39, s, hndiv_s, hs_mod3, hs_mod1⟩ := no_pay_2_3967 hf ha64 hv39_512
  have hobs_ex := obs_lookup hwm
  obtain ⟨⟨v, k, steps⟩, hobs_mem, hvw, hwk_mem, hfind_eq⟩ := hobs_ex
  change v = w at hvw
  subst v
  have hobs_ok := List.all_eq_true.mp obs_checked _ hobs_mem
  simp only [obsRowOK, Bool.and_eq_true, decide_eq_true_eq] at hobs_ok
  have h2k_w : 2 ^ k ∣ n.factorization w := by
    have hfl := floor_step hf 0 steps hobs_ok.2 (by simp)
    simpa [hobs_ok.1] using hfl
  obtain ⟨hwp, hw2, _⟩ := (hS w).mp (by simp)
  obtain ⟨hpure, hseed⟩ := payment_split hf hno2 hno39
  by_cases hz0_pays : w ∣ 1 + z0 ^ n.factorization z0
  · -- Seed z0 pays w: w % 4 cannot be 3, and ¬ 2^s | v(z0)
    have hnot_2s : ¬ 2 ^ s ∣ n.factorization z0 := fun hd =>
      hndiv_s (two_pow_dvd_sub_one_of_dvd_one_add_pow hwp hw2 hd hz0_pays)
    have hw_mod4_1 : w % 4 = 1 := by
      have hw_odd : w % 2 = 1 := hwp.eq_two_or_odd.resolve_left hw2
      by_contra hne1
      have hw3 : w % 4 = 3 := by clear * - hw_odd hne1; omega
      have hs1 : s = 1 := hs_mod3 hw3
      rw [hs1, pow_one] at hnot_2s
      exact hnot_2s (even_iff_two_dvd.mp hz0_ev)
    have htriple : (w, k, s) ∈ ([(15349,4,2),(15541,5,2),(15661,3,2),(15937,4,6),(16189,6,2),(16249,4,3),(16253,3,2),(16417,4,5),(16729,3,3),(16981,4,2),(17029,6,2),(17137,4,4),(17257,3,3),(17449,4,3),(17761,3,5),(17989,4,2),(18049,4,7),(18121,4,3),(18217,9,3),(18229,8,2),(18233,4,3),(18397,9,2),(18661,7,2),(19141,3,2),(19417,6,3),(19477,10,2),(20089,4,3),(20509,6,2),(20641,6,5),(20809,6,3),(21169,6,4),(21589,7,2),(21601,7,5),(22129,8,4),(22741,8,2),(23509,3,2),(23581,6,2),(23929,6,3),(25609,4,3),(25621,4,2),(26029,3,2),(26041,8,3),(26701,5,2),(27361,3,5),(30781,7,2),(33301,10,2)] : List (ℕ × ℕ × ℕ)) := by
      have := hs_mod1 hw_mod4_1
      rwa [hfind_eq] at this
    exact (h3 n hn _ hS hknown_small h3967S hcard hsmall hmod3 hv39_rest ha64 ha4096 ha8192
      hknown_big z0 w k s rfl hz0m3 hz0_mod128 hz0_2a hz0_ev hz0_2M htriple h2k_w
      hz0_pays hnot_2s (hseed hz0_pays)).trans (le_max_right _ _)
  · -- Pure simple-prime payment!
    have hpay := hpure hz0_pays
    set P := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ w ∣ p + 1)
    by_cases hsq : ∃ p ∈ P, w ^ 2 ∣ p + 1
    · exact (h1 n hn _ hS hknown_small h3967S hcard hsmall hmod3 hv39_rest ha64 ha4096 ha8192
        hknown_big z0 w k rfl hz0m3 hz0_mod128 hz0_2a hz0_ev hz0_2M hwk_mem h2k_w
        P rfl hpay hsq).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hnosq : ∀ p ∈ P, ¬ w ^ 2 ∣ p + 1 := fun p hp hd => hsq ⟨p, hp, hd⟩
      have hcard_le := distinct_shifts_card hwp hpay hnosq
      exact (h2 n hn _ hS hknown_small h3967S hcard hsmall hmod3 hv39_rest ha64 ha4096 ha8192
        hknown_big z0 w k rfl hz0m3 hz0_mod128 hz0_2a hz0_ev hz0_2M hwk_mem h2k_w
        P rfl hpay hnosq hcard_le).trans ((le_max_right _ _).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1_H2_R1_H4_R1
