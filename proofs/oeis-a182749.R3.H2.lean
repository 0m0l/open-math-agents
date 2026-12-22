import OMAReductions.R_oeis_a182749_R3
import Mathlib

namespace A182749Finite

open OMA.S_oeis_a182749
open OMA.R_oeis_a182749_R1 (candidate_of_prime_power_window)

/-- Binary exponentiation with reduction modulo `q` at each step. -/
private def powModAux (q a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % q
  | fuel + 1, n =>
    let b := powModAux q a fuel (n / 2)
    if n % 2 = 0 then b ^ 2 % q else (b ^ 2 * a) % q

private theorem powModAux_spec (q a fuel n : ℕ) (hn : n < 2 ^ fuel) :
    powModAux q a fuel n = a ^ n % q := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [powModAux, this]
  | succ fuel ih =>
    have hhalf : n / 2 < 2 ^ fuel :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by simpa [pow_succ] using hn)
    rw [powModAux, ih _ hhalf]
    split
    · rename_i h
      have he : n = (n / 2) * 2 := by omega
      rw [← Nat.pow_mod, ← pow_mul, ← he]
    · rename_i h
      have he : n = (n / 2) * 2 + 1 := by omega
      calc
        _ = ((a ^ (n / 2) % q) ^ 2 % q * (a % q)) % q := Nat.mul_mod _ _ _
        _ = ((a ^ (n / 2)) ^ 2 % q * (a % q)) % q := by rw [← Nat.pow_mod]
        _ = ((a ^ (n / 2)) ^ 2 * a) % q := (Nat.mul_mod _ _ _).symm
        _ = _ := by rw [← pow_mul, ← pow_succ, ← he]

private def powMod (q a n : ℕ) : ℕ := powModAux q a (n.log2 + 1) n

private theorem powMod_spec (q a n : ℕ) : powMod q a n = a ^ n % q := by
  apply powModAux_spec
  by_cases hn : n = 0
  · subst n
    decide
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

private def power (a n : ℕ) : ℕ := powMod 0 a n

private theorem power_spec (a n : ℕ) : power a n = a ^ n := by
  simp [power, powMod_spec]

/-- In Proth's test, the half-power congruence forces `a ^ k` to have order
`2 ^ (s + 1)` modulo the least prime divisor. -/
private theorem prime_of_proth {k s a : ℕ} (hk : 0 < k) (hbound : k < 2 ^ (s + 1))
    (hmod : a ^ (k * 2 ^ s) % (k * 2 ^ (s + 1) + 1) = k * 2 ^ (s + 1) + 1 - 1) :
    (k * 2 ^ (s + 1) + 1).Prime := by
  let n := k * 2 ^ (s + 1) + 1
  change n.Prime
  change _ % n = n - 1 at hmod
  have hn : 1 < n := by
    have : 0 < k * 2 ^ (s + 1) := by positivity
    dsimp [n]
    omega
  by_contra hnprime
  let r := n.minFac
  have hrprime : r.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hrdvd : r ∣ n := Nat.minFac_dvd n
  have hr : 2 < r := by
    have := hrprime.two_le
    by_contra! h
    have he : r = 2 := by omega
    rw [he] at hrdvd
    have hnodd : n = (k * 2 ^ s) * 2 + 1 := by
      dsimp [n]
      rw [pow_succ, Nat.mul_assoc]
    omega
  let : Fact r.Prime := ⟨hrprime⟩
  let : Fact (2 < r) := ⟨hr⟩
  let u := (a : ZMod r) ^ k
  have hcast : ((a ^ (k * 2 ^ s) : ℕ) : ZMod r) = ((n - 1 : ℕ) : ZMod r) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [← hmod, Nat.mod_mod_of_dvd _ hrdvd])
  have hminus : ((n - 1 : ℕ) : ZMod r) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← (Nat.cast_one : ((1 : ℕ) : ZMod r) = 1), ← Nat.cast_add,
      Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact (ZMod.natCast_eq_zero_iff n r).mpr hrdvd
  have hhalf : u ^ (2 ^ s) = -1 := by
    simpa only [u, ← pow_mul, Nat.cast_pow] using hcast.trans hminus
  have hwhole : u ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ 2 s, pow_mul, hhalf]
    simp
  have hne : u ^ (2 ^ s) ≠ 1 := hhalf.symm ▸ ZMod.neg_one_ne_one
  have hu : u ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity : (2 : ℕ) ^ (s + 1) ≠ 0)] at hwhole
    exact zero_ne_one hwhole
  obtain ⟨i, hi, horder⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hwhole)
  have his : i = s + 1 := by
    by_contra h
    apply hne
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [horder]
    exact Nat.pow_dvd_pow _ (by omega)
  have hdvd := ZMod.orderOf_dvd_card_sub_one hu
  rw [horder, his] at hdvd
  have hle : 2 ^ (s + 1) ≤ r - 1 := Nat.le_of_dvd (by omega) hdvd
  have hrle : 2 ^ (s + 1) + 1 ≤ r := by omega
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnprime
  have hlt : n < (2 ^ (s + 1) + 1) ^ 2 := by
    have hpos : 0 < (2 : ℕ) ^ (s + 1) := by positivity
    have hmul := Nat.mul_lt_mul_of_pos_right hbound hpos
    dsimp only [n]
    nlinarith
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hrle 2).trans hsq)) hlt

private def base (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun r => power r.1 r.2).prod

private def divisorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun r => r.2 + 1).prod

private def checkFactors : List (ℕ × ℕ) → Bool
  | [] => true
  | (r, e) :: tail =>
    decide (r.Prime ∧ (power r e).Coprime (base tail)) && checkFactors tail

private theorem base_card {factors : List (ℕ × ℕ)} (h : checkFactors factors = true) :
    (base factors).divisors.card = divisorProduct factors := by
  induction factors with
  | nil => simp [base, divisorProduct]
  | cons head tail ih =>
    obtain ⟨r, e⟩ := head
    simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp, hcop⟩, htail⟩ := h
    change (power r e * base tail).divisors.card = (e + 1) * divisorProduct tail
    rw [hcop.card_divisors_mul, ih htail, power_spec, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow hp]

/-- The prime-exponent pairs give a base with `m` divisors using the allocation
of @FransDevelopment. The last three fields certify a prime
`q = coefficient * 2 ^ (shift + 1) + 1` for the final factor `q ^ (p - 1)`. -/
private structure Row where
  p : ℕ
  m : ℕ
  factors : List (ℕ × ℕ)
  coefficient : ℕ
  shift : ℕ
  witness : ℕ

private def checkRow (row : Row) : Bool :=
  let n := row.p * row.m
  let b := base row.factors
  let q := row.coefficient * power 2 (row.shift + 1) + 1
  let W := b * power q (row.p - 1)
  checkFactors row.factors &&
    decide (0 < row.p ∧ n ∣ b ∧ divisorProduct row.factors = row.m ∧ b.Coprime q ∧
      0 < row.coefficient ∧ row.coefficient < power 2 (row.shift + 1) ∧
      powMod q row.witness (row.coefficient * power 2 row.shift) = q - 1 ∧
      power 10 (n - 1) ≤ W ∧ W < power 10 n)

private theorem checked_candidate {row : Row} (h : checkRow row = true) :
    ∃ W, Candidate (row.p * row.m) W := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hf, hp, hd, hc, hcop, hk, hbound, hmod, hlo, hhi⟩ := h
  have hq : (row.coefficient * power 2 (row.shift + 1) + 1).Prime := by
    simp only [power_spec, powMod_spec] at hbound hmod ⊢
    exact prime_of_proth hk hbound hmod
  exact ⟨_, candidate_of_prime_power_window hp rfl hd ((base_card hf).trans hc) hq hcop
    (by simpa only [power_spec] using hlo) (by simpa only [power_spec] using hhi)⟩

private def diagonalRow (p coefficient shift witness : ℕ) : Row :=
  ⟨p, p, [(p, p - 1)], coefficient, shift, witness⟩

/-- Certificates for the indices `p * p`, using the base `p ^ (p - 1)`. -/
private def diagonal : List Row := [
  diagonalRow 5 61 11 3,
  diagonalRow 7 455 14 3,
  diagonalRow 11 43421 20 3,
  diagonalRow 13 57339 26 5,
  diagonalRow 17 107025 38 7,
  diagonalRow 19 74809 45 3,
  diagonalRow 23 75441 58 11,
  diagonalRow 29 114159 77 5,
  diagonalRow 31 83481 84 5,
  diagonalRow 37 66935 104 3,
  diagonalRow 41 73513 117 3,
  diagonalRow 43 109473 123 11,
  diagonalRow 47 122615 136 3,
  diagonalRow 53 103391 156 3,
  diagonalRow 59 88545 176 7,
  diagonalRow 61 66901 183 3,
  diagonalRow 67 116159 202 3,
  diagonalRow 71 67689 216 7,
  diagonalRow 73 101625 222 7,
  diagonalRow 79 89751 242 7,
  diagonalRow 83 104181 255 5,
  diagonalRow 89 92641 275 3,
  diagonalRow 97 126979 301 3,
  diagonalRow 101 74493 315 7,
  diagonalRow 103 113719 321 3,
  diagonalRow 107 67615 335 3,
  diagonalRow 109 102463 341 3,
  diagonalRow 113 121137 354 5,
  diagonalRow 127 76297 401 3,
  diagonalRow 131 90329 414 3,
  diagonalRow 137 82371 434 7,
  diagonalRow 139 126815 440 3,
  diagonalRow 149 68885 474 3,
  diagonalRow 151 107403 480 5,
  diagonalRow 157 97491 500 5,
  diagonalRow 163 89601 520 5,
  diagonalRow 167 106797 533 7,
  diagonalRow 173 98083 553 3,
  diagonalRow 179 90805 573 3,
  diagonalRow 181 139713 579 13,
  diagonalRow 191 77433 613 5,
  diagonalRow 193 119661 619 5,
  diagonalRow 197 71397 633 13,
  diagonalRow 199 110415 639 13,
  diagonalRow 211 94497 679 5,
  diagonalRow 223 162647 718 3,
  diagonalRow 227 97643 732 3,
  diagonalRow 229 75697 739 3,
  diagonalRow 233 90891 752 5,
  diagonalRow 239 84249 772 7,
  diagonalRow 241 131099 778 3,
  diagonalRow 251 73295 812 3,
  diagonalRow 257 136575 831 11,
  diagonalRow 263 126807 851 5,
  diagonalRow 269 118101 871 5,
  diagonalRow 271 183169 877 3,
  diagonalRow 277 171655 897 3,
  diagonalRow 281 102811 911 3,
  diagonalRow 283 79821 918 23,
  diagonalRow 293 90283 951 3,
  diagonalRow 307 244281 996 5,
  diagonalRow 311 293289 1009 5,
  diagonalRow 313 114489 1017 5,
  diagonalRow 317 68773 1031 3,
  diagonalRow 331 187301 1076 3,
  diagonalRow 337 87397 1097 3,
  diagonalRow 347 98877 1130 5,
  diagonalRow 349 77103 1137 5,
  diagonalRow 353 185439 1149 5,
  diagonalRow 359 173713 1169 3,
  diagonalRow 367 126929 1196 3,
  diagonalRow 373 238275 1215 7,
  diagonalRow 379 223291 1235 3,
  diagonalRow 383 134805 1249 13,
  diagonalRow 389 126627 1269 11
]

/-- Certificates for the indices `p * m` with `p ≠ m`.
Each factor pair lists a prime and its exponent in the base. -/
private def offDiagonal : List Row := [
  ⟨5, 25, [(5, 24)], 67799, 72, 3⟩,
  ⟨5, 35, [(5, 6), (7, 4)], 38001, 122, 7⟩,
  ⟨5, 49, [(5, 6), (7, 6)], 63329, 178, 3⟩,
  ⟨5, 55, [(5, 10), (11, 4)], 40149, 202, 5⟩,
  ⟨5, 65, [(5, 12), (13, 4)], 43731, 242, 7⟩,
  ⟨5, 85, [(5, 16), (17, 4)], 55377, 322, 5⟩,
  ⟨5, 95, [(5, 18), (19, 4)], 63477, 362, 5⟩,
  ⟨5, 115, [(5, 22), (23, 4)], 43527, 443, 5⟩,
  ⟨5, 121, [(5, 10), (11, 10)], 73605, 470, 13⟩,
  ⟨5, 125, [(5, 124)], 39105, 430, 7⟩,
  ⟨5, 145, [(5, 28), (29, 4)], 73417, 563, 3⟩,
  ⟨5, 155, [(5, 30), (31, 4)], 44285, 604, 3⟩,
  ⟨5, 169, [(5, 12), (13, 12)], 59775, 666, 7⟩,
  ⟨5, 175, [(5, 34), (7, 4)], 40501, 687, 3⟩,
  ⟨5, 185, [(5, 36), (37, 4)], 39735, 725, 11⟩,
  ⟨5, 205, [(5, 40), (41, 4)], 59737, 805, 3⟩,
  ⟨5, 215, [(5, 42), (43, 4)], 72963, 845, 5⟩,
  ⟨5, 235, [(5, 46), (47, 4)], 54885, 926, 7⟩,
  ⟨5, 245, [(5, 6), (7, 34)], 73571, 972, 3⟩,
  ⟨5, 265, [(5, 52), (53, 4)], 51343, 1047, 3⟩,
  ⟨5, 275, [(5, 54), (11, 4)], 40767, 1090, 5⟩,
  ⟨5, 289, [(5, 16), (17, 16)], 49213, 1157, 3⟩,
  ⟨5, 295, [(5, 58), (59, 4)], 48989, 1168, 3⟩,
  ⟨5, 305, [(5, 60), (61, 4)], 61611, 1208, 5⟩,
  ⟨5, 325, [(5, 64), (13, 4)], 59361, 1291, 5⟩,
  ⟨5, 335, [(5, 66), (67, 4)], 59787, 1329, 17⟩,
  ⟨5, 343, [(5, 6), (7, 48)], 39789, 1370, 5⟩,
  ⟨5, 355, [(5, 70), (71, 4)], 46487, 1410, 3⟩,
  ⟨5, 361, [(5, 18), (19, 18)], 52431, 1452, 5⟩,
  ⟨5, 365, [(5, 72), (73, 4)], 58857, 1450, 5⟩,
  ⟨5, 385, [(5, 10), (7, 6), (11, 4)], 43083, 1568, 5⟩,
  ⟨5, 395, [(5, 78), (79, 4)], 58353, 1571, 19⟩,
  ⟨7, 49, [(7, 48)], 61101, 150, 17⟩,
  ⟨7, 77, [(7, 10), (11, 6)], 54339, 273, 5⟩,
  ⟨7, 91, [(7, 12), (13, 6)], 57557, 326, 3⟩,
  ⟨7, 119, [(7, 16), (17, 6)], 68861, 432, 3⟩,
  ⟨7, 121, [(7, 10), (11, 10)], 63463, 441, 3⟩,
  ⟨7, 133, [(7, 18), (19, 6)], 77575, 485, 3⟩,
  ⟨7, 161, [(7, 22), (23, 6)], 50133, 592, 5⟩,
  ⟨7, 169, [(7, 12), (13, 12)], 87441, 624, 5⟩,
  ⟨7, 203, [(7, 28), (29, 6)], 77011, 751, 3⟩,
  ⟨7, 217, [(7, 30), (31, 6)], 46207, 805, 3⟩,
  ⟨7, 259, [(7, 36), (37, 6)], 73919, 964, 3⟩,
  ⟨7, 287, [(7, 40), (41, 6)], 52981, 1071, 3⟩,
  ⟨7, 289, [(7, 16), (17, 16)], 70823, 1084, 3⟩,
  ⟨7, 301, [(7, 42), (43, 6)], 62763, 1124, 5⟩,
  ⟨7, 329, [(7, 46), (47, 6)], 88935, 1230, 17⟩,
  ⟨7, 343, [(7, 342)], 55941, 1152, 5⟩,
  ⟨7, 361, [(7, 18), (19, 18)], 85605, 1360, 11⟩,
  ⟨7, 371, [(7, 52), (53, 6)], 78161, 1390, 3⟩,
  ⟨11, 121, [(11, 120)], 81117, 383, 5⟩,
  ⟨11, 143, [(11, 12), (13, 10)], 83917, 497, 3⟩,
  ⟨11, 169, [(11, 12), (13, 12)], 101317, 591, 3⟩,
  ⟨11, 187, [(11, 16), (17, 10)], 84555, 656, 7⟩,
  ⟨11, 209, [(11, 18), (19, 10)], 61491, 736, 5⟩,
  ⟨11, 253, [(11, 22), (23, 10)], 67143, 895, 17⟩,
  ⟨11, 289, [(11, 16), (17, 16)], 102285, 1026, 7⟩,
  ⟨11, 319, [(11, 28), (29, 10)], 57005, 1134, 3⟩,
  ⟨11, 341, [(11, 30), (31, 10)], 86269, 1213, 3⟩,
  ⟨11, 361, [(11, 18), (19, 18)], 62919, 1288, 7⟩,
  ⟨13, 169, [(13, 168)], 70791, 539, 5⟩,
  ⟨13, 221, [(13, 16), (17, 12)], 67497, 769, 7⟩,
  ⟨13, 247, [(13, 18), (19, 12)], 57879, 862, 5⟩,
  ⟨13, 289, [(13, 16), (17, 16)], 86405, 1012, 3⟩,
  ⟨13, 299, [(13, 22), (23, 12)], 91377, 1047, 5⟩,
  ⟨13, 361, [(13, 18), (19, 18)], 63531, 1270, 11⟩,
  ⟨13, 377, [(13, 28), (29, 12)], 63971, 1326, 3⟩,
  ⟨17, 289, [(17, 288)], 79539, 929, 5⟩,
  ⟨17, 323, [(17, 18), (19, 16)], 65447, 1114, 3⟩,
  ⟨17, 361, [(17, 18), (19, 18)], 98557, 1247, 3⟩,
  ⟨17, 391, [(17, 22), (23, 16)], 106755, 1352, 7⟩,
  ⟨19, 361, [(19, 360)], 108271, 1163, 3⟩
]

private def rows : List Row := diagonal ++ offDiagonal

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem diagonal_checks : diagonal.all checkRow = true := by rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem offDiagonal_checks : offDiagonal.all checkRow = true := by rfl

private theorem rows_checked {row : Row} (h : row ∈ rows) : checkRow row = true := by
  rcases List.mem_append.mp h with h | h
  · exact List.all_eq_true.mp diagonal_checks row h
  · exact List.all_eq_true.mp offDiagonal_checks row h

private def covered (p m : ℕ) : Bool :=
  rows.any fun row => decide (row.p = p ∧ row.m = m)

private theorem covered_candidate {p m : ℕ} (h : covered p m = true) :
    ∃ W, Candidate (p * m) W := by
  obtain ⟨row, hrow, hmatch⟩ := List.any_eq_true.mp h
  obtain ⟨hp, hm⟩ := of_decide_eq_true hmatch
  simpa only [hp, hm] using checked_candidate (rows_checked hrow)

/-- If `0 < m` and `m < 396`, every square divisor `r * r` has `r < 20`. -/
private def admissible (p m : ℕ) : Bool :=
  decide (5 ≤ p ∧ p ≤ m ∧ p.Prime) &&
    ((List.range p).all (fun d => decide (2 ≤ d → ¬ d ∣ m)) &&
      (decide (p ∣ m) || (List.range 20).any (fun r => decide (2 ≤ r ∧ r * r ∣ m))))

private theorem admissible_of_conditions {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpm : p ≤ m) (hm : m < 396) (hmin : p ≤ m.minFac)
    (hrepeated : p ∣ m ∨ ¬ Squarefree m) : admissible p m = true := by
  simp only [admissible, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨hp5, hpm, hp⟩, ?_, ?_⟩
  · intro d hd hd2 hdiv
    exact (not_lt_of_ge (hmin.trans (Nat.minFac_le_of_dvd hd2 hdiv))) (List.mem_range.mp hd)
  · rcases hrepeated with hd | hs
    · exact Or.inl hd
    · right
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨r, hr, hdiv⟩ := hs
      have hr20 : r < 20 := by
        by_contra! h
        have hle : r * r ≤ m := Nat.le_of_dvd (by omega) hdiv
        have h400 : 400 ≤ r * r := Nat.mul_le_mul h h
        omega
      exact ⟨r, List.mem_range.mpr hr20, hr.two_le, hdiv⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem diagonal_coverage :
    ((List.range 396).all fun p => !decide (5 ≤ p ∧ p.Prime) || covered p p) = true := by
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem small_coverage :
    ((List.range 20).all fun p =>
      (List.range 396).all fun m => !admissible p m || covered p m) = true := by
  rfl

private theorem finite_candidate {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpm : p ≤ m)
    (hm : m < 396) (hleast : ∀ q ∈ (p * m).primeFactors, p ≤ q)
    (hns : ¬ Squarefree (p * m)) : ∃ W, Candidate (p * m) W := by
  apply covered_candidate
  by_cases he : p = m
  · subst m
    have hc := List.all_eq_true.mp diagonal_coverage p (List.mem_range.mpr hm)
    simpa [hp5, hp] using hc
  have hmin : p ≤ m.minFac :=
    hleast _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
      dvd_mul_of_dvd_right (Nat.minFac_dvd m) p, Nat.mul_ne_zero hp.ne_zero (by omega)⟩)
  have hrepeated : p ∣ m ∨ ¬ Squarefree m := by
    by_cases hd : p ∣ m
    · exact Or.inl hd
    · exact Or.inr fun hs =>
        hns ((Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hd)).mpr ⟨hp.prime.squarefree, hs⟩)
  -- Off the diagonal, m is composite, so p² ≤ m.
  have hp20 : p < 20 := by
    have hnprime : ¬ m.Prime := by
      intro hmprime
      rcases hrepeated with hd | hs
      · exact he ((Nat.prime_dvd_prime_iff_eq hp hmprime).mp hd)
      · exact hs hmprime.prime.squarefree
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hnprime
    by_contra! h
    have h400 : 400 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left (h.trans hmin) 2
    omega
  have hc := List.all_eq_true.mp (List.all_eq_true.mp small_coverage p (List.mem_range.mpr hp20))
    m (List.mem_range.mpr hm)
  simpa [admissible_of_conditions hp hp5 hpm hm hmin hrepeated] using hc

end A182749Finite

theorem OMA.solution : OMA.R_oeis_a182749_R3.H2 := by
  intro p m hp hp5 hpm hm hleast hns
  exact A182749Finite.finite_candidate hp hp5 hpm hm hleast hns
