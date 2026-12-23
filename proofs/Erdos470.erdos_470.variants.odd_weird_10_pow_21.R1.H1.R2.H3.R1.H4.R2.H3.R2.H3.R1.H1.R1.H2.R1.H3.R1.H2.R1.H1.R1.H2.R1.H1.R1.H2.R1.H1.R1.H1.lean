import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Generalizes my PR 266767 by excluding extra powers via deficiency.
-- The fixed prefix B is 49766871. Write the excess as a sum of
-- divisors, then remove them from the proper divisors.
-- The slot unpacking follows @bdolan02's approach in PR 231544.
-- The interval certificate, excess estimate and factor test are for this branch.

namespace OddWeird105667

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 17 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 49766871 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 19 41 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{17}, by decide, by decide⟩
  · exact ⟨{7, 11}, by decide, by decide⟩
  · exact ⟨{1, 7, 11}, by decide, by decide⟩
  · exact ⟨{3, 17}, by decide, by decide⟩
  · exact ⟨{3, 7, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11}, by decide, by decide⟩
  · exact ⟨{1, 3, 19}, by decide, by decide⟩
  · exact ⟨{7, 17}, by decide, by decide⟩
  · exact ⟨{1, 7, 17}, by decide, by decide⟩
  · exact ⟨{7, 19}, by decide, by decide⟩
  · exact ⟨{3, 7, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 17}, by decide, by decide⟩
  · exact ⟨{1, 11, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 19}, by decide, by decide⟩
  · exact ⟨{3, 11, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 17}, by decide, by decide⟩
  · exact ⟨{3, 11, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 19}, by decide, by decide⟩
  · exact ⟨{7, 11, 17}, by decide, by decide⟩
  · exact ⟨{1, 7, 11, 17}, by decide, by decide⟩
  · exact ⟨{7, 11, 19}, by decide, by decide⟩
  · exact ⟨{3, 7, 11, 17}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11, 17}, by decide, by decide⟩
  · exact ⟨{3, 7, 11, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 11, 19}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 49766871) (gap : d + 16 ≤ k) : covers d (k + d) := by
  intro r lo hi
  by_cases h : r ≤ k
  · obtain ⟨s, total, ok⟩ := prev r lo h
    exact ⟨s, total, fun x hx => ⟨(ok x hx).1, (ok x hx).2.trans large.le⟩⟩
  obtain ⟨s, total, ok⟩ := prev (r - d) (by omega) (by omega)
  have fresh : d ∉ s := fun hd => (not_le_of_gt large) (ok d hd).2
  refine ⟨insert d s, ?_, ?_⟩
  · rw [Finset.sum_insert fresh, total]
    omega
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxs
  · exact ⟨div, le_rfl⟩
  exact ⟨(ok x hxs).1, (ok x hxs).2.trans large.le⟩

set_option maxHeartbeats 6000000 in
lemma block : covers 16588957 49765912 := by
  have c0 := seed
  have c1 := grow c0 (d := 21) (by decide) (by decide) (by decide)
  have c2 := grow c1 (d := 23) (by decide) (by decide) (by decide)
  have c3 := grow c2 (d := 29) (by decide) (by decide) (by decide)
  have c4 := grow c3 (d := 33) (by decide) (by decide) (by decide)
  have c5 := grow c4 (d := 51) (by decide) (by decide) (by decide)
  have c6 := grow c5 (d := 57) (by decide) (by decide) (by decide)
  have c7 := grow c6 (d := 69) (by decide) (by decide) (by decide)
  have c8 := grow c7 (d := 77) (by decide) (by decide) (by decide)
  have c9 := grow c8 (d := 87) (by decide) (by decide) (by decide)
  have c10 := grow c9 (d := 119) (by decide) (by decide) (by decide)
  have c11 := grow c10 (d := 133) (by decide) (by decide) (by decide)
  have c12 := grow c11 (d := 161) (by decide) (by decide) (by decide)
  have c13 := grow c12 (d := 187) (by decide) (by decide) (by decide)
  have c14 := grow c13 (d := 203) (by decide) (by decide) (by decide)
  have c15 := grow c14 (d := 209) (by decide) (by decide) (by decide)
  have c16 := grow c15 (d := 231) (by decide) (by decide) (by decide)
  have c17 := grow c16 (d := 253) (by decide) (by decide) (by decide)
  have c18 := grow c17 (d := 319) (by decide) (by decide) (by decide)
  have c19 := grow c18 (d := 323) (by decide) (by decide) (by decide)
  have c20 := grow c19 (d := 357) (by decide) (by decide) (by decide)
  have c21 := grow c20 (d := 391) (by decide) (by decide) (by decide)
  have c22 := grow c21 (d := 399) (by decide) (by decide) (by decide)
  have c23 := grow c22 (d := 437) (by decide) (by decide) (by decide)
  have c24 := grow c23 (d := 483) (by decide) (by decide) (by decide)
  have c25 := grow c24 (d := 493) (by decide) (by decide) (by decide)
  have c26 := grow c25 (d := 551) (by decide) (by decide) (by decide)
  have c27 := grow c26 (d := 561) (by decide) (by decide) (by decide)
  have c28 := grow c27 (d := 609) (by decide) (by decide) (by decide)
  have c29 := grow c28 (d := 627) (by decide) (by decide) (by decide)
  have c30 := grow c29 (d := 667) (by decide) (by decide) (by decide)
  have c31 := grow c30 (d := 759) (by decide) (by decide) (by decide)
  have c32 := grow c31 (d := 957) (by decide) (by decide) (by decide)
  have c33 := grow c32 (d := 969) (by decide) (by decide) (by decide)
  have c34 := grow c33 (d := 1173) (by decide) (by decide) (by decide)
  have c35 := grow c34 (d := 1309) (by decide) (by decide) (by decide)
  have c36 := grow c35 (d := 1311) (by decide) (by decide) (by decide)
  have c37 := grow c36 (d := 1463) (by decide) (by decide) (by decide)
  have c38 := grow c37 (d := 1479) (by decide) (by decide) (by decide)
  have c39 := grow c38 (d := 1653) (by decide) (by decide) (by decide)
  have c40 := grow c39 (d := 1771) (by decide) (by decide) (by decide)
  have c41 := grow c40 (d := 2001) (by decide) (by decide) (by decide)
  have c42 := grow c41 (d := 2233) (by decide) (by decide) (by decide)
  have c43 := grow c42 (d := 2261) (by decide) (by decide) (by decide)
  have c44 := grow c43 (d := 2737) (by decide) (by decide) (by decide)
  have c45 := grow c44 (d := 3059) (by decide) (by decide) (by decide)
  have c46 := grow c45 (d := 3451) (by decide) (by decide) (by decide)
  have c47 := grow c46 (d := 3553) (by decide) (by decide) (by decide)
  have c48 := grow c47 (d := 3857) (by decide) (by decide) (by decide)
  have c49 := grow c48 (d := 3927) (by decide) (by decide) (by decide)
  have c50 := grow c49 (d := 4301) (by decide) (by decide) (by decide)
  have c51 := grow c50 (d := 4389) (by decide) (by decide) (by decide)
  have c52 := grow c51 (d := 4669) (by decide) (by decide) (by decide)
  have c53 := grow c52 (d := 4807) (by decide) (by decide) (by decide)
  have c54 := grow c53 (d := 5313) (by decide) (by decide) (by decide)
  have c55 := grow c54 (d := 5423) (by decide) (by decide) (by decide)
  have c56 := grow c55 (d := 6061) (by decide) (by decide) (by decide)
  have c57 := grow c56 (d := 6699) (by decide) (by decide) (by decide)
  have c58 := grow c57 (d := 6783) (by decide) (by decide) (by decide)
  have c59 := grow c58 (d := 7337) (by decide) (by decide) (by decide)
  have c60 := grow c59 (d := 7429) (by decide) (by decide) (by decide)
  have c61 := grow c60 (d := 8211) (by decide) (by decide) (by decide)
  have c62 := grow c61 (d := 9177) (by decide) (by decide) (by decide)
  have c63 := grow c62 (d := 9367) (by decide) (by decide) (by decide)
  have c64 := grow c63 (d := 10353) (by decide) (by decide) (by decide)
  have c65 := grow c64 (d := 10659) (by decide) (by decide) (by decide)
  have c66 := grow c65 (d := 11339) (by decide) (by decide) (by decide)
  have c67 := grow c66 (d := 11571) (by decide) (by decide) (by decide)
  have c68 := grow c67 (d := 12673) (by decide) (by decide) (by decide)
  have c69 := grow c68 (d := 12903) (by decide) (by decide) (by decide)
  have c70 := grow c69 (d := 14007) (by decide) (by decide) (by decide)
  have c71 := grow c70 (d := 14421) (by decide) (by decide) (by decide)
  have c72 := grow c71 (d := 16269) (by decide) (by decide) (by decide)
  have c73 := grow c72 (d := 18183) (by decide) (by decide) (by decide)
  have c74 := grow c73 (d := 22011) (by decide) (by decide) (by decide)
  have c75 := grow c74 (d := 22287) (by decide) (by decide) (by decide)
  have c76 := grow c75 (d := 24871) (by decide) (by decide) (by decide)
  have c77 := grow c76 (d := 28101) (by decide) (by decide) (by decide)
  have c78 := grow c77 (d := 30107) (by decide) (by decide) (by decide)
  have c79 := grow c78 (d := 33649) (by decide) (by decide) (by decide)
  have c80 := grow c79 (d := 34017) (by decide) (by decide) (by decide)
  have c81 := grow c80 (d := 37961) (by decide) (by decide) (by decide)
  have c82 := grow c81 (d := 38019) (by decide) (by decide) (by decide)
  have c83 := grow c82 (d := 42427) (by decide) (by decide) (by decide)
  have c84 := grow c83 (d := 51359) (by decide) (by decide) (by decide)
  have c85 := grow c84 (d := 52003) (by decide) (by decide) (by decide)
  have c86 := grow c85 (d := 65569) (by decide) (by decide) (by decide)
  have c87 := grow c86 (d := 74613) (by decide) (by decide) (by decide)
  have c88 := grow c87 (d := 79373) (by decide) (by decide) (by decide)
  have c89 := grow c88 (d := 81719) (by decide) (by decide) (by decide)
  have c90 := grow c89 (d := 88711) (by decide) (by decide) (by decide)
  have c91 := grow c90 (d := 90321) (by decide) (by decide) (by decide)
  have c92 := grow c91 (d := 100947) (by decide) (by decide) (by decide)
  have c93 := grow c92 (d := 103037) (by decide) (by decide) (by decide)
  have c94 := grow c93 (d := 113883) (by decide) (by decide) (by decide)
  have c95 := grow c94 (d := 124729) (by decide) (by decide) (by decide)
  have c96 := grow c95 (d := 127281) (by decide) (by decide) (by decide)
  have c97 := grow c96 (d := 139403) (by decide) (by decide) (by decide)
  have c98 := grow c97 (d := 154077) (by decide) (by decide) (by decide)
  have c99 := grow c98 (d := 156009) (by decide) (by decide) (by decide)
  have c100 := grow c99 (d := 196707) (by decide) (by decide) (by decide)
  have c101 := grow c100 (d := 215441) (by decide) (by decide) (by decide)
  have c102 := grow c101 (d := 238119) (by decide) (by decide) (by decide)
  have c103 := grow c102 (d := 245157) (by decide) (by decide) (by decide)
  have c104 := grow c103 (d := 266133) (by decide) (by decide) (by decide)
  have c105 := grow c104 (d := 309111) (by decide) (by decide) (by decide)
  have c106 := grow c105 (d := 374187) (by decide) (by decide) (by decide)
  have c107 := grow c106 (d := 418209) (by decide) (by decide) (by decide)
  have c108 := grow c107 (d := 572033) (by decide) (by decide) (by decide)
  have c109 := grow c108 (d := 646323) (by decide) (by decide) (by decide)
  have c110 := grow c109 (d := 721259) (by decide) (by decide) (by decide)
  have c111 := grow c110 (d := 873103) (by decide) (by decide) (by decide)
  have c112 := grow c111 (d := 975821) (by decide) (by decide) (by decide)
  have c113 := grow c112 (d := 1508087) (by decide) (by decide) (by decide)
  have c114 := grow c113 (d := 1716099) (by decide) (by decide) (by decide)
  have c115 := grow c114 (d := 2163777) (by decide) (by decide) (by decide)
  have c116 := grow c115 (d := 2369851) (by decide) (by decide) (by decide)
  have c117 := grow c116 (d := 2619309) (by decide) (by decide) (by decide)
  have c118 := grow c117 (d := 2927463) (by decide) (by decide) (by decide)
  have c119 := grow c118 (d := 4524261) (by decide) (by decide) (by decide)
  have c120 := grow c119 (d := 7109553) (by decide) (by decide) (by decide)
  have c121 := grow c120 (d := 16588957) (by decide) (by decide) (by decide)
  exact c121

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 31 ≤ p) :
    p.Coprime 49766871 := by
  rw [show 49766871 = 3 * 7 * 11 * 17 * 19 * 23 * 29 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 29 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  exact (((((((h 3 (by decide) (by decide)).mul_right (h 7 (by decide) (by decide))).mul_right (h 11 (by decide) (by decide))).mul_right (h 17 (by decide) (by decide))).mul_right (h 19 (by decide) (by decide))).mul_right (h 23 (by decide) (by decide))).mul_right (h 29 (by decide) (by decide)))

lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  have h : (∑ d ∈ (p ^ 1).divisors, d) = ∑ i ∈ Finset.range (1 + 1), p ^ i :=
    Nat.sum_divisors_prime_pow hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h

set_option maxHeartbeats 1000000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 49766871, d) = 99532800 := by
  rw [show 49766871 = 3 * 7 * 11 * 17 * 19 * 23 * 29 by decide,
    (show Nat.Coprime (3 * 7 * 11 * 17 * 19 * 23) 29 by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7 * 11 * 17 * 19) 23 by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7 * 11 * 17) 19 by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7 * 11) 17 by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 7) 11 by decide).sum_divisors_mul,
    (show Nat.Coprime (3) 7 by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 7 by norm_num),
    sigma_prime (show Nat.Prime 11 by norm_num),
    sigma_prime (show Nat.Prime 17 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 29 by norm_num)]
  <;> norm_num


-- Read the digits from the most significant end. Only the 35 short
-- modular squarings are evaluated, never the integer power.
def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 27732630241) (b : Bool) : ZMod 27732630241 :=
  if b then a * a * 11 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (11 : ZMod 27732630241) ^ (l.foldl digit n) =
      l.foldl squareBit ((11 : ZMod 27732630241) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxHeartbeats 2000000 in
lemma powerCase0 :
    (11 : ZMod 27732630241) ^ ((27732630241 - 1 : ℕ) / 1) = 1 := by
  rw [show (27732630241 - 1 : ℕ) / 1 =
        [true, true, false, false, true, true, true, false, true, false, false, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, false, true, true, true, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2000000 in
lemma powerCase1 :
    (11 : ZMod 27732630241) ^ ((27732630241 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (27732630241 - 1 : ℕ) / 2 =
        [true, true, false, false, true, true, true, false, true, false, false, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, false, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2000000 in
lemma powerCase2 :
    (11 : ZMod 27732630241) ^ ((27732630241 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (27732630241 - 1 : ℕ) / 3 =
        [true, false, false, false, true, false, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, false, false, true, true, true, false, true, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2000000 in
lemma powerCase3 :
    (11 : ZMod 27732630241) ^ ((27732630241 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (27732630241 - 1 : ℕ) / 5 =
        [true, false, true, false, false, true, false, true, false, true, false, false, true, true, false, false, true, false, true, false, false, false, true, false, true, false, true, true, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2000000 in
lemma powerCase4 :
    (11 : ZMod 27732630241) ^ ((27732630241 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (27732630241 - 1 : ℕ) / 7 =
        [true, true, true, false, true, true, false, false, false, false, true, false, false, true, false, false, false, true, false, true, false, true, true, false, false, false, true, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 2000000 in
lemma powerCase5 :
    (11 : ZMod 27732630241) ^ ((27732630241 - 1 : ℕ) / 2751253) ≠ 1 := by
  rw [show (27732630241 - 1 : ℕ) / 2751253 =
        [true, false, false, true, true, true, false, true, true, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 8000000 in
lemma large_prime : Nat.Prime 27732630241 := by
  apply lucas_primality 27732630241 11
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 27732630241 - 1 = (2^5 * 3^2 * 5 * 7 * 2751253 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 2751253 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

lemma not_six {p q : ℕ} (lo : 105667 ≤ p) (ord : p ≤ q) (hi : q ≤ 191000000)
    (he : 6 + 942 * (p * q) = 99532800 * (p + q + 1)) : False := by
  have h1 : 16588800 ≤ 157 * p := by omega
  have h2 : 16588800 ≤ 157 * q := by omega
  have eqn : (157 * p - 16588800) * (157 * q - 16588800) =
      27732630241 * 9923 := by
    rw [Nat.sub_mul, Nat.mul_sub, Nat.mul_sub]
    ring_nf
    omega
  have hd : 27732630241 ∣ (157 * p - 16588800) * (157 * q - 16588800) :=
    ⟨9923, eqn⟩
  have none : ∀ x : ℕ, 105667 ≤ x → x ≤ 191000000 → ¬ 27732630241 ∣ 157 * x - 16588800 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have one : k = 1 := by omega
    rw [one] at hk
    omega
  exact (large_prime.dvd_mul.mp hd).elim (none p lo (ord.trans hi)) (none q (lo.trans ord) hi)

set_option maxHeartbeats 1000000 in
lemma pieces {p E : ℕ} (lo : 105667 ≤ p) (hi : p ≤ 211323)
    (small : 17 ≤ E) (big : E ≤ 49765912 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 49766871) ∧ (∀ i ∈ b, i ∣ 49766871) := by
  by_cases h : E ≤ 49765912
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 17) / p
  let r := (E - 17) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 17 := Nat.mod_add_div _ _
  have lk : 17 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 16 by omega)
    omega
  have uk : k ≤ 49765912 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 49765913 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 17) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 105667 ≤ p) (lt : p < q) (smallp : p ≤ 211323) (hi : q ≤ 191000000)
    (small : 17 ≤ E) (big : E ≤ 99530000 * p) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 49766871) ∧ (∀ i ∈ b, i ∣ 49766871) ∧ (∀ i ∈ c, i ∣ 49766871) := by
  by_cases low : E ≤ 49765912 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo smallp small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  let k := (E - 17) / q
  have eqn : (E - 17) % q + q * k = E - 17 := Nat.mod_add_div _ _
  have hr : (E - 17) % q < q := Nat.mod_lt _ (by omega)
  have lk : 17 ≤ k := by
    by_contra hh
    have hsmall := Nat.mul_le_mul_left q (show k ≤ 16 by omega)
    omega
  obtain ⟨m, ml, mh, lowrest, highrest⟩ :
      ∃ m : ℕ, 17 ≤ m ∧ m ≤ 49765912 ∧ 17 ≤ E - q * m ∧
      E - q * m ≤ 49765912 * p := by
    by_cases h : k ≤ 49765912
    · exact ⟨k, lk, h, by omega, by omega⟩
    have hmul := Nat.mul_le_mul_left q (show 49765912 ≤ k by omega)
    exact ⟨49765912, by decide, le_rfl, by omega, by omega⟩
  obtain ⟨c, hc, dc⟩ := block m ml mh
  obtain ⟨a, b, hab, da, db⟩ := pieces lo smallp lowrest highrest
  refine ⟨a, b, c, ?_, da, db, fun i h => (dc i h).1⟩
  rw [hc, hab]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 49766871) : p * i ∈ (49766871 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 49766871 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 105667 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (49766871 * p * q).properDivisors, d) = 49766871 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 49766871) ∧ (∀ i ∈ b, i ∣ 49766871) ∧ (∀ i ∈ c, i ∣ 49766871)) :
    Nat.Pseudoperfect (49766871 * p * q) := by
  have pp := hp.pos
  have pq := hq.pos
  obtain ⟨a, b, c, hsum, da, db, dc⟩ := ha
  let u := b.image (fun i => p * i)
  let v := c.image (fun i => q * i)
  have np := hp.coprime_iff_not_dvd.mp (base_coprime hp (by omega))
  have nq := hq.coprime_iff_not_dvd.mp (base_coprime hq (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_mul_right p j) (da _ hi))
  have dv : Disjoint (a ∪ u) v := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hv
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    have hqi : q ∣ i := ⟨j, hj.symm⟩
    rcases Finset.mem_union.mp hi with ha | hu
    · exact nq (dvd_trans hqi (da i ha))
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    rcases hq.dvd_mul.mp hqi with bad | good
    · exact (Nat.not_dvd_of_pos_of_lt pp lt) bad
    exact nq (dvd_trans good (db k hk))
  have sub : (a ∪ u) ∪ v ⊆ (49766871 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 49766871 < 49766871 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 49766871 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (49766871 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 105667 ≤ p) (lt : p < q) (hi : q ≤ 191000000) : ¬ Nat.Weird (49766871 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (49766871 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (49766871 * p * q).divisors, d) = 99532800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 49766871 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 49766871 * p * q < ∑ d ∈ (49766871 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 942 * (p * q) = 99532800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 105667 * p + 105667 * q ≤ p * q + 105667 * 105667 := by
    nlinarith [show 105667 ≤ q from lo.trans lt.le]
  have sp : p ≤ 211323 := by
    by_contra hn
    have aux : 211323 * p + 211323 * q ≤ p * q + 211323 * 211323 := by
      nlinarith [show 211323 ≤ p by omega, show 211323 ≤ q by omega]
    omega
  have big : E ≤ 99530000 * p := by omega
  have ne : E ≠ 6 := by
    intro eq
    apply not_six lo lt.le hi
    rw [eq] at he
    exact he
  apply hw.2
  apply remove_pieces hp hq lo lt hE
  by_cases tiny : E = 12
  · subst E
    exact ⟨{1, 11}, ∅, ∅, by simp, by decide, by simp, by simp⟩
  have six : 6 ∣ E := by
    have hsub : E = 99532800 * (p + q + 1) - 942 * (p * q) := by omega
    rw [hsub]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨k, hk⟩ := six
  exact three_blocks lo lt sp hi (by omega) big

lemma tail {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 105667 ≤ p) (lt : p < q) (ha : 0 < a) (hb : 0 < b)
    (bound : 49766871 * p ^ a * q ^ b < 10 ^ 21) :
    ¬ Nat.Weird (49766871 * p ^ a * q ^ b) := by
  have high : 105667 ≤ q := lo.trans lt.le
  have mono : ∀ (x k i : ℕ), 105667 ≤ x → i ≤ k → 105667 ^ i ≤ x ^ k := by
    intro x k i hx hi
    exact (Nat.pow_le_pow_left hx i).trans (Nat.pow_le_pow_right (by omega) hi)
  have e1 : a = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 49766871 (mono p a 2 lo (by omega)))
      (mono q b 1 high hb)
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 49766871 * 105667 ^ 2 * 105667 ^ 1 by decide))
      (hv.trans_lt bound)
  have e2 : b = 1 := by
    by_contra bad
    have hv := Nat.mul_le_mul (Nat.mul_le_mul_left 49766871 (mono p a 1 lo ha))
      (mono q b 2 high (by omega))
    exact (not_lt_of_ge (show 10 ^ 21 ≤ 49766871 * 105667 ^ 1 * 105667 ^ 2 by decide))
      (hv.trans_lt bound)
  rw [e1, e2, pow_one, pow_one] at bound ⊢
  have hi : q ≤ 191000000 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 49766871 lo)
    exact le_of_not_gt (fun bigq => by linarith only [l, bound, bigq])
  exact two_primes hp hq lo lt hi


lemma small_sum {m : ℕ} (hd : m.Deficient) :
    (∑ i ∈ m.divisors, i) < 2 * m := by
  have h : (∑ i ∈ m.properDivisors, i) < m := hd
  have hm : m ≠ 0 := by omega
  rw [← Nat.insert_self_properDivisors hm, Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 49766871)
    (ineq : 2 * (49766871 * r) * (r + 1) ≤ 99532800 * (1 + r + r^2)) :
    ¬ Nat.Deficient (49766871 * r) := by
  intro hd
  have small := small_sum hd
  have full := sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 49766871 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 31 ≤ p)
    (hd : Nat.Deficient (49766871 * p)) : 105667 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  have h : 105662 ≤ p := by omega
  by_contra bad
  have hi : p ≤ 105666 := by omega
  interval_cases p <;> norm_num at hp

lemma pow_bounds (x a : ℕ) (hx : 0 < x) (ha : 0 < a) :
    x ∣ x ^ a ∧ x ≤ x ^ a := by
  have h : x ^ 1 ∣ x ^ a := pow_dvd_pow x ha
  rw [pow_one] at h
  exact ⟨h, Nat.le_of_dvd (by positivity) h⟩

set_option maxHeartbeats 5000000 in
lemma fixed_prefix {p q a b e1 e2 e3 e4 e5 e6 : ℕ}
    (lo : 31 ≤ p) (gap : p + 2 ≤ q)
    (hp : p.Prime) (hq : q.Prime) (ha : 0 < a) (hb : 0 < b)
    (h1 : 1 ≤ e1) (h2 : 1 ≤ e2) (h3 : 1 ≤ e3)
    (h4 : 1 ≤ e4) (h5 : 1 ≤ e5) (h6 : 1 ≤ e6) :
    let v := 3 * 7 ^ e1 * 11 ^ e2 * 17 ^ e3 * 19 ^ e4 * 23 ^ e5 * 29 ^ e6
    let n := v * p^a * q^b
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro v n bound hw hproper
  obtain ⟨u1, _⟩ := pow_bounds 7 e1 (by decide) h1
  obtain ⟨u2, _⟩ := pow_bounds 11 e2 (by decide) h2
  obtain ⟨u3, _⟩ := pow_bounds 17 e3 (by decide) h3
  obtain ⟨u4, _⟩ := pow_bounds 19 e4 (by decide) h4
  obtain ⟨u5, _⟩ := pow_bounds 23 e5 (by decide) h5
  obtain ⟨u6, _⟩ := pow_bounds 29 e6 (by decide) h6
  have bv : 49766871 ∣ v := (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (3 : ℕ)) u1) u2) u3) u4) u5) u6)
  obtain ⟨pd, pl⟩ := pow_bounds p a hp.pos ha
  obtain ⟨_, ql⟩ := pow_bounds q b hq.pos hb
  have vp : 0 < v := by unfold v; positivity
  have bvle := Nat.le_of_dvd vp bv
  have vpm : 49766871 * 31 ≤ v * p^a := Nat.mul_le_mul bvle (lo.trans pl)
  have vn : v * p^a < n := by
    unfold n
    exact lt_mul_of_one_lt_right (Nat.mul_pos vp (by omega)) (by omega)
  have proper : ∀ d : ℕ, d ∣ v → d < v * p^a → d.Deficient := by
    intro d dv lt
    exact hproper d (Nat.mem_properDivisors.mpr
      ⟨dvd_trans (dvd_trans dv (dvd_mul_right v (p^a))) (dvd_mul_right _ _), lt.trans vn⟩)
  have eq1 : e1 = 1 := by
    by_contra hn
    have u : 7^2 ∣ 7^e1 := pow_dvd_pow 7 (by omega)
    have hv : 49766871 * 7 ∣ v := by
      rw [show 49766871 * 7 = 3 * 7^2 * 11 * 17 * 19 * 23 * 29 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (3 : ℕ)) u) u2) u3) u4) u5) u6)
    exact no_extra (r := 7) (m := 7109553) (by norm_num) (by decide) (by decide)
      (by decide) (proper (49766871 * 7) hv (by omega))
  have eq2 : e2 = 1 := by
    by_contra hn
    have u : 11^2 ∣ 11^e2 := pow_dvd_pow 11 (by omega)
    have hv : 49766871 * 11 ∣ v := by
      rw [show 49766871 * 11 = 3 * 7 * 11^2 * 17 * 19 * 23 * 29 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (3 : ℕ)) u1) u) u3) u4) u5) u6)
    exact no_extra (r := 11) (m := 4524261) (by norm_num) (by decide) (by decide)
      (by decide) (proper (49766871 * 11) hv (by omega))
  have eq3 : e3 = 1 := by
    by_contra hn
    have u : 17^2 ∣ 17^e3 := pow_dvd_pow 17 (by omega)
    have hv : 49766871 * 17 ∣ v := by
      rw [show 49766871 * 17 = 3 * 7 * 11 * 17^2 * 19 * 23 * 29 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (3 : ℕ)) u1) u2) u) u4) u5) u6)
    exact no_extra (r := 17) (m := 2927463) (by norm_num) (by decide) (by decide)
      (by decide) (proper (49766871 * 17) hv (by omega))
  have eq4 : e4 = 1 := by
    by_contra hn
    have u : 19^2 ∣ 19^e4 := pow_dvd_pow 19 (by omega)
    have hv : 49766871 * 19 ∣ v := by
      rw [show 49766871 * 19 = 3 * 7 * 11 * 17 * 19^2 * 23 * 29 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (3 : ℕ)) u1) u2) u3) u) u5) u6)
    exact no_extra (r := 19) (m := 2619309) (by norm_num) (by decide) (by decide)
      (by decide) (proper (49766871 * 19) hv (by omega))
  have eq5 : e5 = 1 := by
    by_contra hn
    have u : 23^2 ∣ 23^e5 := pow_dvd_pow 23 (by omega)
    have hv : 49766871 * 23 ∣ v := by
      rw [show 49766871 * 23 = 3 * 7 * 11 * 17 * 19 * 23^2 * 29 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (3 : ℕ)) u1) u2) u3) u4) u) u6)
    exact no_extra (r := 23) (m := 2163777) (by norm_num) (by decide) (by decide)
      (by decide) (proper (49766871 * 23) hv (by omega))
  have eq6 : e6 = 1 := by
    by_contra hn
    have u : 29^2 ∣ 29^e6 := pow_dvd_pow 29 (by omega)
    have hv : 49766871 * 29 ∣ v := by
      rw [show 49766871 * 29 = 3 * 7 * 11 * 17 * 19 * 23 * 29^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl (3 : ℕ)) u1) u2) u3) u4) u5) u)
    exact no_extra (r := 29) (m := 1716099) (by norm_num) (by decide) (by decide)
      (by decide) (proper (49766871 * 29) hv (by omega))
  have veq : v = 49766871 := by
    unfold v
    rw [eq1, eq2, eq3, eq4, eq5, eq6]
    <;> norm_num
  have hd : Nat.Deficient (49766871 * p) := by
    rw [← veq]
    exact hproper _ (Nat.mem_properDivisors.mpr
      ⟨dvd_trans (Nat.mul_dvd_mul (dvd_refl v) pd) (dvd_mul_right _ _),
        lt_of_le_of_lt (Nat.mul_le_mul_left v pl) vn⟩)
  have lower := cutoff hp lo hd
  unfold n at bound hw
  rw [veq] at bound hw
  exact tail hp hq lower (by omega) ha hb bound hw

end OddWeird105667

set_option maxHeartbeats 3000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (19, 1, false), (23, 1, false), (29, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 31) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw hproper
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : e0 = 1 := (h0.2.2.2 rfl).symm
  subst x0
  subst e0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 7 := h1.2.1.symm
  have he1 : 1 ≤ e1 := h1.2.2.1
  subst x1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 11 := h2.2.1.symm
  have he2 : 1 ≤ e2 := h2.2.2.1
  subst x2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 17 := h3.2.1.symm
  have he3 : 1 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 19 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 23 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_cons_left_iff.mp s6 with ⟨⟨x6, e6⟩, xs6, h6, s7, rfl⟩
  have hx6 : x6 = 29 := h6.2.1.symm
  have he6 : 1 ≤ e6 := h6.2.2.1
  subst x6
  rcases List.forall₂_nil_left_iff.mp s7 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gap, _, hq, _, hb, _⟩ := htail
  have hn : n = 3 * 7^e1 * 11^e2 * 17^e3 * 19^e4 * 23^e5 * 29^e6 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  exact OddWeird105667.fixed_prefix lo gap hp hq ha hb he1 he2 he3 he4 he5 he6 hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact fun _ => close_case
