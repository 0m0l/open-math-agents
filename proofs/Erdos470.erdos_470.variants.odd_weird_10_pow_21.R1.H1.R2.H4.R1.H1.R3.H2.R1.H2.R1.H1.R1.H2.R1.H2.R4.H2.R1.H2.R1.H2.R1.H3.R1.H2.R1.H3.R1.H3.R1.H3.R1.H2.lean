import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends my proof in PR 272036. Four possible prefixes have
-- explicit divisor interval certificates. If a tail prime occurs
-- twice, scale by its square and check the remaining small excess
-- on the entire size-bounded interval for that prime.

namespace Deficient263

lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  have h : (∑ d ∈ (p ^ 1).divisors, d) = ∑ i ∈ Finset.range (1 + 1), p ^ i :=
    Nat.sum_divisors_prime_pow hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h


lemma small_sum {m : ℕ} (hd : m.Deficient) :
    (∑ i ∈ m.divisors, i) < 2 * m := by
  have h : (∑ i ∈ m.properDivisors, i) < m := hd
  have hm : m ≠ 0 := by omega
  rw [← Nat.insert_self_properDivisors hm, Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

namespace V1

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 265 ≤ p) :
    p.Coprime 36822168435 := by
  rw [show 36822168435 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 263 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 263 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (53) := by
    exact h 53 (by decide) (by decide)
  have c7 : p.Coprime (263) := by
    exact h 263 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 36822168435, d) = 73574645760 := by
  rw [show 36822168435 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 263 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (263) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (53) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    sigma_prime (show Nat.Prime 53 by norm_num),
    sigma_prime (show Nat.Prime 263 by norm_num)]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 36822168435 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 36822168435) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 36822168435 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 12274056145 36733519230 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3565, 6555,
    13547, 24985, 51285, 93651, 196365, 393185, 774535, 974415, 1179555,
    1217463, 1296327, 1324205, 1473771, 1494103, 1505465, 1589835, 1602985, 1723965,
    2013791, 2029105, 2153973, 2160545, 2323605, 2437747, 2456285, 2641665, 2718105,
    2812785, 3442933, 3562861, 3589955, 3972615, 4167761, 4482309, 4516395, 4808955,
    5617417, 6041373, 6087315, 6091343, 6481635, 7313241, 7368855, 7470515, 8210071,
    9333883, 9938507, 10068955, 10328799, 10688583, 10769865, 12188735, 12503283, 16852251,
    17214665, 17814305, 18274029, 20838805, 22411545, 24630213, 28001649, 28087085, 29815521,
    30206865, 30456715, 36566205, 41050355, 46317193, 46669415, 49692535, 51643995, 53442915,
    62516415, 79187459, 84261255, 91370145, 106730923, 123151065, 129200591, 138951579, 140008245,
    149077605, 188831633, 231585965, 237562377, 320192769, 387601773, 395937295, 533654615, 566494899,
    646002955, 694757895, 944158165, 1187811885, 1600963845, 1938008865, 2454811229, 2832474495, 7364433687,
    12274056145] seed (by decide)

namespace Lucas955039

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 955039) (b : Bool) : ZMod 955039 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 955039) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 955039) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 955039) ^ ((955039 - 1 : ℕ) / 1) = 1 := by
  rw [show (955039 - 1 : ℕ) / 1 =
        [true, true, true, false, true, false, false, true, false, false, true, false, true, false, false, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 955039) ^ ((955039 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (955039 - 1 : ℕ) / 2 =
        [true, true, true, false, true, false, false, true, false, false, true, false, true, false, false, true, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 955039) ^ ((955039 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (955039 - 1 : ℕ) / 3 =
        [true, false, false, true, true, false, true, true, false, true, true, true, false, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 955039) ^ ((955039 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (955039 - 1 : ℕ) / 7 =
        [true, false, false, false, false, true, false, true, false, false, true, true, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 955039) ^ ((955039 - 1 : ℕ) / 22739) ≠ 1 := by
  rw [show (955039 - 1 : ℕ) / 22739 =
        [true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 955039 := by
  apply lucas_primality 955039 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 955039 - 1 = (2 * 3 * 7 * 22739 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 22739 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas955039

namespace Lucas1196959

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 1196959) (b : Bool) : ZMod 1196959 :=
  if b then a * a * 6 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (6 : ZMod 1196959) ^ (l.foldl digit n) =
      l.foldl squareBit ((6 : ZMod 1196959) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (6 : ZMod 1196959) ^ ((1196959 - 1 : ℕ) / 1) = 1 := by
  rw [show (1196959 - 1 : ℕ) / 1 =
        [true, false, false, true, false, false, true, false, false, false, false, true, true, true, false, false, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (6 : ZMod 1196959) ^ ((1196959 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (1196959 - 1 : ℕ) / 2 =
        [true, false, false, true, false, false, true, false, false, false, false, true, true, true, false, false, true, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (6 : ZMod 1196959) ^ ((1196959 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (1196959 - 1 : ℕ) / 3 =
        [true, true, false, false, false, false, true, false, true, true, false, true, false, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (6 : ZMod 1196959) ^ ((1196959 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (1196959 - 1 : ℕ) / 7 =
        [true, false, true, false, false, true, true, false, true, true, true, true, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (6 : ZMod 1196959) ^ ((1196959 - 1 : ℕ) / 28499) ≠ 1 := by
  rw [show (1196959 - 1 : ℕ) / 28499 =
        [true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 1196959 := by
  apply lucas_primality 1196959 6
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 1196959 - 1 = (2 * 3 * 7 * 28499 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 28499 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas1196959

namespace Lucas5266531

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 5266531) (b : Bool) : ZMod 5266531 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 5266531) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 5266531) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 5266531) ^ ((5266531 - 1 : ℕ) / 1) = 1 := by
  rw [show (5266531 - 1 : ℕ) / 1 =
        [true, false, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 5266531) ^ ((5266531 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (5266531 - 1 : ℕ) / 2 =
        [true, false, true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, true, false, false, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 5266531) ^ ((5266531 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (5266531 - 1 : ℕ) / 3 =
        [true, true, false, true, false, true, true, false, false, true, false, false, true, false, true, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 5266531) ^ ((5266531 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (5266531 - 1 : ℕ) / 5 =
        [true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, true, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 5266531) ^ ((5266531 - 1 : ℕ) / 163) ≠ 1 := by
  rw [show (5266531 - 1 : ℕ) / 163 =
        [true, true, true, true, true, true, false, false, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 5266531) ^ ((5266531 - 1 : ℕ) / 359) ≠ 1 := by
  rw [show (5266531 - 1 : ℕ) / 359 =
        [true, true, true, false, false, true, false, true, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 5266531 := by
  apply lucas_primality 5266531 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 5266531 - 1 = (2 * 3^2 * 5 * 163 * 359 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 163 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 359 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas5266531

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1056 ≤ p) (ord : p ≤ q) (hi : p ≤ 164795)
    (he : 30 + 69691110 * (p * q) = 73574645760 * (p + q + 1)) : False := by
  have h1 : 2452488192 ≤ 2323037 * p := by linarith only [lo]
  have h2 : 2452488192 ≤ 2323037 * q := by linarith only [lo, ord]
  have eqn : (2323037 * p - 2452488192) * (2323037 * q - 2452488192) =
      955039 * 1196959 * 5266531 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (2323037*p - 2452488192 + 2452488192) * (2323037*q - 2452488192 + 2452488192) =
        2323037*p*(2323037*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have none0 : ∀ x : ℕ, 1056 ≤ x → x ≤ 164795 → ¬ 955039 ∣ 2323037 * x - 2452488192 := by
    clear eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 2452488192 ≤ 2323037 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 955039 * (531387*x) = 955039 * (218462*k + 560998530) + 308034 := by
      linarith only [heq]
    have le : 531387*x ≤ 218462*k + 560998530 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 955039 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 955039 le
    linarith only [hle, eq, b]
  have none1 : ∀ x : ℕ, 1056 ≤ x → x ≤ 164795 → ¬ 1196959 ∣ 2323037 * x - 2452488192 := by
    clear eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 2452488192 ≤ 2323037 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 1196959 * (1532370*x) = 1196959 * (789563*k + 1617761288) + 816904 := by
      linarith only [heq]
    have le : 1532370*x ≤ 789563*k + 1617761288 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 1196959 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 1196959 le
    linarith only [hle, eq, b]
  have none2 : ∀ x : ℕ, 1056 ≤ x → x ≤ 164795 → ¬ 5266531 ∣ 2323037 * x - 2452488192 := by
    clear eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 2452488192 ≤ 2323037 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 5266531 * (1895928*x) = 5266531 * (4298237*k + 2001578551) + 1140923 := by
      linarith only [heq]
    have le : 1895928*x ≤ 4298237*k + 2001578551 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 5266531 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 5266531 le
    linarith only [hle, eq, b]
  have cop : Nat.Coprime (2323037 * p - 2452488192) (955039 * 1196959 * 5266531) :=
    ((Lucas955039.check.coprime_iff_not_dvd.mpr (none0 p lo hi)).symm.mul_right
      (Lucas1196959.check.coprime_iff_not_dvd.mpr (none1 p lo hi)).symm).mul_right
      (Lucas5266531.check.coprime_iff_not_dvd.mpr (none2 p lo hi)).symm
  have dv : 2323037 * p - 2452488192 ∣ 955039 * 1196959 * 5266531 :=
    ⟨2323037 * q - 2452488192, eqn.symm⟩
  change Nat.gcd _ _ = 1 at cop
  rw [Nat.gcd_eq_left dv] at cop
  have recov := Nat.sub_add_cancel h1
  linarith only [lo, cop, recov]

lemma pieces {p E : ℕ} (lo : 1056 ≤ p) (hi : p ≤ 25717379)
    (small : 31 ≤ E) (big : E ≤ 36733519230 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 36822168435) ∧ (∀ i ∈ b, i ∣ 36822168435) := by
  by_cases h : E ≤ 36733519230
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 36733519230 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 36733519231 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1056 ≤ p) (lt : p < q) (hi : q ≤ 25717379)
    (small : 31 ≤ E) (big : E ≤ 36822168435 * p + 36733519230 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 36822168435) ∧ (∀ i ∈ b, i ∣ 36822168435) ∧ (∀ i ∈ c, i ∣ 36822168435) := by
  by_cases low : E ≤ 36733519230 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 36822168435 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 36822168435 * p by omega) (by omega)
    refine ⟨a, {36822168435}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 18411084217 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 18411084217 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 36822168435) : p * i ∈ (36822168435 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 36822168435 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1056 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (36822168435 * p * q).properDivisors, d) = 36822168435 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 36822168435) ∧ (∀ i ∈ b, i ∣ 36822168435) ∧ (∀ i ∈ c, i ∣ 36822168435)) :
    Nat.Pseudoperfect (36822168435 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (36822168435 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 36822168435 < 36822168435 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 36822168435 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (36822168435 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1056 ≤ p) (lt : p < q)
    (bound : 36822168435 * p * q < 10 ^ 21) : ¬ Nat.Weird (36822168435 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (36822168435 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (36822168435 * p * q).divisors, d) = 73574645760 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 36822168435 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 36822168435 * p * q < ∑ d ∈ (36822168435 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 69691110 * (p * q) = 73574645760 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1056 * p + 1056 * q ≤ p * q + 1056 * 1056 := by
    nlinarith only [lo, show 1056 ≤ q from lo.trans lt.le]
  have hi : q ≤ 25717379 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 36822168435 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 36822168435 * p + 36733519230 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    have top : p ≤ 164795 := by
      by_contra! bad
      have aux := Nat.mul_le_mul (Nat.mul_le_mul_left 36822168435
        (show 164796 ≤ p by omega)) (show 164796 ≤ q by omega)
      linarith only [bound, aux]
    exact not_thirty lo lt.le top (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 2323037*(p*q)) (v := 2452488192*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 265 ≤ p)
    (hd : Nat.Deficient (36822168435 * p)) : 1056 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V53

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 265 ≤ p) :
    p.Coprime 1951574927055 := by
  rw [show 1951574927055 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 263 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 263 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (53^2) := by
    apply Nat.Coprime.pow_right
    exact h 53 (by decide) (by decide)
  have c7 : p.Coprime (263) := by
    exact h 263 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1951574927055, d) = 3900818718720 := by
  have h53 : (∑ d ∈ ((53 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (53 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1951574927055 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 263 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53^2) (263) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (53^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    h53,
    sigma_prime (show Nat.Prime 263 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1951574927055 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 1951574927055) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 1951574927055 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 650524975685 1947767520102 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3565, 6555,
    13547, 24985, 51285, 93651, 196365, 393185, 774535, 1505465, 2812785,
    5660135, 11081505, 22411545, 42109719, 68705331, 70182865, 78109863, 79187459, 79789645,
    84261255, 84958205, 91370145, 106730923, 107542565, 114160569, 114508885, 123151065, 129200591,
    130183105, 138951579, 140008245, 144059565, 149077605, 182475449, 188831633, 190267615, 210548595,
    220891333, 231585965, 237562377, 239368935, 254874615, 297723101, 320192769, 322627695, 322841179,
    343526655, 387601773, 390549315, 395937295, 435133763, 494695799, 526740871, 533654615, 547426347,
    566494899, 570802845, 646002955, 662673999, 694757895, 893169303, 912377245, 944158165, 968523537,
    1104456665, 1187811885, 1305401289, 1484087397, 1488615505, 1580222613, 1600963845, 1614205895, 1938008865,
    2175668815, 2454811229, 2473478995, 2633704355, 2737131735, 2832474495, 3313369995, 4196935327, 4465846515,
    4842617685, 5656738919, 6527006445, 6847631323, 7364433687, 7420436985, 7901113065, 10008076549, 12274056145,
    12590805981, 16970216757, 20542893969, 20984676635, 28283694595, 30024229647, 34238156615, 36822168435, 50040382745,
    62954029905, 84851083785, 102714469845, 130104995137, 150121148235, 390314985411, 650524975685] seed (by decide)

namespace Lucas6111389

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 6111389) (b : Bool) : ZMod 6111389 :=
  if b then a * a * 10 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (10 : ZMod 6111389) ^ (l.foldl digit n) =
      l.foldl squareBit ((10 : ZMod 6111389) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (10 : ZMod 6111389) ^ ((6111389 - 1 : ℕ) / 1) = 1 := by
  rw [show (6111389 - 1 : ℕ) / 1 =
        [true, false, true, true, true, false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (10 : ZMod 6111389) ^ ((6111389 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (6111389 - 1 : ℕ) / 2 =
        [true, false, true, true, true, false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (10 : ZMod 6111389) ^ ((6111389 - 1 : ℕ) / 19) ≠ 1 := by
  rw [show (6111389 - 1 : ℕ) / 19 =
        [true, false, false, true, true, true, false, true, false, false, false, false, true, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (10 : ZMod 6111389) ^ ((6111389 - 1 : ℕ) / 97) ≠ 1 := by
  rw [show (6111389 - 1 : ℕ) / 97 =
        [true, true, true, true, false, true, true, false, false, false, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (10 : ZMod 6111389) ^ ((6111389 - 1 : ℕ) / 829) ≠ 1 := by
  rw [show (6111389 - 1 : ℕ) / 829 =
        [true, true, true, false, false, true, true, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 6111389 := by
  apply lucas_primality 6111389 10
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 6111389 - 1 = (2^2 * 19 * 97 * 829 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 19 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 97 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 829 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas6111389

namespace Lucas73116657997

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 73116657997) (b : Bool) : ZMod 73116657997 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 73116657997) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 73116657997) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 73116657997) ^ ((73116657997 - 1 : ℕ) / 1) = 1 := by
  rw [show (73116657997 - 1 : ℕ) / 1 =
        [true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, true, false, true, true, true, true, false, true, false, true, false, false, true, false, true, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 73116657997) ^ ((73116657997 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (73116657997 - 1 : ℕ) / 2 =
        [true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, true, false, true, true, true, true, false, true, false, true, false, false, true, false, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 73116657997) ^ ((73116657997 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (73116657997 - 1 : ℕ) / 3 =
        [true, false, true, true, false, true, false, true, true, false, false, true, false, true, true, false, false, true, false, true, false, false, false, true, true, false, true, true, true, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 73116657997) ^ ((73116657997 - 1 : ℕ) / 997) ≠ 1 := by
  rw [show (73116657997 - 1 : ℕ) / 997 =
        [true, false, false, false, true, false, true, true, true, true, true, false, false, false, false, false, true, true, true, false, true, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (5 : ZMod 73116657997) ^ ((73116657997 - 1 : ℕ) / 6111389) ≠ 1 := by
  rw [show (73116657997 - 1 : ℕ) / 6111389 =
        [true, false, true, true, true, false, true, false, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 73116657997 := by
  apply lucas_primality 73116657997 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 73116657997 - 1 = (2^2 * 3 * 997 * 6111389 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 997 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 6111389 := (Nat.prime_dvd_prime_iff_eq hr Lucas6111389.check).mp h
    subst r
    exact powerCase4

end Lucas73116657997

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1674 ≤ p) (ord : p ≤ q) (hi : q ≤ 306097)
    (he : 30 + 2331135390 * (p * q) = 3900818718720 * (p + q + 1)) : False := by
  have h1 : 130027290624 ≤ 77704513 * p := by linarith only [lo]
  have h2 : 130027290624 ≤ 77704513 * q := by linarith only [lo, ord]
  have eqn : (77704513 * p - 130027290624) * (77704513 * q - 130027290624) =
      73116657997 * 231372719675 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (77704513*p - 130027290624 + 130027290624) * (77704513*q - 130027290624 + 130027290624) =
        77704513*p*(77704513*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 73116657997 ∣ (77704513 * p - 130027290624) * (77704513 * q - 130027290624) :=
    ⟨231372719675, eqn⟩
  have none : ∀ x : ℕ, 1674 ≤ x → x ≤ 306097 → ¬ 73116657997 ∣ 77704513 * x - 130027290624 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 130027290624 ≤ 77704513 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 73116657997 * (50272429*x) = 73116657997 * (47304227978*k + 84123656189) + 11032484839 := by
      linarith only [heq]
    have le : 50272429*x ≤ 47304227978*k + 84123656189 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 73116657997 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 73116657997 le
    linarith only [hle, eq, b]
  rcases Lucas73116657997.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1674 ≤ p) (hi : p ≤ 306097)
    (small : 31 ≤ E) (big : E ≤ 1947767520102 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1951574927055) ∧ (∀ i ∈ b, i ∣ 1951574927055) := by
  by_cases h : E ≤ 1947767520102
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 1947767520102 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1947767520103 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1674 ≤ p) (lt : p < q) (hi : q ≤ 306097)
    (small : 31 ≤ E) (big : E ≤ 1951574927055 * p + 1947767520102 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1951574927055) ∧ (∀ i ∈ b, i ∣ 1951574927055) ∧ (∀ i ∈ c, i ∣ 1951574927055) := by
  by_cases low : E ≤ 1947767520102 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1951574927055 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1951574927055 * p by omega) (by omega)
    refine ⟨a, {1951574927055}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 975787463527 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 975787463527 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1951574927055) : p * i ∈ (1951574927055 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1951574927055 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1674 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1951574927055 * p * q).properDivisors, d) = 1951574927055 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1951574927055) ∧ (∀ i ∈ b, i ∣ 1951574927055) ∧ (∀ i ∈ c, i ∣ 1951574927055)) :
    Nat.Pseudoperfect (1951574927055 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (1951574927055 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1951574927055 < 1951574927055 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1951574927055 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1951574927055 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1674 ≤ p) (lt : p < q)
    (bound : 1951574927055 * p * q < 10 ^ 21) : ¬ Nat.Weird (1951574927055 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1951574927055 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1951574927055 * p * q).divisors, d) = 3900818718720 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1951574927055 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1951574927055 * p * q < ∑ d ∈ (1951574927055 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 2331135390 * (p * q) = 3900818718720 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1674 * p + 1674 * q ≤ p * q + 1674 * 1674 := by
    nlinarith only [lo, show 1674 ≤ q from lo.trans lt.le]
  have hi : q ≤ 306097 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1951574927055 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1951574927055 * p + 1947767520102 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 77704513*(p*q)) (v := 130027290624*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 265 ≤ p)
    (hd : Nat.Deficient (1951574927055 * p)) : 1674 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V53

namespace V263

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 265 ≤ p) :
    p.Coprime 9684230298405 := by
  rw [show 9684230298405 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 263^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 263 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (53) := by
    exact h 53 (by decide) (by decide)
  have c7 : p.Coprime (263^2) := by
    apply Nat.Coprime.pow_right
    exact h 263 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 9684230298405, d) = 19350410526720 := by
  have h263 : (∑ d ∈ ((263 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (263 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 9684230298405 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 263^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (263^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (53) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    sigma_prime (show Nat.Prime 53 by norm_num),
    h263]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 9684230298405 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 9684230298405) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 9684230298405 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 3228076766135 9649655126189 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3565, 6555,
    13547, 24985, 51285, 93651, 196365, 393185, 774535, 1505465, 2812785,
    5617417, 10997871, 22411545, 41050355, 85423715, 151134265, 320192769, 641127461, 944158165,
    1044797745, 1096121143, 1178847267, 1187811885, 1264755165, 1477380671, 1588881099, 1600963845, 1602023209,
    1704670005, 1923382383, 1938008865, 1964745445, 2159248673, 2454811229, 2613827341, 2648135165, 2716474137,
    2811097329, 2832474495, 3205637305, 3288363429, 4432142013, 4527456895, 4685162215, 4806069627, 5480605715,
    5894236335, 6477746019, 7364433687, 7386903355, 7841482023, 7944405495, 8010116045, 9616911915, 10796243365,
    12181421759, 12274056145, 13069136705, 13582370685, 14055486645, 16441817145, 20826301717, 22160710065, 24030348135,
    28070232749, 32388730095, 33979755433, 36544265277, 36822168435, 39207410115, 49662719479, 60907108795, 62478905151,
    84210698247, 101939266299, 104131508585, 140351163745, 148988158437, 169898777165, 182721326385, 248313597395, 312394525755,
    421053491235, 509696331495, 645615353227, 744940792185, 1936846059681, 3228076766135] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1073 ≤ p) (hi : p ≤ 96235)
    (small : 31 ≤ E) (big : E ≤ 9649655126189 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 9684230298405) ∧ (∀ i ∈ b, i ∣ 9684230298405) := by
  by_cases h : E ≤ 9649655126189
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 9649655126189 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 9649655126190 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1073 ≤ p) (lt : p < q) (hi : q ≤ 96235)
    (small : 31 ≤ E) (big : E ≤ 9684230298405 * p + 9649655126189 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 9684230298405) ∧ (∀ i ∈ b, i ∣ 9684230298405) ∧ (∀ i ∈ c, i ∣ 9684230298405) := by
  by_cases low : E ≤ 9649655126189 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 9684230298405 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 9684230298405 * p by omega) (by omega)
    refine ⟨a, {9684230298405}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 4842115149202 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 4842115149202 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 9684230298405) : p * i ∈ (9684230298405 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 9684230298405 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1073 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (9684230298405 * p * q).properDivisors, d) = 9684230298405 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 9684230298405) ∧ (∀ i ∈ b, i ∣ 9684230298405) ∧ (∀ i ∈ c, i ∣ 9684230298405)) :
    Nat.Pseudoperfect (9684230298405 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (9684230298405 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 9684230298405 < 9684230298405 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 9684230298405 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (9684230298405 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1073 ≤ p) (lt : p < q)
    (bound : 9684230298405 * p * q < 10 ^ 21) : ¬ Nat.Weird (9684230298405 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (9684230298405 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (9684230298405 * p * q).divisors, d) = 19350410526720 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 9684230298405 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 9684230298405 * p * q < ∑ d ∈ (9684230298405 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 18050070090 * (p * q) = 19350410526720 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1073 * p + 1073 * q ≤ p * q + 1073 * 1073 := by
    nlinarith only [lo, show 1073 ≤ q from lo.trans lt.le]
  have hi : q ≤ 96235 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 9684230298405 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 9684230298405 * p + 9649655126189 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 390*u = 390*v) : 31 ≤ e := by omega
    exact div (u := 46282231*(p*q)) (v := 49616437248*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 265 ≤ p)
    (hd : Nat.Deficient (9684230298405 * p)) : 1073 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V263

namespace V2809

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 265 ≤ p) :
    p.Coprime 103433471133915 := by
  rw [show 103433471133915 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 263 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 263 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (31) := by
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (53^3) := by
    apply Nat.Coprime.pow_right
    exact h 53 (by decide) (by decide)
  have c7 : p.Coprime (263) := by
    exact h 263 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 103433471133915, d) = 206744754585600 := by
  have h53 : (∑ d ∈ ((53 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (53 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 103433471133915 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 263 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53^3) (263) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31) (53^3) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 31 by norm_num),
    h53,
    sigma_prime (show Nat.Prime 263 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 103433471133915 ∧ x ≤ m

set_option maxHeartbeats 2000000 in
lemma seed : covers 31 69 := by
  intro r lo hi
  interval_cases r
  · exact ⟨{3, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
  · exact ⟨{5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{3, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 23}, by decide, by decide⟩
  · exact ⟨{13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 31}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{3, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 19}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{3, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 23}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 19, 23}, by decide, by decide⟩
  · exact ⟨{3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 13, 15, 31}, by decide, by decide⟩
  · exact ⟨{1, 5, 13, 19, 31}, by decide, by decide⟩

lemma grow {m k d : ℕ} (prev : covers m k) (large : m < d)
    (div : d ∣ 103433471133915) (gap : d + 30 ≤ k) : covers d (k + d) := by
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

def chain (last total : ℕ) (target endVal : ℕ) : List ℕ → Bool
  | [] => decide (last = target ∧ total = endVal)
  | d :: ds => decide (last < d ∧ d ∣ 103433471133915 ∧ d+30 ≤ total) &&
      chain d (total+d) target endVal ds

lemma follow {m k u v : ℕ} (ds : List ℕ) (h : covers m k)
    (ok : chain m k u v ds = true) : covers u v := by
  induction ds generalizing m k with
  | nil =>
    simp only [chain, decide_eq_true_eq] at ok
    rw [← ok.1, ← ok.2]
    exact h
  | cons d ds ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ih (grow h ok.1.1 ok.1.2.1 ok.1.2.2) ok.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma block : covers 34477823711305 103197493006712 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3565, 6555,
    13547, 24985, 51285, 93651, 196365, 393185, 774535, 1505465, 2828663,
    5806203, 11081505, 22411545, 44514223, 87688553, 149077605, 325296245, 646002955, 1213794181,
    2473478995, 4842617685, 5699755945, 6050510157, 6068970905, 6527006445, 6847631323, 6899704565, 7364433687,
    7420436985, 7635156945, 7901113065, 9671198797, 10008076549, 10084183595, 11159075535, 11707240649, 12274056145,
    12590805981, 12686553555, 13508354595, 15779324353, 16970216757, 17099267835, 17110582487, 18206912715, 20542893969,
    20699113695, 20984676635, 23062089439, 26218877347, 27917266163, 28283694595, 29013596391, 30024229647, 30252550785,
    34238156615, 35121721947, 36822168435, 47337973059, 48355993985, 50040382745, 51331747461, 58536203245, 62954029905,
    69186268317, 78656632041, 78896621765, 83751798489, 84851083785, 85552912435, 102714469845, 115310447195, 130104995137,
    131094386735, 139586330815, 145067981955, 150121148235, 175608609735, 222437572331, 236689865295, 256658737305, 299807162707,
    345931341585, 362924460119, 390314985411, 393283160205, 418758992445, 530428057097, 650524975685, 667312716993, 899421488121,
    1088773380357, 1112187861655, 1499035813535, 1591284171291, 1814622300595, 1951574927055, 2652140285485, 3336563584965, 4497107440605,
    5443866901785, 6895564742261, 7956420856455, 20686694226783, 34477823711305] seed (by decide)

namespace Lucas2519333

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2519333) (b : Bool) : ZMod 2519333 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 2519333) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 2519333) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 2519333) ^ ((2519333 - 1 : ℕ) / 1) = 1 := by
  rw [show (2519333 - 1 : ℕ) / 1 =
        [true, false, false, true, true, false, false, true, true, true, false, false, false, true, false, false, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 2519333) ^ ((2519333 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2519333 - 1 : ℕ) / 2 =
        [true, false, false, true, true, false, false, true, true, true, false, false, false, true, false, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 2519333) ^ ((2519333 - 1 : ℕ) / 17) ≠ 1 := by
  rw [show (2519333 - 1 : ℕ) / 17 =
        [true, false, false, true, false, false, false, false, true, false, true, true, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 2519333) ^ ((2519333 - 1 : ℕ) / 37049) ≠ 1 := by
  rw [show (2519333 - 1 : ℕ) / 37049 =
        [true, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2519333 := by
  apply lucas_primality 2519333 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2519333 - 1 = (2^2 * 17 * 37049 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 37049 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas2519333

namespace Lucas2735443

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2735443) (b : Bool) : ZMod 2735443 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 2735443) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 2735443) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 2735443) ^ ((2735443 - 1 : ℕ) / 1) = 1 := by
  rw [show (2735443 - 1 : ℕ) / 1 =
        [true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, true, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 2735443) ^ ((2735443 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2735443 - 1 : ℕ) / 2 =
        [true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, true, false, true, false, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 2735443) ^ ((2735443 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (2735443 - 1 : ℕ) / 3 =
        [true, true, false, true, true, true, true, false, true, false, false, true, true, true, false, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 2735443) ^ ((2735443 - 1 : ℕ) / 151969) ≠ 1 := by
  rw [show (2735443 - 1 : ℕ) / 151969 =
        [true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2735443 := by
  apply lucas_primality 2735443 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2735443 - 1 = (2 * 3^2 * 151969 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 151969 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas2735443

namespace Lucas4228177

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 4228177) (b : Bool) : ZMod 4228177 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 4228177) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 4228177) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 4228177) ^ ((4228177 - 1 : ℕ) / 1) = 1 := by
  rw [show (4228177 - 1 : ℕ) / 1 =
        [true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 4228177) ^ ((4228177 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (4228177 - 1 : ℕ) / 2 =
        [true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 4228177) ^ ((4228177 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (4228177 - 1 : ℕ) / 3 =
        [true, false, true, false, true, true, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 4228177) ^ ((4228177 - 1 : ℕ) / 59) ≠ 1 := by
  rw [show (4228177 - 1 : ℕ) / 59 =
        [true, false, false, false, true, false, true, true, true, true, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (5 : ZMod 4228177) ^ ((4228177 - 1 : ℕ) / 1493) ≠ 1 := by
  rw [show (4228177 - 1 : ℕ) / 1493 =
        [true, false, true, true, false, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 4228177 := by
  apply lucas_primality 4228177 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 4228177 - 1 = (2^4 * 3 * 59 * 1493 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 59 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 1493 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas4228177

namespace Lucas164180112911

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 164180112911) (b : Bool) : ZMod 164180112911 :=
  if b then a * a * 17 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (17 : ZMod 164180112911) ^ (l.foldl digit n) =
      l.foldl squareBit ((17 : ZMod 164180112911) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (17 : ZMod 164180112911) ^ ((164180112911 - 1 : ℕ) / 1) = 1 := by
  rw [show (164180112911 - 1 : ℕ) / 1 =
        [true, false, false, true, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (17 : ZMod 164180112911) ^ ((164180112911 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (164180112911 - 1 : ℕ) / 2 =
        [true, false, false, true, true, false, false, false, true, true, true, false, false, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, false, false, false, false, false, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (17 : ZMod 164180112911) ^ ((164180112911 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (164180112911 - 1 : ℕ) / 5 =
        [true, true, true, true, false, true, false, false, true, false, true, false, false, true, false, true, true, false, true, true, true, true, true, false, false, false, true, false, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (17 : ZMod 164180112911) ^ ((164180112911 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (164180112911 - 1 : ℕ) / 11 =
        [true, true, false, true, true, true, true, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, true, true, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (17 : ZMod 164180112911) ^ ((164180112911 - 1 : ℕ) / 353) ≠ 1 := by
  rw [show (164180112911 - 1 : ℕ) / 353 =
        [true, true, false, true, true, true, false, true, true, true, false, false, false, true, true, false, true, true, false, true, false, true, true, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (17 : ZMod 164180112911) ^ ((164180112911 - 1 : ℕ) / 4228177) ≠ 1 := by
  rw [show (164180112911 - 1 : ℕ) / 4228177 =
        [true, false, false, true, false, true, true, true, true, false, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 164180112911 := by
  apply lucas_primality 164180112911 17
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 164180112911 - 1 = (2 * 5 * 11 * 353 * 4228177 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 353 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 4228177 := (Nat.prime_dvd_prime_iff_eq hr Lucas4228177.check).mp h
    subst r
    exact powerCase5

end Lucas164180112911

namespace Lucas47520728012262214655811979

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 47520728012262214655811979) (b : Bool) : ZMod 47520728012262214655811979 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 47520728012262214655811979) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 47520728012262214655811979) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 47520728012262214655811979) ^ ((47520728012262214655811979 - 1 : ℕ) / 1) = 1 := by
  rw [show (47520728012262214655811979 - 1 : ℕ) / 1 =
        [true, false, false, true, true, true, false, true, false, false, true, true, true, false, true, true, true, false, false, true, true, true, true, true, false, true, false, false, true, true, true, true, false, true, false, false, true, true, true, false, true, true, true, false, false, false, true, true, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 47520728012262214655811979) ^ ((47520728012262214655811979 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (47520728012262214655811979 - 1 : ℕ) / 2 =
        [true, false, false, true, true, true, false, true, false, false, true, true, true, false, true, true, true, false, false, true, true, true, true, true, false, true, false, false, true, true, true, true, false, true, false, false, true, true, true, false, true, true, true, false, false, false, true, true, false, true, true, true, false, false, false, false, false, true, true, true, false, true, false, false, false, true, true, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 47520728012262214655811979) ^ ((47520728012262214655811979 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (47520728012262214655811979 - 1 : ℕ) / 3 =
        [true, true, false, true, false, false, false, true, true, false, true, false, false, true, false, false, true, true, false, true, false, true, false, false, false, true, true, false, true, false, false, true, true, false, true, true, true, true, true, false, true, false, false, false, false, true, false, false, true, false, false, true, false, true, false, true, true, true, true, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 47520728012262214655811979) ^ ((47520728012262214655811979 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (47520728012262214655811979 - 1 : ℕ) / 7 =
        [true, false, true, true, false, false, true, true, true, false, true, true, false, false, false, true, true, true, false, true, true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, false, false, true, false, true, false, true, true, false, true, true, true, false, true, true, true, false, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 47520728012262214655811979) ^ ((47520728012262214655811979 - 1 : ℕ) / 2519333) ≠ 1 := by
  rw [show (47520728012262214655811979 - 1 : ℕ) / 2519333 =
        [true, false, false, false, false, false, true, false, true, true, true, false, false, false, true, false, false, true, true, false, false, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, false, false, false, true, false, true, false, false, false, false, false, true, true, true, true, true, false, false, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (3 : ZMod 47520728012262214655811979) ^ ((47520728012262214655811979 - 1 : ℕ) / 2735443) ≠ 1 := by
  rw [show (47520728012262214655811979 - 1 : ℕ) / 2735443 =
        [true, true, true, true, false, false, false, true, false, false, false, true, false, true, true, false, true, false, false, false, true, false, false, true, true, false, false, false, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, false, false, false, false, true, false, false, true, true, true, true, false, true, false, false, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (3 : ZMod 47520728012262214655811979) ^ ((47520728012262214655811979 - 1 : ℕ) / 164180112911) ≠ 1 := by
  rw [show (47520728012262214655811979 - 1 : ℕ) / 164180112911 =
        [true, false, false, false, false, false, true, true, true, false, false, true, true, true, true, true, true, false, false, false, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 47520728012262214655811979 := by
  apply lucas_primality 47520728012262214655811979 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 47520728012262214655811979 - 1 = (2 * 3 * 7 * 2519333 * 2735443 * 164180112911 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 2519333 := (Nat.prime_dvd_prime_iff_eq hr Lucas2519333.check).mp h
    subst r
    exact powerCase4
  · have eq : r = 2735443 := (Nat.prime_dvd_prime_iff_eq hr Lucas2735443.check).mp h
    subst r
    exact powerCase5
  · have eq : r = 164180112911 := (Nat.prime_dvd_prime_iff_eq hr Lucas164180112911.check).mp h
    subst r
    exact powerCase6

end Lucas47520728012262214655811979

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1693 ≤ p) (ord : p ≤ q) (hi : q ≤ 5710)
    (he : 30 + 122187682230 * (p * q) = 206744754585600 * (p + q + 1)) : False := by
  have h1 : 6891491819520 ≤ 4072922741 * p := by linarith only [lo]
  have h2 : 6891491819520 ≤ 4072922741 * q := by linarith only [lo, ord]
  have eqn : (4072922741 * p - 6891491819520) * (4072922741 * q - 6891491819520) =
      47520728012262214655811979 * 1 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (4072922741*p - 6891491819520 + 6891491819520) * (4072922741*q - 6891491819520 + 6891491819520) =
        4072922741*p*(4072922741*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 47520728012262214655811979 ∣ (4072922741 * p - 6891491819520) * (4072922741 * q - 6891491819520) :=
    ⟨1, eqn⟩
  have none : ∀ x : ℕ, 1693 ≤ x → x ≤ 5710 → ¬ 47520728012262214655811979 ∣ 4072922741 * x - 6891491819520 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 4072922741 * x - 6891491819520 < 47520728012262214655811979 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas47520728012262214655811979.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1693 ≤ p) (hi : p ≤ 5710)
    (small : 31 ≤ E) (big : E ≤ 103197493006712 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 103433471133915) ∧ (∀ i ∈ b, i ∣ 103433471133915) := by
  by_cases h : E ≤ 103197493006712
  · obtain ⟨a, ha, da⟩ := block E small h
    exact ⟨a, ∅, by simp [ha], fun i h => (da i h).1, by simp⟩
  let k := (E - 31) / p
  let r := (E - 31) % p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have eqn : r + p * k = E - 31 := Nat.mod_add_div _ _
  have lk : 31 ≤ k := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show k ≤ 30 by omega)
    omega
  have uk : k ≤ 103197493006712 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 103197493006713 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1693 ≤ p) (lt : p < q) (hi : q ≤ 5710)
    (small : 31 ≤ E) (big : E ≤ 103433471133915 * p + 103197493006712 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 103433471133915) ∧ (∀ i ∈ b, i ∣ 103433471133915) ∧ (∀ i ∈ c, i ∣ 103433471133915) := by
  by_cases low : E ≤ 103197493006712 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 103433471133915 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 103433471133915 * p by omega) (by omega)
    refine ⟨a, {103433471133915}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 51716735566957 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 51716735566957 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 103433471133915) : p * i ∈ (103433471133915 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 103433471133915 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1693 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (103433471133915 * p * q).properDivisors, d) = 103433471133915 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 103433471133915) ∧ (∀ i ∈ b, i ∣ 103433471133915) ∧ (∀ i ∈ c, i ∣ 103433471133915)) :
    Nat.Pseudoperfect (103433471133915 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (103433471133915 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 103433471133915 < 103433471133915 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 103433471133915 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (103433471133915 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1693 ≤ p) (lt : p < q)
    (bound : 103433471133915 * p * q < 10 ^ 21) : ¬ Nat.Weird (103433471133915 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (103433471133915 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (103433471133915 * p * q).divisors, d) = 206744754585600 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 103433471133915 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 103433471133915 * p * q < ∑ d ∈ (103433471133915 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 122187682230 * (p * q) = 206744754585600 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1693 * p + 1693 * q ≤ p * q + 1693 * 1693 := by
    nlinarith only [lo, show 1693 ≤ q from lo.trans lt.le]
  have hi : q ≤ 5710 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 103433471133915 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 103433471133915 * p + 103197493006712 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 4072922741*(p*q)) (v := 6891491819520*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 265 ≤ p)
    (hd : Nat.Deficient (103433471133915 * p)) : 1693 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V2809

-- A repeated tail factor r satisfies 1056 ≤ r ≤ 5071.
-- For excess 30 the coefficient of the other prime would divide
-- the constant term. These are exact natural number remainders.
def num (r : ℕ) := 73574645760 * (1+r+r^2)
def test (r : ℕ) := decide (¬ 2*36822168435*r^2 - num r ∣ num r - 30)

def testRange (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => testRange a n && test (a+n)

lemma checked {a r n : ℕ} (ok : testRange a n = true) (lo : a ≤ r)
    (hi : r < a+n) : test r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [testRange, Bool.and_eq_true] at ok
    by_cases h : r = a+n
    · rw [h]
      exact ok.2
    exact ih ok.1 (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
lemma remainder {r : ℕ} (lo : 1056 ≤ r) (hi : r ≤ 5071) : test r = true := by
  by_cases h0 : r < 1306
  · exact checked (a := 1056) (n := 250) (by decide) (by omega) (by omega)
  by_cases h1 : r < 1556
  · exact checked (a := 1306) (n := 250) (by decide) (by omega) (by omega)
  by_cases h2 : r < 1806
  · exact checked (a := 1556) (n := 250) (by decide) (by omega) (by omega)
  by_cases h3 : r < 2056
  · exact checked (a := 1806) (n := 250) (by decide) (by omega) (by omega)
  by_cases h4 : r < 2306
  · exact checked (a := 2056) (n := 250) (by decide) (by omega) (by omega)
  by_cases h5 : r < 2556
  · exact checked (a := 2306) (n := 250) (by decide) (by omega) (by omega)
  by_cases h6 : r < 2806
  · exact checked (a := 2556) (n := 250) (by decide) (by omega) (by omega)
  by_cases h7 : r < 3056
  · exact checked (a := 2806) (n := 250) (by decide) (by omega) (by omega)
  by_cases h8 : r < 3306
  · exact checked (a := 3056) (n := 250) (by decide) (by omega) (by omega)
  by_cases h9 : r < 3556
  · exact checked (a := 3306) (n := 250) (by decide) (by omega) (by omega)
  by_cases h10 : r < 3806
  · exact checked (a := 3556) (n := 250) (by decide) (by omega) (by omega)
  by_cases h11 : r < 4056
  · exact checked (a := 3806) (n := 250) (by decide) (by omega) (by omega)
  by_cases h12 : r < 4306
  · exact checked (a := 4056) (n := 250) (by decide) (by omega) (by omega)
  by_cases h13 : r < 4556
  · exact checked (a := 4306) (n := 250) (by decide) (by omega) (by omega)
  by_cases h14 : r < 4806
  · exact checked (a := 4556) (n := 250) (by decide) (by omega) (by omega)
  by_cases h15 : r < 5056
  · exact checked (a := 4806) (n := 250) (by decide) (by omega) (by omega)
  exact checked (a := 5056) (n := 16) (by decide) (by omega) (by omega)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 1056 ≤ r)
    (hex : (∑ d ∈ (36822168435 * r^2 * s).properDivisors, d) = 36822168435 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 36822168435) ∧ (∀ i ∈ b, i ∣ 36822168435)) :
    Nat.Pseudoperfect (36822168435 * r^2 * s) := by
  have pp := hr.pos
  have pq := hs.pos
  obtain ⟨a, b, hsum, da, db⟩ := ha
  let u := b.image (fun i => r^2 * i)
  have np := hr.coprime_iff_not_dvd.mp (V1.base_coprime hr (by omega))
  have du : Disjoint a u := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact np (dvd_trans (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0))
      (dvd_mul_right _ _)) (da _ hi))
  have sub : a ∪ u ⊆ (36822168435 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 36822168435 * r^2 := by
      rcases Finset.mem_union.mp hi with ha | hu
      · exact dvd_trans (da _ ha) (dvd_mul_right _ _)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      rw [mul_comm (r^2) j]
      exact Nat.mul_dvd_mul (db _ hj) (dvd_refl _)
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_trans dvd (dvd_mul_right _ _), lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hs.one_lt)⟩
  have tot : (∑ i ∈ a ∪ u, i) = E := by
    rw [Finset.sum_union du]
    unfold u
    rw [Finset.sum_image, ← Finset.mul_sum]
    · exact hsum
    intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < r^2) eq
  refine ⟨by positivity, (36822168435 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 1056 ≤ r) (ls : 1056 ≤ s)
    (cap : 36822168435 * r^2 * s < 10^21)
    (hw : Nat.Weird (36822168435 * r^2 * s))
    (proper : ∀ d ∈ (36822168435 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 1056^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 25717379 := by
    have h := Nat.mul_le_mul_left (36822168435 * r^2) ls
    linarith only [h, cap]
  have limit : r ≤ 5071 := by
    by_contra! bad
    have h := Nat.pow_le_pow_left (show 5072 ≤ r by omega) 2
    linarith only [upper, h]
  have high : s ≤ 24353 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 36822168435 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (36822168435 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 36822168435 * r^2 * s = 36822168435 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 36822168435 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (36822168435 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 36822168435 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 36822168435 * r^2 * s < ∑ d ∈ (36822168435 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*36822168435*r^2*s = num r * (s+1) := by linarith only [sig]
  have low : E ≠ 30 := by
    intro eq
    have ok := remainder lo limit
    unfold test at ok
    rw [decide_eq_true_eq] at ok
    apply ok
    have big : 30 ≤ num r := by unfold num; linarith only [Nat.zero_le r, Nat.zero_le (r^2)]
    have hh : num r < 2*36822168435*r^2 := by
      by_contra! le
      linarith only [he, eq, big, Nat.mul_le_mul_right s le, show 30 < num r by
        unfold num; linarith only [Nat.zero_le r, Nat.zero_le (r^2)]]
    refine ⟨s, ?_⟩
    have h1 := Nat.sub_add_cancel big
    have h3 := congrArg (fun x : ℕ => x * s) (Nat.sub_add_cancel hh.le)
    dsimp at h3
    linarith only [he, eq, h1, h3]
  unfold num at he
  have hmin : 31 ≤ E := by
    have aux {e x y : ℕ} (p : 0 < e) (n : e ≠ 30) (h : e + 30*x = 30*y) : 31 ≤ e := by omega
    exact aux (x := 2454811229 * r^2*s) (y := 2452488192 * (1+r+r^2)*(s+1))
      hpos low (by linarith only [he])
  have hmax : E ≤ 36733519230 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 36822168435)
    (ineq : 2 * (36822168435 * r) * (r + 1) ≤ 73574645760 * (1 + r + r^2)) :
    ¬ Nat.Deficient (36822168435 * r) := by
  intro hd
  have small := small_sum hd
  have full := V1.sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 36822168435 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient263

set_option maxHeartbeats 12000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (263, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 265) ∧ ys.length = 2 →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < 10 ^ 21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro xs ys ⟨s0, htail, hlen⟩ _ n hlt hw hproper
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : 1 ≤ e0 := h0.2.2.1
  subst x0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 5 := h1.2.1.symm
  have he1 : 1 ≤ e1 := h1.2.2.1
  subst x1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 13 := h2.2.1.symm
  have he2 : 1 ≤ e2 := h2.2.2.1
  subst x2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 19 := h3.2.1.symm
  have he3 : 1 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 23 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 31 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_cons_left_iff.mp s6 with ⟨⟨x6, e6⟩, xs6, h6, s7, rfl⟩
  have hx6 : x6 = 53 := h6.2.1.symm
  have he6 : 1 ≤ e6 := h6.2.2.1
  subst x6
  rcases List.forall₂_cons_left_iff.mp s7 with ⟨⟨x7, e7⟩, xs7, h7, s8, rfl⟩
  have hx7 : x7 = 263 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 36822168435 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^a * q^b := by
    rw [show 36822168435 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 263 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 263 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (36822168435 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 36822168435 * p by positivity)
  have strong := Deficient263.V1.cutoff hp lo hd
  have one3 : e3 = 1 := by
    by_contra bad
    have hv : 36822168435 * 19 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^a * q^b := by
      rw [show 36822168435 * 19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 263 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 (show 2 ≤ e3 by omega))) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 263 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 36822168435 * 19 < 36822168435 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 36822168435 strong) (show 1056 ≤ q by omega)
      omega
    exact Deficient263.no_extra (r := 19) (m := 1938008865) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 36822168435 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^a * q^b := by
      rw [show 36822168435 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 263 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 263 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 36822168435 * 23 < 36822168435 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 36822168435 strong) (show 1056 ≤ q by omega)
      omega
    exact Deficient263.no_extra (r := 23) (m := 1600963845) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one5 : e5 = 1 := by
    by_contra bad
    have hv : 36822168435 * 31 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^a * q^b := by
      rw [show 36822168435 * 31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 263 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 53 he6)) (pow_dvd_pow 263 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 36822168435 * 31 < 36822168435 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 36822168435 strong) (show 1056 ≤ q by omega)
      omega
    exact Deficient263.no_extra (r := 31) (m := 1187811885) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have cut6 : 2 ≤ e6 → 1674 ≤ p := by
    intro large
    have hv : 1951574927055 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^a * q^b := by
      rw [show 1951574927055 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 263 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 (show 2 ≤ e6 by omega))) (pow_dvd_pow 263 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient263.V53.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 1951574927055 * p by positivity)
  have cut7 : 2 ≤ e7 → 1073 ≤ p := by
    intro large
    have hv : 9684230298405 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^a * q^b := by
      rw [show 9684230298405 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 263^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 263 (show 2 ≤ e7 by omega))) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient263.V263.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 9684230298405 * p by positivity)
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  have cut8 : 3 ≤ e6 → 1693 ≤ p := by
    intro large
    have hv : 103433471133915 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 263^e7 * p^a * q^b := by
      rw [show 103433471133915 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 263 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 (show 3 ≤ e6 by omega))) (pow_dvd_pow 263 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient263.V2809.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 103433471133915 * p by positivity)
  rw [one0, one1, one2, one3, one4, one5, pow_one, pow_one, pow_one, pow_one,
    pow_one, pow_one] at hlt hw hproper
  have high : 1056 ≤ q := by omega
  have suffix : (a = 1 ∧ b = 1) ∨
      (e6 = 1 ∧ e7 = 1 ∧ ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2))) := by
    have bad1131 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 3 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 3).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 263) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1122 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 263) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1113 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 3 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 3).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 263) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad2121 : ¬ (2 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 263) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad2112 : ¬ (2 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 263) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1221 : ¬ (1 ≤ e6 ∧ 2 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 263) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1212 : ¬ (1 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 263) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    omega
  rcases suffix with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [pow_one, pow_one] at hlt hw
    have bad41 : ¬ (4 ≤ e6 ∧ 1 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut6 (by omega)
      have hq' : 1674 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 263) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad13 : ¬ (1 ≤ e6 ∧ 3 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut7 (by omega)
      have hq' : 1073 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 263) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad22 : ¬ (2 ≤ e6 ∧ 2 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut6 (by omega)
      have hq' : 1674 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 263) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have cases : (e6 = 1 ∧ e7 = 1) ∨ (e6 = 2 ∧ e7 = 1) ∨ (e6 = 3 ∧ e7 = 1) ∨
        (e6 = 1 ∧ e7 = 2) := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Deficient263.V1.two_primes hp hq strong (by omega) hlt hw
    · exact Deficient263.V53.two_primes hp hq (cut6 le_rfl) (by omega) hlt hw
    · exact Deficient263.V2809.two_primes hp hq (cut8 le_rfl) (by omega) hlt hw
    · exact Deficient263.V263.two_primes hp hq (cut7 le_rfl) (by omega) hlt hw
  · rw [pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient263.square_tail hp hq (by omega) strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient263.square_tail hq hp (by omega) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  exact close_case
