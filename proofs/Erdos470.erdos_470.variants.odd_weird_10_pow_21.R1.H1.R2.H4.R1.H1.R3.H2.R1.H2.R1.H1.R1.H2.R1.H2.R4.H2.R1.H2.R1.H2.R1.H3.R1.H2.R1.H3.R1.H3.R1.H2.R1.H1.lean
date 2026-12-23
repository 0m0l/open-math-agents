import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends my three-block proof in PR 271708. Deficiency forces the
-- last two primes to occur just once, by a sharp cubic inequality.
-- Only the base and two one-square variants can occur. Each has a
-- finite interval certificate and a separate small-excess check.

namespace Deficient239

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 241 ≤ p) :
    p.Coprime 33461970555 := by
  rw [show 33461970555 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 239 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 239 → p.Coprime k := by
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
  have c7 : p.Coprime (239) := by
    exact h 239 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 33461970555, d) = 66886041600 := by
  rw [show 33461970555 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 239 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (239) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 239 by norm_num)]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 33461970555 ∧ x ≤ m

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
    (div : d ∣ 33461970555) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 33461970555 ∧ d+30 ≤ total) &&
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
lemma block : covers 11153990185 33417787490 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3585, 6555,
    13623, 24645, 47541, 96317, 190005, 320385, 347415, 357305, 392677,
    405821, 422313, 468255, 481585, 491257, 494013, 511221, 522215, 528333,
    566835, 703855, 717991, 722019, 823355, 852035, 874023, 880555, 885495,
    903279, 1071915, 1178031, 1203365, 1217463, 1357759, 1444755, 1456705, 1473771,
    1505465, 1566645, 1830023, 1963385, 2029105, 2111565, 2153973, 2215291, 2456285,
    2470065, 2556105, 2641665, 3128749, 3237733, 3589955, 3610095, 3787433, 4073277,
    4370115, 4516395, 5104801, 5490069, 5535479, 5890155, 6087315, 6645873, 6788795,
    7368855, 7460863, 9031571, 9150115, 9333883, 9386247, 9713199, 10769865, 11076455,
    11362299, 15314403, 15643745, 16188665, 16606437, 18937165, 20366385, 22382589, 25524005,
    27094713, 27450345, 27677395, 28001649, 33229365, 37304315, 42090529, 45157855, 46669415,
    46931235, 48565995, 56811495, 71961227, 76572015, 83032185, 96991219, 111912945, 117410423,
    126271587, 135473565, 140008245, 171599849, 210452645, 215883681, 290973657, 352231269, 359806135,
    484956095, 514799547, 587052115, 631357935, 857999245, 1079418405, 1454868285, 1761156345, 2230798037,
    2573997735, 6692394111, 11153990185] seed (by decide)

namespace Lucas21863531

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 21863531) (b : Bool) : ZMod 21863531 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 21863531) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 21863531) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 21863531) ^ ((21863531 - 1 : ℕ) / 1) = 1 := by
  rw [show (21863531 - 1 : ℕ) / 1 =
        [true, false, true, false, false, true, true, false, true, true, false, false, true, true, true, false, false, false, true, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 21863531) ^ ((21863531 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (21863531 - 1 : ℕ) / 2 =
        [true, false, true, false, false, true, true, false, true, true, false, false, true, true, true, false, false, false, true, true, false, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 21863531) ^ ((21863531 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (21863531 - 1 : ℕ) / 5 =
        [true, false, false, false, false, true, false, true, false, true, true, true, false, false, false, true, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 21863531) ^ ((21863531 - 1 : ℕ) / 13) ≠ 1 := by
  rw [show (21863531 - 1 : ℕ) / 13 =
        [true, true, false, false, true, true, false, true, false, true, false, false, true, true, false, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 21863531) ^ ((21863531 - 1 : ℕ) / 17) ≠ 1 := by
  rw [show (21863531 - 1 : ℕ) / 17 =
        [true, false, false, true, true, true, false, false, true, true, true, true, true, true, true, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 21863531) ^ ((21863531 - 1 : ℕ) / 761) ≠ 1 := by
  rw [show (21863531 - 1 : ℕ) / 761 =
        [true, true, true, false, false, false, false, false, false, true, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 21863531 := by
  apply lucas_primality 21863531 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 21863531 - 1 = (2 * 5 * 13^2 * 17 * 761 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 13 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase3
  · have eq : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 761 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas21863531

namespace Lucas43727063

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 43727063) (b : Bool) : ZMod 43727063 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 43727063) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 43727063) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 43727063) ^ ((43727063 - 1 : ℕ) / 1) = 1 := by
  rw [show (43727063 - 1 : ℕ) / 1 =
        [true, false, true, false, false, true, true, false, true, true, false, false, true, true, true, false, false, false, true, true, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 43727063) ^ ((43727063 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (43727063 - 1 : ℕ) / 2 =
        [true, false, true, false, false, true, true, false, true, true, false, false, true, true, true, false, false, false, true, true, false, true, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 43727063) ^ ((43727063 - 1 : ℕ) / 21863531) ≠ 1 := by
  rw [show (43727063 - 1 : ℕ) / 21863531 =
        [true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 43727063 := by
  apply lucas_primality 43727063 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 43727063 - 1 = (2 * 21863531 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with h | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 21863531 := (Nat.prime_dvd_prime_iff_eq hr Lucas21863531.check).mp h
    subst r
    exact powerCase2

end Lucas43727063

namespace Lucas3235802663

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 3235802663) (b : Bool) : ZMod 3235802663 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 3235802663) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 3235802663) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 3235802663) ^ ((3235802663 - 1 : ℕ) / 1) = 1 := by
  rw [show (3235802663 - 1 : ℕ) / 1 =
        [true, true, false, false, false, false, false, false, true, true, false, true, true, true, true, false, false, true, true, false, true, true, true, false, false, false, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 3235802663) ^ ((3235802663 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (3235802663 - 1 : ℕ) / 2 =
        [true, true, false, false, false, false, false, false, true, true, false, true, true, true, true, false, false, true, true, false, true, true, true, false, false, false, true, false, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 3235802663) ^ ((3235802663 - 1 : ℕ) / 37) ≠ 1 := by
  rw [show (3235802663 - 1 : ℕ) / 37 =
        [true, false, true, false, false, true, true, false, true, true, false, false, true, true, true, false, false, false, true, true, false, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 3235802663) ^ ((3235802663 - 1 : ℕ) / 43727063) ≠ 1 := by
  rw [show (3235802663 - 1 : ℕ) / 43727063 =
        [true, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 3235802663 := by
  apply lucas_primality 3235802663 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 3235802663 - 1 = (2 * 37 * 43727063 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 37 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 43727063 := (Nat.prime_dvd_prime_iff_eq hr Lucas43727063.check).mp h
    subst r
    exact powerCase3

end Lucas3235802663

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1765 ≤ p) (ord : p ≤ q) (hi : q ≤ 16931825)
    (he : 30 + 37899510 * (p * q) = 66886041600 * (p + q + 1)) : False := by
  have h1 : 2229534720 ≤ 1263317 * p := by linarith only [lo]
  have h2 : 2229534720 ≤ 1263317 * q := by linarith only [lo, ord]
  have eqn : (1263317 * p - 2229534720) * (1263317 * q - 2229534720) =
      3235802663 * 1537065821 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (1263317*p - 2229534720 + 2229534720) * (1263317*q - 2229534720 + 2229534720) =
        1263317*p*(1263317*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 3235802663 ∣ (1263317 * p - 2229534720) * (1263317 * q - 2229534720) :=
    ⟨1537065821, eqn⟩
  have none : ∀ x : ℕ, 1765 ≤ x → x ≤ 16931825 → ¬ 3235802663 ∣ 1263317 * x - 2229534720 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 2229534720 ≤ 1263317 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 3235802663 * (943142*x) = 3235802663 * (2415720991*k + 1664481547) + 970347859 := by
      linarith only [heq]
    have le : 943142*x ≤ 2415720991*k + 1664481547 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 3235802663 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 3235802663 le
    linarith only [hle, eq, b]
  rcases Lucas3235802663.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1765 ≤ p) (hi : p ≤ 16931825)
    (small : 31 ≤ E) (big : E ≤ 33417787490 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 33461970555) ∧ (∀ i ∈ b, i ∣ 33461970555) := by
  by_cases h : E ≤ 33417787490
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
  have uk : k ≤ 33417787490 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 33417787491 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1765 ≤ p) (lt : p < q) (hi : q ≤ 16931825)
    (small : 31 ≤ E) (big : E ≤ 33461970555 * p + 33417787490 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 33461970555) ∧ (∀ i ∈ b, i ∣ 33461970555) ∧ (∀ i ∈ c, i ∣ 33461970555) := by
  by_cases low : E ≤ 33417787490 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 33461970555 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 33461970555 * p by omega) (by omega)
    refine ⟨a, {33461970555}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 16730985277 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 16730985277 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 33461970555) : p * i ∈ (33461970555 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 33461970555 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1765 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (33461970555 * p * q).properDivisors, d) = 33461970555 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 33461970555) ∧ (∀ i ∈ b, i ∣ 33461970555) ∧ (∀ i ∈ c, i ∣ 33461970555)) :
    Nat.Pseudoperfect (33461970555 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (33461970555 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 33461970555 < 33461970555 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 33461970555 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (33461970555 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1765 ≤ p) (lt : p < q)
    (bound : 33461970555 * p * q < 10 ^ 21) : ¬ Nat.Weird (33461970555 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (33461970555 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (33461970555 * p * q).divisors, d) = 66886041600 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 33461970555 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 33461970555 * p * q < ∑ d ∈ (33461970555 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 37899510 * (p * q) = 66886041600 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1765 * p + 1765 * q ≤ p * q + 1765 * 1765 := by
    nlinarith only [lo, show 1765 ≤ q from lo.trans lt.le]
  have hi : q ≤ 16931825 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 33461970555 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 33461970555 * p + 33417787490 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 1263317*(p*q)) (v := 2229534720*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 241 ≤ p)
    (hd : Nat.Deficient (33461970555 * p)) : 1765 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V53

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 241 ≤ p) :
    p.Coprime 1773484439415 := by
  rw [show 1773484439415 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 239 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 239 → p.Coprime k := by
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
  have c7 : p.Coprime (239) := by
    exact h 239 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1773484439415, d) = 3546198835200 := by
  have h53 : (∑ d ∈ ((53 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (53 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1773484439415 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 239 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53^2) (239) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 239 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1773484439415 ∧ x ≤ m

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
    (div : d ∣ 1773484439415) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 1773484439415 ∧ d+30 ≤ total) &&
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
lemma block : covers 591161479805 1772116013432 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3585, 6555,
    13623, 24645, 47541, 96317, 193821, 357305, 722019, 1456705, 2641665,
    5535479, 11076455, 21508513, 26036621, 26182689, 27094713, 27450345, 27677395, 28001649,
    30042255, 33229365, 37304315, 38053523, 38267007, 42090529, 43637815, 45157855, 46323219,
    46669415, 46931235, 47873787, 48565995, 56811495, 62435643, 63778345, 64525539, 71961227,
    76572015, 77205365, 78109863, 79789645, 83032185, 96991219, 104059405, 107542565, 111912945,
    114160569, 117410423, 126271587, 130183105, 130913445, 135473565, 140008245, 165823697, 171599849,
    190267615, 191335035, 200733949, 210452645, 215883681, 231616095, 239368935, 270554453, 290973657,
    293380387, 312178215, 322627695, 352231269, 359806135, 390549315, 395425739, 478673263, 484956095,
    494695799, 497471091, 514799547, 570802845, 587052115, 602201847, 631357935, 811663359, 829118485,
    857999245, 880141161, 1003669745, 1079418405, 1186277217, 1352772265, 1436019789, 1454868285, 1466901935,
    1484087397, 1761156345, 1977128695, 2230798037, 2393366315, 2473478995, 2487355455, 2573997735, 3011009235,
    3813945031, 4058316795, 4400705805, 5140534607, 5931386085, 6222752419, 6692394111, 7180098945, 7420436985,
    9094791997, 11153990185, 11441835093, 15421603821, 18668257257, 19069725155, 25702673035, 27284375991, 31113762095,
    33461970555, 45473959985, 57209175465, 77108019105, 93341286285, 118232295961, 136421879955, 354696887883, 591161479805] seed (by decide)

namespace Lucas8640559

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 8640559) (b : Bool) : ZMod 8640559 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 8640559) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 8640559) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 8640559) ^ ((8640559 - 1 : ℕ) / 1) = 1 := by
  rw [show (8640559 - 1 : ℕ) / 1 =
        [true, false, false, false, false, false, true, true, true, true, false, true, true, false, false, false, false, false, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 8640559) ^ ((8640559 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (8640559 - 1 : ℕ) / 2 =
        [true, false, false, false, false, false, true, true, true, true, false, true, true, false, false, false, false, false, true, false, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 8640559) ^ ((8640559 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (8640559 - 1 : ℕ) / 3 =
        [true, false, true, false, true, true, true, true, true, true, false, false, true, false, true, false, true, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 8640559) ^ ((8640559 - 1 : ℕ) / 71) ≠ 1 := by
  rw [show (8640559 - 1 : ℕ) / 71 =
        [true, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 8640559) ^ ((8640559 - 1 : ℕ) / 6761) ≠ 1 := by
  rw [show (8640559 - 1 : ℕ) / 6761 =
        [true, false, false, true, true, true, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 8640559 := by
  apply lucas_primality 8640559 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 8640559 - 1 = (2 * 3^2 * 71 * 6761 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 71 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 6761 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas8640559

namespace Lucas1244240497

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 1244240497) (b : Bool) : ZMod 1244240497 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 1244240497) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 1244240497) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 1244240497) ^ ((1244240497 - 1 : ℕ) / 1) = 1 := by
  rw [show (1244240497 - 1 : ℕ) / 1 =
        [true, false, false, true, false, true, false, false, false, true, false, true, false, false, true, true, false, false, true, true, false, true, false, false, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 1244240497) ^ ((1244240497 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (1244240497 - 1 : ℕ) / 2 =
        [true, false, false, true, false, true, false, false, false, true, false, true, false, false, true, true, false, false, true, true, false, true, false, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 1244240497) ^ ((1244240497 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (1244240497 - 1 : ℕ) / 3 =
        [true, true, false, false, false, true, false, true, true, true, false, false, false, true, false, false, false, true, false, false, false, true, true, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 1244240497) ^ ((1244240497 - 1 : ℕ) / 8640559) ≠ 1 := by
  rw [show (1244240497 - 1 : ℕ) / 8640559 =
        [true, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 1244240497 := by
  apply lucas_primality 1244240497 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 1244240497 - 1 = (2^4 * 3^2 * 8640559 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 8640559 := (Nat.prime_dvd_prime_iff_eq hr Lucas8640559.check).mp h
    subst r
    exact powerCase3

end Lucas1244240497

namespace Lucas2127544680671431951

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2127544680671431951) (b : Bool) : ZMod 2127544680671431951 :=
  if b then a * a * 6 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (6 : ZMod 2127544680671431951) ^ (l.foldl digit n) =
      l.foldl squareBit ((6 : ZMod 2127544680671431951) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (6 : ZMod 2127544680671431951) ^ ((2127544680671431951 - 1 : ℕ) / 1) = 1 := by
  rw [show (2127544680671431951 - 1 : ℕ) / 1 =
        [true, true, true, false, true, true, false, false, false, false, true, true, false, true, false, false, false, true, true, true, false, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, true, false, false, true, true, false, false, false, true, false, true, false, false, true, true, false, true, false, false, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (6 : ZMod 2127544680671431951) ^ ((2127544680671431951 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2127544680671431951 - 1 : ℕ) / 2 =
        [true, true, true, false, true, true, false, false, false, false, true, true, false, true, false, false, false, true, true, true, false, true, false, false, true, true, true, false, true, false, true, true, false, false, true, true, true, false, false, true, true, false, false, false, true, false, true, false, false, true, true, false, true, false, false, false, false, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (6 : ZMod 2127544680671431951) ^ ((2127544680671431951 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (2127544680671431951 - 1 : ℕ) / 3 =
        [true, false, false, true, true, true, false, true, false, true, true, true, true, false, false, false, false, true, false, false, true, true, false, true, true, true, true, true, false, false, true, false, false, false, true, false, false, true, true, false, false, true, false, true, true, true, false, false, false, true, false, false, false, true, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (6 : ZMod 2127544680671431951) ^ ((2127544680671431951 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (2127544680671431951 - 1 : ℕ) / 5 =
        [true, false, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, false, false, false, false, true, true, true, true, true, false, true, true, true, true, false, true, true, false, false, false, false, true, false, false, true, true, true, false, true, true, true, false, false, false, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (6 : ZMod 2127544680671431951) ^ ((2127544680671431951 - 1 : ℕ) / 43) ≠ 1 := by
  rw [show (2127544680671431951 - 1 : ℕ) / 43 =
        [true, false, true, false, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, false, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (6 : ZMod 2127544680671431951) ^ ((2127544680671431951 - 1 : ℕ) / 353) ≠ 1 := by
  rw [show (2127544680671431951 - 1 : ℕ) / 353 =
        [true, false, true, false, true, false, true, true, false, true, false, false, true, true, false, false, false, true, true, true, true, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, true, true, true, false, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (6 : ZMod 2127544680671431951) ^ ((2127544680671431951 - 1 : ℕ) / 751) ≠ 1 := by
  rw [show (2127544680671431951 - 1 : ℕ) / 751 =
        [true, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, true, true, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase7 :
    (6 : ZMod 2127544680671431951) ^ ((2127544680671431951 - 1 : ℕ) / 1244240497) ≠ 1 := by
  rw [show (2127544680671431951 - 1 : ℕ) / 1244240497 =
        [true, true, false, false, true, false, true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, false, false, true, true, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2127544680671431951 := by
  apply lucas_primality 2127544680671431951 6
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2127544680671431951 - 1 = (2 * 3 * 5^2 * 43 * 353 * 751 * 1244240497 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((((h | h) | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase3
  · have eq : r = 43 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 353 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 751 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6
  · have eq : r = 1244240497 := (Nat.prime_dvd_prime_iff_eq hr Lucas1244240497.check).mp h
    subst r
    exact powerCase7

end Lucas2127544680671431951

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 4606 ≤ p) (ord : p ≤ q) (hi : q ≤ 122418)
    (he : 30 + 770043630 * (p * q) = 3546198835200 * (p + q + 1)) : False := by
  have h1 : 118206627840 ≤ 25668121 * p := by linarith only [lo]
  have h2 : 118206627840 ≤ 25668121 * q := by linarith only [lo, ord]
  have eqn : (25668121 * p - 118206627840) * (25668121 * q - 118206627840) =
      2127544680671431951 * 6569 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (25668121*p - 118206627840 + 118206627840) * (25668121*q - 118206627840 + 118206627840) =
        25668121*p*(25668121*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 2127544680671431951 ∣ (25668121 * p - 118206627840) * (25668121 * q - 118206627840) :=
    ⟨6569, eqn⟩
  have none : ∀ x : ℕ, 4606 ≤ x → x ≤ 122418 → ¬ 2127544680671431951 ∣ 25668121 * x - 118206627840 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 25668121 * x - 118206627840 < 2127544680671431951 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas2127544680671431951.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 4606 ≤ p) (hi : p ≤ 122418)
    (small : 31 ≤ E) (big : E ≤ 1772116013432 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1773484439415) ∧ (∀ i ∈ b, i ∣ 1773484439415) := by
  by_cases h : E ≤ 1772116013432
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
  have uk : k ≤ 1772116013432 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1772116013433 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 4606 ≤ p) (lt : p < q) (hi : q ≤ 122418)
    (small : 31 ≤ E) (big : E ≤ 1773484439415 * p + 1772116013432 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1773484439415) ∧ (∀ i ∈ b, i ∣ 1773484439415) ∧ (∀ i ∈ c, i ∣ 1773484439415) := by
  by_cases low : E ≤ 1772116013432 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1773484439415 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1773484439415 * p by omega) (by omega)
    refine ⟨a, {1773484439415}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 886742219707 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 886742219707 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1773484439415) : p * i ∈ (1773484439415 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1773484439415 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 4606 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1773484439415 * p * q).properDivisors, d) = 1773484439415 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1773484439415) ∧ (∀ i ∈ b, i ∣ 1773484439415) ∧ (∀ i ∈ c, i ∣ 1773484439415)) :
    Nat.Pseudoperfect (1773484439415 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (1773484439415 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1773484439415 < 1773484439415 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1773484439415 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1773484439415 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 4606 ≤ p) (lt : p < q)
    (bound : 1773484439415 * p * q < 10 ^ 21) : ¬ Nat.Weird (1773484439415 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1773484439415 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1773484439415 * p * q).divisors, d) = 3546198835200 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1773484439415 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1773484439415 * p * q < ∑ d ∈ (1773484439415 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 770043630 * (p * q) = 3546198835200 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 4606 * p + 4606 * q ≤ p * q + 4606 * 4606 := by
    nlinarith only [lo, show 4606 ≤ q from lo.trans lt.le]
  have hi : q ≤ 122418 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1773484439415 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1773484439415 * p + 1772116013432 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 25668121*(p*q)) (v := 118206627840*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 241 ≤ p)
    (hd : Nat.Deficient (1773484439415 * p)) : 4606 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V53

namespace V239

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 241 ≤ p) :
    p.Coprime 7997410962645 := by
  rw [show 7997410962645 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 239^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 239 → p.Coprime k := by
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
  have c7 : p.Coprime (239^2) := by
    apply Nat.Coprime.pow_right
    exact h 239 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 7997410962645, d) = 15986042634240 := by
  have h239 : (∑ d ∈ ((239 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (239 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 7997410962645 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 239^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (239^2) by decide).sum_divisors_mul,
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
    h239]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 7997410962645 ∧ x ≤ m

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
    (div : d ∣ 7997410962645) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 7997410962645 ∧ d+30 ≤ total) &&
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
lemma block : covers 2665803654215 7987601033357 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3585, 6555,
    13623, 24645, 47541, 96317, 190005, 357305, 742573, 1473771, 2641665,
    5535479, 11076455, 20366385, 42326661, 46931235, 48565995, 51237537, 56811495, 57520847,
    69059289, 69630499, 70544435, 71961227, 74885631, 76572015, 83032185, 85395895, 93849803,
    96991219, 100932807, 111912945, 115098815, 117410423, 118069107, 122181819, 124809385, 126271587,
    135473565, 140008245, 168221345, 171599849, 172562541, 196781845, 203636365, 208891497, 210452645,
    211633305, 215883681, 256187685, 281549409, 287604235, 290973657, 324504401, 345296445, 348152495,
    352231269, 359806135, 374428155, 437375497, 469249015, 484956095, 504664035, 514799547, 529454549,
    587052115, 590345535, 610909095, 631357935, 747771011, 773818187, 857999245, 862812705, 905196487,
    973513203, 1044457485, 1079418405, 1220047439, 1312126491, 1322979481, 1407747045, 1454868285, 1588363647,
    1622522005, 1761156345, 1783146257, 2158545469, 2186877485, 2230798037, 2243313033, 2321454561, 2573997735,
    2647272745, 2715589461, 3660142317, 3738855055, 3869090935, 3968938443, 4525982435, 4867566015, 5349438771,
    6100237195, 6475636407, 6560632455, 6614897405, 6692394111, 7941818235, 8915731285, 10059636431, 10792727345,
    11153990185, 11216565165, 11607272805, 13577947305, 17198733253, 18300711585, 19844692215, 23180901341, 26747193855,
    28061091097, 30178909293, 32378182035, 33461970555, 41012363911, 50298182155, 51596199759, 69542704023, 84183273291,
    85993666265, 115904506705, 123037091733, 140305455485, 150894546465, 205061819555, 257980998795, 347713520115, 420916366455,
    533160730843, 615185458665, 1599482192529, 2665803654215] seed (by decide)

lemma pieces {p E : ℕ} (lo : 1821 ≤ p) (hi : p ≤ 68665)
    (small : 31 ≤ E) (big : E ≤ 7987601033357 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 7997410962645) ∧ (∀ i ∈ b, i ∣ 7997410962645) := by
  by_cases h : E ≤ 7987601033357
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
  have uk : k ≤ 7987601033357 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 7987601033358 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1821 ≤ p) (lt : p < q) (hi : q ≤ 68665)
    (small : 31 ≤ E) (big : E ≤ 7997410962645 * p + 7987601033357 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 7997410962645) ∧ (∀ i ∈ b, i ∣ 7997410962645) ∧ (∀ i ∈ c, i ∣ 7997410962645) := by
  by_cases low : E ≤ 7987601033357 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 7997410962645 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 7997410962645 * p by omega) (by omega)
    refine ⟨a, {7997410962645}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 3998705481322 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 3998705481322 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 7997410962645) : p * i ∈ (7997410962645 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 7997410962645 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1821 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (7997410962645 * p * q).properDivisors, d) = 7997410962645 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 7997410962645) ∧ (∀ i ∈ b, i ∣ 7997410962645) ∧ (∀ i ∈ c, i ∣ 7997410962645)) :
    Nat.Pseudoperfect (7997410962645 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (7997410962645 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 7997410962645 < 7997410962645 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 7997410962645 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (7997410962645 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1821 ≤ p) (lt : p < q)
    (bound : 7997410962645 * p * q < 10 ^ 21) : ¬ Nat.Weird (7997410962645 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (7997410962645 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (7997410962645 * p * q).divisors, d) = 15986042634240 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 7997410962645 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 7997410962645 * p * q < ∑ d ∈ (7997410962645 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 8779291050 * (p * q) = 15986042634240 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1821 * p + 1821 * q ≤ p * q + 1821 * 1821 := by
    nlinarith only [lo, show 1821 ≤ q from lo.trans lt.le]
  have hi : q ≤ 68665 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 7997410962645 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 7997410962645 * p + 7987601033357 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 570*u = 570*v) : 31 ≤ e := by omega
    exact div (u := 15402265*(p*q)) (v := 28045688832*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 241 ≤ p)
    (hd : Nat.Deficient (7997410962645 * p)) : 1821 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V239

-- A deficient two-prime extension satisfies m(p+q) < pq.
-- The cubic minimum comes from (2p-3m)^2 * (p+3m).
set_option maxHeartbeats 2000000 in
lemma cubic {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : 241 ≤ p)
    (lt : p < q) (lo : 1765 ≤ p) (hd : Nat.Deficient (33461970555 * p * q)) :
    10^21 ≤ 33461970555 * p * p * q := by
  have hq' : (33461970555 * p).Coprime q :=
    ((V1.base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have small := small_sum hd
  rw [hq'.sum_divisors_mul, (V1.base_coprime hp hl).symm.sum_divisors_mul,
    V1.sigma_base, sigma_prime hp, sigma_prime hq] at small
  have key : 1764 * (p+q) < p*q := by
    linarith only [small, Nat.zero_le p, Nat.zero_le q]
  have square : 12 * 1764 * p ≤ 4*p^2 + 9*1764^2 := by
    have s : 12 * 1764 * (p:ℤ) ≤ 4*(p:ℤ)^2 + 9*1764^2 := by
      nlinarith [sq_nonneg ((2:ℤ) * p - 5292)]
    exact_mod_cast s
  have poly := Nat.mul_le_mul_right (p + 5292) square
  have aux := Nat.mul_lt_mul_of_pos_right key (show 0 < p*p by have := hp.pos; positivity)
  by_contra! bad
  have bound : 4 * (p*p*q) ≤ 148203857088 := by
    linarith only [bad]
  have product := Nat.mul_le_mul_right (p-1764) bound
  have step : 4 * (p*p*q) * p ≤ 148203857088 * (p-1764) + 4*(p*p*q)*1764 := by
    calc
      _ = 4 * (p*p*q) * (p-1764+1764) := by rw [Nat.sub_add_cancel (by omega : 1764 ≤ p)]
      _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_right product _
  have recover := Nat.sub_add_cancel (show 1764 ≤ p by omega)
  linarith only [poly, aux, step, recover]

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 33461970555)
    (ineq : 2 * (33461970555 * r) * (r + 1) ≤ 66886041600 * (1 + r + r^2)) :
    ¬ Nat.Deficient (33461970555 * r) := by
  intro hd
  have small := small_sum hd
  have full := V1.sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 33461970555 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient239

set_option maxHeartbeats 8500000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (239, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 241) ∧ ys.length = 2 →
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
  have hx7 : x7 = 239 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 33461970555 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^a * q^b := by
    rw [show 33461970555 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 239 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 239 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (33461970555 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 33461970555 * p by positivity)
  have strong := Deficient239.V1.cutoff hp lo hd
  have impossible : ¬ 33461970555 * p * p * q ≤ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^a * q^b := by
    intro large
    have hdef := hproper (33461970555 * p * q) (Nat.mem_properDivisors.mpr
      ⟨dvd, lt_of_lt_of_le (by
        have h := Nat.mul_lt_mul_of_pos_right
          (lt_mul_of_one_lt_right (show 0 < 33461970555 * p by positivity) hp.one_lt) posq
        exact h) large⟩)
    exact not_lt_of_ge (Deficient239.cubic hp hq lo (by omega) strong hdef) (large.trans_lt hlt)
  have ea : a = 1 := by
    by_contra bad
    apply impossible
    apply Nat.le_of_dvd (by positivity)
    rw [show 33461970555 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 239 by decide, mul_assoc _ p p, ← pow_two]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 239 he7)) (pow_dvd_pow p (by omega))) dq)
  have eb : b = 1 := by
    by_contra bad
    apply impossible
    refine le_trans (Nat.mul_le_mul_right q (Nat.mul_le_mul_left (33461970555 * p) (show p ≤ q by omega))) ?_
    apply Nat.le_of_dvd (by positivity)
    rw [show 33461970555 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 239 by decide, mul_assoc _ q q, ← pow_two]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 239 he7)) dp) (pow_dvd_pow q (by omega)))
  have one3 : e3 = 1 := by
    by_contra bad
    have hv : 33461970555 * 19 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^a * q^b := by
      rw [show 33461970555 * 19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 239 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 (show 2 ≤ e3 by omega))) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 239 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 33461970555 * 19 < 33461970555 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 33461970555 strong) (show 1765 ≤ q by omega)
      omega
    exact Deficient239.no_extra (r := 19) (m := 1761156345) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 33461970555 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^a * q^b := by
      rw [show 33461970555 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 239 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 239 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 33461970555 * 23 < 33461970555 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 33461970555 strong) (show 1765 ≤ q by omega)
      omega
    exact Deficient239.no_extra (r := 23) (m := 1454868285) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one5 : e5 = 1 := by
    by_contra bad
    have hv : 33461970555 * 31 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^a * q^b := by
      rw [show 33461970555 * 31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 239 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 53 he6)) (pow_dvd_pow 239 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 33461970555 * 31 < 33461970555 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 33461970555 strong) (show 1765 ≤ q by omega)
      omega
    exact Deficient239.no_extra (r := 31) (m := 1079418405) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have cut6 : 2 ≤ e6 → 4606 ≤ p := by
    intro large
    have hv : 1773484439415 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^a * q^b := by
      rw [show 1773484439415 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 239 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 (show 2 ≤ e6 by omega))) (pow_dvd_pow 239 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient239.V53.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 1773484439415 * p by positivity)
  have cut7 : 2 ≤ e7 → 1821 ≤ p := by
    intro large
    have hv : 7997410962645 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 239^e7 * p^a * q^b := by
      rw [show 7997410962645 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 239^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 239 (show 2 ≤ e7 by omega))) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient239.V239.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 7997410962645 * p by positivity)
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  rw [one0, one1, one2, one3, one4, one5, ea, eb, pow_one, pow_one, pow_one, pow_one,
    pow_one, pow_one, pow_one, pow_one] at hlt hw
  have bad31 : ¬ (3 ≤ e6 ∧ 1 ≤ e7) := by
    rintro ⟨j, k⟩
    have hp' := cut6 (by omega)
    have hq' : 4606 ≤ q := by omega
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
      (Nat.pow_le_pow_right (by decide : 0 < 239) k)) hp') hq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad13 : ¬ (1 ≤ e6 ∧ 3 ≤ e7) := by
    rintro ⟨j, k⟩
    have hp' := cut7 (by omega)
    have hq' : 1821 ≤ q := by omega
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
      (Nat.pow_le_pow_right (by decide : 0 < 239) k)) hp') hq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad22 : ¬ (2 ≤ e6 ∧ 2 ≤ e7) := by
    rintro ⟨j, k⟩
    have hp' := cut6 (by omega)
    have hq' : 4606 ≤ q := by omega
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
      (Nat.pow_le_pow_right (by decide : 0 < 239) k)) hp') hq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have cases : (e6 = 1 ∧ e7 = 1) ∨ (e6 = 2 ∧ e7 = 1) ∨ (e6 = 1 ∧ e7 = 2) := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Deficient239.V1.two_primes hp hq strong (by omega) hlt hw
  · exact Deficient239.V53.two_primes hp hq (cut6 le_rfl) (by omega) hlt hw
  · exact Deficient239.V239.two_primes hp hq (cut7 le_rfl) (by omega) hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  exact close_case
