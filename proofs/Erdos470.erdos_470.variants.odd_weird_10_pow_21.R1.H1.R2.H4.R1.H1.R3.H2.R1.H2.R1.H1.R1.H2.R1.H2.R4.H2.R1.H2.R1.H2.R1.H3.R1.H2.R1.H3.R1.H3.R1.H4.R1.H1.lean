import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends my proof in PR 272036. Four possible prefixes have
-- explicit divisor interval certificates. If a tail prime occurs
-- twice, scale by its square and check the remaining small excess
-- on the entire size-bounded interval for that prime.

namespace Deficient269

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

namespace V31

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 271 ≤ p) :
    p.Coprime 1167528755055 := by
  rw [show 1167528755055 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 269 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 269 → p.Coprime k := by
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
  have c5 : p.Coprime (31^2) := by
    apply Nat.Coprime.pow_right
    exact h 31 (by decide) (by decide)
  have c6 : p.Coprime (53) := by
    exact h 53 (by decide) (by decide)
  have c7 : p.Coprime (269) := by
    exact h 269 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1167528755055, d) = 2335002163200 := by
  have h31 : (∑ d ∈ ((31 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (31 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1167528755055 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 269 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2 * 53) (269) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31^2) (53) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (31^2) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    h31,
    sigma_prime (show Nat.Prime 53 by norm_num),
    sigma_prime (show Nat.Prime 269 by norm_num)]
  norm_num [Finset.sum_range_succ]

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 271 ≤ p)
    (hd : Nat.Deficient (1167528755055 * p)) : 42189 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V31

namespace V1

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 271 ≤ p) :
    p.Coprime 37662217905 := by
  rw [show 37662217905 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 269 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 269 → p.Coprime k := by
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
  have c7 : p.Coprime (269) := by
    exact h 269 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 37662217905, d) = 75246796800 := by
  rw [show 37662217905 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 269 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (269) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 269 by norm_num)]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 37662217905 ∧ x ≤ m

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
    (div : d ∣ 37662217905) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 37662217905 ∧ d+30 ≤ total) &&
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
lemma block : covers 12554072635 37522567855 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3565, 6555,
    13547, 25555, 52455, 93651, 196365, 352659, 717991, 1354415, 2780115,
    3644143, 4063245, 4262843, 4516395, 4584567, 4918665, 5745571, 6087315, 6179199,
    6230309, 6629505, 7368855, 7480083, 7640945, 8397373, 9333883, 10165241, 10298665,
    10564437, 10769865, 10932429, 12466805, 12788529, 17236713, 17607395, 18220715, 18690927,
    21314215, 22922835, 25192119, 28001649, 28727855, 30495723, 30895995, 31151545, 37400415,
    41986865, 46669415, 47373859, 50826205, 52822185, 54662145, 63942645, 80994017, 86183565,
    93454635, 109165849, 125960595, 132148133, 140008245, 142121577, 152478615, 193139579, 236869295,
    242982051, 327497547, 396444399, 404970085, 545829245, 579418737, 660740665, 710607885, 965697895,
    1214910255, 1637487735, 1982221995, 2510814527, 2897093685, 7532443581, 12554072635] seed (by decide)

namespace Lucas3100177

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 3100177) (b : Bool) : ZMod 3100177 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 3100177) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 3100177) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 3100177) ^ ((3100177 - 1 : ℕ) / 1) = 1 := by
  rw [show (3100177 - 1 : ℕ) / 1 =
        [true, false, true, true, true, true, false, true, false, false, true, true, true, false, false, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 3100177) ^ ((3100177 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (3100177 - 1 : ℕ) / 2 =
        [true, false, true, true, true, true, false, true, false, false, true, true, true, false, false, false, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 3100177) ^ ((3100177 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (3100177 - 1 : ℕ) / 3 =
        [true, true, true, true, true, true, false, false, false, true, false, false, true, false, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 3100177) ^ ((3100177 - 1 : ℕ) / 21529) ≠ 1 := by
  rw [show (3100177 - 1 : ℕ) / 21529 =
        [true, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 3100177 := by
  apply lucas_primality 3100177 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 3100177 - 1 = (2^4 * 3^2 * 21529 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 21529 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas3100177

namespace Lucas13147581803450207

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 13147581803450207) (b : Bool) : ZMod 13147581803450207 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 13147581803450207) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 13147581803450207) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 13147581803450207) ^ ((13147581803450207 - 1 : ℕ) / 1) = 1 := by
  rw [show (13147581803450207 - 1 : ℕ) / 1 =
        [true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, false, true, true, true, true, true, true, false, true, true, true, true, false, false, false, false, true, true, false, false, true, true, false, false, true, true, true, true, false, true, false, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 13147581803450207) ^ ((13147581803450207 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (13147581803450207 - 1 : ℕ) / 2 =
        [true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, false, true, true, true, true, true, true, false, true, true, true, true, false, false, false, false, true, true, false, false, true, true, false, false, true, true, true, true, false, true, false, true, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 13147581803450207) ^ ((13147581803450207 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (13147581803450207 - 1 : ℕ) / 7 =
        [true, true, false, true, false, true, false, true, true, false, false, false, false, true, true, true, true, false, false, true, false, false, false, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, false, false, false, true, false, false, false, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 13147581803450207) ^ ((13147581803450207 - 1 : ℕ) / 19) ≠ 1 := by
  rw [show (13147581803450207 - 1 : ℕ) / 19 =
        [true, false, false, true, true, true, false, true, false, true, false, true, false, true, true, false, false, true, true, false, true, false, true, true, true, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, true, false, true, true, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (5 : ZMod 13147581803450207) ^ ((13147581803450207 - 1 : ℕ) / 113) ≠ 1 := by
  rw [show (13147581803450207 - 1 : ℕ) / 113 =
        [true, true, false, true, false, false, true, true, true, false, true, false, false, false, true, true, true, true, false, true, false, false, true, false, false, true, true, false, false, false, true, true, true, true, true, false, true, false, false, false, false, true, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (5 : ZMod 13147581803450207) ^ ((13147581803450207 - 1 : ℕ) / 199) ≠ 1 := by
  rw [show (13147581803450207 - 1 : ℕ) / 199 =
        [true, true, true, true, false, false, false, false, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, false, false, true, false, false, true, true, true, false, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (5 : ZMod 13147581803450207) ^ ((13147581803450207 - 1 : ℕ) / 709) ≠ 1 := by
  rw [show (13147581803450207 - 1 : ℕ) / 709 =
        [true, false, false, false, false, true, true, false, true, true, true, false, true, true, false, false, true, false, false, true, false, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, false, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase7 :
    (5 : ZMod 13147581803450207) ^ ((13147581803450207 - 1 : ℕ) / 3100177) ≠ 1 := by
  rw [show (13147581803450207 - 1 : ℕ) / 3100177 =
        [true, true, true, true, true, true, false, false, true, true, false, false, false, true, true, true, false, false, true, true, false, false, true, true, false, true, true, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 13147581803450207 := by
  apply lucas_primality 13147581803450207 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 13147581803450207 - 1 = (2 * 7 * 19 * 113 * 199 * 709 * 3100177 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((((h | h) | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 19 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 113 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 199 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 709 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6
  · have eq : r = 3100177 := (Nat.prime_dvd_prime_iff_eq hr Lucas3100177.check).mp h
    subst r
    exact powerCase7

end Lucas13147581803450207

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 970 ≤ p) (ord : p ≤ q) (hi : q ≤ 27372998)
    (he : 30 + 77639010 * (p * q) = 75246796800 * (p + q + 1)) : False := by
  have h1 : 2508226560 ≤ 2587967 * p := by linarith only [lo]
  have h2 : 2508226560 ≤ 2587967 * q := by linarith only [lo, ord]
  have eqn : (2587967 * p - 2508226560) * (2587967 * q - 2508226560) =
      13147581803450207 * 479 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (2587967*p - 2508226560 + 2508226560) * (2587967*q - 2508226560 + 2508226560) =
        2587967*p*(2587967*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 13147581803450207 ∣ (2587967 * p - 2508226560) * (2587967 * q - 2508226560) :=
    ⟨479, eqn⟩
  have none : ∀ x : ℕ, 970 ≤ x → x ≤ 27372998 → ¬ 13147581803450207 ∣ 2587967 * x - 2508226560 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 2587967 * x - 2508226560 < 13147581803450207 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas13147581803450207.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 970 ≤ p) (hi : p ≤ 27372998)
    (small : 31 ≤ E) (big : E ≤ 37522567855 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 37662217905) ∧ (∀ i ∈ b, i ∣ 37662217905) := by
  by_cases h : E ≤ 37522567855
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
  have uk : k ≤ 37522567855 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 37522567856 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 970 ≤ p) (lt : p < q) (hi : q ≤ 27372998)
    (small : 31 ≤ E) (big : E ≤ 37662217905 * p + 37522567855 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 37662217905) ∧ (∀ i ∈ b, i ∣ 37662217905) ∧ (∀ i ∈ c, i ∣ 37662217905) := by
  by_cases low : E ≤ 37522567855 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 37662217905 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 37662217905 * p by omega) (by omega)
    refine ⟨a, {37662217905}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 18831108952 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 18831108952 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 37662217905) : p * i ∈ (37662217905 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 37662217905 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 970 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (37662217905 * p * q).properDivisors, d) = 37662217905 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 37662217905) ∧ (∀ i ∈ b, i ∣ 37662217905) ∧ (∀ i ∈ c, i ∣ 37662217905)) :
    Nat.Pseudoperfect (37662217905 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (37662217905 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 37662217905 < 37662217905 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 37662217905 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (37662217905 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 970 ≤ p) (lt : p < q)
    (bound : 37662217905 * p * q < 10 ^ 21) : ¬ Nat.Weird (37662217905 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (37662217905 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (37662217905 * p * q).divisors, d) = 75246796800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 37662217905 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 37662217905 * p * q < ∑ d ∈ (37662217905 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 77639010 * (p * q) = 75246796800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 970 * p + 970 * q ≤ p * q + 970 * 970 := by
    nlinarith only [lo, show 970 ≤ q from lo.trans lt.le]
  have hi : q ≤ 27372998 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 37662217905 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 37662217905 * p + 37522567855 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 2587967*(p*q)) (v := 2508226560*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 271 ≤ p)
    (hd : Nat.Deficient (37662217905 * p)) : 970 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V53

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 271 ≤ p) :
    p.Coprime 1996097548965 := by
  rw [show 1996097548965 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 269 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 269 → p.Coprime k := by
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
  have c7 : p.Coprime (269) := by
    exact h 269 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1996097548965, d) = 3989473689600 := by
  have h53 : (∑ d ∈ ((53 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (53 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1996097548965 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 269 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53^2) (269) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 269 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1996097548965 ∧ x ≤ m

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
    (div : d ∣ 1996097548965) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 1996097548965 ∧ d+30 ≤ total) &&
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
lemma block : covers 665365849655 1993271056897 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3565, 6555,
    13547, 25555, 52455, 93651, 196365, 352659, 717991, 1354415, 2780115,
    4199455, 4262843, 4516395, 4584567, 4918665, 4963503, 5660135, 5745571, 6008451,
    6087315, 6137665, 6179199, 6230309, 6629505, 7368855, 7480083, 7640945, 8272505,
    8397373, 9333883, 9823073, 10014085, 10165241, 10298665, 10407345, 10564437, 10769865,
    10932429, 11334315, 12466805, 12598365, 12788529, 14356799, 15957929, 16980405, 17236713,
    17379283, 17607395, 18220715, 18412995, 18690927, 21314215, 21508513, 22922835, 23424251,
    24817515, 25192119, 26036621, 28001649, 28727855, 29469219, 30042255, 30495723, 30895995,
    31151545, 37400415, 38053523, 41986865, 43070397, 46669415, 47373859, 47873787, 49115365,
    50826205, 52137849, 52822185, 54662145, 63942645, 64525539, 70272753, 71783995, 78109863,
    79789645, 80994017, 86183565, 86896415, 93454635, 107542565, 109165849, 114160569, 117121255,
    125960595, 130183105, 132148133, 140008245, 142121577, 147346095, 152478615, 186638387, 190267615,
    193139579, 215351985, 225930679, 236869295, 239368935, 242982051, 260689245, 304515263, 322627695,
    327497547, 330206377, 351363765, 390549315, 396444399, 404970085, 445060769, 494695799, 538757773,
    545829245, 559915161, 570802845, 579418737, 660740665, 677792037, 710607885, 913545789, 933191935,
    965697895, 990619131, 1129653395, 1214910255, 1335182307, 1484087397, 1522576315, 1616273319, 1637487735,
    1651031885, 1982221995, 2225303845, 2473478995, 2510814527, 2693788865, 2799575805, 2897093685, 3388960185,
    4292682901, 4567728945, 4953095655, 5785789997, 6675911535, 7003851049, 7420436985, 7532443581, 8081366595,
    10236397687, 12554072635, 12878048703, 17357369991, 21011553147, 21463414505, 28928949985, 30709193061, 35019255245,
    37662217905, 51181988435, 64390243515, 86786849955, 105057765735, 133073169931, 153545965305, 399219509793, 665365849655] seed (by decide)

namespace Lucas66614334560381

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 66614334560381) (b : Bool) : ZMod 66614334560381 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 66614334560381) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 66614334560381) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 66614334560381) ^ ((66614334560381 - 1 : ℕ) / 1) = 1 := by
  rw [show (66614334560381 - 1 : ℕ) / 1 =
        [true, true, true, true, false, false, true, false, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, true, true, true, true, true, false, false, true, true, false, false, false, false, true, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 66614334560381) ^ ((66614334560381 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (66614334560381 - 1 : ℕ) / 2 =
        [true, true, true, true, false, false, true, false, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, true, true, true, true, true, true, true, false, false, true, true, false, false, false, false, true, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 66614334560381) ^ ((66614334560381 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (66614334560381 - 1 : ℕ) / 5 =
        [true, true, false, false, false, false, false, true, true, true, false, true, true, true, true, true, true, false, false, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 66614334560381) ^ ((66614334560381 - 1 : ℕ) / 223) ≠ 1 := by
  rw [show (66614334560381 - 1 : ℕ) / 223 =
        [true, false, false, false, true, false, true, true, false, false, false, true, true, false, true, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 66614334560381) ^ ((66614334560381 - 1 : ℕ) / 29819) ≠ 1 := by
  rw [show (66614334560381 - 1 : ℕ) / 29819 =
        [true, false, false, false, false, true, false, true, false, false, true, false, false, true, true, true, false, true, true, true, false, true, true, false, true, false, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 66614334560381) ^ ((66614334560381 - 1 : ℕ) / 500887) ≠ 1 := by
  rw [show (66614334560381 - 1 : ℕ) / 500887 =
        [true, true, true, true, true, true, false, true, true, false, true, false, true, false, false, true, true, true, false, true, true, true, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 66614334560381 := by
  apply lucas_primality 66614334560381 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 66614334560381 - 1 = (2^2 * 5 * 223 * 29819 * 500887 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 223 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 29819 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 500887 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas66614334560381

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1466 ≤ p) (ord : p ≤ q) (hi : q ≤ 341730)
    (he : 30 + 2721408330 * (p * q) = 3989473689600 * (p + q + 1)) : False := by
  have h1 : 132982456320 ≤ 90713611 * p := by linarith only [lo]
  have h2 : 132982456320 ≤ 90713611 * q := by linarith only [lo, ord]
  have eqn : (90713611 * p - 132982456320) * (90713611 * q - 132982456320) =
      66614334560381 * 265654489 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (90713611*p - 132982456320 + 132982456320) * (90713611*q - 132982456320 + 132982456320) =
        90713611*p*(90713611*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 66614334560381 ∣ (90713611 * p - 132982456320) * (90713611 * q - 132982456320) :=
    ⟨265654489, eqn⟩
  have none : ∀ x : ℕ, 1466 ≤ x → x ≤ 341730 → ¬ 66614334560381 ∣ 90713611 * x - 132982456320 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 90713611 * x - 132982456320 < 66614334560381 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas66614334560381.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1466 ≤ p) (hi : p ≤ 341730)
    (small : 31 ≤ E) (big : E ≤ 1993271056897 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1996097548965) ∧ (∀ i ∈ b, i ∣ 1996097548965) := by
  by_cases h : E ≤ 1993271056897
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
  have uk : k ≤ 1993271056897 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1993271056898 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1466 ≤ p) (lt : p < q) (hi : q ≤ 341730)
    (small : 31 ≤ E) (big : E ≤ 1996097548965 * p + 1993271056897 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1996097548965) ∧ (∀ i ∈ b, i ∣ 1996097548965) ∧ (∀ i ∈ c, i ∣ 1996097548965) := by
  by_cases low : E ≤ 1993271056897 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1996097548965 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1996097548965 * p by omega) (by omega)
    refine ⟨a, {1996097548965}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 998048774482 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 998048774482 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1996097548965) : p * i ∈ (1996097548965 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1996097548965 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1466 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1996097548965 * p * q).properDivisors, d) = 1996097548965 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1996097548965) ∧ (∀ i ∈ b, i ∣ 1996097548965) ∧ (∀ i ∈ c, i ∣ 1996097548965)) :
    Nat.Pseudoperfect (1996097548965 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (1996097548965 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1996097548965 < 1996097548965 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1996097548965 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1996097548965 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1466 ≤ p) (lt : p < q)
    (bound : 1996097548965 * p * q < 10 ^ 21) : ¬ Nat.Weird (1996097548965 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1996097548965 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1996097548965 * p * q).divisors, d) = 3989473689600 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1996097548965 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1996097548965 * p * q < ∑ d ∈ (1996097548965 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 2721408330 * (p * q) = 3989473689600 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1466 * p + 1466 * q ≤ p * q + 1466 * 1466 := by
    nlinarith only [lo, show 1466 ≤ q from lo.trans lt.le]
  have hi : q ≤ 341730 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1996097548965 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1996097548965 * p + 1993271056897 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 90713611*(p*q)) (v := 132982456320*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 271 ≤ p)
    (hd : Nat.Deficient (1996097548965 * p)) : 1466 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V53

namespace V269

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 271 ≤ p) :
    p.Coprime 10131136616445 := by
  rw [show 10131136616445 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 269^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 269 → p.Coprime k := by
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
  have c7 : p.Coprime (269^2) := by
    apply Nat.Coprime.pow_right
    exact h 269 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 10131136616445, d) = 20241667031040 := by
  have h269 : (∑ d ∈ ((269 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (269 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 10131136616445 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 269^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (269^2) by decide).sum_divisors_mul,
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
    h269]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 10131136616445 ∧ x ≤ m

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
    (div : d ∣ 10131136616445) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 10131136616445 ∧ d+30 ≤ total) &&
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
lemma block : covers 3377045538815 10096822110415 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3565, 6555,
    13547, 25555, 52455, 93651, 196365, 361805, 717991, 1473771, 2876955,
    5745571, 11505399, 22922835, 42620629, 88208059, 158108785, 327497547, 660740665, 747850935,
    773900895, 947277851, 965697895, 980274467, 1093012905, 1146704767, 1214910255, 1233248523, 1323120885,
    1545558599, 1637487735, 1662204531, 1675953121, 1783336845, 1982221995, 2012142327, 2055414205, 2258893337,
    2510814527, 2734449829, 2770340885, 2841833553, 2897093685, 2940823401, 3353570545, 3440114301, 4636675797,
    4736389255, 4901372335, 5027859363, 5733523835, 6166242615, 6776680011, 7532443581, 7727792995, 8203349487,
    8311022655, 8379765605, 10060711635, 11294466685, 12554072635, 12743568071, 13672249145, 14209167765, 14704117005,
    17200571505, 21787390573, 23183378985, 25139296815, 29365613381, 33883400055, 35547847777, 37662217905, 38230704213,
    41016747435, 51954546751, 63717840355, 65362171719, 88096840143, 106643543331, 108936952865, 146828066905, 155863640253,
    177739238885, 191153521065, 259772733755, 326810858595, 440484200715, 533217716655, 675409107763, 779318201265, 2026227323289,
    3377045538815] seed (by decide)

lemma pieces {p E : ℕ} (lo : 983 ≤ p) (hi : p ≤ 100412)
    (small : 31 ≤ E) (big : E ≤ 10096822110415 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 10131136616445) ∧ (∀ i ∈ b, i ∣ 10131136616445) := by
  by_cases h : E ≤ 10096822110415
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
  have uk : k ≤ 10096822110415 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 10096822110416 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 983 ≤ p) (lt : p < q) (hi : q ≤ 100412)
    (small : 31 ≤ E) (big : E ≤ 10131136616445 * p + 10096822110415 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 10131136616445) ∧ (∀ i ∈ b, i ∣ 10131136616445) ∧ (∀ i ∈ c, i ∣ 10131136616445) := by
  by_cases low : E ≤ 10096822110415 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 10131136616445 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 10131136616445 * p by omega) (by omega)
    refine ⟨a, {10131136616445}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 5065568308222 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 5065568308222 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 10131136616445) : p * i ∈ (10131136616445 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 10131136616445 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 983 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (10131136616445 * p * q).properDivisors, d) = 10131136616445 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 10131136616445) ∧ (∀ i ∈ b, i ∣ 10131136616445) ∧ (∀ i ∈ c, i ∣ 10131136616445)) :
    Nat.Pseudoperfect (10131136616445 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (10131136616445 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 10131136616445 < 10131136616445 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 10131136616445 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (10131136616445 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 983 ≤ p) (lt : p < q)
    (bound : 10131136616445 * p * q < 10 ^ 21) : ¬ Nat.Weird (10131136616445 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (10131136616445 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (10131136616445 * p * q).divisors, d) = 20241667031040 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 10131136616445 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 10131136616445 * p * q < ∑ d ∈ (10131136616445 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 20606201850 * (p * q) = 20241667031040 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 983 * p + 983 * q ≤ p * q + 983 * 983 := by
    nlinarith only [lo, show 983 ≤ q from lo.trans lt.le]
  have hi : q ≤ 100412 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 10131136616445 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 10131136616445 * p + 10096822110415 * q := by
    linarith only [lo, gap, hprod, he]
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (eq : e + 390*u = 390*v) : 31 ≤ e := by omega
    exact div (u := 52836415*(p*q)) (v := 51901710336*(p+q+1)) hpos (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 271 ≤ p)
    (hd : Nat.Deficient (10131136616445 * p)) : 983 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V269

namespace V2809

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 271 ≤ p) :
    p.Coprime 105793170095145 := by
  rw [show 105793170095145 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 269 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 269 → p.Coprime k := by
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
  have c7 : p.Coprime (269) := by
    exact h 269 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 105793170095145, d) = 211443499008000 := by
  have h53 : (∑ d ∈ ((53 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (53 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 105793170095145 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 269 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53^3) (269) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 269 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 105793170095145 ∧ x ≤ m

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
    (div : d ∣ 105793170095145) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 105793170095145 ∧ d+30 ≤ total) &&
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
lemma block : covers 35264390031715 105549886345783 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3565, 6555,
    13547, 25555, 52455, 93651, 196365, 352659, 744385, 1473771, 2876955,
    5806203, 11334315, 22922835, 44514223, 87688553, 152478615, 330206377, 660740665, 1315328295,
    2603114345, 4567728945, 4605509995, 4953095655, 5699755945, 5785789997, 6050510157, 6207426515, 6675911535,
    6899704565, 7003851049, 7420436985, 7532443581, 7809343035, 8081366595, 9891834511, 10084183595, 10236397687,
    11413655205, 11974325987, 12554072635, 12686553555, 12878048703, 13816529985, 16139308939, 17099267835, 17357369991,
    17500937981, 18622279545, 20699113695, 21011553147, 21463414505, 23588220757, 26218877347, 28554161969, 28928949985,
    29675503533, 30252550785, 30709193061, 35019255245, 35922977961, 37662217905, 48417926817, 49459172555, 51181988435,
    52502813943, 59871629935, 64390243515, 70764662271, 78656632041, 80696544695, 85662485907, 86786849955, 87504689905,
    105057765735, 117941103785, 131094386735, 133073169931, 142770809845, 148377517665, 153545965305, 179614889805, 227512193753,
    242089634085, 262514069715, 306646869841, 353823311355, 371204105597, 393283160205, 399219509793, 428312429535, 542529077411,
    665365849655, 682536581259, 919940609523, 1113612316791, 1137560968765, 1533234349205, 1627587232233, 1856020527985, 1996097548965,
    2712645387055, 3412682906295, 4599703047615, 5568061583955, 7052878006343, 8137936161165, 21158634019029, 35264390031715] seed (by decide)

namespace Lucas26549381

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 26549381) (b : Bool) : ZMod 26549381 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 26549381) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 26549381) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 26549381) ^ ((26549381 - 1 : ℕ) / 1) = 1 := by
  rw [show (26549381 - 1 : ℕ) / 1 =
        [true, true, false, false, true, false, true, false, true, false, false, false, true, true, true, false, false, true, false, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 26549381) ^ ((26549381 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (26549381 - 1 : ℕ) / 2 =
        [true, true, false, false, true, false, true, false, true, false, false, false, true, true, true, false, false, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 26549381) ^ ((26549381 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (26549381 - 1 : ℕ) / 5 =
        [true, false, true, false, false, false, true, false, false, false, false, false, true, false, true, true, false, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 26549381) ^ ((26549381 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (26549381 - 1 : ℕ) / 11 =
        [true, false, false, true, false, false, true, true, false, true, false, true, false, false, false, false, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 26549381) ^ ((26549381 - 1 : ℕ) / 13) ≠ 1 := by
  rw [show (26549381 - 1 : ℕ) / 13 =
        [true, true, true, true, true, false, false, true, false, true, false, false, true, true, false, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 26549381) ^ ((26549381 - 1 : ℕ) / 9283) ≠ 1 := by
  rw [show (26549381 - 1 : ℕ) / 9283 =
        [true, false, true, true, false, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 26549381 := by
  apply lucas_primality 26549381 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 26549381 - 1 = (2^2 * 5 * 11 * 13 * 9283 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 13 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 9283 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas26549381

namespace Lucas113783161

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 113783161) (b : Bool) : ZMod 113783161 :=
  if b then a * a * 11 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (11 : ZMod 113783161) ^ (l.foldl digit n) =
      l.foldl squareBit ((11 : ZMod 113783161) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (11 : ZMod 113783161) ^ ((113783161 - 1 : ℕ) / 1) = 1 := by
  rw [show (113783161 - 1 : ℕ) / 1 =
        [true, true, false, true, true, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, true, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (11 : ZMod 113783161) ^ ((113783161 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (113783161 - 1 : ℕ) / 2 =
        [true, true, false, true, true, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (11 : ZMod 113783161) ^ ((113783161 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (113783161 - 1 : ℕ) / 3 =
        [true, false, false, true, false, false, false, false, true, false, true, false, true, true, true, false, true, true, false, false, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (11 : ZMod 113783161) ^ ((113783161 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (113783161 - 1 : ℕ) / 5 =
        [true, false, true, false, true, true, false, true, true, false, false, true, true, true, true, false, true, false, false, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (11 : ZMod 113783161) ^ ((113783161 - 1 : ℕ) / 43) ≠ 1 := by
  rw [show (113783161 - 1 : ℕ) / 43 =
        [true, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (11 : ZMod 113783161) ^ ((113783161 - 1 : ℕ) / 22051) ≠ 1 := by
  rw [show (113783161 - 1 : ℕ) / 22051 =
        [true, false, true, false, false, false, false, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 113783161 := by
  apply lucas_primality 113783161 11
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 113783161 - 1 = (2^3 * 3 * 5 * 43 * 22051 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 43 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 22051 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas113783161

namespace Lucas682698967

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 682698967) (b : Bool) : ZMod 682698967 :=
  if b then a * a * 6 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (6 : ZMod 682698967) ^ (l.foldl digit n) =
      l.foldl squareBit ((6 : ZMod 682698967) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (6 : ZMod 682698967) ^ ((682698967 - 1 : ℕ) / 1) = 1 := by
  rw [show (682698967 - 1 : ℕ) / 1 =
        [true, false, true, false, false, false, true, false, true, true, false, false, false, true, false, false, true, false, true, false, false, false, true, true, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (6 : ZMod 682698967) ^ ((682698967 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (682698967 - 1 : ℕ) / 2 =
        [true, false, true, false, false, false, true, false, true, true, false, false, false, true, false, false, true, false, true, false, false, false, true, true, false, true, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (6 : ZMod 682698967) ^ ((682698967 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (682698967 - 1 : ℕ) / 3 =
        [true, true, false, true, true, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, true, true, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (6 : ZMod 682698967) ^ ((682698967 - 1 : ℕ) / 113783161) ≠ 1 := by
  rw [show (682698967 - 1 : ℕ) / 113783161 =
        [true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 682698967 := by
  apply lucas_primality 682698967 6
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 682698967 - 1 = (2 * 3 * 113783161 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 113783161 := (Nat.prime_dvd_prime_iff_eq hr Lucas113783161.check).mp h
    subst r
    exact powerCase3

end Lucas682698967

namespace Lucas810089252338668250339

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 810089252338668250339) (b : Bool) : ZMod 810089252338668250339 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 810089252338668250339) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 810089252338668250339) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 810089252338668250339) ^ ((810089252338668250339 - 1 : ℕ) / 1) = 1 := by
  rw [show (810089252338668250339 - 1 : ℕ) / 1 =
        [true, false, true, false, true, true, true, true, true, false, true, false, true, false, false, false, true, true, true, true, true, true, false, false, true, false, true, false, true, false, true, true, true, true, false, true, true, true, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, true, true, false, true, false, false, true, false, false, true, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 810089252338668250339) ^ ((810089252338668250339 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (810089252338668250339 - 1 : ℕ) / 2 =
        [true, false, true, false, true, true, true, true, true, false, true, false, true, false, false, false, true, true, true, true, true, true, false, false, true, false, true, false, true, false, true, true, true, true, false, true, true, true, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, true, true, false, true, false, false, true, false, false, true, true, true, false, false, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 810089252338668250339) ^ ((810089252338668250339 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (810089252338668250339 - 1 : ℕ) / 3 =
        [true, true, true, false, true, false, true, false, false, false, true, true, false, true, true, false, true, false, true, false, false, true, true, false, false, false, true, true, true, false, true, false, false, true, true, true, true, false, true, true, false, false, true, false, true, false, true, true, false, false, true, true, false, false, true, true, false, true, true, false, true, true, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 810089252338668250339) ^ ((810089252338668250339 - 1 : ℕ) / 13) ≠ 1 := by
  rw [show (810089252338668250339 - 1 : ℕ) / 13 =
        [true, true, false, true, true, false, false, false, false, false, true, true, false, false, true, false, false, true, true, true, false, false, true, false, false, false, false, false, true, true, true, false, true, false, false, true, true, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, true, true, true, true, false, true, true, true, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 810089252338668250339) ^ ((810089252338668250339 - 1 : ℕ) / 191) ≠ 1 := by
  rw [show (810089252338668250339 - 1 : ℕ) / 191 =
        [true, true, true, false, true, false, true, true, false, true, true, true, false, false, false, false, true, false, false, true, false, false, false, true, true, false, true, false, false, true, true, true, false, true, false, true, true, false, true, false, false, true, false, false, true, true, true, false, false, true, false, false, false, true, true, false, false, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (3 : ZMod 810089252338668250339) ^ ((810089252338668250339 - 1 : ℕ) / 26549381) ≠ 1 := by
  rw [show (810089252338668250339 - 1 : ℕ) / 26549381 =
        [true, true, false, true, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (3 : ZMod 810089252338668250339) ^ ((810089252338668250339 - 1 : ℕ) / 682698967) ≠ 1 := by
  rw [show (810089252338668250339 - 1 : ℕ) / 682698967 =
        [true, false, false, false, true, false, true, false, false, false, true, false, false, false, true, true, false, true, true, false, false, false, false, false, true, false, false, false, true, true, false, true, true, true, true, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 810089252338668250339 := by
  apply lucas_primality 810089252338668250339 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 810089252338668250339 - 1 = (2 * 3^2 * 13 * 191 * 26549381 * 682698967 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 13 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 191 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 26549381 := (Nat.prime_dvd_prime_iff_eq hr Lucas26549381.check).mp h
    subst r
    exact powerCase5
  · have eq : r = 682698967 := (Nat.prime_dvd_prime_iff_eq hr Lucas682698967.check).mp h
    subst r
    exact powerCase6

end Lucas810089252338668250339

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1481 ≤ p) (ord : p ≤ q) (hi : q ≤ 6382)
    (he : 30 + 142841182290 * (p * q) = 211443499008000 * (p + q + 1)) : False := by
  have h1 : 7048116633600 ≤ 4761372743 * p := by linarith only [lo]
  have h2 : 7048116633600 ≤ 4761372743 * q := by linarith only [lo, ord]
  have eqn : (4761372743 * p - 7048116633600) * (4761372743 * q - 7048116633600) =
      810089252338668250339 * 61363 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (4761372743*p - 7048116633600 + 7048116633600) * (4761372743*q - 7048116633600 + 7048116633600) =
        4761372743*p*(4761372743*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 810089252338668250339 ∣ (4761372743 * p - 7048116633600) * (4761372743 * q - 7048116633600) :=
    ⟨61363, eqn⟩
  have none : ∀ x : ℕ, 1481 ≤ x → x ≤ 6382 → ¬ 810089252338668250339 ∣ 4761372743 * x - 7048116633600 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 4761372743 * x - 7048116633600 < 810089252338668250339 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas810089252338668250339.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1481 ≤ p) (hi : p ≤ 6382)
    (small : 31 ≤ E) (big : E ≤ 105549886345783 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 105793170095145) ∧ (∀ i ∈ b, i ∣ 105793170095145) := by
  by_cases h : E ≤ 105549886345783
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
  have uk : k ≤ 105549886345783 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 105549886345784 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1481 ≤ p) (lt : p < q) (hi : q ≤ 6382)
    (small : 31 ≤ E) (big : E ≤ 105793170095145 * p + 105549886345783 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 105793170095145) ∧ (∀ i ∈ b, i ∣ 105793170095145) ∧ (∀ i ∈ c, i ∣ 105793170095145) := by
  by_cases low : E ≤ 105549886345783 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 105793170095145 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 105793170095145 * p by omega) (by omega)
    refine ⟨a, {105793170095145}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 52896585047572 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 52896585047572 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 105793170095145) : p * i ∈ (105793170095145 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 105793170095145 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1481 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (105793170095145 * p * q).properDivisors, d) = 105793170095145 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 105793170095145) ∧ (∀ i ∈ b, i ∣ 105793170095145) ∧ (∀ i ∈ c, i ∣ 105793170095145)) :
    Nat.Pseudoperfect (105793170095145 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (105793170095145 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 105793170095145 < 105793170095145 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 105793170095145 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (105793170095145 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1481 ≤ p) (lt : p < q)
    (bound : 105793170095145 * p * q < 10 ^ 21) : ¬ Nat.Weird (105793170095145 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (105793170095145 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (105793170095145 * p * q).divisors, d) = 211443499008000 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 105793170095145 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 105793170095145 * p * q < ∑ d ∈ (105793170095145 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 142841182290 * (p * q) = 211443499008000 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1481 * p + 1481 * q ≤ p * q + 1481 * 1481 := by
    nlinarith only [lo, show 1481 ≤ q from lo.trans lt.le]
  have hi : q ≤ 6382 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 105793170095145 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 105793170095145 * p + 105549886345783 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 4761372743*(p*q)) (v := 7048116633600*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 271 ≤ p)
    (hd : Nat.Deficient (105793170095145 * p)) : 1481 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V2809

-- A repeated tail factor r satisfies 970 ≤ r ≤ 5231.
-- For excess 30 the coefficient of the other prime would divide
-- the constant term. These are exact natural number remainders.
def num (r : ℕ) := 75246796800 * (1+r+r^2)
def test (r : ℕ) := decide (¬ 2*37662217905*r^2 - num r ∣ num r - 30)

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
lemma remainder {r : ℕ} (lo : 970 ≤ r) (hi : r ≤ 5231) : test r = true := by
  by_cases h0 : r < 1220
  · exact checked (a := 970) (n := 250) (by decide) (by omega) (by omega)
  by_cases h1 : r < 1470
  · exact checked (a := 1220) (n := 250) (by decide) (by omega) (by omega)
  by_cases h2 : r < 1720
  · exact checked (a := 1470) (n := 250) (by decide) (by omega) (by omega)
  by_cases h3 : r < 1970
  · exact checked (a := 1720) (n := 250) (by decide) (by omega) (by omega)
  by_cases h4 : r < 2220
  · exact checked (a := 1970) (n := 250) (by decide) (by omega) (by omega)
  by_cases h5 : r < 2470
  · exact checked (a := 2220) (n := 250) (by decide) (by omega) (by omega)
  by_cases h6 : r < 2720
  · exact checked (a := 2470) (n := 250) (by decide) (by omega) (by omega)
  by_cases h7 : r < 2970
  · exact checked (a := 2720) (n := 250) (by decide) (by omega) (by omega)
  by_cases h8 : r < 3220
  · exact checked (a := 2970) (n := 250) (by decide) (by omega) (by omega)
  by_cases h9 : r < 3470
  · exact checked (a := 3220) (n := 250) (by decide) (by omega) (by omega)
  by_cases h10 : r < 3720
  · exact checked (a := 3470) (n := 250) (by decide) (by omega) (by omega)
  by_cases h11 : r < 3970
  · exact checked (a := 3720) (n := 250) (by decide) (by omega) (by omega)
  by_cases h12 : r < 4220
  · exact checked (a := 3970) (n := 250) (by decide) (by omega) (by omega)
  by_cases h13 : r < 4470
  · exact checked (a := 4220) (n := 250) (by decide) (by omega) (by omega)
  by_cases h14 : r < 4720
  · exact checked (a := 4470) (n := 250) (by decide) (by omega) (by omega)
  by_cases h15 : r < 4970
  · exact checked (a := 4720) (n := 250) (by decide) (by omega) (by omega)
  by_cases h16 : r < 5220
  · exact checked (a := 4970) (n := 250) (by decide) (by omega) (by omega)
  exact checked (a := 5220) (n := 12) (by decide) (by omega) (by omega)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 970 ≤ r)
    (hex : (∑ d ∈ (37662217905 * r^2 * s).properDivisors, d) = 37662217905 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 37662217905) ∧ (∀ i ∈ b, i ∣ 37662217905)) :
    Nat.Pseudoperfect (37662217905 * r^2 * s) := by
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
  have sub : a ∪ u ⊆ (37662217905 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 37662217905 * r^2 := by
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
  refine ⟨by positivity, (37662217905 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 970 ≤ r) (ls : 970 ≤ s)
    (cap : 37662217905 * r^2 * s < 10^21)
    (hw : Nat.Weird (37662217905 * r^2 * s))
    (proper : ∀ d ∈ (37662217905 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 970^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 27372998 := by
    have h := Nat.mul_le_mul_left (37662217905 * r^2) ls
    linarith only [h, cap]
  have limit : r ≤ 5231 := by
    by_contra! bad
    have h := Nat.pow_le_pow_left (show 5232 ≤ r by omega) 2
    linarith only [upper, h]
  have high : s ≤ 28219 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 37662217905 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (37662217905 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 37662217905 * r^2 * s = 37662217905 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 37662217905 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (37662217905 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 37662217905 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 37662217905 * r^2 * s < ∑ d ∈ (37662217905 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*37662217905*r^2*s = num r * (s+1) := by linarith only [sig]
  have low : E ≠ 30 := by
    intro eq
    have ok := remainder lo limit
    unfold test at ok
    rw [decide_eq_true_eq] at ok
    apply ok
    have big : 30 ≤ num r := by unfold num; linarith only [Nat.zero_le r, Nat.zero_le (r^2)]
    have hh : num r < 2*37662217905*r^2 := by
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
    exact aux (x := 2510814527 * r^2*s) (y := 2508226560 * (1+r+r^2)*(s+1))
      hpos low (by linarith only [he])
  have hmax : E ≤ 37522567855 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 37662217905)
    (ineq : 2 * (37662217905 * r) * (r + 1) ≤ 75246796800 * (1 + r + r^2)) :
    ¬ Nat.Deficient (37662217905 * r) := by
  intro hd
  have small := small_sum hd
  have full := V1.sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 37662217905 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient269

set_option maxHeartbeats 12000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (269, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 271) ∧ ys.length = 2 →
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
  have hx7 : x7 = 269 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 269^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 37662217905 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 269^e7 * p^a * q^b := by
    rw [show 37662217905 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 269 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 269 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (37662217905 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 37662217905 * p by positivity)
  have strong := Deficient269.V1.cutoff hp lo hd
  have one3 : e3 = 1 := by
    by_contra bad
    have hv : 37662217905 * 19 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 269^e7 * p^a * q^b := by
      rw [show 37662217905 * 19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 269 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 (show 2 ≤ e3 by omega))) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 269 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 37662217905 * 19 < 37662217905 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 37662217905 strong) (show 970 ≤ q by omega)
      omega
    exact Deficient269.no_extra (r := 19) (m := 1982221995) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 37662217905 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 269^e7 * p^a * q^b := by
      rw [show 37662217905 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 269 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 269 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 37662217905 * 23 < 37662217905 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 37662217905 strong) (show 970 ≤ q by omega)
      omega
    exact Deficient269.no_extra (r := 23) (m := 1637487735) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one5 : e5 = 1 := by
    by_contra bad
    have hv : 1167528755055 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 269^e7 * p^a * q^b := by
      rw [show 1167528755055 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 269 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 53 he6)) (pow_dvd_pow 269 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    have high : 42189 ≤ p := by
      apply Deficient269.V31.cutoff hp lo
      apply hproper
      apply Nat.mem_properDivisors.mpr
      refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
        (show 0 < 1167528755055 * p by positivity)
    have limit := Nat.mul_le_mul (Nat.mul_le_mul_left 1167528755055 high) (show 42189 ≤ q by omega)
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) limit)) (hv'.trans_lt hlt)
  have cut6 : 2 ≤ e6 → 1466 ≤ p := by
    intro large
    have hv : 1996097548965 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 269^e7 * p^a * q^b := by
      rw [show 1996097548965 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 269 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 (show 2 ≤ e6 by omega))) (pow_dvd_pow 269 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient269.V53.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 1996097548965 * p by positivity)
  have cut7 : 2 ≤ e7 → 983 ≤ p := by
    intro large
    have hv : 10131136616445 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 269^e7 * p^a * q^b := by
      rw [show 10131136616445 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 269^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 269 (show 2 ≤ e7 by omega))) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient269.V269.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 10131136616445 * p by positivity)
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  have cut8 : 3 ≤ e6 → 1481 ≤ p := by
    intro large
    have hv : 105793170095145 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 269^e7 * p^a * q^b := by
      rw [show 105793170095145 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 269 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 (show 3 ≤ e6 by omega))) (pow_dvd_pow 269 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient269.V2809.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 105793170095145 * p by positivity)
  rw [one0, one1, one2, one3, one4, one5, pow_one, pow_one, pow_one, pow_one,
    pow_one, pow_one] at hlt hw hproper
  have high : 970 ≤ q := by omega
  have suffix : (a = 1 ∧ b = 1) ∨
      (e6 = 1 ∧ e7 = 1 ∧ ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2))) := by
    have bad1131 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 3 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 3).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 269) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1122 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 269) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1113 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 3 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 3).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 269) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad2121 : ¬ (2 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 269) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad2112 : ¬ (2 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 269) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1221 : ¬ (1 ≤ e6 ∧ 2 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 269) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1212 : ¬ (1 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 269) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    omega
  rcases suffix with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [pow_one, pow_one] at hlt hw
    have bad41 : ¬ (4 ≤ e6 ∧ 1 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut6 (by omega)
      have hq' : 1466 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 269) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad13 : ¬ (1 ≤ e6 ∧ 3 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut7 (by omega)
      have hq' : 983 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 269) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad22 : ¬ (2 ≤ e6 ∧ 2 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut6 (by omega)
      have hq' : 1466 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 269) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have cases : (e6 = 1 ∧ e7 = 1) ∨ (e6 = 2 ∧ e7 = 1) ∨ (e6 = 3 ∧ e7 = 1) ∨
        (e6 = 1 ∧ e7 = 2) := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Deficient269.V1.two_primes hp hq strong (by omega) hlt hw
    · exact Deficient269.V53.two_primes hp hq (cut6 le_rfl) (by omega) hlt hw
    · exact Deficient269.V2809.two_primes hp hq (cut8 le_rfl) (by omega) hlt hw
    · exact Deficient269.V269.two_primes hp hq (cut7 le_rfl) (by omega) hlt hw
  · rw [pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient269.square_tail hp hq (by omega) strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient269.square_tail hq hp (by omega) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  exact close_case
