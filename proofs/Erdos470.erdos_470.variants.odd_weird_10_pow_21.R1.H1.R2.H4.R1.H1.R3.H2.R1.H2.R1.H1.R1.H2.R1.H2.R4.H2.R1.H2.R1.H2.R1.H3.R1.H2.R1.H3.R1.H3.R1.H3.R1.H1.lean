import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends my proof in PR 272036. Four possible prefixes have
-- explicit divisor interval certificates. If a tail prime occurs
-- twice, scale by its square and check the remaining small excess
-- on the entire size-bounded interval for that prime.

namespace Deficient257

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 259 ≤ p) :
    p.Coprime 35982118965 := by
  rw [show 35982118965 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 257 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 257 → p.Coprime k := by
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
  have c7 : p.Coprime (257) := by
    exact h 257 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 35982118965, d) = 71902494720 := by
  rw [show 35982118965 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 257 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (257) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 257 by norm_num)]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 35982118965 ∧ x ≤ m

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
    (div : d ∣ 35982118965) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 35982118965 ∧ d+30 ≤ total) &&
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
lemma block : covers 11994039655 35892832637 :=
  follow [
    39, 69, 115, 257, 465, 897, 1767, 3565, 6555,
    13621, 24645, 50115, 93651, 190437, 384215, 756865, 1505465, 1553565,
    1566415, 1684635, 1967849, 2029105, 2111255, 2153973, 2270595, 2382133, 2456285,
    2641665, 2656095, 2748615, 3364387, 3481579, 3589955, 3881985, 4072679, 4380051,
    4516395, 4699245, 5489263, 5903547, 5952377, 6087315, 6333765, 7146399, 7300085,
    7368855, 8022769, 9333883, 9711773, 9839245, 10093161, 10444737, 10769865, 11910665,
    12218037, 16467789, 16821935, 17407895, 17857131, 20363395, 21900255, 24068307, 27446315,
    28001649, 29135319, 29517735, 29761885, 35731995, 40113845, 45260527, 46669415, 48558865,
    50465805, 52223685, 61090185, 77380901, 82338945, 89285655, 104295997, 120341535, 126253049,
    135781581, 140008245, 145676595, 184523687, 226302635, 232142703, 312887991, 378759147, 386904505,
    521479985, 553571061, 631265245, 678907905, 922618435, 1160713515, 1564439955, 1893795735, 2398807931,
    2767855305, 7196423793, 11994039655] seed (by decide)

namespace Lucas136873151321

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 136873151321) (b : Bool) : ZMod 136873151321 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 136873151321) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 136873151321) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 136873151321) ^ ((136873151321 - 1 : ℕ) / 1) = 1 := by
  rw [show (136873151321 - 1 : ℕ) / 1 =
        [true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, false, false, false, true, true, false, true, false, false, false, true, false, true, true, false, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 136873151321) ^ ((136873151321 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (136873151321 - 1 : ℕ) / 2 =
        [true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, false, false, false, true, true, false, true, false, false, false, true, false, true, true, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 136873151321) ^ ((136873151321 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (136873151321 - 1 : ℕ) / 5 =
        [true, true, false, false, true, false, true, true, true, true, true, true, false, true, false, false, true, true, true, true, false, true, true, false, true, false, true, false, true, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 136873151321) ^ ((136873151321 - 1 : ℕ) / 37) ≠ 1 := by
  rw [show (136873151321 - 1 : ℕ) / 37 =
        [true, true, false, true, true, true, false, false, false, true, true, true, true, true, true, false, false, true, true, true, false, false, true, false, false, true, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 136873151321) ^ ((136873151321 - 1 : ℕ) / 349) ≠ 1 := by
  rw [show (136873151321 - 1 : ℕ) / 349 =
        [true, false, true, true, true, false, true, true, false, false, false, false, false, false, true, false, false, true, false, true, true, false, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (3 : ZMod 136873151321) ^ ((136873151321 - 1 : ℕ) / 264991) ≠ 1 := by
  rw [show (136873151321 - 1 : ℕ) / 264991 =
        [true, true, true, true, true, true, false, false, false, false, true, true, false, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 136873151321 := by
  apply lucas_primality 136873151321 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 136873151321 - 1 = (2^3 * 5 * 37 * 349 * 264991 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 37 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 349 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 264991 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas136873151321

namespace Lucas5201179750199

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 5201179750199) (b : Bool) : ZMod 5201179750199 :=
  if b then a * a * 11 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (11 : ZMod 5201179750199) ^ (l.foldl digit n) =
      l.foldl squareBit ((11 : ZMod 5201179750199) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (11 : ZMod 5201179750199) ^ ((5201179750199 - 1 : ℕ) / 1) = 1 := by
  rw [show (5201179750199 - 1 : ℕ) / 1 =
        [true, false, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, false, true, false, true, false, true, true, true, true, false, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (11 : ZMod 5201179750199) ^ ((5201179750199 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (5201179750199 - 1 : ℕ) / 2 =
        [true, false, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, false, true, false, true, false, true, true, true, true, false, false, true, true, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (11 : ZMod 5201179750199) ^ ((5201179750199 - 1 : ℕ) / 19) ≠ 1 := by
  rw [show (5201179750199 - 1 : ℕ) / 19 =
        [true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, false, false, false, true, true, false, true, false, false, false, true, false, true, true, false, true, false, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (11 : ZMod 5201179750199) ^ ((5201179750199 - 1 : ℕ) / 136873151321) ≠ 1 := by
  rw [show (5201179750199 - 1 : ℕ) / 136873151321 =
        [true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 5201179750199 := by
  apply lucas_primality 5201179750199 11
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 5201179750199 - 1 = (2 * 19 * 136873151321 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 19 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 136873151321 := (Nat.prime_dvd_prime_iff_eq hr Lucas136873151321.check).mp h
    subst r
    exact powerCase3

end Lucas5201179750199

namespace Lucas249656628009553

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 249656628009553) (b : Bool) : ZMod 249656628009553 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 249656628009553) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 249656628009553) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 249656628009553) ^ ((249656628009553 - 1 : ℕ) / 1) = 1 := by
  rw [show (249656628009553 - 1 : ℕ) / 1 =
        [true, true, true, false, false, false, true, true, false, false, false, false, true, true, true, true, true, false, true, true, false, true, true, false, true, false, true, false, false, false, false, false, true, true, false, true, true, false, true, false, false, true, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 249656628009553) ^ ((249656628009553 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (249656628009553 - 1 : ℕ) / 2 =
        [true, true, true, false, false, false, true, true, false, false, false, false, true, true, true, true, true, false, true, true, false, true, true, false, true, false, true, false, false, false, false, false, true, true, false, true, true, false, true, false, false, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 249656628009553) ^ ((249656628009553 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (249656628009553 - 1 : ℕ) / 3 =
        [true, false, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, false, false, true, true, true, true, false, false, false, true, false, true, false, true, true, true, true, false, false, true, true, false, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 249656628009553) ^ ((249656628009553 - 1 : ℕ) / 5201179750199) ≠ 1 := by
  rw [show (249656628009553 - 1 : ℕ) / 5201179750199 =
        [true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 249656628009553 := by
  apply lucas_primality 249656628009553 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 249656628009553 - 1 = (2^4 * 3 * 5201179750199 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 5201179750199 := (Nat.prime_dvd_prime_iff_eq hr Lucas5201179750199.check).mp h
    subst r
    exact powerCase3

end Lucas249656628009553

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1165 ≤ p) (ord : p ≤ q) (hi : q ≤ 23855434)
    (he : 30 + 61743210 * (p * q) = 71902494720 * (p + q + 1)) : False := by
  have h1 : 2396749824 ≤ 2058107 * p := by linarith only [lo]
  have h2 : 2396749824 ≤ 2058107 * q := by linarith only [lo, ord]
  have eqn : (2058107 * p - 2396749824) * (2058107 * q - 2396749824) =
      249656628009553 * 23029 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (2058107*p - 2396749824 + 2396749824) * (2058107*q - 2396749824 + 2396749824) =
        2058107*p*(2058107*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 249656628009553 ∣ (2058107 * p - 2396749824) * (2058107 * q - 2396749824) :=
    ⟨23029, eqn⟩
  have none : ∀ x : ℕ, 1165 ≤ x → x ≤ 23855434 → ¬ 249656628009553 ∣ 2058107 * x - 2396749824 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 2058107 * x - 2396749824 < 249656628009553 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas249656628009553.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1165 ≤ p) (hi : p ≤ 23855434)
    (small : 31 ≤ E) (big : E ≤ 35892832637 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 35982118965) ∧ (∀ i ∈ b, i ∣ 35982118965) := by
  by_cases h : E ≤ 35892832637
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
  have uk : k ≤ 35892832637 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 35892832638 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1165 ≤ p) (lt : p < q) (hi : q ≤ 23855434)
    (small : 31 ≤ E) (big : E ≤ 35982118965 * p + 35892832637 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 35982118965) ∧ (∀ i ∈ b, i ∣ 35982118965) ∧ (∀ i ∈ c, i ∣ 35982118965) := by
  by_cases low : E ≤ 35892832637 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 35982118965 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 35982118965 * p by omega) (by omega)
    refine ⟨a, {35982118965}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 17991059482 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 17991059482 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 35982118965) : p * i ∈ (35982118965 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 35982118965 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1165 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (35982118965 * p * q).properDivisors, d) = 35982118965 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 35982118965) ∧ (∀ i ∈ b, i ∣ 35982118965) ∧ (∀ i ∈ c, i ∣ 35982118965)) :
    Nat.Pseudoperfect (35982118965 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (35982118965 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 35982118965 < 35982118965 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 35982118965 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (35982118965 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1165 ≤ p) (lt : p < q)
    (bound : 35982118965 * p * q < 10 ^ 21) : ¬ Nat.Weird (35982118965 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (35982118965 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (35982118965 * p * q).divisors, d) = 71902494720 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 35982118965 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 35982118965 * p * q < ∑ d ∈ (35982118965 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 61743210 * (p * q) = 71902494720 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1165 * p + 1165 * q ≤ p * q + 1165 * 1165 := by
    nlinarith only [lo, show 1165 ≤ q from lo.trans lt.le]
  have hi : q ≤ 23855434 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 35982118965 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 35982118965 * p + 35892832637 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 2058107*(p*q)) (v := 2396749824*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 259 ≤ p)
    (hd : Nat.Deficient (35982118965 * p)) : 1165 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V53

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 259 ≤ p) :
    p.Coprime 1907052305145 := by
  rw [show 1907052305145 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 257 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 257 → p.Coprime k := by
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
  have c7 : p.Coprime (257) := by
    exact h 257 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1907052305145, d) = 3812163747840 := by
  have h53 : (∑ d ∈ ((53 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (53 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1907052305145 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 257 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53^2) (257) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 257 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1907052305145 ∧ x ≤ m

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
    (div : d ∣ 1907052305145) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 1907052305145 ∧ d+30 ≤ total) &&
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
lemma block : covers 635684101715 1903520986192 :=
  follow [
    39, 69, 115, 257, 465, 897, 1767, 3565, 6555,
    13621, 24645, 50115, 93651, 193821, 384215, 756865, 1505465, 2748615,
    5660135, 10828695, 21900255, 41149041, 77380901, 78109863, 79789645, 82338945, 83019995,
    89285655, 104295997, 107542565, 111896515, 114160569, 120341535, 126253049, 130183105, 135781581,
    140008245, 140773035, 145676595, 178312511, 184523687, 190267615, 205745205, 215851987, 226302635,
    232142703, 239368935, 249059985, 290930939, 312887991, 315475981, 322627695, 335689545, 378759147,
    386904505, 390549315, 425206757, 494695799, 514723969, 521479985, 534937533, 553571061, 570802845,
    631265245, 647555961, 678907905, 872792817, 891562555, 922618435, 946427943, 1079259935, 1160713515,
    1275620271, 1454654695, 1484087397, 1544171907, 1564439955, 1577379905, 1893795735, 2126033785, 2398807931,
    2473478995, 2573619845, 2674687665, 2767855305, 3237779805, 4101187753, 4363964085, 4732139715, 5527687841,
    6378101355, 6691411597, 7196423793, 7420436985, 7720859535, 9779755411, 11994039655, 12303563259, 16583063523,
    20074234791, 20505938765, 27638439205, 29339266233, 33457057985, 35982118965, 48898777055, 61517816295, 82915317615,
    100371173955, 127136820343, 146696331165, 381410461029, 635684101715] seed (by decide)

namespace Lucas12981667

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 12981667) (b : Bool) : ZMod 12981667 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 12981667) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 12981667) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 12981667) ^ ((12981667 - 1 : ℕ) / 1) = 1 := by
  rw [show (12981667 - 1 : ℕ) / 1 =
        [true, true, false, false, false, true, true, false, false, false, false, true, false, true, false, true, true, false, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 12981667) ^ ((12981667 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (12981667 - 1 : ℕ) / 2 =
        [true, true, false, false, false, true, true, false, false, false, false, true, false, true, false, true, true, false, true, false, false, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 12981667) ^ ((12981667 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (12981667 - 1 : ℕ) / 3 =
        [true, false, false, false, false, true, false, false, false, false, false, false, true, true, true, false, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 12981667) ^ ((12981667 - 1 : ℕ) / 41) ≠ 1 := by
  rw [show (12981667 - 1 : ℕ) / 41 =
        [true, false, false, true, true, false, true, false, true, false, false, true, true, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 12981667) ^ ((12981667 - 1 : ℕ) / 113) ≠ 1 := by
  rw [show (12981667 - 1 : ℕ) / 113 =
        [true, true, true, false, false, false, false, false, false, true, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (3 : ZMod 12981667) ^ ((12981667 - 1 : ℕ) / 467) ≠ 1 := by
  rw [show (12981667 - 1 : ℕ) / 467 =
        [true, true, false, true, true, false, false, true, false, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 12981667 := by
  apply lucas_primality 12981667 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 12981667 - 1 = (2 * 3 * 41 * 113 * 467 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 41 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 113 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 467 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas12981667

namespace Lucas2461298099867

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2461298099867) (b : Bool) : ZMod 2461298099867 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 2461298099867) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 2461298099867) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 2461298099867) ^ ((2461298099867 - 1 : ℕ) / 1) = 1 := by
  rw [show (2461298099867 - 1 : ℕ) / 1 =
        [true, false, false, false, true, true, true, true, false, true, false, false, false, true, false, false, false, false, true, true, false, false, true, true, false, false, true, false, false, false, false, true, true, false, true, false, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 2461298099867) ^ ((2461298099867 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2461298099867 - 1 : ℕ) / 2 =
        [true, false, false, false, true, true, true, true, false, true, false, false, false, true, false, false, false, false, true, true, false, false, true, true, false, false, true, false, false, false, false, true, true, false, true, false, false, true, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 2461298099867) ^ ((2461298099867 - 1 : ℕ) / 47) ≠ 1 := by
  rw [show (2461298099867 - 1 : ℕ) / 47 =
        [true, true, false, false, false, false, true, true, false, false, false, true, false, true, true, false, false, false, false, false, true, true, true, true, false, false, true, false, true, false, false, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 2461298099867) ^ ((2461298099867 - 1 : ℕ) / 2017) ≠ 1 := by
  rw [show (2461298099867 - 1 : ℕ) / 2017 =
        [true, false, false, true, false, false, false, true, false, true, true, true, false, true, true, true, true, true, true, false, false, false, true, true, true, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 2461298099867) ^ ((2461298099867 - 1 : ℕ) / 12981667) ≠ 1 := by
  rw [show (2461298099867 - 1 : ℕ) / 12981667 =
        [true, false, true, true, true, false, false, true, false, false, true, false, false, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2461298099867 := by
  apply lucas_primality 2461298099867 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2461298099867 - 1 = (2 * 47 * 2017 * 12981667 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 47 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 2017 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 12981667 := (Nat.prime_dvd_prime_iff_eq hr Lucas12981667.check).mp h
    subst r
    exact powerCase4

end Lucas2461298099867

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1965 ≤ p) (ord : p ≤ q) (hi : q ≤ 266854)
    (he : 30 + 1940862450 * (p * q) = 3812163747840 * (p + q + 1)) : False := by
  have h1 : 127072124928 ≤ 64695415 * p := by linarith only [lo]
  have h2 : 127072124928 ≤ 64695415 * q := by linarith only [lo, ord]
  have eqn : (64695415 * p - 127072124928) * (64695415 * q - 127072124928) =
      2461298099867 * 6563831467 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (64695415*p - 127072124928 + 127072124928) * (64695415*q - 127072124928 + 127072124928) =
        64695415*p*(64695415*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 2461298099867 ∣ (64695415 * p - 127072124928) * (64695415 * q - 127072124928) :=
    ⟨6563831467, eqn⟩
  have none : ∀ x : ℕ, 1965 ≤ x → x ≤ 266854 → ¬ 2461298099867 ∣ 64695415 * x - 127072124928 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 127072124928 ≤ 64695415 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 2461298099867 * (47515787*x) = 2461298099867 * (1807709499302*k + 93328592477) + 1934381899697 := by
      linarith only [heq]
    have le : 47515787*x ≤ 1807709499302*k + 93328592477 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 2461298099867 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 2461298099867 le
    linarith only [hle, eq, b]
  rcases Lucas2461298099867.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1965 ≤ p) (hi : p ≤ 266854)
    (small : 31 ≤ E) (big : E ≤ 1903520986192 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1907052305145) ∧ (∀ i ∈ b, i ∣ 1907052305145) := by
  by_cases h : E ≤ 1903520986192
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
  have uk : k ≤ 1903520986192 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1903520986193 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1965 ≤ p) (lt : p < q) (hi : q ≤ 266854)
    (small : 31 ≤ E) (big : E ≤ 1907052305145 * p + 1903520986192 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1907052305145) ∧ (∀ i ∈ b, i ∣ 1907052305145) ∧ (∀ i ∈ c, i ∣ 1907052305145) := by
  by_cases low : E ≤ 1903520986192 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1907052305145 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1907052305145 * p by omega) (by omega)
    refine ⟨a, {1907052305145}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 953526152572 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 953526152572 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1907052305145) : p * i ∈ (1907052305145 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1907052305145 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1965 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1907052305145 * p * q).properDivisors, d) = 1907052305145 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1907052305145) ∧ (∀ i ∈ b, i ∣ 1907052305145) ∧ (∀ i ∈ c, i ∣ 1907052305145)) :
    Nat.Pseudoperfect (1907052305145 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (1907052305145 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1907052305145 < 1907052305145 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1907052305145 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1907052305145 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1965 ≤ p) (lt : p < q)
    (bound : 1907052305145 * p * q < 10 ^ 21) : ¬ Nat.Weird (1907052305145 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1907052305145 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1907052305145 * p * q).divisors, d) = 3812163747840 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1907052305145 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1907052305145 * p * q < ∑ d ∈ (1907052305145 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 1940862450 * (p * q) = 3812163747840 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1965 * p + 1965 * q ≤ p * q + 1965 * 1965 := by
    nlinarith only [lo, show 1965 ≤ q from lo.trans lt.le]
  have hi : q ≤ 266854 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1907052305145 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1907052305145 * p + 1903520986192 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 64695415*(p*q)) (v := 127072124928*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 259 ≤ p)
    (hd : Nat.Deficient (1907052305145 * p)) : 1965 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V53

namespace V257

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 259 ≤ p) :
    p.Coprime 9247404574005 := by
  rw [show 9247404574005 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 257^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 257 → p.Coprime k := by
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
  have c7 : p.Coprime (257^2) := by
    apply Nat.Coprime.pow_right
    exact h 257 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 9247404574005, d) = 18479219834880 := by
  have h257 : (∑ d ∈ ((257 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (257 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 9247404574005 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 257^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (257^2) by decide).sum_divisors_mul,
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
    h257]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 9247404574005 ∧ x ≤ m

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
    (div : d ∣ 9247404574005) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 9247404574005 ∧ d+30 ≤ total) &&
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
lemma block : covers 3082468191335 9222546345399 :=
  follow [
    39, 69, 115, 257, 465, 897, 1767, 3565, 6555,
    13621, 24645, 50115, 93651, 190437, 384215, 756865, 1519127, 2748615,
    5489263, 10769865, 21900255, 40113845, 82338945, 145676595, 296229765, 521479985, 542592535,
    553571061, 583542915, 612208181, 631265245, 678907905, 682616415, 706394055, 864647459, 894765803,
    922618435, 997670145, 1046678503, 1125673107, 1160713515, 1207705965, 1410740591, 1517211579, 1529760889,
    1564439955, 1627777605, 1836624543, 1876121845, 1893795735, 2061851633, 2398807931, 2495925661, 2528685965,
    2593942377, 2684297409, 2767855305, 3061040905, 3140035509, 4232221773, 4323237295, 4473829015, 4589282667,
    5233392515, 5628365535, 6185554899, 7053702955, 7196423793, 7487776983, 7586057895, 7648804445, 9183122715,
    10309258165, 11631955439, 11994039655, 12479628305, 12969711885, 13421487045, 15700177545, 19886891557, 21161108865,
    22946413335, 26804071229, 30927774495, 32447033593, 34895866317, 35982118965, 37438884915, 47422587559, 58159777195,
    59660674671, 80412213687, 97341100779, 99434457785, 134020356145, 142267762677, 162235167965, 174479331585, 237112937795,
    298303373355, 402061068435, 486705503895, 616493638267, 711338813385, 1849480914801, 3082468191335] seed (by decide)

namespace Lucas24249881

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 24249881) (b : Bool) : ZMod 24249881 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 24249881) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 24249881) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 24249881) ^ ((24249881 - 1 : ℕ) / 1) = 1 := by
  rw [show (24249881 - 1 : ℕ) / 1 =
        [true, false, true, true, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 24249881) ^ ((24249881 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (24249881 - 1 : ℕ) / 2 =
        [true, false, true, true, true, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 24249881) ^ ((24249881 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (24249881 - 1 : ℕ) / 5 =
        [true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 24249881) ^ ((24249881 - 1 : ℕ) / 606247) ≠ 1 := by
  rw [show (24249881 - 1 : ℕ) / 606247 =
        [true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 24249881 := by
  apply lucas_primality 24249881 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 24249881 - 1 = (2^3 * 5 * 606247 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 606247 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas24249881

namespace Lucas109335637

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 109335637) (b : Bool) : ZMod 109335637 :=
  if b then a * a * 7 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (7 : ZMod 109335637) ^ (l.foldl digit n) =
      l.foldl squareBit ((7 : ZMod 109335637) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (7 : ZMod 109335637) ^ ((109335637 - 1 : ℕ) / 1) = 1 := by
  rw [show (109335637 - 1 : ℕ) / 1 =
        [true, true, false, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, true, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (7 : ZMod 109335637) ^ ((109335637 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (109335637 - 1 : ℕ) / 2 =
        [true, true, false, true, false, false, false, false, true, false, false, false, true, false, true, false, true, false, false, false, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (7 : ZMod 109335637) ^ ((109335637 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (109335637 - 1 : ℕ) / 3 =
        [true, false, false, false, true, false, true, true, false, false, false, false, false, true, true, true, false, false, false, false, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (7 : ZMod 109335637) ^ ((109335637 - 1 : ℕ) / 17) ≠ 1 := by
  rw [show (109335637 - 1 : ℕ) / 17 =
        [true, true, false, false, false, true, false, false, false, true, false, false, false, true, true, false, false, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (7 : ZMod 109335637) ^ ((109335637 - 1 : ℕ) / 31) ≠ 1 := by
  rw [show (109335637 - 1 : ℕ) / 31 =
        [true, true, false, true, false, true, true, true, false, true, false, false, false, true, false, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (7 : ZMod 109335637) ^ ((109335637 - 1 : ℕ) / 113) ≠ 1 := by
  rw [show (109335637 - 1 : ℕ) / 113 =
        [true, true, true, false, true, true, false, false, false, false, true, true, true, false, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 109335637 := by
  apply lucas_primality 109335637 7
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 109335637 - 1 = (2^2 * 3^3 * 17^2 * 31 * 113 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase3
  · have eq : r = 31 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 113 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas109335637

namespace Lucas8079660615844586241163

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 8079660615844586241163) (b : Bool) : ZMod 8079660615844586241163 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 8079660615844586241163) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 8079660615844586241163) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 8079660615844586241163) ^ ((8079660615844586241163 - 1 : ℕ) / 1) = 1 := by
  rw [show (8079660615844586241163 - 1 : ℕ) / 1 =
        [true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, false, true, false, true, false, false, true, true, false, true, false, true, false, true, false, true, true, true, true, false, false, true, false, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 8079660615844586241163) ^ ((8079660615844586241163 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (8079660615844586241163 - 1 : ℕ) / 2 =
        [true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, false, false, true, true, false, false, true, false, true, false, false, false, true, true, true, false, true, true, true, true, true, false, true, false, true, false, false, true, true, false, true, false, true, false, true, false, true, true, true, true, false, false, true, false, false, false, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 8079660615844586241163) ^ ((8079660615844586241163 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (8079660615844586241163 - 1 : ℕ) / 3 =
        [true, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, false, false, false, false, true, true, false, true, true, false, true, false, false, true, false, true, false, false, true, true, true, false, false, false, true, false, false, false, true, true, true, false, false, true, false, true, false, false, false, false, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 8079660615844586241163) ^ ((8079660615844586241163 - 1 : ℕ) / 79) ≠ 1 := by
  rw [show (8079660615844586241163 - 1 : ℕ) / 79 =
        [true, false, true, true, false, false, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true, false, false, true, false, true, false, true, true, false, false, true, false, true, false, false, true, true, false, true, true, false, true, true, false, true, false, false, false, false, true, false, true, true, true, true, true, false, false, true, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 8079660615844586241163) ^ ((8079660615844586241163 - 1 : ℕ) / 2143) ≠ 1 := by
  rw [show (8079660615844586241163 - 1 : ℕ) / 2143 =
        [true, true, false, true, false, false, false, true, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, true, false, true, false, true, false, true, false, true, true, true, false, true, true, true, false, false, false, false, true, true, true, true, false, true, false, true, true, true, true, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 8079660615844586241163) ^ ((8079660615844586241163 - 1 : ℕ) / 24249881) ≠ 1 := by
  rw [show (8079660615844586241163 - 1 : ℕ) / 24249881 =
        [true, false, false, true, false, true, true, true, true, false, false, false, false, false, true, true, true, false, true, false, true, false, true, false, true, false, false, false, true, true, true, true, false, true, true, false, false, true, true, true, false, false, false, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (2 : ZMod 8079660615844586241163) ^ ((8079660615844586241163 - 1 : ℕ) / 109335637) ≠ 1 := by
  rw [show (8079660615844586241163 - 1 : ℕ) / 109335637 =
        [true, false, false, false, false, true, true, false, false, true, true, false, true, false, true, true, false, true, false, true, false, true, false, true, true, false, false, true, true, false, false, true, false, true, false, false, true, false, false, false, true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 8079660615844586241163 := by
  apply lucas_primality 8079660615844586241163 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 8079660615844586241163 - 1 = (2 * 3^2 * 79 * 2143 * 24249881 * 109335637 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 79 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 2143 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 24249881 := (Nat.prime_dvd_prime_iff_eq hr Lucas24249881.check).mp h
    subst r
    exact powerCase5
  · have eq : r = 109335637 := (Nat.prime_dvd_prime_iff_eq hr Lucas109335637.check).mp h
    subst r
    exact powerCase6

end Lucas8079660615844586241163

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1186 ≤ p) (ord : p ≤ q) (hi : q ≤ 91179)
    (he : 30 + 15589313130 * (p * q) = 18479219834880 * (p + q + 1)) : False := by
  have h1 : 615973994496 ≤ 519643771 * p := by linarith only [lo]
  have h2 : 615973994496 ≤ 519643771 * q := by linarith only [lo, ord]
  have eqn : (519643771 * p - 615973994496) * (519643771 * q - 615973994496) =
      8079660615844586241163 * 47 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (519643771*p - 615973994496 + 615973994496) * (519643771*q - 615973994496 + 615973994496) =
        519643771*p*(519643771*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 8079660615844586241163 ∣ (519643771 * p - 615973994496) * (519643771 * q - 615973994496) :=
    ⟨47, eqn⟩
  have none : ∀ x : ℕ, 1186 ≤ x → x ≤ 91179 → ¬ 8079660615844586241163 ∣ 519643771 * x - 615973994496 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 519643771 * x - 615973994496 < 8079660615844586241163 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas8079660615844586241163.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1186 ≤ p) (hi : p ≤ 91179)
    (small : 31 ≤ E) (big : E ≤ 9222546345399 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 9247404574005) ∧ (∀ i ∈ b, i ∣ 9247404574005) := by
  by_cases h : E ≤ 9222546345399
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
  have uk : k ≤ 9222546345399 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 9222546345400 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1186 ≤ p) (lt : p < q) (hi : q ≤ 91179)
    (small : 31 ≤ E) (big : E ≤ 9247404574005 * p + 9222546345399 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 9247404574005) ∧ (∀ i ∈ b, i ∣ 9247404574005) ∧ (∀ i ∈ c, i ∣ 9247404574005) := by
  by_cases low : E ≤ 9222546345399 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 9247404574005 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 9247404574005 * p by omega) (by omega)
    refine ⟨a, {9247404574005}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 4623702287002 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 4623702287002 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 9247404574005) : p * i ∈ (9247404574005 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 9247404574005 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1186 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (9247404574005 * p * q).properDivisors, d) = 9247404574005 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 9247404574005) ∧ (∀ i ∈ b, i ∣ 9247404574005) ∧ (∀ i ∈ c, i ∣ 9247404574005)) :
    Nat.Pseudoperfect (9247404574005 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (9247404574005 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 9247404574005 < 9247404574005 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 9247404574005 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (9247404574005 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1186 ≤ p) (lt : p < q)
    (bound : 9247404574005 * p * q < 10 ^ 21) : ¬ Nat.Weird (9247404574005 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (9247404574005 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (9247404574005 * p * q).divisors, d) = 18479219834880 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 9247404574005 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 9247404574005 * p * q < ∑ d ∈ (9247404574005 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 15589313130 * (p * q) = 18479219834880 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1186 * p + 1186 * q ≤ p * q + 1186 * 1186 := by
    nlinarith only [lo, show 1186 ≤ q from lo.trans lt.le]
  have hi : q ≤ 91179 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 9247404574005 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 9247404574005 * p + 9222546345399 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 519643771*(p*q)) (v := 615973994496*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 259 ≤ p)
    (hd : Nat.Deficient (9247404574005 * p)) : 1186 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V257

namespace V2809

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 259 ≤ p) :
    p.Coprime 101073772172685 := by
  rw [show 101073772172685 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 257 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 257 → p.Coprime k := by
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
  have c7 : p.Coprime (257) := by
    exact h 257 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 101073772172685, d) = 202046010163200 := by
  have h53 : (∑ d ∈ ((53 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (53 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 101073772172685 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 257 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53^3) (257) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 257 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 101073772172685 ∧ x ≤ m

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
    (div : d ∣ 101073772172685) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 101073772172685 ∧ d+30 ≤ total) &&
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
lemma block : covers 33691257390895 100965298995622 :=
  follow [
    39, 69, 115, 257, 465, 897, 1767, 3565, 6555,
    13621, 24645, 50115, 93651, 193821, 384215, 756865, 1505465, 2828663,
    5806203, 10828695, 22379303, 44514223, 89285655, 178312511, 249059985, 263065659, 290930939,
    299987155, 312887991, 315475981, 318447903, 322627695, 325296245, 335689545, 378759147, 386904505,
    390549315, 425206757, 438442765, 494695799, 497398057, 514723969, 521479985, 530746505, 534937533,
    551589285, 553571061, 570802845, 573920835, 631265245, 647555961, 667713345, 678907905, 726966391,
    845770237, 872792817, 880011947, 891562555, 899961465, 922618435, 946427943, 975888735, 1079259935,
    1139951189, 1160713515, 1186103059, 1275620271, 1315328295, 1379940913, 1454654695, 1484087397, 1492194171,
    1544171907, 1564439955, 1577379905, 1592239515, 1893795735, 2016836719, 2126033785, 2180899173, 2398807931,
    2473478995, 2486990285, 2537310711, 2573619845, 2640035841, 2674687665, 2767855305, 3237779805, 3419853567,
    3558309177, 3634831955, 4101187753, 4139822739, 4228851185, 4363964085, 4400059735, 4732139715, 5527687841,
    5699755945, 5930515295, 6050510157, 6378101355, 6691411597, 6899704565, 7196423793, 7420436985, 7460970855,
    7720859535, 9450563083, 9779755411, 10084183595, 10904495865, 11440155311, 11994039655, 12303563259, 12686553555,
    13200179205, 15419339767, 16583063523, 16720226993, 17099267835, 17791545885, 20074234791, 20505938765, 20699113695,
    22535958121, 26218877347, 27280370357, 27638439205, 28351689249, 29339266233, 30252550785, 33457057985, 34320465933,
    35982118965, 46258019301, 47252815415, 48898777055, 50160680979, 57200776555, 61517816295, 67607874363, 77096698835,
    78656632041, 81841111071, 82915317615, 83601134965, 100371173955, 112679790605, 127136820343, 131094386735, 136401851785,
    141758446245, 146696331165, 171602329665, 217362950909, 231290096505, 250803404895, 292967455573, 338039371815, 354644814641,
    381410461029, 393283160205, 409205555355, 518327036783, 635684101715, 652088852727, 878902366719, 1063934443923, 1086814754545,
    1464837277865, 1554981110349, 1773224073205, 1907052305145, 2591635183915, 3260444263635, 4394511833595, 5319672219615, 6738251478179,
    7774905551745, 20214754434537, 33691257390895] seed (by decide)

namespace Lucas50128051

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 50128051) (b : Bool) : ZMod 50128051 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 50128051) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 50128051) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 50128051) ^ ((50128051 - 1 : ℕ) / 1) = 1 := by
  rw [show (50128051 - 1 : ℕ) / 1 =
        [true, false, true, true, true, true, true, true, false, false, true, true, true, false, false, true, false, false, true, false, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 50128051) ^ ((50128051 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (50128051 - 1 : ℕ) / 2 =
        [true, false, true, true, true, true, true, true, false, false, true, true, true, false, false, true, false, false, true, false, true, true, false, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 50128051) ^ ((50128051 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (50128051 - 1 : ℕ) / 3 =
        [true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, false, true, true, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 50128051) ^ ((50128051 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (50128051 - 1 : ℕ) / 5 =
        [true, false, false, true, true, false, false, false, true, true, true, true, true, false, true, false, true, false, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 50128051) ^ ((50128051 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (50128051 - 1 : ℕ) / 7 =
        [true, true, false, true, true, false, true, false, true, false, false, false, true, false, true, false, false, true, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 50128051) ^ ((50128051 - 1 : ℕ) / 47741) ≠ 1 := by
  rw [show (50128051 - 1 : ℕ) / 47741 =
        [true, false, false, false, false, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 50128051 := by
  apply lucas_primality 50128051 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 50128051 - 1 = (2 * 3 * 5^2 * 7 * 47741 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase3
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 47741 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas50128051

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1990 ≤ p) (ord : p ≤ q) (hi : q ≤ 4971)
    (he : 30 + 101534182170 * (p * q) = 202046010163200 * (p + q + 1)) : False := by
  have h1 : 6734867005440 ≤ 3384472739 * p := by linarith only [lo]
  have h2 : 6734867005440 ≤ 3384472739 * q := by linarith only [lo, ord]
  have eqn : (3384472739 * p - 6734867005440) * (3384472739 * q - 6734867005440) =
      50128051 * 905306044209559471 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (3384472739*p - 6734867005440 + 6734867005440) * (3384472739*q - 6734867005440 + 6734867005440) =
        3384472739*p*(3384472739*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 50128051 ∣ (3384472739 * p - 6734867005440) * (3384472739 * q - 6734867005440) :=
    ⟨905306044209559471, eqn⟩
  have none : ∀ x : ℕ, 1990 ≤ x → x ≤ 4971 → ¬ 50128051 ∣ 3384472739 * x - 6734867005440 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 6734867005440 ≤ 3384472739 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 50128051 * (1669580957*x) = 50128051 * (24728472*k + 3322350796518) + 1961262 := by
      linarith only [heq]
    have le : 1669580957*x ≤ 24728472*k + 3322350796518 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 50128051 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 50128051 le
    linarith only [hle, eq, b]
  rcases Lucas50128051.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1990 ≤ p) (hi : p ≤ 4971)
    (small : 31 ≤ E) (big : E ≤ 100965298995622 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 101073772172685) ∧ (∀ i ∈ b, i ∣ 101073772172685) := by
  by_cases h : E ≤ 100965298995622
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
  have uk : k ≤ 100965298995622 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 100965298995623 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1990 ≤ p) (lt : p < q) (hi : q ≤ 4971)
    (small : 31 ≤ E) (big : E ≤ 101073772172685 * p + 100965298995622 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 101073772172685) ∧ (∀ i ∈ b, i ∣ 101073772172685) ∧ (∀ i ∈ c, i ∣ 101073772172685) := by
  by_cases low : E ≤ 100965298995622 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 101073772172685 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 101073772172685 * p by omega) (by omega)
    refine ⟨a, {101073772172685}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 50536886086342 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 50536886086342 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 101073772172685) : p * i ∈ (101073772172685 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 101073772172685 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1990 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (101073772172685 * p * q).properDivisors, d) = 101073772172685 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 101073772172685) ∧ (∀ i ∈ b, i ∣ 101073772172685) ∧ (∀ i ∈ c, i ∣ 101073772172685)) :
    Nat.Pseudoperfect (101073772172685 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (101073772172685 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 101073772172685 < 101073772172685 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 101073772172685 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (101073772172685 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1990 ≤ p) (lt : p < q)
    (bound : 101073772172685 * p * q < 10 ^ 21) : ¬ Nat.Weird (101073772172685 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (101073772172685 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (101073772172685 * p * q).divisors, d) = 202046010163200 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 101073772172685 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 101073772172685 * p * q < ∑ d ∈ (101073772172685 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 101534182170 * (p * q) = 202046010163200 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1990 * p + 1990 * q ≤ p * q + 1990 * 1990 := by
    nlinarith only [lo, show 1990 ≤ q from lo.trans lt.le]
  have hi : q ≤ 4971 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 101073772172685 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 101073772172685 * p + 100965298995622 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 3384472739*(p*q)) (v := 6734867005440*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 259 ≤ p)
    (hd : Nat.Deficient (101073772172685 * p)) : 1990 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V2809

-- A repeated tail factor r satisfies 1165 ≤ r ≤ 4884.
-- For excess 30 the coefficient of the other prime would divide
-- the constant term. These are exact natural number remainders.
def num (r : ℕ) := 71902494720 * (1+r+r^2)
def test (r : ℕ) := decide (¬ 2*35982118965*r^2 - num r ∣ num r - 30)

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
lemma remainder {r : ℕ} (lo : 1165 ≤ r) (hi : r ≤ 4884) : test r = true := by
  by_cases h0 : r < 1415
  · exact checked (a := 1165) (n := 250) (by decide) (by omega) (by omega)
  by_cases h1 : r < 1665
  · exact checked (a := 1415) (n := 250) (by decide) (by omega) (by omega)
  by_cases h2 : r < 1915
  · exact checked (a := 1665) (n := 250) (by decide) (by omega) (by omega)
  by_cases h3 : r < 2165
  · exact checked (a := 1915) (n := 250) (by decide) (by omega) (by omega)
  by_cases h4 : r < 2415
  · exact checked (a := 2165) (n := 250) (by decide) (by omega) (by omega)
  by_cases h5 : r < 2665
  · exact checked (a := 2415) (n := 250) (by decide) (by omega) (by omega)
  by_cases h6 : r < 2915
  · exact checked (a := 2665) (n := 250) (by decide) (by omega) (by omega)
  by_cases h7 : r < 3165
  · exact checked (a := 2915) (n := 250) (by decide) (by omega) (by omega)
  by_cases h8 : r < 3415
  · exact checked (a := 3165) (n := 250) (by decide) (by omega) (by omega)
  by_cases h9 : r < 3665
  · exact checked (a := 3415) (n := 250) (by decide) (by omega) (by omega)
  by_cases h10 : r < 3915
  · exact checked (a := 3665) (n := 250) (by decide) (by omega) (by omega)
  by_cases h11 : r < 4165
  · exact checked (a := 3915) (n := 250) (by decide) (by omega) (by omega)
  by_cases h12 : r < 4415
  · exact checked (a := 4165) (n := 250) (by decide) (by omega) (by omega)
  by_cases h13 : r < 4665
  · exact checked (a := 4415) (n := 250) (by decide) (by omega) (by omega)
  exact checked (a := 4665) (n := 220) (by decide) (by omega) (by omega)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 1165 ≤ r)
    (hex : (∑ d ∈ (35982118965 * r^2 * s).properDivisors, d) = 35982118965 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 35982118965) ∧ (∀ i ∈ b, i ∣ 35982118965)) :
    Nat.Pseudoperfect (35982118965 * r^2 * s) := by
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
  have sub : a ∪ u ⊆ (35982118965 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 35982118965 * r^2 := by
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
  refine ⟨by positivity, (35982118965 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 1165 ≤ r) (ls : 1165 ≤ s)
    (cap : 35982118965 * r^2 * s < 10^21)
    (hw : Nat.Weird (35982118965 * r^2 * s))
    (proper : ∀ d ∈ (35982118965 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 1165^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 23855434 := by
    have h := Nat.mul_le_mul_left (35982118965 * r^2) ls
    linarith only [h, cap]
  have limit : r ≤ 4884 := by
    by_contra! bad
    have h := Nat.pow_le_pow_left (show 4885 ≤ r by omega) 2
    linarith only [upper, h]
  have high : s ≤ 20476 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 35982118965 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (35982118965 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 35982118965 * r^2 * s = 35982118965 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 35982118965 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (35982118965 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 35982118965 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 35982118965 * r^2 * s < ∑ d ∈ (35982118965 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*35982118965*r^2*s = num r * (s+1) := by linarith only [sig]
  have low : E ≠ 30 := by
    intro eq
    have ok := remainder lo limit
    unfold test at ok
    rw [decide_eq_true_eq] at ok
    apply ok
    have big : 30 ≤ num r := by unfold num; linarith only [Nat.zero_le r, Nat.zero_le (r^2)]
    have hh : num r < 2*35982118965*r^2 := by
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
    exact aux (x := 2398807931 * r^2*s) (y := 2396749824 * (1+r+r^2)*(s+1))
      hpos low (by linarith only [he])
  have hmax : E ≤ 35892832637 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 35982118965)
    (ineq : 2 * (35982118965 * r) * (r + 1) ≤ 71902494720 * (1 + r + r^2)) :
    ¬ Nat.Deficient (35982118965 * r) := by
  intro hd
  have small := small_sum hd
  have full := V1.sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 35982118965 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient257

set_option maxHeartbeats 12000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (257, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 259) ∧ ys.length = 2 →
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
  have hx7 : x7 = 257 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 35982118965 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^a * q^b := by
    rw [show 35982118965 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 257 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 257 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (35982118965 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 35982118965 * p by positivity)
  have strong := Deficient257.V1.cutoff hp lo hd
  have one3 : e3 = 1 := by
    by_contra bad
    have hv : 35982118965 * 19 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^a * q^b := by
      rw [show 35982118965 * 19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 257 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 (show 2 ≤ e3 by omega))) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 257 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 35982118965 * 19 < 35982118965 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 35982118965 strong) (show 1165 ≤ q by omega)
      omega
    exact Deficient257.no_extra (r := 19) (m := 1893795735) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 35982118965 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^a * q^b := by
      rw [show 35982118965 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 257 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 257 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 35982118965 * 23 < 35982118965 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 35982118965 strong) (show 1165 ≤ q by omega)
      omega
    exact Deficient257.no_extra (r := 23) (m := 1564439955) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one5 : e5 = 1 := by
    by_contra bad
    have hv : 35982118965 * 31 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^a * q^b := by
      rw [show 35982118965 * 31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 257 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 53 he6)) (pow_dvd_pow 257 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 35982118965 * 31 < 35982118965 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 35982118965 strong) (show 1165 ≤ q by omega)
      omega
    exact Deficient257.no_extra (r := 31) (m := 1160713515) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have cut6 : 2 ≤ e6 → 1965 ≤ p := by
    intro large
    have hv : 1907052305145 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^a * q^b := by
      rw [show 1907052305145 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 257 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 (show 2 ≤ e6 by omega))) (pow_dvd_pow 257 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient257.V53.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 1907052305145 * p by positivity)
  have cut7 : 2 ≤ e7 → 1186 ≤ p := by
    intro large
    have hv : 9247404574005 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^a * q^b := by
      rw [show 9247404574005 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 257^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 257 (show 2 ≤ e7 by omega))) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient257.V257.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 9247404574005 * p by positivity)
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  have cut8 : 3 ≤ e6 → 1990 ≤ p := by
    intro large
    have hv : 101073772172685 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 257^e7 * p^a * q^b := by
      rw [show 101073772172685 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 257 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 (show 3 ≤ e6 by omega))) (pow_dvd_pow 257 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient257.V2809.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 101073772172685 * p by positivity)
  rw [one0, one1, one2, one3, one4, one5, pow_one, pow_one, pow_one, pow_one,
    pow_one, pow_one] at hlt hw hproper
  have high : 1165 ≤ q := by omega
  have suffix : (a = 1 ∧ b = 1) ∨
      (e6 = 1 ∧ e7 = 1 ∧ ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2))) := by
    have bad1131 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 3 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 3).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 257) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1122 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 257) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1113 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 3 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 3).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 257) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad2121 : ¬ (2 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 257) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad2112 : ¬ (2 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 257) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1221 : ¬ (1 ≤ e6 ∧ 2 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 257) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1212 : ¬ (1 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 257) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    omega
  rcases suffix with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [pow_one, pow_one] at hlt hw
    have bad41 : ¬ (4 ≤ e6 ∧ 1 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut6 (by omega)
      have hq' : 1965 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 257) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad13 : ¬ (1 ≤ e6 ∧ 3 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut7 (by omega)
      have hq' : 1186 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 257) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad22 : ¬ (2 ≤ e6 ∧ 2 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut6 (by omega)
      have hq' : 1965 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 257) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have cases : (e6 = 1 ∧ e7 = 1) ∨ (e6 = 2 ∧ e7 = 1) ∨ (e6 = 3 ∧ e7 = 1) ∨
        (e6 = 1 ∧ e7 = 2) := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Deficient257.V1.two_primes hp hq strong (by omega) hlt hw
    · exact Deficient257.V53.two_primes hp hq (cut6 le_rfl) (by omega) hlt hw
    · exact Deficient257.V2809.two_primes hp hq (cut8 le_rfl) (by omega) hlt hw
    · exact Deficient257.V257.two_primes hp hq (cut7 le_rfl) (by omega) hlt hw
  · rw [pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient257.square_tail hp hq (by omega) strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient257.square_tail hq hp (by omega) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  exact close_case
