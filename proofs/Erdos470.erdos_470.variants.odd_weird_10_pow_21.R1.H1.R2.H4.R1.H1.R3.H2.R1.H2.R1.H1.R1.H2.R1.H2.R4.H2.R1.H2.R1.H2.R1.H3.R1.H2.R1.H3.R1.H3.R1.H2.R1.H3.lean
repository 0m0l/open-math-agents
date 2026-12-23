import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends my proof in PR 271708. Four possible prefixes have
-- explicit divisor interval certificates. If a tail prime occurs
-- twice, scale by its square and check the remaining small excess
-- on the entire size-bounded interval for that prime.

namespace Deficient251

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 253 ≤ p) :
    p.Coprime 35142069495 := by
  rw [show 35142069495 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 251 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 251 → p.Coprime k := by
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
  have c7 : p.Coprime (251) := by
    exact h 251 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 35142069495, d) = 70230343680 := by
  rw [show 35142069495 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 251 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (251) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 251 by norm_num)]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 35142069495 ∧ x ≤ m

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
    (div : d ∣ 35142069495) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 35142069495 ∧ d+30 ≤ total) &&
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
lemma block : covers 11714023165 35062603342 :=
  follow [
    39, 69, 115, 251, 465, 897, 1767, 3565, 6555,
    13547, 24645, 48945, 93651, 188945, 375245, 758271, 1473771, 1505465,
    1517295, 1529845, 1645305, 1921907, 2029105, 2061965, 2153973, 2217585, 2326519,
    2456285, 2594085, 2641665, 2684445, 3285841, 3400297, 3589955, 3791355, 3977597,
    4277793, 4516395, 4589535, 5361109, 5765721, 5813411, 6087315, 6185895, 6979557,
    7129655, 7368855, 7835467, 9333883, 9485039, 9609535, 9857523, 10200891, 10769865,
    11632595, 11932791, 16083327, 16429205, 17001485, 17440233, 19887985, 21388965, 23506401,
    26805545, 28001649, 28455117, 28828605, 29067055, 34897785, 39177335, 44203861, 46669415,
    47425195, 49287615, 51004455, 59663955, 75574343, 80416635, 87201165, 101861071, 117532005,
    123305507, 132611583, 140008245, 142275585, 180215741, 221019305, 226723029, 305583213, 369916521,
    377871715, 509305355, 540647223, 616527535, 663057915, 901078705, 1133615145, 1527916065, 1849582605,
    2342804633, 2703236115, 7028413899, 11714023165] seed (by decide)

namespace Lucas5125137353261

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 5125137353261) (b : Bool) : ZMod 5125137353261 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 5125137353261) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 5125137353261) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 5125137353261) ^ ((5125137353261 - 1 : ℕ) / 1) = 1 := by
  rw [show (5125137353261 - 1 : ℕ) / 1 =
        [true, false, false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, true, true, true, true, true, true, false, true, true, true, false, false, true, false, true, false, false, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 5125137353261) ^ ((5125137353261 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (5125137353261 - 1 : ℕ) / 2 =
        [true, false, false, true, false, true, false, true, false, false, true, false, true, false, false, true, false, false, true, true, true, true, true, true, true, false, true, true, true, false, false, true, false, true, false, false, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 5125137353261) ^ ((5125137353261 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (5125137353261 - 1 : ℕ) / 5 =
        [true, true, true, false, true, true, true, false, true, false, true, false, true, false, false, false, false, true, true, false, false, true, false, true, true, true, true, true, false, true, false, true, false, false, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 5125137353261) ^ ((5125137353261 - 1 : ℕ) / 191) ≠ 1 := by
  rw [show (5125137353261 - 1 : ℕ) / 191 =
        [true, true, false, false, false, true, true, true, true, true, true, false, true, true, false, false, false, false, true, true, true, false, true, false, true, false, false, true, true, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 5125137353261) ^ ((5125137353261 - 1 : ℕ) / 193) ≠ 1 := by
  rw [show (5125137353261 - 1 : ℕ) / 193 =
        [true, true, false, false, false, true, false, true, true, true, false, true, true, false, false, true, true, true, false, true, true, true, false, true, false, false, true, false, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 5125137353261) ^ ((5125137353261 - 1 : ℕ) / 373) ≠ 1 := by
  rw [show (5125137353261 - 1 : ℕ) / 373 =
        [true, true, false, false, true, true, false, false, true, false, true, true, true, true, true, true, false, false, true, false, false, false, true, true, true, true, true, true, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase6 :
    (2 : ZMod 5125137353261) ^ ((5125137353261 - 1 : ℕ) / 18637) ≠ 1 := by
  rw [show (5125137353261 - 1 : ℕ) / 18637 =
        [true, false, false, false, false, false, true, true, false, false, true, false, false, false, false, true, false, false, false, true, false, true, true, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 5125137353261 := by
  apply lucas_primality 5125137353261 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 5125137353261 - 1 = (2^2 * 5 * 191 * 193 * 373 * 18637 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((((h | h) | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 191 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 193 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 373 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5
  · have eq : r = 18637 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase6

end Lucas5125137353261

namespace Lucas676518130630453

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 676518130630453) (b : Bool) : ZMod 676518130630453 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 676518130630453) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 676518130630453) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 676518130630453) ^ ((676518130630453 - 1 : ℕ) / 1) = 1 := by
  rw [show (676518130630453 - 1 : ℕ) / 1 =
        [true, false, false, true, true, false, false, true, true, true, false, true, false, false, true, false, true, false, false, false, true, false, false, true, true, false, true, true, false, true, true, true, false, false, false, false, true, true, true, true, true, true, false, false, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 676518130630453) ^ ((676518130630453 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (676518130630453 - 1 : ℕ) / 2 =
        [true, false, false, true, true, false, false, true, true, true, false, true, false, false, true, false, true, false, false, false, true, false, false, true, true, false, true, true, false, true, true, true, false, false, false, false, true, true, true, true, true, true, false, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 676518130630453) ^ ((676518130630453 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (676518130630453 - 1 : ℕ) / 3 =
        [true, true, false, false, true, true, false, true, false, false, false, true, true, false, false, false, true, false, true, true, false, true, true, true, true, false, false, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 676518130630453) ^ ((676518130630453 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (676518130630453 - 1 : ℕ) / 11 =
        [true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, false, false, true, false, true, false, true, true, true, true, false, true, false, false, false, false, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 676518130630453) ^ ((676518130630453 - 1 : ℕ) / 5125137353261) ≠ 1 := by
  rw [show (676518130630453 - 1 : ℕ) / 5125137353261 =
        [true, false, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 676518130630453 := by
  apply lucas_primality 676518130630453 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 676518130630453 - 1 = (2^2 * 3 * 11 * 5125137353261 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 5125137353261 := (Nat.prime_dvd_prime_iff_eq hr Lucas5125137353261.check).mp h
    subst r
    exact powerCase4

end Lucas676518130630453

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1306 ≤ p) (ord : p ≤ q) (hi : q ≤ 21788608)
    (he : 30 + 53795310 * (p * q) = 70230343680 * (p + q + 1)) : False := by
  have h1 : 2341011456 ≤ 1793177 * p := by linarith only [lo]
  have h2 : 2341011456 ≤ 1793177 * q := by linarith only [lo, ord]
  have eqn : (1793177 * p - 2341011456) * (1793177 * q - 2341011456) =
      676518130630453 * 8107 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (1793177*p - 2341011456 + 2341011456) * (1793177*q - 2341011456 + 2341011456) =
        1793177*p*(1793177*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 676518130630453 ∣ (1793177 * p - 2341011456) * (1793177 * q - 2341011456) :=
    ⟨8107, eqn⟩
  have none : ∀ x : ℕ, 1306 ≤ x → x ≤ 21788608 → ¬ 676518130630453 ∣ 1793177 * x - 2341011456 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 1793177 * x - 2341011456 < 676518130630453 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas676518130630453.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1306 ≤ p) (hi : p ≤ 21788608)
    (small : 31 ≤ E) (big : E ≤ 35062603342 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 35142069495) ∧ (∀ i ∈ b, i ∣ 35142069495) := by
  by_cases h : E ≤ 35062603342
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
  have uk : k ≤ 35062603342 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 35062603343 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1306 ≤ p) (lt : p < q) (hi : q ≤ 21788608)
    (small : 31 ≤ E) (big : E ≤ 35142069495 * p + 35062603342 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 35142069495) ∧ (∀ i ∈ b, i ∣ 35142069495) ∧ (∀ i ∈ c, i ∣ 35142069495) := by
  by_cases low : E ≤ 35062603342 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 35142069495 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 35142069495 * p by omega) (by omega)
    refine ⟨a, {35142069495}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 17571034747 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 17571034747 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 35142069495) : p * i ∈ (35142069495 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 35142069495 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1306 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (35142069495 * p * q).properDivisors, d) = 35142069495 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 35142069495) ∧ (∀ i ∈ b, i ∣ 35142069495) ∧ (∀ i ∈ c, i ∣ 35142069495)) :
    Nat.Pseudoperfect (35142069495 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (35142069495 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 35142069495 < 35142069495 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 35142069495 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (35142069495 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1306 ≤ p) (lt : p < q)
    (bound : 35142069495 * p * q < 10 ^ 21) : ¬ Nat.Weird (35142069495 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (35142069495 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (35142069495 * p * q).divisors, d) = 70230343680 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 35142069495 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 35142069495 * p * q < ∑ d ∈ (35142069495 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 53795310 * (p * q) = 70230343680 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1306 * p + 1306 * q ≤ p * q + 1306 * 1306 := by
    nlinarith only [lo, show 1306 ≤ q from lo.trans lt.le]
  have hi : q ≤ 21788608 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 35142069495 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 35142069495 * p + 35062603342 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 1793177*(p*q)) (v := 2341011456*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 253 ≤ p)
    (hd : Nat.Deficient (35142069495 * p)) : 1306 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V53

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 253 ≤ p) :
    p.Coprime 1862529683235 := by
  rw [show 1862529683235 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 251 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 251 → p.Coprime k := by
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
  have c7 : p.Coprime (251) := by
    exact h 251 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1862529683235, d) = 3723508776960 := by
  have h53 : (∑ d ∈ ((53 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (53 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1862529683235 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 251 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53^2) (251) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 251 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1862529683235 ∧ x ≤ m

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
    (div : d ∣ 1862529683235) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 1862529683235 ∧ d+30 ≤ total) &&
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
lemma block : covers 620843227745 1860007514907 :=
  follow [
    39, 69, 115, 251, 465, 897, 1767, 3565, 6555,
    13547, 24645, 48945, 93651, 193821, 375245, 758271, 1517295, 2684445,
    5660135, 10769865, 21856829, 40188363, 45828835, 46669415, 47425195, 47873787, 48649071,
    49287615, 51004455, 59663955, 64525539, 65570487, 66980605, 75574343, 78109863, 79789645,
    80416635, 81081785, 87201165, 101861071, 107542565, 109284145, 114160569, 117532005, 123305507,
    130183105, 132611583, 137486505, 140008245, 142275585, 174149573, 180215741, 190267615, 200941815,
    210812641, 221019305, 226723029, 239368935, 243245355, 284138777, 305583213, 308110783, 322627695,
    327852435, 369916521, 377871715, 390549315, 415279751, 494695799, 502707067, 509305355, 522448719,
    540647223, 570802845, 616527535, 632437923, 663057915, 852416331, 870747865, 901078705, 924332349,
    1054063205, 1133615145, 1245839253, 1420693885, 1484087397, 1508121201, 1527916065, 1540553915, 1849582605,
    2076398755, 2342804633, 2473478995, 2513535335, 2612243595, 2703236115, 3162189615, 4005440179, 4262081655,
    4621661745, 5398636763, 6229196265, 6535191871, 7028413899, 7420436985, 7540606005, 9551434273, 11714023165,
    12016320537, 16195910289, 19605575613, 20027200895, 26993183815, 28654302819, 32675959355, 35142069495, 47757171365,
    60081602685, 80979551445, 98027878065, 124168645549, 143271514095, 372505936647, 620843227745] seed (by decide)

namespace Lucas2708085923

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2708085923) (b : Bool) : ZMod 2708085923 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 2708085923) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 2708085923) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 2708085923) ^ ((2708085923 - 1 : ℕ) / 1) = 1 := by
  rw [show (2708085923 - 1 : ℕ) / 1 =
        [true, false, true, false, false, false, false, true, false, true, true, false, true, false, true, false, false, false, false, true, true, true, false, false, true, false, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 2708085923) ^ ((2708085923 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2708085923 - 1 : ℕ) / 2 =
        [true, false, true, false, false, false, false, true, false, true, true, false, true, false, true, false, false, false, false, true, true, true, false, false, true, false, true, false, false, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 2708085923) ^ ((2708085923 - 1 : ℕ) / 19) ≠ 1 := by
  rw [show (2708085923 - 1 : ℕ) / 19 =
        [true, false, false, false, false, true, true, true, true, true, true, false, true, true, false, true, true, false, false, true, false, false, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 2708085923) ^ ((2708085923 - 1 : ℕ) / 431) ≠ 1 := by
  rw [show (2708085923 - 1 : ℕ) / 431 =
        [true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 2708085923) ^ ((2708085923 - 1 : ℕ) / 165349) ≠ 1 := by
  rw [show (2708085923 - 1 : ℕ) / 165349 =
        [true, true, true, true, true, true, true, true, true, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2708085923 := by
  apply lucas_primality 2708085923 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2708085923 - 1 = (2 * 19 * 431 * 165349 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 19 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 431 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 165349 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas2708085923

namespace Lucas199498190541194801

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 199498190541194801) (b : Bool) : ZMod 199498190541194801 :=
  if b then a * a * 6 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (6 : ZMod 199498190541194801) ^ (l.foldl digit n) =
      l.foldl squareBit ((6 : ZMod 199498190541194801) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (6 : ZMod 199498190541194801) ^ ((199498190541194801 - 1 : ℕ) / 1) = 1 := by
  rw [show (199498190541194801 - 1 : ℕ) / 1 =
        [true, false, true, true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, true, true, false, false, false, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (6 : ZMod 199498190541194801) ^ ((199498190541194801 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (199498190541194801 - 1 : ℕ) / 2 =
        [true, false, true, true, false, false, false, true, false, false, true, true, false, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, false, true, false, true, false, false, false, false, true, true, false, false, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (6 : ZMod 199498190541194801) ^ ((199498190541194801 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (199498190541194801 - 1 : ℕ) / 5 =
        [true, false, false, false, true, true, false, true, true, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, true, true, false, true, true, false, false, false, false, false, true, true, false, true, true, true, false, true, true, false, true, false, false, false, true, true, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (6 : ZMod 199498190541194801) ^ ((199498190541194801 - 1 : ℕ) / 43) ≠ 1 := by
  rw [show (199498190541194801 - 1 : ℕ) / 43 =
        [true, false, false, false, false, false, true, true, true, true, false, true, true, true, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, false, true, true, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (6 : ZMod 199498190541194801) ^ ((199498190541194801 - 1 : ℕ) / 4283) ≠ 1 := by
  rw [show (199498190541194801 - 1 : ℕ) / 4283 =
        [true, false, true, false, true, false, false, true, false, true, true, true, false, true, false, false, false, false, true, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false, true, true, true, true, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (6 : ZMod 199498190541194801) ^ ((199498190541194801 - 1 : ℕ) / 2708085923) ≠ 1 := by
  rw [show (199498190541194801 - 1 : ℕ) / 2708085923 =
        [true, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 199498190541194801 := by
  apply lucas_primality 199498190541194801 6
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 199498190541194801 - 1 = (2^4 * 5^2 * 43 * 4283 * 2708085923 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 43 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 4283 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 2708085923 := (Nat.prime_dvd_prime_iff_eq hr Lucas2708085923.check).mp h
    subst r
    exact powerCase5

end Lucas199498190541194801

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 2402 ≤ p) (ord : p ≤ q) (hi : q ≤ 223523)
    (he : 30 + 1550589510 * (p * q) = 3723508776960 * (p + q + 1)) : False := by
  have h1 : 124116959232 ≤ 51686317 * p := by linarith only [lo]
  have h2 : 124116959232 ≤ 51686317 * q := by linarith only [lo, ord]
  have eqn : (51686317 * p - 124116959232) * (51686317 * q - 124116959232) =
      199498190541194801 * 77251 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (51686317*p - 124116959232 + 124116959232) * (51686317*q - 124116959232 + 124116959232) =
        51686317*p*(51686317*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 199498190541194801 ∣ (51686317 * p - 124116959232) * (51686317 * q - 124116959232) :=
    ⟨77251, eqn⟩
  have none : ∀ x : ℕ, 2402 ≤ x → x ≤ 223523 → ¬ 199498190541194801 ∣ 51686317 * x - 124116959232 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 51686317 * x - 124116959232 < 199498190541194801 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas199498190541194801.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 2402 ≤ p) (hi : p ≤ 223523)
    (small : 31 ≤ E) (big : E ≤ 1860007514907 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1862529683235) ∧ (∀ i ∈ b, i ∣ 1862529683235) := by
  by_cases h : E ≤ 1860007514907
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
  have uk : k ≤ 1860007514907 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1860007514908 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 2402 ≤ p) (lt : p < q) (hi : q ≤ 223523)
    (small : 31 ≤ E) (big : E ≤ 1862529683235 * p + 1860007514907 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1862529683235) ∧ (∀ i ∈ b, i ∣ 1862529683235) ∧ (∀ i ∈ c, i ∣ 1862529683235) := by
  by_cases low : E ≤ 1860007514907 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1862529683235 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1862529683235 * p by omega) (by omega)
    refine ⟨a, {1862529683235}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 931264841617 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 931264841617 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1862529683235) : p * i ∈ (1862529683235 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1862529683235 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 2402 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1862529683235 * p * q).properDivisors, d) = 1862529683235 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1862529683235) ∧ (∀ i ∈ b, i ∣ 1862529683235) ∧ (∀ i ∈ c, i ∣ 1862529683235)) :
    Nat.Pseudoperfect (1862529683235 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (1862529683235 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1862529683235 < 1862529683235 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1862529683235 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1862529683235 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 2402 ≤ p) (lt : p < q)
    (bound : 1862529683235 * p * q < 10 ^ 21) : ¬ Nat.Weird (1862529683235 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1862529683235 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1862529683235 * p * q).divisors, d) = 3723508776960 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1862529683235 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1862529683235 * p * q < ∑ d ∈ (1862529683235 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 1550589510 * (p * q) = 3723508776960 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 2402 * p + 2402 * q ≤ p * q + 2402 * 2402 := by
    nlinarith only [lo, show 2402 ≤ q from lo.trans lt.le]
  have hi : q ≤ 223523 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1862529683235 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1862529683235 * p + 1860007514907 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 51686317*(p*q)) (v := 124116959232*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 253 ≤ p)
    (hd : Nat.Deficient (1862529683235 * p)) : 2402 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V53

namespace V251

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 253 ≤ p) :
    p.Coprime 8820659443245 := by
  rw [show 8820659443245 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 251^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 251 → p.Coprime k := by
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
  have c7 : p.Coprime (251^2) := by
    apply Nat.Coprime.pow_right
    exact h 251 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 8820659443245, d) = 17628094955520 := by
  have h251 : (∑ d ∈ ((251 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (251 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 8820659443245 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 251^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (251^2) by decide).sum_divisors_mul,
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
    h251]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 8820659443245 ∧ x ≤ m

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
    (div : d ∣ 8820659443245) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 8820659443245 ∧ d+30 ≤ total) &&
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
lemma block : covers 2940219814415 8795187862573 :=
  follow [
    39, 69, 115, 251, 465, 897, 1767, 3565, 6555,
    13547, 24645, 48945, 93651, 189003, 375245, 758271, 1505465, 2684445,
    5361109, 10769865, 21735345, 43407689, 82594311, 142275585, 310531929, 616527535, 663057915,
    673795695, 824746091, 853474547, 901078705, 951630105, 998376847, 1073726043, 1133615145, 1151973285,
    1345638359, 1447195971, 1459166161, 1527916065, 1552659645, 1751868807, 1789543405, 1849582605, 1966702217,
    2342804633, 2380744789, 2411993285, 2474238273, 2560423641, 2703236115, 2919781345, 2995130541, 4036915077,
    4123730455, 4267372735, 4377498483, 4991884235, 5368630215, 5900106651, 6728191795, 7028413899, 7142234367,
    7235979855, 7295830805, 8759344035, 9833511085, 11095169111, 11714023165, 11903723945, 12371191365, 12802118205,
    14975652705, 18969160093, 20184575385, 21887492415, 25567128821, 29500533255, 30949682257, 33285507333, 35142069495,
    35711171835, 45234150991, 55475845555, 56907480279, 76701386463, 92849046771, 94845800465, 127835644105, 135702452973,
    154748411285, 166427536665, 226170754955, 284537401395, 383506932315, 464245233855, 588043962883, 678512264865, 1764131888649,
    2940219814415] seed (by decide)

namespace Lucas9702743

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 9702743) (b : Bool) : ZMod 9702743 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 9702743) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 9702743) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 9702743) ^ ((9702743 - 1 : ℕ) / 1) = 1 := by
  rw [show (9702743 - 1 : ℕ) / 1 =
        [true, false, false, true, false, true, false, false, false, false, false, false, true, true, false, true, false, true, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 9702743) ^ ((9702743 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (9702743 - 1 : ℕ) / 2 =
        [true, false, false, true, false, true, false, false, false, false, false, false, true, true, false, true, false, true, false, true, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 9702743) ^ ((9702743 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (9702743 - 1 : ℕ) / 7 =
        [true, false, true, false, true, false, false, true, false, false, true, true, false, false, true, true, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 9702743) ^ ((9702743 - 1 : ℕ) / 563) ≠ 1 := by
  rw [show (9702743 - 1 : ℕ) / 563 =
        [true, false, false, false, false, true, true, false, true, false, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (5 : ZMod 9702743) ^ ((9702743 - 1 : ℕ) / 1231) ≠ 1 := by
  rw [show (9702743 - 1 : ℕ) / 1231 =
        [true, true, true, true, false, true, true, false, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 9702743 := by
  apply lucas_primality 9702743 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 9702743 - 1 = (2 * 7 * 563 * 1231 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 563 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 1231 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas9702743

namespace Lucas9197809556917447

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 9197809556917447) (b : Bool) : ZMod 9197809556917447 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 9197809556917447) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 9197809556917447) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 9197809556917447) ^ ((9197809556917447 - 1 : ℕ) / 1) = 1 := by
  rw [show (9197809556917447 - 1 : ℕ) / 1 =
        [true, false, false, false, false, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, false, false, false, false, true, true, false, false, true, true, false, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 9197809556917447) ^ ((9197809556917447 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (9197809556917447 - 1 : ℕ) / 2 =
        [true, false, false, false, false, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, false, false, false, false, true, true, false, false, true, true, false, false, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 9197809556917447) ^ ((9197809556917447 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (9197809556917447 - 1 : ℕ) / 3 =
        [true, false, true, false, true, true, true, false, false, true, false, false, false, true, true, true, false, false, true, true, true, true, true, true, true, false, false, true, false, false, false, true, true, true, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 9197809556917447) ^ ((9197809556917447 - 1 : ℕ) / 311) ≠ 1 := by
  rw [show (9197809556917447 - 1 : ℕ) / 311 =
        [true, true, false, true, false, true, true, true, false, false, true, false, true, true, true, true, true, false, true, false, false, false, true, true, false, true, false, false, false, true, true, false, true, false, true, false, false, false, true, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 9197809556917447) ^ ((9197809556917447 - 1 : ℕ) / 169339) ≠ 1 := by
  rw [show (9197809556917447 - 1 : ℕ) / 169339 =
        [true, true, false, false, true, false, true, false, false, true, false, true, false, true, true, true, true, false, true, true, true, false, true, true, false, true, false, false, false, true, true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (3 : ZMod 9197809556917447) ^ ((9197809556917447 - 1 : ℕ) / 9702743) ≠ 1 := by
  rw [show (9197809556917447 - 1 : ℕ) / 9702743 =
        [true, true, true, false, false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, true, true, true, true, false, true, false, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 9197809556917447 := by
  apply lucas_primality 9197809556917447 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 9197809556917447 - 1 = (2 * 3^2 * 311 * 169339 * 9702743 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 311 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 169339 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 9702743 := (Nat.prime_dvd_prime_iff_eq hr Lucas9702743.check).mp h
    subst r
    exact powerCase5

end Lucas9197809556917447

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1334 ≤ p) (ord : p ≤ q) (hi : q ≤ 84985)
    (he : 30 + 13223930970 * (p * q) = 17628094955520 * (p + q + 1)) : False := by
  have h1 : 587603165184 ≤ 440797699 * p := by linarith only [lo]
  have h2 : 587603165184 ≤ 440797699 * q := by linarith only [lo, ord]
  have eqn : (440797699 * p - 587603165184) * (440797699 * q - 587603165184) =
      9197809556917447 * 37567259 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (440797699*p - 587603165184 + 587603165184) * (440797699*q - 587603165184 + 587603165184) =
        440797699*p*(440797699*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 9197809556917447 ∣ (440797699 * p - 587603165184) * (440797699 * q - 587603165184) :=
    ⟨37567259, eqn⟩
  have none : ∀ x : ℕ, 1334 ≤ x → x ≤ 84985 → ¬ 9197809556917447 ∣ 440797699 * x - 587603165184 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 440797699 * x - 587603165184 < 9197809556917447 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas9197809556917447.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1334 ≤ p) (hi : p ≤ 84985)
    (small : 31 ≤ E) (big : E ≤ 8795187862573 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 8820659443245) ∧ (∀ i ∈ b, i ∣ 8820659443245) := by
  by_cases h : E ≤ 8795187862573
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
  have uk : k ≤ 8795187862573 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 8795187862574 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1334 ≤ p) (lt : p < q) (hi : q ≤ 84985)
    (small : 31 ≤ E) (big : E ≤ 8820659443245 * p + 8795187862573 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 8820659443245) ∧ (∀ i ∈ b, i ∣ 8820659443245) ∧ (∀ i ∈ c, i ∣ 8820659443245) := by
  by_cases low : E ≤ 8795187862573 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 8820659443245 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 8820659443245 * p by omega) (by omega)
    refine ⟨a, {8820659443245}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 4410329721622 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 4410329721622 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 8820659443245) : p * i ∈ (8820659443245 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 8820659443245 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1334 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (8820659443245 * p * q).properDivisors, d) = 8820659443245 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 8820659443245) ∧ (∀ i ∈ b, i ∣ 8820659443245) ∧ (∀ i ∈ c, i ∣ 8820659443245)) :
    Nat.Pseudoperfect (8820659443245 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (8820659443245 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 8820659443245 < 8820659443245 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 8820659443245 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (8820659443245 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1334 ≤ p) (lt : p < q)
    (bound : 8820659443245 * p * q < 10 ^ 21) : ¬ Nat.Weird (8820659443245 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (8820659443245 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (8820659443245 * p * q).divisors, d) = 17628094955520 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 8820659443245 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 8820659443245 * p * q < ∑ d ∈ (8820659443245 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 13223930970 * (p * q) = 17628094955520 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1334 * p + 1334 * q ≤ p * q + 1334 * 1334 := by
    nlinarith only [lo, show 1334 ≤ q from lo.trans lt.le]
  have hi : q ≤ 84985 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 8820659443245 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 8820659443245 * p + 8795187862573 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 440797699*(p*q)) (v := 587603165184*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 253 ≤ p)
    (hd : Nat.Deficient (8820659443245 * p)) : 1334 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V251

namespace V2809

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 253 ≤ p) :
    p.Coprime 98714073211455 := by
  rw [show 98714073211455 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 251 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 251 → p.Coprime k := by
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
  have c7 : p.Coprime (251) := by
    exact h 251 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 98714073211455, d) = 197347265740800 := by
  have h53 : (∑ d ∈ ((53 : ℕ)^3).divisors, d) = ∑ i ∈ Finset.range (3+1), (53 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 98714073211455 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 251 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53^3) (251) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 251 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 98714073211455 ∧ x ≤ m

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
    (div : d ∣ 98714073211455) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 98714073211455 ∧ d+30 ≤ total) &&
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
lemma block : covers 32904691070485 98631634316636 :=
  follow [
    39, 69, 115, 251, 465, 897, 1767, 3565, 6555,
    13547, 24645, 48945, 93651, 193821, 375245, 758271, 1517295, 2828663,
    5813411, 11632595, 23075935, 45828835, 51004455, 51362565, 59663955, 59997431, 64525539,
    65059249, 65570487, 66980605, 69227805, 75574343, 78109863, 79789645, 80416635, 81081785,
    87201165, 87688553, 101861071, 106149301, 107542565, 109284145, 110317857, 112104381, 114160569,
    117532005, 123305507, 130183105, 132611583, 133542669, 137486505, 140008245, 142275585, 174149573,
    179992293, 180215741, 183863095, 186840635, 190267615, 195177747, 200941815, 210812641, 221019305,
    222571115, 226723029, 239368935, 243245355, 263065659, 284138777, 299987155, 305583213, 308110783,
    318447903, 322627695, 325296245, 327852435, 369916521, 377871715, 390549315, 415279751, 438442765,
    485785651, 494695799, 502707067, 509305355, 522448719, 530746505, 540647223, 551589285, 560521905,
    570802845, 616527535, 632437923, 663057915, 667713345, 709994413, 845770237, 852416331, 859466921,
    870747865, 899961465, 901078705, 924332349, 975888735, 1054063205, 1133615145, 1139951189, 1158411937,
    1245839253, 1315328295, 1379940913, 1420693885, 1457356953, 1484087397, 1508121201, 1527916065, 1540553915,
    1592239515, 1849582605, 2016836719, 2076398755, 2129983239, 2342804633, 2428928255, 2473478995, 2513535335,
    2537310711, 2578400763, 2612243595, 2703236115, 3162189615, 3419853567, 3475235811, 3549972065, 4005440179,
    4139822739, 4228851185, 4262081655, 4297334605, 4621661745, 5398636763, 5699755945, 5792059685, 6050510157,
    6229196265, 6535191871, 6899704565, 7028413899, 7286784765, 7420436985, 7540606005, 9229927369, 9551434273,
    10084183595, 10649916195, 11173069973, 11714023165, 12016320537, 12686553555, 12892003815, 15059355181, 16195910289,
    16329871499, 17099267835, 17376179055, 19605575613, 20027200895, 20699113695, 22009826803, 26218877347, 26643474551,
    26993183815, 27689782107, 28654302819, 30252550785, 32675959355, 33519209919, 35142069495, 45178065543, 46149636845,
    47757171365, 48989614497, 55865349865, 60081602685, 66029480409, 75296775905, 78656632041, 79930423653, 80979551445,
    81649357495, 98027878065, 110049134015, 124168645549, 131094386735, 133217372755, 138448910535, 143271514095, 167596049595,
    212288329487, 225890327715, 244948072485, 286127748439, 330147402045, 346365169163, 372505936647, 393283160205, 399652118265,
    506226016469, 620843227745, 636864988461, 858383245317, 1039095507489, 1061441647435, 1430638742195, 1518678049407, 1731825845815,
    1862529683235, 2531130082345, 3184324942305, 4291916226585, 5195477537445, 6580938214097, 7593390247035, 19742814642291, 32904691070485] seed (by decide)

namespace Lucas47286779

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 47286779) (b : Bool) : ZMod 47286779 :=
  if b then a * a * 2 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (2 : ZMod 47286779) ^ (l.foldl digit n) =
      l.foldl squareBit ((2 : ZMod 47286779) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (2 : ZMod 47286779) ^ ((47286779 - 1 : ℕ) / 1) = 1 := by
  rw [show (47286779 - 1 : ℕ) / 1 =
        [true, false, true, true, false, true, false, false, false, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (2 : ZMod 47286779) ^ ((47286779 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (47286779 - 1 : ℕ) / 2 =
        [true, false, true, true, false, true, false, false, false, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (2 : ZMod 47286779) ^ ((47286779 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (47286779 - 1 : ℕ) / 7 =
        [true, true, false, false, true, true, true, false, false, false, true, false, false, true, true, true, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (2 : ZMod 47286779) ^ ((47286779 - 1 : ℕ) / 11) ≠ 1 := by
  rw [show (47286779 - 1 : ℕ) / 11 =
        [true, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (2 : ZMod 47286779) ^ ((47286779 - 1 : ℕ) / 199) ≠ 1 := by
  rw [show (47286779 - 1 : ℕ) / 199 =
        [true, true, true, false, true, false, false, false, false, false, false, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (2 : ZMod 47286779) ^ ((47286779 - 1 : ℕ) / 1543) ≠ 1 := by
  rw [show (47286779 - 1 : ℕ) / 1543 =
        [true, true, true, false, true, true, true, true, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 47286779 := by
  apply lucas_primality 47286779 2
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 47286779 - 1 = (2 * 7 * 11 * 199 * 1543 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 199 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 1543 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase5

end Lucas47286779

namespace Lucas44747668114817

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 44747668114817) (b : Bool) : ZMod 44747668114817 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 44747668114817) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 44747668114817) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 44747668114817) ^ ((44747668114817 - 1 : ℕ) / 1) = 1 := by
  rw [show (44747668114817 - 1 : ℕ) / 1 =
        [true, false, true, false, false, false, true, false, true, true, false, false, true, false, true, false, true, false, false, false, false, false, true, true, false, true, true, true, false, false, true, true, false, false, true, true, false, true, true, false, false, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 44747668114817) ^ ((44747668114817 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (44747668114817 - 1 : ℕ) / 2 =
        [true, false, true, false, false, false, true, false, true, true, false, false, true, false, true, false, true, false, false, false, false, false, true, true, false, true, true, true, false, false, true, true, false, false, true, true, false, true, true, false, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 44747668114817) ^ ((44747668114817 - 1 : ℕ) / 7393) ≠ 1 := by
  rw [show (44747668114817 - 1 : ℕ) / 7393 =
        [true, false, true, true, false, true, false, false, false, true, true, false, false, false, true, false, false, true, true, true, true, true, true, false, true, true, false, false, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 44747668114817) ^ ((44747668114817 - 1 : ℕ) / 47286779) ≠ 1 := by
  rw [show (44747668114817 - 1 : ℕ) / 47286779 =
        [true, true, true, false, false, true, true, true, false, false, false, false, true, false, false, false, false, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 44747668114817 := by
  apply lucas_primality 44747668114817 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 44747668114817 - 1 = (2^7 * 7393 * 47286779 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 7393 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 47286779 := (Nat.prime_dvd_prime_iff_eq hr Lucas47286779.check).mp h
    subst r
    exact powerCase3

end Lucas44747668114817

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 2440 ≤ p) (ord : p ≤ q) (hi : q ≤ 4151)
    (he : 30 + 80880682110 * (p * q) = 197347265740800 * (p + q + 1)) : False := by
  have h1 : 6578242191360 ≤ 2696022737 * p := by linarith only [lo]
  have h2 : 6578242191360 ≤ 2696022737 * q := by linarith only [lo, ord]
  have eqn : (2696022737 * p - 6578242191360) * (2696022737 * q - 6578242191360) =
      44747668114817 * 967447181999 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (2696022737*p - 6578242191360 + 6578242191360) * (2696022737*q - 6578242191360 + 6578242191360) =
        2696022737*p*(2696022737*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 44747668114817 ∣ (2696022737 * p - 6578242191360) * (2696022737 * q - 6578242191360) :=
    ⟨967447181999, eqn⟩
  have none : ∀ x : ℕ, 2440 ≤ x → x ≤ 4151 → ¬ 44747668114817 ∣ 2696022737 * x - 6578242191360 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 2696022737 * x - 6578242191360 < 44747668114817 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas44747668114817.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 2440 ≤ p) (hi : p ≤ 4151)
    (small : 31 ≤ E) (big : E ≤ 98631634316636 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 98714073211455) ∧ (∀ i ∈ b, i ∣ 98714073211455) := by
  by_cases h : E ≤ 98631634316636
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
  have uk : k ≤ 98631634316636 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 98631634316637 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 2440 ≤ p) (lt : p < q) (hi : q ≤ 4151)
    (small : 31 ≤ E) (big : E ≤ 98714073211455 * p + 98631634316636 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 98714073211455) ∧ (∀ i ∈ b, i ∣ 98714073211455) ∧ (∀ i ∈ c, i ∣ 98714073211455) := by
  by_cases low : E ≤ 98631634316636 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 98714073211455 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 98714073211455 * p by omega) (by omega)
    refine ⟨a, {98714073211455}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 49357036605727 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 49357036605727 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 98714073211455) : p * i ∈ (98714073211455 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 98714073211455 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 2440 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (98714073211455 * p * q).properDivisors, d) = 98714073211455 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 98714073211455) ∧ (∀ i ∈ b, i ∣ 98714073211455) ∧ (∀ i ∈ c, i ∣ 98714073211455)) :
    Nat.Pseudoperfect (98714073211455 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (98714073211455 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 98714073211455 < 98714073211455 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 98714073211455 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (98714073211455 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 2440 ≤ p) (lt : p < q)
    (bound : 98714073211455 * p * q < 10 ^ 21) : ¬ Nat.Weird (98714073211455 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (98714073211455 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (98714073211455 * p * q).divisors, d) = 197347265740800 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 98714073211455 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 98714073211455 * p * q < ∑ d ∈ (98714073211455 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 80880682110 * (p * q) = 197347265740800 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 2440 * p + 2440 * q ≤ p * q + 2440 * 2440 := by
    nlinarith only [lo, show 2440 ≤ q from lo.trans lt.le]
  have hi : q ≤ 4151 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 98714073211455 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 98714073211455 * p + 98631634316636 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 2696022737*(p*q)) (v := 6578242191360*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 253 ≤ p)
    (hd : Nat.Deficient (98714073211455 * p)) : 2440 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V2809

-- A repeated tail factor r satisfies 1306 ≤ r ≤ 4667.
-- For excess 30 the coefficient of the other prime would divide
-- the constant term. These are exact natural number remainders.
def num (r : ℕ) := 70230343680 * (1+r+r^2)
def test (r : ℕ) := decide (¬ 2*35142069495*r^2 - num r ∣ num r - 30)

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
lemma remainder {r : ℕ} (lo : 1306 ≤ r) (hi : r ≤ 4667) : test r = true := by
  by_cases h0 : r < 1556
  · exact checked (a := 1306) (n := 250) (by decide) (by omega) (by omega)
  by_cases h1 : r < 1806
  · exact checked (a := 1556) (n := 250) (by decide) (by omega) (by omega)
  by_cases h2 : r < 2056
  · exact checked (a := 1806) (n := 250) (by decide) (by omega) (by omega)
  by_cases h3 : r < 2306
  · exact checked (a := 2056) (n := 250) (by decide) (by omega) (by omega)
  by_cases h4 : r < 2556
  · exact checked (a := 2306) (n := 250) (by decide) (by omega) (by omega)
  by_cases h5 : r < 2806
  · exact checked (a := 2556) (n := 250) (by decide) (by omega) (by omega)
  by_cases h6 : r < 3056
  · exact checked (a := 2806) (n := 250) (by decide) (by omega) (by omega)
  by_cases h7 : r < 3306
  · exact checked (a := 3056) (n := 250) (by decide) (by omega) (by omega)
  by_cases h8 : r < 3556
  · exact checked (a := 3306) (n := 250) (by decide) (by omega) (by omega)
  by_cases h9 : r < 3806
  · exact checked (a := 3556) (n := 250) (by decide) (by omega) (by omega)
  by_cases h10 : r < 4056
  · exact checked (a := 3806) (n := 250) (by decide) (by omega) (by omega)
  by_cases h11 : r < 4306
  · exact checked (a := 4056) (n := 250) (by decide) (by omega) (by omega)
  by_cases h12 : r < 4556
  · exact checked (a := 4306) (n := 250) (by decide) (by omega) (by omega)
  exact checked (a := 4556) (n := 112) (by decide) (by omega) (by omega)

lemma remove_square {r s E : ℕ} (hr : r.Prime) (hs : s.Prime) (lo : 1306 ≤ r)
    (hex : (∑ d ∈ (35142069495 * r^2 * s).properDivisors, d) = 35142069495 * r^2 * s + E)
    (ha : ∃ a b : Finset ℕ, (∑ i ∈ a, i) + r^2 * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 35142069495) ∧ (∀ i ∈ b, i ∣ 35142069495)) :
    Nat.Pseudoperfect (35142069495 * r^2 * s) := by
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
  have sub : a ∪ u ⊆ (35142069495 * r^2 * s).properDivisors := by
    intro i hi
    have dvd : i ∣ 35142069495 * r^2 := by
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
  refine ⟨by positivity, (35142069495 * r^2 * s).properDivisors \ (a ∪ u),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 3000000 in
lemma square_tail {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ne : r ≠ s)
    (lo : 1306 ≤ r) (ls : 1306 ≤ s)
    (cap : 35142069495 * r^2 * s < 10^21)
    (hw : Nat.Weird (35142069495 * r^2 * s))
    (proper : ∀ d ∈ (35142069495 * r^2 * s).properDivisors, d.Deficient) : False := by
  have rp := hr.pos
  have sp := hs.pos
  have lower : 1306^2 ≤ r^2 := Nat.pow_le_pow_left lo 2
  have upper : r^2 ≤ 21788608 := by
    have h := Nat.mul_le_mul_left (35142069495 * r^2) ls
    linarith only [h, cap]
  have limit : r ≤ 4667 := by
    by_contra! bad
    have h := Nat.pow_le_pow_left (show 4668 ≤ r by omega) 2
    linarith only [upper, h]
  have high : s ≤ 16683 := by
    have h := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 35142069495 lower)
    linarith only [h, cap]
  have smaller : Nat.Deficient (35142069495 * r * s) := by
    apply proper
    apply Nat.mem_properDivisors.mpr
    rw [show 35142069495 * r^2 * s = 35142069495 * r * s * r by ring]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (by positivity) hr.one_lt⟩
  have cr := (V1.base_coprime hr (by omega)).symm
  have cs := V1.base_coprime hs (by omega)
  have cp := (Nat.coprime_primes hs hr).mpr (Ne.symm ne)
  have small := small_sum smaller
  rw [(cs.mul_right cp).symm.sum_divisors_mul, cr.sum_divisors_mul,
    V1.sigma_base, sigma_prime hr, sigma_prime hs] at small
  have cr2 : Nat.Coprime 35142069495 (r^2) := by
    apply Nat.Coprime.pow_right
    exact cr
  have cp2 : s.Coprime (r^2) := by
    apply Nat.Coprime.pow_right
    exact cp
  have sq : (∑ i ∈ (r^2).divisors, i) = 1+r+r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have sig : (∑ d ∈ (35142069495 * r^2 * s).divisors, d) = num r * (s+1) := by
    rw [(cs.mul_right cp2).symm.sum_divisors_mul, cr2.sum_divisors_mul,
      V1.sigma_base, sq, sigma_prime hs]
    rfl
  have pos : 35142069495 * r^2 * s ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 35142069495 * r^2 * s < ∑ d ∈ (35142069495 * r^2 * s).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  rw [hE] at sig
  have he : E + 2*35142069495*r^2*s = num r * (s+1) := by linarith only [sig]
  have low : E ≠ 30 := by
    intro eq
    have ok := remainder lo limit
    unfold test at ok
    rw [decide_eq_true_eq] at ok
    apply ok
    have big : 30 ≤ num r := by unfold num; linarith only [Nat.zero_le r, Nat.zero_le (r^2)]
    have hh : num r < 2*35142069495*r^2 := by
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
    exact aux (x := 2342804633 * r^2*s) (y := 2341011456 * (1+r+r^2)*(s+1))
      hpos low (by linarith only [he])
  have hmax : E ≤ 35062603342 * r^2 := by
    have h := Nat.mul_lt_mul_of_pos_right small rp
    linarith only [h, he, high, lower]
  exact hw.2 (remove_square hr hs lo hE (V1.pieces (by omega) upper hmin hmax))

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 35142069495)
    (ineq : 2 * (35142069495 * r) * (r + 1) ≤ 70230343680 * (1 + r + r^2)) :
    ¬ Nat.Deficient (35142069495 * r) := by
  intro hd
  have small := small_sum hd
  have full := V1.sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 35142069495 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient251

set_option maxHeartbeats 12000000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (251, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 253) ∧ ys.length = 2 →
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
  have hx7 : x7 = 251 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 35142069495 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^a * q^b := by
    rw [show 35142069495 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 251 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 251 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (35142069495 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 35142069495 * p by positivity)
  have strong := Deficient251.V1.cutoff hp lo hd
  have one3 : e3 = 1 := by
    by_contra bad
    have hv : 35142069495 * 19 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^a * q^b := by
      rw [show 35142069495 * 19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 251 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 (show 2 ≤ e3 by omega))) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 251 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 35142069495 * 19 < 35142069495 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 35142069495 strong) (show 1306 ≤ q by omega)
      omega
    exact Deficient251.no_extra (r := 19) (m := 1849582605) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 35142069495 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^a * q^b := by
      rw [show 35142069495 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 251 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 251 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 35142069495 * 23 < 35142069495 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 35142069495 strong) (show 1306 ≤ q by omega)
      omega
    exact Deficient251.no_extra (r := 23) (m := 1527916065) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one5 : e5 = 1 := by
    by_contra bad
    have hv : 35142069495 * 31 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^a * q^b := by
      rw [show 35142069495 * 31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 251 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 53 he6)) (pow_dvd_pow 251 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 35142069495 * 31 < 35142069495 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 35142069495 strong) (show 1306 ≤ q by omega)
      omega
    exact Deficient251.no_extra (r := 31) (m := 1133615145) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have cut6 : 2 ≤ e6 → 2402 ≤ p := by
    intro large
    have hv : 1862529683235 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^a * q^b := by
      rw [show 1862529683235 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 251 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 (show 2 ≤ e6 by omega))) (pow_dvd_pow 251 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient251.V53.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 1862529683235 * p by positivity)
  have cut7 : 2 ≤ e7 → 1334 ≤ p := by
    intro large
    have hv : 8820659443245 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^a * q^b := by
      rw [show 8820659443245 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 251^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 251 (show 2 ≤ e7 by omega))) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient251.V251.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 8820659443245 * p by positivity)
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  have cut8 : 3 ≤ e6 → 2440 ≤ p := by
    intro large
    have hv : 98714073211455 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 251^e7 * p^a * q^b := by
      rw [show 98714073211455 = 3 * 5 * 13 * 19 * 23 * 31 * 53^3 * 251 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 (show 3 ≤ e6 by omega))) (pow_dvd_pow 251 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient251.V2809.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 98714073211455 * p by positivity)
  rw [one0, one1, one2, one3, one4, one5, pow_one, pow_one, pow_one, pow_one,
    pow_one, pow_one] at hlt hw hproper
  have high : 1306 ≤ q := by omega
  have suffix : (a = 1 ∧ b = 1) ∨
      (e6 = 1 ∧ e7 = 1 ∧ ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2))) := by
    have bad1131 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 3 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 3).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 251) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1122 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 251) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1113 : ¬ (1 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 3 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 3).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 251) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad2121 : ¬ (2 ≤ e6 ∧ 1 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 251) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad2112 : ¬ (2 ≤ e6 ∧ 1 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 251) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1221 : ¬ (1 ≤ e6 ∧ 2 ≤ e7 ∧ 2 ≤ a ∧ 1 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 2).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 1).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 251) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad1212 : ¬ (1 ≤ e6 ∧ 2 ≤ e7 ∧ 1 ≤ a ∧ 2 ≤ b) := by
      rintro ⟨u, v, w, x⟩
      have dp' := (Nat.pow_le_pow_left strong 1).trans (Nat.pow_le_pow_right posp w)
      have dq' := (Nat.pow_le_pow_left high 2).trans (Nat.pow_le_pow_right posq x)
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) u))
        (Nat.pow_le_pow_right (by decide : 0 < 251) v)) dp') dq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    omega
  rcases suffix with ⟨rfl, rfl⟩ | ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rw [pow_one, pow_one] at hlt hw
    have bad41 : ¬ (4 ≤ e6 ∧ 1 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut6 (by omega)
      have hq' : 2402 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 251) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad13 : ¬ (1 ≤ e6 ∧ 3 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut7 (by omega)
      have hq' : 1334 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 251) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have bad22 : ¬ (2 ≤ e6 ∧ 2 ≤ e7) := by
      rintro ⟨j, k⟩
      have hp' := cut6 (by omega)
      have hq' : 2402 ≤ q := by omega
      have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
        (Nat.pow_le_pow_right (by decide : 0 < 251) k)) hp') hq'
      exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
    have cases : (e6 = 1 ∧ e7 = 1) ∨ (e6 = 2 ∧ e7 = 1) ∨ (e6 = 3 ∧ e7 = 1) ∨
        (e6 = 1 ∧ e7 = 2) := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Deficient251.V1.two_primes hp hq strong (by omega) hlt hw
    · exact Deficient251.V53.two_primes hp hq (cut6 le_rfl) (by omega) hlt hw
    · exact Deficient251.V2809.two_primes hp hq (cut8 le_rfl) (by omega) hlt hw
    · exact Deficient251.V251.two_primes hp hq (cut7 le_rfl) (by omega) hlt hw
  · rw [pow_one, pow_one, pow_one] at hlt hw hproper
    exact Deficient251.square_tail hp hq (by omega) strong high hlt hw hproper
  · rw [pow_one, pow_one, pow_one, mul_right_comm _ p (q^2)] at hlt hw hproper
    exact Deficient251.square_tail hq hp (by omega) high strong hlt hw hproper

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  exact close_case
