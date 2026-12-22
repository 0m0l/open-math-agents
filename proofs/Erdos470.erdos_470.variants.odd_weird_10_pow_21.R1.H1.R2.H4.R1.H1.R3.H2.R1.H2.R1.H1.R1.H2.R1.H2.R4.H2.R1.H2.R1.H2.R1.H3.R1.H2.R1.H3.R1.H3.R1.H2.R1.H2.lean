import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Extends my three-block proof in PR 271708. Deficiency forces the
-- last two primes to occur just once, by a sharp cubic inequality.
-- Only the base and two one-square variants can occur. Each has a
-- finite interval certificate and a separate small-excess check.

namespace Deficient241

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

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 243 ≤ p) :
    p.Coprime 33741987045 := by
  rw [show 33741987045 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 241 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 241 → p.Coprime k := by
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
  have c7 : p.Coprime (241) := by
    exact h 241 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 33741987045, d) = 67443425280 := by
  rw [show 33741987045 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 241 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (241) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 241 by norm_num)]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 33741987045 ∧ x ≤ m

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
    (div : d ∣ 33741987045) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 33741987045 ∧ d+30 ≤ total) &&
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
lemma block : covers 11247329015 33671982101 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3615, 6555,
    13737, 24645, 47541, 97123, 196365, 360295, 728061, 1473771, 1579755,
    1845337, 1979815, 2029105, 2129235, 2153973, 2233829, 2456285, 2490735, 2577495,
    2641665, 3154931, 3264827, 3589955, 3640305, 3819127, 4107363, 4406685, 4516395,
    5147519, 5536011, 5581801, 5939445, 6087315, 6701487, 6845605, 7368855, 7523297,
    9107149, 9226685, 9333883, 9464793, 9794481, 10769865, 11169145, 11457381, 15442557,
    15774655, 16324135, 16745403, 19095635, 20536815, 22569891, 25737595, 27321447, 27680055,
    27909005, 28001649, 33507435, 37616485, 42442751, 45535745, 46669415, 47323965, 48972405,
    57286905, 72563413, 77212785, 83727015, 97802861, 112849455, 118392937, 127328253, 136607235,
    140008245, 173035831, 212213755, 217690239, 293408583, 355178811, 362817065, 489014305, 519107493,
    591964685, 636641265, 865179155, 1088451195, 1467042915, 1775894055, 2249465803, 2595537465, 6748397409,
    11247329015] seed (by decide)

namespace Lucas2052023

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2052023) (b : Bool) : ZMod 2052023 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 2052023) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 2052023) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 2052023) ^ ((2052023 - 1 : ℕ) / 1) = 1 := by
  rw [show (2052023 - 1 : ℕ) / 1 =
        [true, true, true, true, true, false, true, false, false, true, true, true, true, true, false, true, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 2052023) ^ ((2052023 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2052023 - 1 : ℕ) / 2 =
        [true, true, true, true, true, false, true, false, false, true, true, true, true, true, false, true, true, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 2052023) ^ ((2052023 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (2052023 - 1 : ℕ) / 7 =
        [true, false, false, false, true, true, true, true, false, false, true, false, false, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 2052023) ^ ((2052023 - 1 : ℕ) / 20939) ≠ 1 := by
  rw [show (2052023 - 1 : ℕ) / 20939 =
        [true, true, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2052023 := by
  apply lucas_primality 2052023 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2052023 - 1 = (2 * 7^2 * 20939 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 20939 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas2052023

namespace Lucas19477802317

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 19477802317) (b : Bool) : ZMod 19477802317 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 19477802317) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 19477802317) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 19477802317) ^ ((19477802317 - 1 : ℕ) / 1) = 1 := by
  rw [show (19477802317 - 1 : ℕ) / 1 =
        [true, false, false, true, false, false, false, true, false, false, false, true, true, true, true, false, true, true, true, true, false, true, false, true, true, false, true, false, true, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 19477802317) ^ ((19477802317 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (19477802317 - 1 : ℕ) / 2 =
        [true, false, false, true, false, false, false, true, false, false, false, true, true, true, true, false, true, true, true, true, false, true, false, true, true, false, true, false, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 19477802317) ^ ((19477802317 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (19477802317 - 1 : ℕ) / 3 =
        [true, true, false, false, false, false, false, true, false, true, true, true, true, true, true, false, true, false, false, true, true, true, false, false, true, true, true, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 19477802317) ^ ((19477802317 - 1 : ℕ) / 7) ≠ 1 := by
  rw [show (19477802317 - 1 : ℕ) / 7 =
        [true, false, true, false, false, true, false, true, true, true, false, true, true, false, true, false, false, false, true, true, true, true, false, true, false, true, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (5 : ZMod 19477802317) ^ ((19477802317 - 1 : ℕ) / 113) ≠ 1 := by
  rw [show (19477802317 - 1 : ℕ) / 113 =
        [true, false, true, false, false, true, false, false, false, true, true, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase5 :
    (5 : ZMod 19477802317) ^ ((19477802317 - 1 : ℕ) / 2052023) ≠ 1 := by
  rw [show (19477802317 - 1 : ℕ) / 2052023 =
        [true, false, false, true, false, true, false, false, false, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 19477802317 := by
  apply lucas_primality 19477802317 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 19477802317 - 1 = (2^2 * 3 * 7 * 113 * 2052023 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (((h | h) | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 113 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4
  · have eq : r = 2052023 := (Nat.prime_dvd_prime_iff_eq hr Lucas2052023.check).mp h
    subst r
    exact powerCase5

end Lucas19477802317

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1664 ≤ p) (ord : p ≤ q) (hi : q ≤ 17810496)
    (he : 30 + 40548810 * (p * q) = 67443425280 * (p + q + 1)) : False := by
  have h1 : 2248114176 ≤ 1351627 * p := by linarith only [lo]
  have h2 : 2248114176 ≤ 1351627 * q := by linarith only [lo, ord]
  have eqn : (1351627 * p - 2248114176) * (1351627 * q - 2248114176) =
      19477802317 * 259631753 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (1351627*p - 2248114176 + 2248114176) * (1351627*q - 2248114176 + 2248114176) =
        1351627*p*(1351627*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 19477802317 ∣ (1351627 * p - 2248114176) * (1351627 * q - 2248114176) :=
    ⟨259631753, eqn⟩
  have none : ∀ x : ℕ, 1664 ≤ x → x ≤ 17810496 → ¬ 19477802317 ∣ 1351627 * x - 2248114176 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 2248114176 ≤ 1351627 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 19477802317 * (170319*x) = 19477802317 * (2454404812*k + 283285668) + 10956522156 := by
      linarith only [heq]
    have le : 170319*x ≤ 2454404812*k + 283285668 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 19477802317 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 19477802317 le
    linarith only [hle, eq, b]
  rcases Lucas19477802317.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1664 ≤ p) (hi : p ≤ 17810496)
    (small : 31 ≤ E) (big : E ≤ 33671982101 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 33741987045) ∧ (∀ i ∈ b, i ∣ 33741987045) := by
  by_cases h : E ≤ 33671982101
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
  have uk : k ≤ 33671982101 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 33671982102 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1664 ≤ p) (lt : p < q) (hi : q ≤ 17810496)
    (small : 31 ≤ E) (big : E ≤ 33741987045 * p + 33671982101 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 33741987045) ∧ (∀ i ∈ b, i ∣ 33741987045) ∧ (∀ i ∈ c, i ∣ 33741987045) := by
  by_cases low : E ≤ 33671982101 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 33741987045 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 33741987045 * p by omega) (by omega)
    refine ⟨a, {33741987045}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 16870993522 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 16870993522 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 33741987045) : p * i ∈ (33741987045 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 33741987045 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1664 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (33741987045 * p * q).properDivisors, d) = 33741987045 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 33741987045) ∧ (∀ i ∈ b, i ∣ 33741987045) ∧ (∀ i ∈ c, i ∣ 33741987045)) :
    Nat.Pseudoperfect (33741987045 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (33741987045 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 33741987045 < 33741987045 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 33741987045 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (33741987045 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1664 ≤ p) (lt : p < q)
    (bound : 33741987045 * p * q < 10 ^ 21) : ¬ Nat.Weird (33741987045 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (33741987045 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (33741987045 * p * q).divisors, d) = 67443425280 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 33741987045 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 33741987045 * p * q < ∑ d ∈ (33741987045 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 40548810 * (p * q) = 67443425280 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1664 * p + 1664 * q ≤ p * q + 1664 * 1664 := by
    nlinarith only [lo, show 1664 ≤ q from lo.trans lt.le]
  have hi : q ≤ 17810496 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 33741987045 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 33741987045 * p + 33671982101 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 1351627*(p*q)) (v := 2248114176*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 243 ≤ p)
    (hd : Nat.Deficient (33741987045 * p)) : 1664 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V1

namespace V53

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 243 ≤ p) :
    p.Coprime 1788325313385 := by
  rw [show 1788325313385 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 241 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 241 → p.Coprime k := by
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
  have c7 : p.Coprime (241) := by
    exact h 241 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 1788325313385, d) = 3575750492160 := by
  have h53 : (∑ d ∈ ((53 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (53 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 1788325313385 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 241 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53^2) (241) by decide).sum_divisors_mul,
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
    sigma_prime (show Nat.Prime 241 by norm_num)]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 1788325313385 ∧ x ≤ m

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
    (div : d ∣ 1788325313385) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 1788325313385 ∧ d+30 ≤ total) &&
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
lemma block : covers 596108437795 1786957498858 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3615, 6555,
    13737, 24645, 47541, 97123, 196365, 360295, 728061, 1473771, 2641665,
    5581801, 11169145, 19095635, 20536815, 20986039, 21508513, 22569891, 24817515, 25737595,
    26036621, 26401791, 27321447, 27680055, 27909005, 28001649, 30042255, 33507435, 37616485,
    38053523, 38587233, 42442751, 44002985, 45535745, 46669415, 46710861, 47323965, 47873787,
    48972405, 57286905, 62958117, 64312055, 64525539, 72563413, 77212785, 77851435, 78109863,
    79789645, 83727015, 97802861, 104930195, 107542565, 112849455, 114160569, 118392937, 127328253,
    130183105, 132008955, 136607235, 140008245, 167211343, 173035831, 190267615, 192936165, 202413731,
    212213755, 217690239, 233554305, 239368935, 272818507, 293408583, 295835453, 314790585, 322627695,
    355178811, 362817065, 390549315, 398734741, 482678897, 489014305, 494695799, 501634029, 519107493,
    570802845, 591964685, 607241193, 636641265, 818455521, 836056715, 865179155, 887506359, 1012068655,
    1088451195, 1196204223, 1364092535, 1448036691, 1467042915, 1479177265, 1484087397, 1775894055, 1993673705,
    2249465803, 2413394485, 2473478995, 2508170145, 2595537465, 3036205965, 3845860889, 4092277605, 4437531795,
    5183551633, 5981021115, 6274825661, 6748397409, 7240183455, 7420436985, 9170899043, 11247329015, 11537582667,
    15550654899, 18824476983, 19229304445, 25917758165, 27512697129, 31374128305, 33741987045, 45854495215, 57687913335,
    77753274495, 94122384915, 119221687559, 137563485645, 357665062677, 596108437795] seed (by decide)

namespace Lucas227680107287

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 227680107287) (b : Bool) : ZMod 227680107287 :=
  if b then a * a * 5 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (5 : ZMod 227680107287) ^ (l.foldl digit n) =
      l.foldl squareBit ((5 : ZMod 227680107287) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (5 : ZMod 227680107287) ^ ((227680107287 - 1 : ℕ) / 1) = 1 := by
  rw [show (227680107287 - 1 : ℕ) / 1 =
        [true, true, false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, true, false, true, true, true, false, true, true, false, false, false, true, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (5 : ZMod 227680107287) ^ ((227680107287 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (227680107287 - 1 : ℕ) / 2 =
        [true, true, false, true, false, true, false, false, false, false, false, false, true, false, true, true, false, false, true, false, true, false, true, false, true, true, true, false, true, true, false, false, false, true, false, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (5 : ZMod 227680107287) ^ ((227680107287 - 1 : ℕ) / 178103) ≠ 1 := by
  rw [show (227680107287 - 1 : ℕ) / 178103 =
        [true, false, false, true, true, true, false, false, false, false, false, false, true, true, false, false, true, true, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (5 : ZMod 227680107287) ^ ((227680107287 - 1 : ℕ) / 639181) ≠ 1 := by
  rw [show (227680107287 - 1 : ℕ) / 639181 =
        [true, false, true, false, true, true, false, true, true, true, true, false, true, true, false, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 227680107287 := by
  apply lucas_primality 227680107287 5
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 227680107287 - 1 = (2 * 178103 * 639181 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 178103 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 639181 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3

end Lucas227680107287

namespace Lucas11384005364351

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 11384005364351) (b : Bool) : ZMod 11384005364351 :=
  if b then a * a * 7 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (7 : ZMod 11384005364351) ^ (l.foldl digit n) =
      l.foldl squareBit ((7 : ZMod 11384005364351) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (7 : ZMod 11384005364351) ^ ((11384005364351 - 1 : ℕ) / 1) = 1 := by
  rw [show (11384005364351 - 1 : ℕ) / 1 =
        [true, false, true, false, false, true, false, true, true, false, true, false, true, false, false, false, true, false, true, true, true, false, false, true, true, false, false, false, true, false, false, false, true, false, true, false, false, true, true, true, true, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (7 : ZMod 11384005364351) ^ ((11384005364351 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (11384005364351 - 1 : ℕ) / 2 =
        [true, false, true, false, false, true, false, true, true, false, true, false, true, false, false, false, true, false, true, true, true, false, false, true, true, false, false, false, true, false, false, false, true, false, true, false, false, true, true, true, true, true, true].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (7 : ZMod 11384005364351) ^ ((11384005364351 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (11384005364351 - 1 : ℕ) / 5 =
        [true, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, true, true, true, true, true, false, true, false, true, true, false, true, false, false, true, true, true, false, true, true, true, false, false, true, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (7 : ZMod 11384005364351) ^ ((11384005364351 - 1 : ℕ) / 227680107287) ≠ 1 := by
  rw [show (11384005364351 - 1 : ℕ) / 227680107287 =
        [true, true, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 11384005364351 := by
  apply lucas_primality 11384005364351 7
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 11384005364351 - 1 = (2 * 5^2 * 227680107287 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with (h | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase2
  · have eq : r = 227680107287 := (Nat.prime_dvd_prime_iff_eq hr Lucas227680107287.check).mp h
    subst r
    exact powerCase3

end Lucas11384005364351

namespace Lucas7741123647758681

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 7741123647758681) (b : Bool) : ZMod 7741123647758681 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 7741123647758681) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 7741123647758681) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 7741123647758681) ^ ((7741123647758681 - 1 : ℕ) / 1) = 1 := by
  rw [show (7741123647758681 - 1 : ℕ) / 1 =
        [true, true, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, true, true, false, true, false, false, true, false, true, true, true, true, true, true, true, false, false, false, false, true, false, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 7741123647758681) ^ ((7741123647758681 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (7741123647758681 - 1 : ℕ) / 2 =
        [true, true, false, true, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, true, true, false, true, false, false, true, false, true, true, true, true, true, true, true, false, false, false, false, true, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 7741123647758681) ^ ((7741123647758681 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (7741123647758681 - 1 : ℕ) / 5 =
        [true, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, false, true, false, false, true, false, false, false, false, true, false, false, true, true, false, false, true, false, false, true, true, false, true, true, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 7741123647758681) ^ ((7741123647758681 - 1 : ℕ) / 17) ≠ 1 := by
  rw [show (7741123647758681 - 1 : ℕ) / 17 =
        [true, true, false, false, true, true, true, true, false, false, false, true, false, false, true, false, true, true, true, false, false, true, true, true, true, true, true, false, true, false, true, false, true, true, false, true, false, false, false, true, true, true, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 7741123647758681) ^ ((7741123647758681 - 1 : ℕ) / 11384005364351) ≠ 1 := by
  rw [show (7741123647758681 - 1 : ℕ) / 11384005364351 =
        [true, false, true, false, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 7741123647758681 := by
  apply lucas_primality 7741123647758681 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 7741123647758681 - 1 = (2^3 * 5 * 17 * 11384005364351 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 17 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 11384005364351 := (Nat.prime_dvd_prime_iff_eq hr Lucas11384005364351.check).mp h
    subst r
    exact powerCase4

end Lucas7741123647758681

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 3973 ≤ p) (ord : p ≤ q) (hi : q ≤ 140745)
    (he : 30 + 900134610 * (p * q) = 3575750492160 * (p + q + 1)) : False := by
  have h1 : 119191683072 ≤ 30004487 * p := by linarith only [lo]
  have h2 : 119191683072 ≤ 30004487 * q := by linarith only [lo, ord]
  have eqn : (30004487 * p - 119191683072) * (30004487 * q - 119191683072) =
      7741123647758681 * 1835681 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (30004487*p - 119191683072 + 119191683072) * (30004487*q - 119191683072 + 119191683072) =
        30004487*p*(30004487*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 7741123647758681 ∣ (30004487 * p - 119191683072) * (30004487 * q - 119191683072) :=
    ⟨1835681, eqn⟩
  have none : ∀ x : ℕ, 3973 ≤ x → x ≤ 140745 → ¬ 7741123647758681 ∣ 30004487 * x - 119191683072 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have ub : 30004487 * x - 119191683072 < 7741123647758681 := by
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by linarith only [b])
    exact (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (by linarith only [a])) ub) ⟨k, hk⟩
  rcases Lucas7741123647758681.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 3973 ≤ p) (hi : p ≤ 140745)
    (small : 31 ≤ E) (big : E ≤ 1786957498858 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 1788325313385) ∧ (∀ i ∈ b, i ∣ 1788325313385) := by
  by_cases h : E ≤ 1786957498858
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
  have uk : k ≤ 1786957498858 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 1786957498859 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 3973 ≤ p) (lt : p < q) (hi : q ≤ 140745)
    (small : 31 ≤ E) (big : E ≤ 1788325313385 * p + 1786957498858 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1788325313385) ∧ (∀ i ∈ b, i ∣ 1788325313385) ∧ (∀ i ∈ c, i ∣ 1788325313385) := by
  by_cases low : E ≤ 1786957498858 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 1788325313385 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 1788325313385 * p by omega) (by omega)
    refine ⟨a, {1788325313385}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 894162656692 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 894162656692 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 1788325313385) : p * i ∈ (1788325313385 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 1788325313385 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 3973 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (1788325313385 * p * q).properDivisors, d) = 1788325313385 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 1788325313385) ∧ (∀ i ∈ b, i ∣ 1788325313385) ∧ (∀ i ∈ c, i ∣ 1788325313385)) :
    Nat.Pseudoperfect (1788325313385 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (1788325313385 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 1788325313385 < 1788325313385 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 1788325313385 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (1788325313385 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 3973 ≤ p) (lt : p < q)
    (bound : 1788325313385 * p * q < 10 ^ 21) : ¬ Nat.Weird (1788325313385 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (1788325313385 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (1788325313385 * p * q).divisors, d) = 3575750492160 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 1788325313385 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 1788325313385 * p * q < ∑ d ∈ (1788325313385 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 900134610 * (p * q) = 3575750492160 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 3973 * p + 3973 * q ≤ p * q + 3973 * 3973 := by
    nlinarith only [lo, show 3973 ≤ q from lo.trans lt.le]
  have hi : q ≤ 140745 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 1788325313385 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 1788325313385 * p + 1786957498858 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 30004487*(p*q)) (v := 119191683072*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 243 ≤ p)
    (hd : Nat.Deficient (1788325313385 * p)) : 3973 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V53

namespace V241

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 243 ≤ p) :
    p.Coprime 8131818877845 := by
  rw [show 8131818877845 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 241^2 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 241 → p.Coprime k := by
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
  have c7 : p.Coprime (241^2) := by
    apply Nat.Coprime.pow_right
    exact h 241 (by decide) (by decide)
  exact (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 8131818877845, d) = 16254144184320 := by
  have h241 : (∑ d ∈ ((241 : ℕ)^2).divisors, d) = ∑ i ∈ Finset.range (2+1), (241 : ℕ)^i :=
    Nat.sum_divisors_prime_pow (by norm_num)
  rw [show 8131818877845 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 241^2 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23 * 31 * 53) (241^2) by decide).sum_divisors_mul,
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
    h241]
  norm_num [Finset.sum_range_succ]

def covers (m k : ℕ) : Prop :=
  ∀ r : ℕ, 31 ≤ r → r ≤ k →
    ∃ s : Finset ℕ, (∑ x ∈ s, x) = r ∧ ∀ x ∈ s, x ∣ 8131818877845 ∧ x ≤ m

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
    (div : d ∣ 8131818877845) (gap : d + 30 ≤ k) : covers d (k + d) := by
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
  | d :: ds => decide (last < d ∧ d ∣ 8131818877845 ∧ d+30 ≤ total) &&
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
lemma block : covers 2710606292615 8114012464949 :=
  follow [
    39, 69, 115, 247, 465, 897, 1767, 3615, 6555,
    13737, 24645, 47541, 97123, 196365, 360295, 728061, 1473771, 2641665,
    5581801, 11169145, 20536815, 42442751, 83727015, 140008245, 293408583, 477135415, 489014305,
    513145635, 519107493, 538352789, 591964685, 600267135, 621176295, 636641265, 760338371, 786823307,
    865179155, 877313505, 920409607, 989874483, 1062011085, 1088451195, 1240552079, 1334178651, 1345214041,
    1431406245, 1467042915, 1615058367, 1649790805, 1775894055, 1813114577, 2194822909, 2223631085, 2249465803,
    2281015113, 2360469921, 2595537465, 2691763945, 2761228821, 3721656237, 3801691855, 3934116535, 4035642123,
    4602048035, 4949372415, 5439343731, 6202760395, 6584468727, 6670893255, 6726070205, 6748397409, 8075291835,
    9065572885, 10228702991, 10974114545, 11247329015, 11405075565, 11802349605, 13806144105, 17487782533, 18608281185,
    20178210615, 23570489501, 27196718655, 28532697817, 30686108973, 32922343635, 33741987045, 41701635271, 51143514955,
    52463347599, 70711468503, 85598093451, 87438912665, 117852447505, 125104905813, 142663489085, 153430544865, 208508176355,
    262316737995, 353557342515, 427990467255, 542121258523, 625524529065, 1626363775569, 2710606292615] seed (by decide)

namespace Lucas2082181

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 2082181) (b : Bool) : ZMod 2082181 :=
  if b then a * a * 6 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (6 : ZMod 2082181) ^ (l.foldl digit n) =
      l.foldl squareBit ((6 : ZMod 2082181) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (6 : ZMod 2082181) ^ ((2082181 - 1 : ℕ) / 1) = 1 := by
  rw [show (2082181 - 1 : ℕ) / 1 =
        [true, true, true, true, true, true, true, false, false, false, true, false, true, true, false, false, false, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (6 : ZMod 2082181) ^ ((2082181 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (2082181 - 1 : ℕ) / 2 =
        [true, true, true, true, true, true, true, false, false, false, true, false, true, true, false, false, false, false, true, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (6 : ZMod 2082181) ^ ((2082181 - 1 : ℕ) / 3) ≠ 1 := by
  rw [show (2082181 - 1 : ℕ) / 3 =
        [true, false, true, false, true, false, false, true, false, true, true, true, false, false, true, false, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (6 : ZMod 2082181) ^ ((2082181 - 1 : ℕ) / 5) ≠ 1 := by
  rw [show (2082181 - 1 : ℕ) / 5 =
        [true, true, false, false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (6 : ZMod 2082181) ^ ((2082181 - 1 : ℕ) / 34703) ≠ 1 := by
  rw [show (2082181 - 1 : ℕ) / 34703 =
        [true, true, true, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 2082181 := by
  apply lucas_primality 2082181 6
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 2082181 - 1 = (2^2 * 3 * 5 * 34703 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 3 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 34703 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase4

end Lucas2082181

namespace Lucas150200208617

def digit (n : ℕ) (b : Bool) : ℕ := if b then n + n + 1 else n + n

def squareBit (a : ZMod 150200208617) (b : Bool) : ZMod 150200208617 :=
  if b then a * a * 3 else a * a

lemma powerBits (l : List Bool) (n : ℕ) :
    (3 : ZMod 150200208617) ^ (l.foldl digit n) =
      l.foldl squareBit ((3 : ZMod 150200208617) ^ n) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    cases b <;> simp only [digit, squareBit, Bool.false_eq_true, if_false, if_true, pow_succ, pow_add]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase0 :
    (3 : ZMod 150200208617) ^ ((150200208617 - 1 : ℕ) / 1) = 1 := by
  rw [show (150200208617 - 1 : ℕ) / 1 =
        [true, false, false, false, true, false, true, true, true, true, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, true, true, false, false, true, true, true, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase1 :
    (3 : ZMod 150200208617) ^ ((150200208617 - 1 : ℕ) / 2) ≠ 1 := by
  rw [show (150200208617 - 1 : ℕ) / 2 =
        [true, false, false, false, true, false, true, true, true, true, true, false, false, false, true, false, true, false, false, false, false, true, false, true, false, false, true, true, false, false, true, true, true, false, true, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase2 :
    (3 : ZMod 150200208617) ^ ((150200208617 - 1 : ℕ) / 71) ≠ 1 := by
  rw [show (150200208617 - 1 : ℕ) / 71 =
        [true, true, true, true, true, true, false, false, false, false, true, false, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase3 :
    (3 : ZMod 150200208617) ^ ((150200208617 - 1 : ℕ) / 127) ≠ 1 := by
  rw [show (150200208617 - 1 : ℕ) / 127 =
        [true, false, false, false, true, true, false, false, true, true, true, true, true, true, false, false, false, true, true, true, true, true, true, false, false, false, true, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
lemma powerCase4 :
    (3 : ZMod 150200208617) ^ ((150200208617 - 1 : ℕ) / 2082181) ≠ 1 := by
  rw [show (150200208617 - 1 : ℕ) / 2082181 =
        [true, false, false, false, true, true, false, false, true, true, true, false, false, true, false, false, false].foldl digit 0 by decide,
      powerBits, pow_zero]
  decide

set_option maxHeartbeats 3000000 in
lemma check : Nat.Prime 150200208617 := by
  apply lucas_primality 150200208617 3
  · simpa using powerCase0
  intro r hr hdiv
  rw [show 150200208617 - 1 = (2^3 * 71 * 127 * 2082181 : ℕ) by decide] at hdiv
  simp only [hr.dvd_mul] at hdiv
  rcases hdiv with ((h | h) | h) | h
  · have eq : r = 2 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h)
    subst r
    exact powerCase1
  · have eq : r = 71 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase2
  · have eq : r = 127 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h
    subst r
    exact powerCase3
  · have eq : r = 2082181 := (Nat.prime_dvd_prime_iff_eq hr Lucas2082181.check).mp h
    subst r
    exact powerCase4

end Lucas150200208617

set_option maxHeartbeats 2500000 in
lemma not_thirty {p q : ℕ} (lo : 1713 ≤ p) (ord : p ≤ q) (hi : q ≤ 71788)
    (he : 30 + 9493571370 * (p * q) = 16254144184320 * (p + q + 1)) : False := by
  have h1 : 541804806144 ≤ 316452379 * p := by linarith only [lo]
  have h2 : 541804806144 ≤ 316452379 * q := by linarith only [lo, ord]
  have eqn : (316452379 * p - 541804806144) * (316452379 * q - 541804806144) =
      150200208617 * 1955549237149 := by
    have a := Nat.sub_add_cancel h1
    have b := Nat.sub_add_cancel h2
    have prod : (316452379*p - 541804806144 + 541804806144) * (316452379*q - 541804806144 + 541804806144) =
        316452379*p*(316452379*q) := by rw [a, b]
    linarith only [a, b, prod, he]
  have hd : 150200208617 ∣ (316452379 * p - 541804806144) * (316452379 * q - 541804806144) :=
    ⟨1955549237149, eqn⟩
  have none : ∀ x : ℕ, 1713 ≤ x → x ≤ 71788 → ¬ 150200208617 ∣ 316452379 * x - 541804806144 := by
    clear hd eqn he
    intro x a b h
    obtain ⟨k, hk⟩ := h
    have hxs : 541804806144 ≤ 316452379 * x := by omega
    have heq := Nat.sub_add_cancel hxs
    rw [hk] at heq
    have eq : x + 150200208617 * (212138275*x) = 150200208617 * (100688809044*k + 363206424060) + 108085841316 := by
      linarith only [heq]
    have le : 212138275*x ≤ 100688809044*k + 363206424060 := by
      by_contra! bad
      have hbad := Nat.mul_le_mul_left 150200208617 (Nat.succ_le_of_lt bad)
      linarith only [hbad, eq, Nat.zero_le x]
    have hle := Nat.mul_le_mul_left 150200208617 le
    linarith only [hle, eq, b]
  rcases Lucas150200208617.check.dvd_mul.mp hd with bad | bad
  · exact none p lo (ord.trans hi) bad
  · exact none q (lo.trans ord) hi bad

lemma pieces {p E : ℕ} (lo : 1713 ≤ p) (hi : p ≤ 71788)
    (small : 31 ≤ E) (big : E ≤ 8114012464949 * p) :
    ∃ a b : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) = E ∧
      (∀ i ∈ a, i ∣ 8131818877845) ∧ (∀ i ∈ b, i ∣ 8131818877845) := by
  by_cases h : E ≤ 8114012464949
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
  have uk : k ≤ 8114012464949 := by
    by_contra hn
    have := Nat.mul_le_mul_left p (show 8114012464950 ≤ k by omega)
    omega
  obtain ⟨a, ha, da⟩ := block (r + 31) (by omega) (by omega)
  obtain ⟨b, hb, db⟩ := block k lk uk
  refine ⟨a, b, ?_, fun i h => (da i h).1, fun i h => (db i h).1⟩
  rw [ha, hb]
  omega


lemma three_blocks {p q E : ℕ} (lo : 1713 ≤ p) (lt : p < q) (hi : q ≤ 71788)
    (small : 31 ≤ E) (big : E ≤ 8131818877845 * p + 8114012464949 * q) :
    ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 8131818877845) ∧ (∀ i ∈ b, i ∣ 8131818877845) ∧ (∀ i ∈ c, i ∣ 8131818877845) := by
  by_cases low : E ≤ 8114012464949 * p
  · obtain ⟨a, b, hab, ha, hb⟩ := pieces lo (lt.le.trans hi) small low
    exact ⟨a, b, ∅, by simp [hab], ha, hb, by simp⟩
  by_cases high : 8131818877845 * p + 31 ≤ E
  · obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
      (show 31 ≤ E - 8131818877845 * p by omega) (by omega)
    refine ⟨a, {8131818877845}, c, ?_, da, by simp, dc⟩
    rw [Finset.sum_singleton]
    omega
  obtain ⟨b, hb, db⟩ := block 4065909438922 (by decide) (by decide)
  obtain ⟨a, c, hac, da, dc⟩ := pieces (lo.trans lt.le) hi
    (show 31 ≤ E - 4065909438922 * p by omega) (by omega)
  refine ⟨a, b, c, ?_, da, fun i h => (db i h).1, dc⟩
  rw [hb]
  omega

lemma scaled {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    (∑ x ∈ s.image (fun i => p * i), x) = p * ∑ i ∈ s, i := by
  rw [Finset.sum_image, Finset.mul_sum]
  intro i _ j _ eq
  exact Nat.eq_of_mul_eq_mul_left hp.pos eq

lemma scaled_proper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {i : ℕ}
    (hi : i ∣ 8131818877845) : p * i ∈ (8131818877845 * p * q).properDivisors := by
  have pp := hp.pos
  have dvd : p * i ∣ 8131818877845 * p := by
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by rw [hk]; ring⟩
  exact Nat.mem_properDivisors.mpr
    ⟨dvd_trans dvd (dvd_mul_right _ _),
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) dvd)
        (lt_mul_of_one_lt_right (by positivity) hq.one_lt)⟩

lemma remove_pieces {p q E : ℕ} (hp : p.Prime) (hq : q.Prime) (lo : 1713 ≤ p)
    (lt : p < q)
    (hex : (∑ d ∈ (8131818877845 * p * q).properDivisors, d) = 8131818877845 * p * q + E)
    (ha : ∃ a b c : Finset ℕ, (∑ i ∈ a, i) + p * (∑ i ∈ b, i) + q * (∑ i ∈ c, i) = E ∧
      (∀ i ∈ a, i ∣ 8131818877845) ∧ (∀ i ∈ b, i ∣ 8131818877845) ∧ (∀ i ∈ c, i ∣ 8131818877845)) :
    Nat.Pseudoperfect (8131818877845 * p * q) := by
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
  have sub : (a ∪ u) ∪ v ⊆ (8131818877845 * p * q).properDivisors := by
    intro i hi
    rcases Finset.mem_union.mp hi with hau | hv
    · rcases Finset.mem_union.mp hau with ha | hu
      · have hlt : 8131818877845 < 8131818877845 * p * q :=
          lt_trans (lt_mul_of_one_lt_right (by decide) hp.one_lt)
            (lt_mul_of_one_lt_right (by positivity) hq.one_lt)
        have h := da i ha
        exact Nat.mem_properDivisors.mpr
          ⟨dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _),
            lt_of_le_of_lt (Nat.le_of_dvd (by decide) h) hlt⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact scaled_proper hp hq (db j hj)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [mul_right_comm 8131818877845 p q]
    exact scaled_proper hq hp (dc j hj)
  have tot : (∑ i ∈ (a ∪ u) ∪ v, i) = E := by
    rw [Finset.sum_union dv, Finset.sum_union du]
    unfold u v
    rw [scaled hp b, scaled hq c, hsum]
  refine ⟨by positivity, (8131818877845 * p * q).properDivisors \ ((a ∪ u) ∪ v),
    Finset.sdiff_subset, ?_⟩
  have aux := Finset.sum_sdiff sub (f := fun i : ℕ => i)
  rw [tot, hex] at aux
  exact Nat.add_right_cancel aux

set_option maxHeartbeats 2000000 in
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lo : 1713 ≤ p) (lt : p < q)
    (bound : 8131818877845 * p * q < 10 ^ 21) : ¬ Nat.Weird (8131818877845 * p * q) := by
  intro hw
  have ppos := hp.pos
  have qpos := hq.pos
  have hbp := (base_coprime hp (by omega)).symm
  have hq' : (8131818877845 * p).Coprime q :=
    ((base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have sig : (∑ d ∈ (8131818877845 * p * q).divisors, d) = 16254144184320 * (p+1) * (q+1) := by
    rw [hq'.sum_divisors_mul, hbp.sum_divisors_mul, sigma_base, sigma_prime hp, sigma_prime hq]
  have pos : 8131818877845 * p * q ≠ 0 := by positivity
  rw [← Nat.insert_self_properDivisors pos, Finset.sum_insert Nat.self_notMem_properDivisors] at sig
  have hab : 8131818877845 * p * q < ∑ d ∈ (8131818877845 * p * q).properDivisors, d := hw.1
  obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hab.le
  have hpos : 0 < E := by omega
  have he : E + 9493571370 * (p * q) = 16254144184320 * (p + q + 1) := by
    rw [hE] at sig
    linarith only [sig]
  have hprod : 1713 * p + 1713 * q ≤ p * q + 1713 * 1713 := by
    nlinarith only [lo, show 1713 ≤ q from lo.trans lt.le]
  have hi : q ≤ 71788 := by
    have l := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 8131818877845 lo)
    rw [mul_assoc] at l bound
    omega
  have gap : p+2 ≤ q := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
    omega
  have big : E ≤ 8131818877845 * p + 8114012464949 * q := by
    linarith only [lo, gap, hprod, he]
  have ne : E ≠ 30 := by
    intro eq
    exact not_thirty lo lt.le hi (by rw [eq] at he; exact he)
  have small : 31 ≤ E := by
    have div {e u v : ℕ} (pos : 0 < e) (bad : e ≠ 30) (eq : e + 30*u = 30*v) : 31 ≤ e := by
      omega
    exact div (u := 316452379*(p*q)) (v := 541804806144*(p+q+1)) hpos ne (by linarith only [he])
  apply hw.2
  exact remove_pieces hp hq lo lt hE (three_blocks lo lt hi small big)

lemma cutoff {p : ℕ} (hp : p.Prime) (hl : 243 ≤ p)
    (hd : Nat.Deficient (8131818877845 * p)) : 1713 ≤ p := by
  have small := small_sum hd
  rw [(base_coprime hp hl).symm.sum_divisors_mul, sigma_base, sigma_prime hp] at small
  omega

end V241

-- A deficient two-prime extension satisfies m(p+q) < pq.
-- The cubic minimum comes from (2p-3m)^2 * (p+3m).
set_option maxHeartbeats 2000000 in
lemma cubic {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : 243 ≤ p)
    (lt : p < q) (lo : 1664 ≤ p) (hd : Nat.Deficient (33741987045 * p * q)) :
    10^21 ≤ 33741987045 * p * p * q := by
  have hq' : (33741987045 * p).Coprime q :=
    ((V1.base_coprime hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (Ne.symm lt.ne))).symm
  have small := small_sum hd
  rw [hq'.sum_divisors_mul, (V1.base_coprime hp hl).symm.sum_divisors_mul,
    V1.sigma_base, sigma_prime hp, sigma_prime hq] at small
  have key : 1663 * (p+q) < p*q := by
    linarith only [small, Nat.zero_le p, Nat.zero_le q]
  have square : 12 * 1663 * p ≤ 4*p^2 + 9*1663^2 := by
    have s : 12 * 1663 * (p:ℤ) ≤ 4*(p:ℤ)^2 + 9*1663^2 := by
      nlinarith [sq_nonneg ((2:ℤ) * p - 4989)]
    exact_mod_cast s
  have poly := Nat.mul_le_mul_right (p + 4989) square
  have aux := Nat.mul_lt_mul_of_pos_right key (show 0 < p*p by have := hp.pos; positivity)
  by_contra! bad
  have bound : 4 * (p*p*q) ≤ 124176813669 := by
    linarith only [bad]
  have product := Nat.mul_le_mul_right (p-1663) bound
  have step : 4 * (p*p*q) * p ≤ 124176813669 * (p-1663) + 4*(p*p*q)*1663 := by
    calc
      _ = 4 * (p*p*q) * (p-1663+1663) := by rw [Nat.sub_add_cancel (by omega : 1663 ≤ p)]
      _ ≤ _ := by rw [Nat.mul_add]; exact Nat.add_le_add_right product _
  have recover := Nat.sub_add_cancel (show 1663 ≤ p by omega)
  linarith only [poly, aux, step, recover]

lemma no_extra {r m : ℕ} (hr : r.Prime) (cop : r.Coprime m)
    (factor : r * m = 33741987045)
    (ineq : 2 * (33741987045 * r) * (r + 1) ≤ 67443425280 * (1 + r + r^2)) :
    ¬ Nat.Deficient (33741987045 * r) := by
  intro hd
  have small := small_sum hd
  have full := V1.sigma_base
  have hsq : (∑ i ∈ (r^2).divisors, i) = 1 + r + r^2 := by
    rw [Nat.sum_divisors_prime_pow hr]
    simp [Finset.sum_range_succ]
  have csq : (r^2).Coprime m := by
    apply Nat.Coprime.pow_left
    exact cop
  have twice : 33741987045 * r = r^2 * m := by rw [← factor]; ring
  rw [twice, csq.sum_divisors_mul, hsq] at small
  rw [← factor, cop.sum_divisors_mul, sigma_prime hr] at full
  have bound := Nat.mul_lt_mul_of_pos_right small (show 0 < r+1 by omega)
  rw [twice, ← full] at ineq
  linarith only [ineq, bound]

end Deficient241

set_option maxHeartbeats 8500000 in
private lemma close_case :
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, false), (23, 1, false), (31, 1, false), (53, 1, false), (241, 1, false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 243) ∧ ys.length = 2 →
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
  have hx7 : x7 = 241 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst x7
  rcases List.forall₂_nil_left_iff.mp s8 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | _⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨lo, _, hp, _, ha, gq, _, hq, _, hb, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^a * q^b := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hw hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dvd : 33741987045 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^a * q^b := by
    rw [show 33741987045 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 241 by decide]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 241 he7)) dp) dq)
  have le := Nat.le_of_dvd (by positivity) dvd
  have hd : Nat.Deficient (33741987045 * p) := by
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) dvd, lt_of_lt_of_le ?_ le⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 33741987045 * p by positivity)
  have strong := Deficient241.V1.cutoff hp lo hd
  have impossible : ¬ 33741987045 * p * p * q ≤ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^a * q^b := by
    intro large
    have hdef := hproper (33741987045 * p * q) (Nat.mem_properDivisors.mpr
      ⟨dvd, lt_of_lt_of_le (by
        have h := Nat.mul_lt_mul_of_pos_right
          (lt_mul_of_one_lt_right (show 0 < 33741987045 * p by positivity) hp.one_lt) posq
        exact h) large⟩)
    exact not_lt_of_ge (Deficient241.cubic hp hq lo (by omega) strong hdef) (large.trans_lt hlt)
  have ea : a = 1 := by
    by_contra bad
    apply impossible
    apply Nat.le_of_dvd (by positivity)
    rw [show 33741987045 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 241 by decide, mul_assoc _ p p, ← pow_two]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 241 he7)) (pow_dvd_pow p (by omega))) dq)
  have eb : b = 1 := by
    by_contra bad
    apply impossible
    refine le_trans (Nat.mul_le_mul_right q (Nat.mul_le_mul_left (33741987045 * p) (show p ≤ q by omega))) ?_
    apply Nat.le_of_dvd (by positivity)
    rw [show 33741987045 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 241 by decide, mul_assoc _ q q, ← pow_two]
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 241 he7)) dp) (pow_dvd_pow q (by omega)))
  have one3 : e3 = 1 := by
    by_contra bad
    have hv : 33741987045 * 19 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^a * q^b := by
      rw [show 33741987045 * 19 = 3 * 5 * 13 * 19^2 * 23 * 31 * 53 * 241 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 (show 2 ≤ e3 by omega))) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 241 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 33741987045 * 19 < 33741987045 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 33741987045 strong) (show 1664 ≤ q by omega)
      omega
    exact Deficient241.no_extra (r := 19) (m := 1775894055) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one4 : e4 = 1 := by
    by_contra bad
    have hv : 33741987045 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^a * q^b := by
      rw [show 33741987045 * 23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 53 * 241 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 (show 2 ≤ e4 by omega))) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 241 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 33741987045 * 23 < 33741987045 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 33741987045 strong) (show 1664 ≤ q by omega)
      omega
    exact Deficient241.no_extra (r := 23) (m := 1467042915) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have one5 : e5 = 1 := by
    by_contra bad
    have hv : 33741987045 * 31 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^a * q^b := by
      rw [show 33741987045 * 31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 53 * 241 by decide]
      exact dvd_trans (dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 (show 2 ≤ e5 by omega))) (pow_dvd_pow 53 he6)) (pow_dvd_pow 241 he7)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
    have small : 33741987045 * 31 < 33741987045 * p * q := by
      have lb := Nat.mul_le_mul (Nat.mul_le_mul_left 33741987045 strong) (show 1664 ≤ q by omega)
      omega
    exact Deficient241.no_extra (r := 31) (m := 1088451195) (by norm_num) (by decide)
      (by decide) (by decide) (hproper _ (Nat.mem_properDivisors.mpr ⟨hv, lt_of_lt_of_le small le⟩))
  have cut6 : 2 ≤ e6 → 3973 ≤ p := by
    intro large
    have hv : 1788325313385 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^a * q^b := by
      rw [show 1788325313385 = 3 * 5 * 13 * 19 * 23 * 31 * 53^2 * 241 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 (show 2 ≤ e6 by omega))) (pow_dvd_pow 241 he7)) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient241.V53.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 1788325313385 * p by positivity)
  have cut7 : 2 ≤ e7 → 1713 ≤ p := by
    intro large
    have hv : 8131818877845 * p * q ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 31^e5 * 53^e6 * 241^e7 * p^a * q^b := by
      rw [show 8131818877845 = 3 * 5 * 13 * 19 * 23 * 31 * 53 * 241^2 by decide]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4)) (pow_dvd_pow 31 he5)) (pow_dvd_pow 53 he6)) (pow_dvd_pow 241 (show 2 ≤ e7 by omega))) dp) dq)
    have hv' := Nat.le_of_dvd (by positivity) hv
    apply Deficient241.V241.cutoff hp lo
    apply hproper
    apply Nat.mem_properDivisors.mpr
    refine ⟨dvd_trans (dvd_mul_right _ _) hv, lt_of_lt_of_le ?_ hv'⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q by omega)
      (show 0 < 8131818877845 * p by positivity)
  have one0 : e0 = 1 := (h0.2.2.2 rfl).symm
  have one1 : e1 = 1 := (h1.2.2.2 rfl).symm
  have one2 : e2 = 1 := (h2.2.2.2 rfl).symm
  rw [one0, one1, one2, one3, one4, one5, ea, eb, pow_one, pow_one, pow_one, pow_one,
    pow_one, pow_one, pow_one, pow_one] at hlt hw
  have bad31 : ¬ (3 ≤ e6 ∧ 1 ≤ e7) := by
    rintro ⟨j, k⟩
    have hp' := cut6 (by omega)
    have hq' : 3973 ≤ q := by omega
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
      (Nat.pow_le_pow_right (by decide : 0 < 241) k)) hp') hq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad13 : ¬ (1 ≤ e6 ∧ 3 ≤ e7) := by
    rintro ⟨j, k⟩
    have hp' := cut7 (by omega)
    have hq' : 1713 ≤ q := by omega
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
      (Nat.pow_le_pow_right (by decide : 0 < 241) k)) hp') hq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have bad22 : ¬ (2 ≤ e6 ∧ 2 ≤ e7) := by
    rintro ⟨j, k⟩
    have hp' := cut6 (by omega)
    have hq' : 3973 ≤ q := by omega
    have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (3 * 5 * 13 * 19 * 23 * 31) (Nat.pow_le_pow_right (by decide : 0 < 53) j))
      (Nat.pow_le_pow_right (by decide : 0 < 241) k)) hp') hq'
    exact (not_lt_of_ge (show 10^21 ≤ _ from le_trans (by decide) lower)) hlt
  have cases : (e6 = 1 ∧ e7 = 1) ∨ (e6 = 2 ∧ e7 = 1) ∨ (e6 = 1 ∧ e7 = 2) := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Deficient241.V1.two_primes hp hq strong (by omega) hlt hw
  · exact Deficient241.V53.two_primes hp hq (cut6 le_rfl) (by omega) hlt hw
  · exact Deficient241.V241.two_primes hp hq (cut7 le_rfl) (by omega) hlt hw

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  exact close_case
