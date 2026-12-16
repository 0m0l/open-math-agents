import OMAReductions.R_oeis_a236569_R1
import Mathlib

namespace OMA.P_oeis_a236569_R1_H1

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

def MASK130 : ℕ := 170152392186162032610075049835446806700

def PRIM130 : ℕ := smallPrimes.prod

def isP (p : ℕ) : Bool :=
  if p ≤ 130 then MASK130 / 2 ^ p % 2 == 1
  else decide (p < 17161) && Nat.gcd p PRIM130 == 1

set_option maxRecDepth 4000 in
lemma small_char : ∀ p, p < 131 →
    (MASK130 / 2 ^ p % 2 = 1 ↔ (2 ≤ p ∧ ∀ m, m < p → 2 ≤ m → p % m ≠ 0)) := by
  decide +kernel

lemma small_mem_of_mask : ∀ r, r < 131 → MASK130 / 2 ^ r % 2 = 1 → r ∈ smallPrimes := by
  decide +kernel

lemma smallPrimes_spec : ∀ q ∈ smallPrimes, q ≤ 130 ∧ MASK130 / 2 ^ q % 2 = 1 := by
  decide +kernel

lemma prim130_pos : 0 < PRIM130 := by
  decide +kernel

lemma small_prime_iff (p : ℕ) (hp : p ≤ 130) : MASK130 / 2 ^ p % 2 = 1 ↔ p.Prime := by
  rw [small_char p (by omega), Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm2 hm1 hd => h m hm1 hm2 (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 hd => h m hm2 hm1 (Nat.dvd_of_mod_eq_zero hd)⟩

lemma prime_dvd_list_prod {r : ℕ} (hr : r.Prime) :
    ∀ {l : List ℕ}, r ∣ l.prod → ∃ q ∈ l, r ∣ q
  | [], h => by simp at h; exact (hr.ne_one h).elim
  | q :: qs, h => by
    rw [List.prod_cons] at h
    rcases hr.dvd_mul.mp h with h1 | h2
    · exact ⟨q, List.mem_cons_self, h1⟩
    · obtain ⟨y, hy1, hy2⟩ := prime_dvd_list_prod hr h2
      exact ⟨y, List.mem_cons_of_mem q hy1, hy2⟩

lemma isP_iff_prime (p : ℕ) (hp : p < 17161) : isP p = true ↔ p.Prime := by
  unfold isP
  split_ifs with hle
  · simpa using small_prime_iff p hle
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hp, true_and]
    constructor
    · intro hg
      by_contra hnp
      have hpos : 0 < p := by omega
      have hsq := Nat.minFac_sq_le_self hpos hnp
      have hr : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
      have hr130 : Nat.minFac p ≤ 130 := by
        by_contra hc
        have h131 := Nat.pow_le_pow_left (show 131 ≤ Nat.minFac p by omega) 2
        omega
      have hrM : MASK130 / 2 ^ (Nat.minFac p) % 2 = 1 :=
        (small_prime_iff _ hr130).mpr hr
      have hr_mem : Nat.minFac p ∈ smallPrimes :=
        small_mem_of_mask _ (by omega) hrM
      have hrP : Nat.minFac p ∣ PRIM130 := List.dvd_prod hr_mem
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hrP
      rw [hg] at hd
      exact hr.one_lt.ne' (Nat.dvd_one.mp hd)
    · intro hprime
      by_contra hne
      have hdpos : 0 < Nat.gcd p PRIM130 :=
        Nat.gcd_pos_of_pos_right p prim130_pos
      have hd1 : Nat.gcd p PRIM130 ≠ 1 := hne
      let r := (Nat.gcd p PRIM130).minFac
      have hr : r.Prime := Nat.minFac_prime hd1
      have hrd : r ∣ Nat.gcd p PRIM130 := Nat.minFac_dvd _
      have hrp : r ∣ p := dvd_trans hrd (Nat.gcd_dvd_left p PRIM130)
      have hrP : r ∣ PRIM130 := dvd_trans hrd (Nat.gcd_dvd_right p PRIM130)
      obtain ⟨q, hq_mem, hrq⟩ := prime_dvd_list_prod hr hrP
      have hq_spec := smallPrimes_spec q hq_mem
      have hq_prime : q.Prime := (small_prime_iff q hq_spec.1).mp hq_spec.2
      have hreq : r = q := (hq_prime.eq_one_or_self_of_dvd r hrq).resolve_left hr.ne_one
      have hr_lt : r < p := by omega
      rcases hprime.eq_one_or_self_of_dvd r hrp with r1 | rp
      · exact hr.ne_one r1
      · omega

def WIT27 : List (ℕ × ℕ) := [(3, 11), (5, 17), (11, 41), (31, 137), (41, 191), (43, 197), (47, 227), (67, 347), (79, 419), (107, 599), (199, 1229), (223, 1427), (251, 1607), (263, 1697), (311, 2081), (313, 2087), (461, 3299), (467, 3329), (499, 3581), (577, 4229), (599, 4421), (727, 5519), (743, 5657), (919, 7211), (1429, 11939), (1447, 12107), (1621, 13721)]

def RANK27 : List (ℕ × ℕ) := WIT27.map (fun pq => (pq.2, pq.1 + 1))

def checkRanks : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, cur, cnt, (q, target) :: rest =>
    if cur == q then
      (cnt == target) && isP cur && checkRanks fuel (cur + 1) (cnt + 1) rest
    else
      checkRanks fuel (cur + 1) (if isP cur then cnt + 1 else cnt) ((q, target) :: rest)

lemma checkRanks_sound : ∀ (fuel cur cnt : ℕ) (ps : List (ℕ × ℕ)),
    checkRanks fuel cur cnt ps = true →
    cnt = Nat.count Nat.Prime cur →
    cur + fuel ≤ 17161 →
    ∀ pq ∈ ps, Nat.nth Nat.Prime pq.2 = pq.1
  | 0, _, _, [], _, _, _, _, hmem => by simp at hmem
  | 0, _, _, _ :: _, h, _, _, _, _ => by simp [checkRanks] at h
  | fuel + 1, cur, cnt, [], _, _, _, _, hmem => by simp at hmem
  | fuel + 1, cur, cnt, (q, target) :: rest, h, hcnt, hbound, pq, hmem => by
    have hcur_lt : cur < 17161 := by omega
    have hsucc_cnt : (if isP cur then cnt + 1 else cnt) = Nat.count Nat.Prime (cur + 1) := by
      rw [Nat.count_succ, hcnt]
      by_cases hp : cur.Prime
      · have his : isP cur = true := (isP_iff_prime cur hcur_lt).mpr hp
        simp [his, hp]
      · have his : isP cur = false := by
          cases hb : isP cur
          · rfl
          · exact (hp ((isP_iff_prime cur hcur_lt).mp hb)).elim
        simp [his, hp]
    rcases eq_or_ne cur q with rfl | hne
    · simp only [checkRanks, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hct, hqis⟩, hrest⟩ := h
      have hq_prime : cur.Prime := (isP_iff_prime cur hcur_lt).mp hqis
      have hcnt_q : Nat.count Nat.Prime cur = target := by rw [← hcnt, hct]
      have hnth_q : Nat.nth Nat.Prime target = cur := by rw [← hcnt_q]; exact Nat.nth_count hq_prime
      have hsucc_q : cnt + 1 = Nat.count Nat.Prime (cur + 1) := by simpa [hqis] using hsucc_cnt
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · exact hnth_q
      · exact checkRanks_sound fuel (cur + 1) (cnt + 1) rest hrest hsucc_q (by omega) pq hmem_rest
    · have hbeq : (cur == q) = false := beq_false_of_ne hne
      simp only [checkRanks, hbeq, Bool.false_eq_true, ↓reduceIte] at h
      exact checkRanks_sound fuel (cur + 1) (if isP cur then cnt + 1 else cnt)
        ((q, target) :: rest) h hsucc_cnt (by omega) pq hmem

set_option maxRecDepth 20000 in
lemma ranks_ok : checkRanks 13730 0 0 RANK27 = true := by
  decide +kernel

def checkWitPairs : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, q) :: rest => decide (p < 17161) && decide (q + 2 < 17161) && isP p && isP (q + 2) && checkWitPairs rest

lemma witPairs_ok : checkWitPairs WIT27 = true := by
  decide +kernel

lemma witPairs_sound : ∀ ps : List (ℕ × ℕ), checkWitPairs ps = true →
    ∀ pq ∈ ps, pq.1.Prime ∧ (pq.2 + 2).Prime
  | [], _, _, h => by simp at h
  | (p, q) :: rest, h, pq, hmem => by
    simp only [checkWitPairs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hp_lt, hq_lt⟩, hp_is⟩, hq_is⟩, hrest⟩ := h
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · exact ⟨(isP_iff_prime p hp_lt).mp hp_is, (isP_iff_prime (q + 2) hq_lt).mp hq_is⟩
    · exact witPairs_sound rest hrest pq hmem_rest

lemma wit27_valid : ∀ pq ∈ WIT27, OMA.S_oeis_a236569.InA236568 pq.1 := by
  intro pq hmem
  have hpr := witPairs_sound WIT27 witPairs_ok pq hmem
  have hmem_r : (pq.2, pq.1 + 1) ∈ RANK27 :=
    List.mem_map.mpr ⟨pq, hmem, rfl⟩
  have hnth := checkRanks_sound 13730 0 0 RANK27 ranks_ok (Nat.count_zero Nat.Prime).symm (by omega)
    (pq.2, pq.1 + 1) hmem_r
  refine ⟨hpr.1, ?_⟩
  rw [hnth]
  exact hpr.2

def witIdx : List ℕ := [
    0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 3, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 3, 0, 0, 1, 3, 0, 1, 0, 0, 1, 5, 0, 1,
    0, 1, 2, 0, 1, 5, 3, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 5, 2, 5, 3, 0, 1, 0, 1, 2, 0, 0, 1, 5, 2, 2, 0, 0, 1, 3, 0, 1, 7,
    0, 1, 0, 1, 2, 0, 1, 3, 0, 0, 1, 3, 2, 2, 0, 0, 1, 0, 0, 1, 5, 2, 2, 3, 0, 1, 7, 4, 2, 3, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0,
    1, 7, 2, 2, 0, 1, 3, 0, 1, 3, 0, 1, 3, 0, 0, 1, 7, 0, 1, 0, 0, 1, 7, 2, 2, 0, 1, 3, 3, 2, 5, 3, 0, 1, 0, 0, 1, 0, 1, 2,
    5, 2, 6, 11, 0, 1, 3, 0, 1, 3, 9, 2, 0, 0, 1, 0, 1, 2, 0, 1, 10, 3, 0, 1, 5, 0, 1, 3, 0, 1, 0, 1, 2, 0, 1, 5, 3, 0, 1, 0,
    1, 2, 3, 0, 1, 5, 9, 2, 0, 0, 1, 3, 2, 2, 0, 0, 1, 3, 0, 1, 0, 1, 2, 0, 1, 6, 8, 0, 1, 0, 0, 1, 0, 1, 2, 5, 2, 3, 0, 1,
    5, 3, 0, 1, 0, 1, 2, 5, 0, 1, 0, 1, 2, 0, 1, 7, 3, 2, 3, 0, 0, 1, 3, 2, 2, 8, 6, 3, 5, 0, 1, 10, 0, 1, 3, 6, 2, 0, 1, 4,
    0, 1, 6, 0, 0, 1, 3, 0, 1, 5, 9, 2, 0, 1, 3, 0, 1, 3, 0, 0, 1, 3, 0, 1, 5, 0, 1, 0, 0, 1, 8, 2, 2, 3, 0, 1, 3, 4, 2, 0,
    0, 1, 0, 1, 2, 0, 1, 4, 0, 0, 1, 7, 2, 2, 3, 0, 1, 0, 1, 2, 0, 1, 3, 3, 0, 1, 7, 4, 2, 0, 1, 3, 7, 0, 1, 5, 4, 2, 0, 1,
    5, 7, 0, 1, 5, 0, 1, 3, 0, 1, 0, 1, 2, 5, 0, 1, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 5, 3, 0, 1, 5, 20, 2, 0, 1, 3,
    7, 2, 4, 0, 0, 1, 3, 2, 2, 0, 0, 1, 0, 0, 1, 7, 2, 2, 0, 1, 9, 8, 2, 3, 3, 0, 1, 0, 0, 1, 0, 1, 2, 5, 2, 6, 7, 0, 1, 0,
    0, 1, 0, 1, 2, 5, 2, 4, 5, 4, 5, 3, 0, 1, 0, 1, 2, 5, 0, 1, 5, 4, 2, 0, 1, 8, 3, 0, 1, 0, 1, 2, 0, 1, 5, 0, 1, 3, 5, 2,
    6, 3, 0, 1, 0, 1, 2, 0, 1, 3, 0, 1, 5, 11, 0, 1, 3, 0, 1, 7, 13, 2, 5, 0, 1, 0, 1, 2, 0, 0, 1, 3, 2, 2, 0, 0, 1, 3, 0, 1,
    8, 9, 2, 0, 0, 1, 7, 2, 2, 0, 0, 1, 3, 0, 1, 5, 6, 2, 3, 9, 6, 7, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 4, 0, 1, 6, 3, 0, 1, 3,
    0, 1, 5, 0, 1, 5, 4, 2, 8, 4, 5, 3, 4, 5, 0, 0, 1, 3, 2, 2, 0, 1, 4, 5, 0, 1, 19, 12, 2, 0, 1, 8, 0, 1, 3, 0, 1, 6, 3, 0,
    1, 8, 6, 2, 5, 0, 1, 0, 1, 2, 0, 1, 5, 0, 0, 1, 7, 0, 1, 3, 13, 2, 8, 0, 1, 5, 4, 2, 0, 1, 5, 3, 2, 4, 5, 6, 4, 0, 0, 1,
    0, 1, 2, 0, 0, 1, 7, 0, 1, 0, 0, 1, 0, 1, 2, 7, 2, 3, 0, 0, 1, 3, 0, 1, 3, 6, 2, 5, 4, 4, 5, 4, 3, 3, 6, 7, 3, 4, 4, 0,
    1, 4, 0, 1, 6, 0, 1, 8, 8, 0, 1, 7, 9, 2, 7, 9, 3, 8, 0, 1, 8, 4, 2, 0, 1, 5, 18, 2, 4, 5, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1,
    6, 7, 0, 1, 0, 0, 1, 3, 0, 1, 5, 4, 2, 5, 0, 1, 3, 4, 2, 0, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 6, 8, 2, 3, 0, 1, 3, 3, 2, 3,
    0, 1, 3, 5, 0, 1, 7, 4, 2, 11, 0, 1, 7, 0, 1, 0, 1, 2, 0, 1, 5, 8, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 5, 2, 5, 3, 0, 1, 0,
    1, 2, 0, 0, 1, 0, 1, 2, 0, 0, 1, 3, 0, 1, 7, 13, 2, 0, 1, 3, 7, 2, 3, 3, 4, 5, 3, 0, 1, 5, 0, 1, 0, 0, 1, 7, 2, 2, 10, 6,
    7, 3, 9, 8, 3, 0, 1, 0, 0, 1, 5, 2, 2, 0, 1, 6, 21, 2, 10, 0, 0, 1, 3, 2, 2, 0, 1, 3, 5, 0, 1, 8, 0, 1, 3, 0, 1, 7, 0, 1,
    5, 6, 2, 3, 4, 5, 3, 0, 1, 3, 0, 1, 0, 0, 1, 5, 2, 2, 5, 0, 1, 3, 12, 2, 0, 1, 3, 3, 2, 4, 0, 1, 4, 3, 0, 1, 8, 9, 2, 5,
    13, 6, 0, 1, 3, 7, 2, 9, 3, 0, 1, 7, 0, 1, 0, 0, 1, 0, 0, 1, 11, 2, 2, 0, 1, 9, 3, 2, 3, 0, 1, 3, 0, 1, 4, 0, 1, 3, 5, 2,
    6, 7, 4, 3, 0, 0, 1, 7, 2, 2, 7, 4, 5, 0, 0, 1, 8, 2, 2, 3, 17, 7, 11, 4, 4, 0, 1, 3, 0, 1, 8, 10, 0, 1, 5, 0, 1, 0, 0, 1,
    0, 1, 2, 8, 0, 1, 3, 0, 1, 3, 6, 2, 0, 0, 1, 5, 2, 2, 0, 1, 5, 3, 2, 4, 5, 0, 1, 3, 12, 2, 0, 1, 3, 0, 1, 6, 7, 2, 5, 0,
    0, 1, 0, 0, 1, 5, 2, 2, 0, 1, 5, 8, 2, 3, 0, 0, 1, 3, 2, 2, 5, 4, 3, 0, 0, 1, 24, 0, 1, 0, 0, 1, 7, 2, 2, 0, 1, 3, 3, 0,
    1, 3, 4, 2, 3, 6, 4, 5, 0, 1, 5, 6, 2, 3, 4, 5, 7, 6, 4, 5, 0, 1, 0, 1, 2, 0, 1, 4, 5, 0, 1, 7, 12, 2, 3, 9, 3, 0, 0, 1,
    0, 1, 2, 3, 0, 1, 8, 6, 2, 5, 13, 3, 0, 0, 1, 0, 1, 2, 3, 0, 1, 7, 0, 1, 5, 0, 1, 0, 1, 2, 7, 2, 4, 0, 0, 1, 3, 2, 2, 3,
    13, 3, 5, 12, 4, 0, 1, 3, 0, 0, 1, 7, 0, 1, 0, 1, 2, 0, 1, 3, 8, 2, 3, 3, 0, 1, 3, 0, 1, 0, 0, 1, 5, 0, 1, 0, 1, 2, 0, 1,
    7, 3, 2, 3, 0, 1, 4, 0, 1, 3, 0, 1, 3, 5, 2, 5, 7, 0, 1, 0, 1, 2, 0, 1, 3, 7, 2, 5, 0, 1, 5, 3, 0, 1, 11, 0, 1, 0, 1, 2,
    10, 2, 3, 10, 6, 8, 3, 4, 5, 3, 0, 1, 5, 20, 2, 5, 4, 5, 24, 0, 1, 18, 9, 2, 0, 1, 8, 7, 0, 1, 0, 1, 2, 0, 0, 1, 21, 0, 1, 5,
    9, 2, 3, 4, 3, 10, 6, 3, 0, 1, 5, 3, 2, 4, 0, 0, 1, 5, 2, 2, 7, 12, 3, 0, 1, 7, 7, 0, 1, 0, 1, 2, 8, 2, 4, 0, 1, 3, 18, 2,
    7, 3, 0, 1, 15, 6, 2, 0, 0, 1, 0, 1, 2, 8, 0, 1, 3, 0, 1, 7, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 5, 3, 0, 1, 0, 0, 1, 3, 0, 1,
    5, 4, 2, 0, 0, 1, 3, 2, 2, 0, 1, 4, 3, 0, 1, 0, 1, 2, 3, 2, 6, 8, 0, 1, 5, 6, 2, 0, 1, 3, 7, 2, 4, 0, 0, 1, 3, 0, 1, 0,
    0, 1, 5, 2, 2, 7, 4, 3, 0, 1, 9, 3, 2, 3, 3, 0, 1, 0, 1, 2, 0, 1, 3, 15, 0, 1, 7, 0, 1, 0, 1, 2, 7, 2, 3, 5, 4, 5, 0, 1,
    5, 3, 0, 1, 5, 9, 2, 0, 1, 5, 0, 1, 3, 0, 1, 8, 3, 0, 1, 7, 6, 2, 0, 1, 3, 8, 2, 3, 0, 1, 5, 3, 2, 5, 7, 0, 1, 0, 1, 2,
    0, 1, 3, 0, 0, 1, 21, 2, 2, 3, 6, 3, 10, 12, 3, 5, 4, 3, 0, 0, 1, 21, 2, 2, 0, 1, 6, 7, 0, 1, 0, 1, 2, 3, 2, 7, 7, 0, 1, 0,
    1, 2, 3, 0, 1, 10, 6, 2, 5, 0, 1, 3, 0, 1, 11, 9, 2, 3, 0, 1, 0, 1, 2, 0, 1, 6, 3, 2, 4, 5, 9, 4, 3, 0, 1, 7, 9, 2, 0, 0,
    1, 7, 2, 2, 7, 6, 10, 0, 1, 9, 7, 2, 3, 3, 12, 6, 8, 4, 4, 5, 0, 1, 0, 0, 1, 7, 2, 2, 18, 0, 1, 7, 0, 1, 0, 1, 2, 3, 2, 4,
    0, 1, 4, 0, 1, 6, 3, 0, 1, 0, 1, 2, 5, 0, 1, 7, 6, 2, 8, 4, 5, 3, 4, 3, 0, 0, 1, 0, 0, 1, 8, 2, 2, 5, 0, 1, 10, 14, 2, 3,
    13, 3, 3, 4, 4, 5, 4, 4, 0, 0, 1, 8, 0, 1, 5, 0, 1, 7, 0, 1, 0, 1, 2, 0, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 2, 5, 2, 3, 0, 0,
    1, 7, 2, 2, 0, 0, 1, 7, 2, 2, 5, 4, 3, 0, 0, 1, 7, 2, 2, 3, 6, 6, 0, 1, 4, 0, 1, 3, 3, 2, 7, 7, 4, 4, 5, 0, 1, 7, 12, 2,
    21, 4, 5, 0, 1, 5, 7, 0, 1, 0, 0, 1, 0, 0, 1, 5, 2, 2, 11, 13, 8, 3, 4, 3, 0, 1, 3, 3, 0, 1, 5, 4, 2, 5, 0, 1, 10, 0, 1, 7,
    20, 2, 0, 0, 1, 0, 1, 2, 0, 0, 1, 3, 0, 1, 5, 9, 2, 0, 0, 1, 7, 2, 2, 3, 0, 1, 3, 4, 2, 0, 0, 1, 3, 2, 2, 0, 1, 4, 3, 2,
    6, 7, 0, 1, 3, 0, 1, 0, 1, 2, 0, 1, 6, 10, 0, 1, 3, 0, 1, 3, 0, 1, 5, 13, 2, 5, 4, 5, 0, 1, 5, 3, 2, 4, 0, 0, 1, 0, 1, 2,
    5, 2, 3, 8, 0, 1, 7, 0, 1, 0, 1, 2, 7, 0, 1, 5, 4, 2, 0, 1, 7, 3, 0, 1, 5, 0, 1, 3, 0, 1, 10, 6, 2, 5, 13, 6, 3, 4, 5, 0,
    1, 4, 0, 0, 1, 5, 2, 2, 0, 1, 6, 8, 2, 3, 7, 0, 1, 0, 1, 2, 0, 1, 3, 5, 2, 6, 8, 4, 5, 0, 0, 1, 10, 2, 2, 0, 1, 5, 10, 2,
    5, 8, 0, 1, 0, 0, 1, 7, 2, 2, 0, 1, 6, 8, 2, 5, 3, 0, 1, 0, 1, 2, 5, 0, 1, 5, 6, 2, 8, 4, 5, 3, 0, 1, 0, 1, 2, 0, 0, 1,
    0, 1, 2, 0, 0, 1, 3, 2, 2, 7, 0, 1, 0, 1, 2, 7, 2, 3, 3, 4, 5, 8, 0, 1, 3, 6, 2, 21, 13, 4, 5, 4, 5, 0, 1, 7, 3, 2, 8, 0,
    0, 1, 0, 1, 2, 0, 1, 3, 0, 0, 1, 18, 0, 1, 3, 6, 2, 15, 4, 3, 5, 4, 3, 0, 0, 1, 3, 0, 1, 5, 6, 2, 5, 12, 6, 0, 1, 3, 0, 1,
    7, 3, 2, 4, 0, 0, 1, 5, 0, 1, 8, 9, 2, 11, 0, 1, 7, 4, 2, 3, 6, 8, 0, 0, 1, 0, 1, 2, 0, 1, 6, 19, 2, 4, 5, 0, 1, 0, 0, 1,
    7, 2, 2, 5, 4, 5, 7, 0, 1, 3, 6, 2, 3, 13, 4, 5, 4, 4, 5, 0, 1, 3, 13, 2, 0, 1, 4, 0, 0, 1, 7, 2, 2, 0, 0, 1, 8, 2, 2, 0,
    0, 1, 3, 2, 2, 0, 1, 3, 0, 0, 1, 7, 2, 2, 0, 0, 1, 8, 2, 2, 0, 1, 3, 0, 1, 5, 7, 0, 1, 3, 6, 2, 7, 4, 3, 5, 6, 3, 8, 4,
    5, 3, 0, 1, 11, 6, 2, 0, 0, 1, 18, 2, 2, 0, 1, 7, 3, 0, 1, 7, 0, 1, 3, 16, 2, 0, 1, 3, 5, 2, 6, 3, 4, 5, 0, 1, 4, 0, 1, 3,
    5, 2, 6, 0, 1, 5, 8, 2, 3, 0, 0, 1, 7, 2, 2, 8, 4, 3, 8, 0, 1, 23, 0, 1, 0, 1, 2, 0, 1, 4, 0, 1, 6, 3, 2, 7, 3, 9, 3, 0,
    0, 1, 5, 2, 2, 0, 1, 5, 8, 2, 5, 7, 0, 1, 3, 0, 1, 0, 0, 1, 0, 1, 2, 15, 2, 5, 3, 6, 8, 3, 13, 3, 0, 0, 1, 5, 2, 2, 5, 0,
    1, 25, 0, 1, 7, 22, 2, 3, 14, 7, 0, 1, 4, 3, 0, 1, 3, 0, 1, 5, 0, 1, 5, 13, 2, 7, 16, 9, 3, 0, 1, 3, 6, 2, 3, 13, 4, 0, 0, 1,
    0, 1, 2, 0, 0, 1, 7, 0, 1, 5, 0, 1, 3, 12, 2, 0, 1, 3, 0, 1, 5, 3, 2, 4, 0, 1, 4, 5, 2, 3, 0, 1, 3, 10, 2, 5, 7, 4, 3, 0,
    0, 1, 7, 0, 1, 0, 1, 2, 8, 2, 5, 10, 6, 3, 0, 1, 7, 3, 0, 1, 5, 6, 2, 5, 4, 5, 19, 6, 3, 11, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0,
    1, 8, 2, 2, 3, 0, 1, 0, 1, 2, 5, 2, 3, 3, 0, 1, 8, 4, 2, 3, 6, 3, 7, 16, 4, 5, 4, 5, 3, 0, 1, 7, 16, 2, 0, 1, 6, 0, 1, 7,
    11, 2, 9, 0, 1, 8, 7, 2, 3, 5, 0, 1, 8, 0, 1, 15, 4, 2, 0, 1, 11, 7, 2, 5, 0, 0, 1, 0, 1, 2, 0, 1, 3, 5, 0, 1, 10, 0, 1, 3,
    6, 2, 0, 0, 1, 0, 1, 2, 3, 2, 5, 3, 0, 1, 5, 0, 1, 3, 0, 1, 0, 1, 2, 0, 0, 1, 3, 2, 2, 0, 0, 1, 3, 2, 2, 5, 9, 3, 0, 1,
    5, 8, 2, 3, 0, 1, 6, 7, 0, 1, 5, 6, 2, 8, 9, 7, 7, 0, 1, 0, 1, 2, 0, 1, 5, 15, 2, 4, 0, 0, 1, 3, 0, 1, 15, 0, 1, 5, 0, 1,
    7, 4, 2, 3, 6, 10, 3, 4, 4, 3, 6, 4, 0, 1, 4, 0, 1, 4, 5, 2, 6, 7, 0, 1, 0, 1, 2, 7, 0, 1, 7, 4, 2, 0, 1, 5, 3, 0, 1, 26,
    9, 2, 3, 0, 1, 11, 6, 2, 5, 12, 6, 3, 0, 1, 0, 0, 1, 0, 1, 2, 7, 2, 4, 5, 9, 6, 3, 9, 3, 0, 1, 3, 5, 2, 4, 0, 1, 5, 0, 0,
    1, 8, 2, 2, 7, 9, 7, 0, 1, 3, 0, 1, 3, 0, 1, 5, 10, 2, 4, 5, 0, 1, 11, 12, 2, 0, 1, 3, 11, 2, 5, 7, 0, 1, 0, 1, 2, 8, 2, 3,
    5, 9, 6, 15, 4, 5, 3, 6, 3, 0, 1, 4, 0, 1, 5, 0, 1, 7, 0, 1, 21, 10, 0, 1, 7, 0, 1, 0, 0, 1, 8, 2, 2, 10, 0, 1, 3, 0, 1, 0,
    0, 1, 3, 0, 1, 5, 4, 2, 3, 6, 6, 3, 16, 3, 0, 1, 4, 0, 0, 1, 0, 1, 2, 5, 2, 6, 7, 9, 3, 0, 0, 1, 0, 1, 2, 7, 2, 4, 0, 0,
    1, 8, 0, 1, 0, 1, 2, 15, 2, 4, 5, 4, 3, 3, 6, 8, 3, 0, 1, 5, 0, 1, 5, 0, 1, 0, 1, 2, 8, 0, 1, 3, 9, 2, 0, 1, 4, 3, 2, 3,
    5, 9, 4, 3, 4, 5, 10, 6, 3, 5, 0, 1, 7, 4, 2, 7, 6, 7, 0, 0, 1, 7, 0, 1, 0, 0, 1, 0, 0, 1, 5, 2, 2, 0, 1, 9, 3, 2, 3, 3,
    0, 1, 3, 0, 1, 0, 1, 2, 5, 0, 1, 7, 4, 2, 0, 1, 7, 0, 1, 3, 5, 2, 4, 3, 4, 5, 8, 0, 1, 0, 0, 1, 7, 0, 1, 7, 4, 2, 8, 6,
    9, 3, 12, 3, 3, 9, 4, 3, 0, 1, 0, 1, 2, 5, 0, 1, 26, 9, 2, 0, 1, 7, 0, 1, 3, 0, 1, 4, 3, 0, 1, 8, 0, 1, 5, 13, 2, 10, 0, 1,
    0, 1, 2, 0, 0, 1, 3, 0, 1, 0, 1, 2, 0, 0, 1, 11, 2, 2, 0, 0, 1, 3, 2, 2, 5, 6, 3, 0, 1, 5, 0, 1, 3, 3, 2, 6, 7, 4, 4, 5,
    0, 1, 0, 1, 2, 7, 2, 5, 0, 1, 5, 7, 2, 12, 3, 0, 1, 8, 12, 2, 5, 4, 3, 11, 6, 8, 10, 4, 5, 0, 1, 9, 0, 1, 4, 5, 2, 6
  ]

def checkTable : ℕ → List ℕ → Bool
  | _, [] => true
  | n, idx :: rest =>
    match WIT27[idx]? with
    | none => false
    | some pq => decide (pq.1 < 2 * n) && decide (2 * n - pq.1 < 17161) && isP (2 * n - pq.1) && checkTable (n + 1) rest

lemma checkTable_sound : ∀ (base : ℕ) (xs : List ℕ),
    checkTable base xs = true →
    ∀ n, base ≤ n → n < base + xs.length →
      ∃ pq ∈ WIT27, pq.1 < 2 * n ∧ (2 * n - pq.1).Prime
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | base, idx :: rest, h, n, h1, h2 => by
    simp only [checkTable] at h
    cases hget : WIT27[idx]? with
    | none => simp [hget] at h
    | some pq =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hlt1, hlt2⟩, his⟩, hrest⟩ := h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
      · exact ⟨pq, List.mem_of_getElem? hget, hlt1, (isP_iff_prime (2 * base - pq.1) hlt2).mp his⟩
      · simp only [List.length_cons] at h2
        exact checkTable_sound (base + 1) rest hrest n (by omega) (by omega)

lemma table_ok : checkTable 3 witIdx = true := by
  decide +kernel

lemma pos_of_witness {n p : ℕ} (hp_lt : p < 2 * n)
    (h1 : OMA.S_oeis_a236569.InA236568 p) (h2 : (2 * n - p).Prime) :
    0 < OMA.S_oeis_a236569.a n := by
  classical
  unfold OMA.S_oeis_a236569.a
  let L := (List.range (2 * n)).filter
    (fun q => decide (OMA.S_oeis_a236569.InA236568 q ∧ Nat.Prime (2 * n - q)))
  have hmem_L : p ∈ L := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr hp_lt, decide_eq_true ⟨h1, h2⟩⟩
  change 0 < L.head?.getD 0
  cases hL : L with
  | nil =>
    rw [hL] at hmem_L
    simp at hmem_L
  | cons q qs =>
    have hq_mem : q ∈ L := hL ▸ List.mem_cons_self
    rw [List.mem_filter] at hq_mem
    have hq_cond := of_decide_eq_true hq_mem.2
    exact hq_cond.1.1.pos

end OMA.P_oeis_a236569_R1_H1

theorem OMA.solution : OMA.R_oeis_a236569_R1.H1 := by
  intro n hn1 hn2
  have hlen : OMA.P_oeis_a236569_R1_H1.witIdx.length = 2998 := by decide +kernel
  obtain ⟨pq, hpq_mem, hpq_lt, hpq_prime⟩ :=
    OMA.P_oeis_a236569_R1_H1.checkTable_sound 3 OMA.P_oeis_a236569_R1_H1.witIdx
      OMA.P_oeis_a236569_R1_H1.table_ok n hn1 (by omega)
  exact OMA.P_oeis_a236569_R1_H1.pos_of_witness hpq_lt
    (OMA.P_oeis_a236569_R1_H1.wit27_valid pq hpq_mem) hpq_prime

