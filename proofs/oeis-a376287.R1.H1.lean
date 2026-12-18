import OMAReductions.R_oeis_a376287_R1

-- Step oeis-a376287.R1.H1: hypothesis H1 of reduction oeis-a376287.R1
-- Credit: @din-G-ZHen
-- H1 := ∀ n : ℕ, n ≤ 100 → ∃ k : ℕ, 1 ≤ k ∧ c k = n

namespace OMA.P_oeis_a376287_R1_H1

open OMA.S_oeis_a376287

def maxK : ℕ := 35699
def boundM : ℕ := 71400

def fastPow2Aux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n == 0 then 1
    else
      let h := fastPow2Aux fuel (n / 2)
      if n % 2 == 0 then h * h else h * h * 2

def fastPow2 (n : ℕ) : ℕ := fastPow2Aux 20 n

lemma fastPow2Aux_eq : ∀ fuel n, n < 2 ^ fuel → fastPow2Aux fuel n = 2 ^ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    rfl
  | succ fuel ih =>
    intro n hn
    unfold fastPow2Aux
    by_cases hn0 : n = 0
    · subst hn0; rfl
    · have hbeq : (n == 0) = false := beq_false_of_ne hn0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := by rw [pow_succ]
        omega
      rw [ih (n / 2) hhalf]
      by_cases heven : n % 2 = 0
      · have hbeqm : (n % 2 == 0) = true := beq_iff_eq.mpr heven
        simp only [hbeqm, ↓reduceIte]
        rw [← pow_add, ← Nat.two_mul]
        congr 1
        omega
      · have hbeqm : (n % 2 == 0) = false := beq_false_of_ne heven
        simp only [hbeqm, Bool.false_eq_true, ↓reduceIte]
        rw [← pow_add, ← pow_succ, ← Nat.two_mul]
        congr 1
        omega

lemma fastPow2_eq {n : ℕ} (hn : n < 1048576) : fastPow2 n = 2 ^ n :=
  fastPow2Aux_eq 20 n (by simpa using hn)

def geomMask (q m : ℕ) : ℕ :=
  (fastPow2 (q * m) - 1) / (fastPow2 q - 1)

lemma geomMask_eq {q m : ℕ} (hq : q < 1048576) (hqm : q * m < 1048576) :
    geomMask q m = (2 ^ (q * m) - 1) / (2 ^ q - 1) := by
  simp only [geomMask, fastPow2_eq hq, fastPow2_eq hqm]

lemma pow_sub_one_step (q m : ℕ) :
    2 ^ (q * (m + 1)) - 1 = (2 ^ (q * m) - 1) * 2 ^ q + (2 ^ q - 1) := by
  have h1 : 1 ≤ 2 ^ (q * m) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hmul : 2 ^ (q * (m + 1)) = 2 ^ (q * m) * 2 ^ q := by
    rw [Nat.mul_add, Nat.mul_one, pow_add]
  have h12 : 1 ≤ 2 ^ (q * m) * 2 ^ q := by nlinarith
  rw [hmul]
  zify [h1, h2, h12]
  ring

lemma dvd_pow_sub_one (q m : ℕ) : (2 ^ q - 1) ∣ (2 ^ (q * m) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨t * 2 ^ q + 1, ?_⟩
    rw [pow_sub_one_step, ht]
    ring

def geomMaskPure (q m : ℕ) : ℕ :=
  (2 ^ (q * m) - 1) / (2 ^ q - 1)

lemma geomMaskPure_zero (q : ℕ) : geomMaskPure q 0 = 0 := by
  simp [geomMaskPure]

lemma geomMaskPure_succ (q m : ℕ) (hq : 0 < q) :
    geomMaskPure q (m + 1) = geomMaskPure q m * 2 ^ q + 1 := by
  unfold geomMaskPure
  have hpos : 0 < 2 ^ q - 1 := by
    have : 2 ≤ 2 ^ q := Nat.le_self_pow (by omega) 2
    omega
  rcases dvd_pow_sub_one q m with ⟨t, ht⟩
  have hnum : 2 ^ (q * (m + 1)) - 1 = (2 ^ q - 1) * (t * 2 ^ q + 1) := by
    rw [pow_sub_one_step, ht]
    ring
  rw [hnum, ht, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

lemma testBit_mul_two_pow_add_one (x q r : ℕ) (hq : 0 < q) :
    (x * 2 ^ q + 1).testBit r =
      if r = 0 then true
      else if r < q then false
      else x.testBit (r - q) := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, Nat.testBit_zero]
    have heven : 2 ∣ 2 ^ q := dvd_pow_self 2 (by omega)
    rcases heven with ⟨k, hk⟩
    have hmod : (x * 2 ^ q + 1) % 2 = 1 := by
      rw [hk, show x * (2 * k) + 1 = 2 * (x * k) + 1 by ring, Nat.mul_add_mod]
    simp [hmod]
  · simp only [hr0, ↓reduceIte]
    by_cases hrq : r < q
    · simp only [hrq, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ q = 2 ^ r * 2 ^ (q - r) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv : (x * 2 ^ q + 1) / 2 ^ r = x * 2 ^ (q - r) := by
        have hlt : 1 < 2 ^ r := Nat.one_lt_pow (by omega) (by omega)
        have hEq : x * 2 ^ q + 1 = 2 ^ r * (x * 2 ^ (q - r)) + 1 := by rw [hpow]; ring
        rw [hEq, Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hdiv]
      have heven : 2 ∣ 2 ^ (q - r) := dvd_pow_self 2 (by omega)
      rcases heven with ⟨k, hk⟩
      have hmod : (x * 2 ^ (q - r)) % 2 = 0 := by
        rw [hk, show x * (2 * k) = 2 * (x * k) by ring, Nat.mul_mod_right]
      simp [hmod]
    · simp only [hrq, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ r = 2 ^ q * 2 ^ (r - q) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hlt : 1 < 2 ^ q := Nat.one_lt_pow (by omega) (by omega)
      have hdiv : (x * 2 ^ q + 1) / 2 ^ q = x := by
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos q), Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hdiv]

lemma testBit_geomMaskPure (q : ℕ) (hq : 0 < q) :
    ∀ m r, (geomMaskPure q m).testBit r = true ↔ q ∣ r ∧ r < q * m := by
  intro m
  induction m with
  | zero =>
    intro r
    simp [geomMaskPure_zero]
  | succ m ih =>
    intro r
    rw [geomMaskPure_succ q m hq, testBit_mul_two_pow_add_one _ q r hq]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceIte, true_iff, dvd_zero, true_and]
      exact Nat.mul_pos hq (Nat.succ_pos m)
    · simp only [hr0, ↓reduceIte]
      by_cases hrq : r < q
      · simp only [hrq, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
        intro hdvd
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      · simp only [hrq, ↓reduceIte, ih]
        constructor
        · rintro ⟨hdvd, hlt⟩
          refine ⟨?_, ?_⟩
          · rcases hdvd with ⟨k, hk⟩
            exact ⟨k + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
          · rw [Nat.mul_add, Nat.mul_one]; omega
        · rintro ⟨hdvd, hlt⟩
          refine ⟨?_, ?_⟩
          · rcases hdvd with ⟨k, hk⟩
            have hk1 : 1 ≤ k := by
              by_contra h
              have : k = 0 := by omega
              subst this; omega
            exact ⟨k - 1, by rw [Nat.mul_sub, Nat.mul_one]; omega⟩
          · rw [Nat.mul_add, Nat.mul_one] at hlt; omega

def multMask (q : ℕ) : ℕ :=
  geomMask q ((boundM - q * q) / q + 1) * fastPow2 (q * q)

lemma multMask_eq_shift {q : ℕ} (hq1 : 2 ≤ q) (hq2 : q < 268) :
    multMask q = geomMaskPure q ((boundM - q * q) / q + 1) <<< (q * q) := by
  unfold multMask
  have hqq : q * q < 1048576 := by nlinarith
  have hqm : q * ((boundM - q * q) / q + 1) < 1048576 := by
    unfold boundM
    have hle : q * ((71400 - q * q) / q) ≤ 71400 - q * q := Nat.mul_div_le _ _
    have : q * ((71400 - q * q) / q + 1) = q * ((71400 - q * q) / q) + q := by ring
    omega
  rw [geomMask_eq (by omega) hqm, fastPow2_eq hqq, Nat.shiftLeft_eq]
  rfl

lemma testBit_multMask_imp {q p : ℕ} (hq1 : 2 ≤ q) (hq2 : q < 268)
    (h : (multMask q).testBit p = true) :
    q * q ≤ p ∧ q ∣ p := by
  rw [multMask_eq_shift hq1 hq2, Nat.testBit_shiftLeft] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hle, htb⟩
  rw [testBit_geomMaskPure q (by omega)] at htb
  rcases htb.1 with ⟨k, hk⟩
  exact ⟨hle, ⟨k + q, by rw [Nat.mul_add]; omega⟩⟩

lemma testBit_multMask_of_dvd {q p : ℕ} (hq1 : 2 ≤ q) (hq2 : q < 268) (hp : p ≤ boundM)
    (hle : q * q ≤ p) (hdvd : q ∣ p) :
    (multMask q).testBit p = true := by
  rw [multMask_eq_shift hq1 hq2, Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hle, ?_⟩
  rw [testBit_geomMaskPure q (by omega)]
  refine ⟨?_, ?_⟩
  · rcases hdvd with ⟨k, hk⟩
    have hkq : q ≤ k := by nlinarith
    exact ⟨k - q, by rw [Nat.mul_sub]; omega⟩
  · have hlt : boundM - q * q < q * ((boundM - q * q) / q + 1) := by
      have := Nat.lt_mul_div_succ (boundM - q * q) (show 0 < q by omega)
      linarith
    omega

def compMaskAux : ℕ → ℕ
  | 0 => 3
  | n + 1 => compMaskAux n ||| multMask (n + 2)

def compMask : ℕ := compMaskAux 266

lemma testBit_compMaskAux :
    ∀ n p, (compMaskAux n).testBit p = true ↔
      p < 2 ∨ ∃ q, 2 ≤ q ∧ q < n + 2 ∧ (multMask q).testBit p = true := by
  intro n
  induction n with
  | zero =>
    intro p
    simp only [compMaskAux]
    constructor
    · intro h
      left
      by_contra hge
      have hp : 2 ≤ p := by omega
      have h4 : 4 ≤ 2 ^ p := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
      have hdiv : 3 / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
    · rintro (hlt | ⟨q, hq1, hq2, _⟩)
      · interval_cases p <;> decide
      · omega
  | succ n ih =>
    intro p
    simp only [compMaskAux, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro ((hlt | ⟨q, hq1, hq2, hm⟩) | hm)
      · exact Or.inl hlt
      · exact Or.inr ⟨q, hq1, by omega, hm⟩
      · exact Or.inr ⟨n + 2, by omega, by omega, hm⟩
    · rintro (hlt | ⟨q, hq1, hq2, hm⟩)
      · exact Or.inl (Or.inl hlt)
      · by_cases hqeq : q = n + 2
        · subst hqeq; exact Or.inr hm
        · exact Or.inl (Or.inr ⟨q, hq1, by omega, hm⟩)

lemma testBit_compMask_false_iff {p : ℕ} (hp : p ≤ boundM) :
    compMask.testBit p = false ↔ p.Prime := by
  rw [Bool.eq_false_iff]
  unfold compMask
  change ¬ ((compMaskAux 266).testBit p = true) ↔ p.Prime
  rw [testBit_compMaskAux]
  constructor
  · intro h
    push Not at h
    rcases h with ⟨hp2, hqall⟩
    by_contra hnp
    have hsq : p.minFac * p.minFac ≤ p := by
      have := Nat.minFac_sq_le_self (by omega) hnp
      simpa [sq] using this
    have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hq2 : 2 ≤ p.minFac := hmp.two_le
    have hqlt : p.minFac < 268 := by
      by_contra hge
      have : 268 * 268 ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
      unfold boundM at hp
      omega
    have hm := testBit_multMask_of_dvd hq2 hqlt hp hsq (Nat.minFac_dvd p)
    exact hqall p.minFac hq2 hqlt hm
  · intro hprime h
    rcases h with hlt | ⟨q, hq2, hqlt, hm⟩
    · have := hprime.two_le; omega
    · rcases testBit_multMask_imp hq2 hqlt hm with ⟨hsq, hdvd⟩
      rcases hprime.eq_one_or_self_of_dvd q hdvd with rfl | rfl
      · omega
      · nlinarith

def primeMask : ℕ :=
  let full := fastPow2 (boundM + 1) - 1
  full ^^^ (compMask &&& full)

lemma testBit_two_pow_sub_one (n p : ℕ) :
    (2 ^ n - 1).testBit p = decide (p < n) := by
  have h := testBit_geomMaskPure 1 (by omega) n p
  unfold geomMaskPure at h
  simp only [Nat.one_mul, pow_one, Nat.reduceSub, Nat.div_one, one_dvd, true_and] at h
  cases hb : (2 ^ n - 1).testBit p
  · rw [hb] at h
    have hnot : ¬ (p < n) := by
      intro hlt
      exact Bool.false_ne_true (h.mpr hlt)
    rw [decide_eq_false hnot]
  · rw [hb] at h
    have hlt : p < n := h.mp rfl
    rw [decide_eq_true hlt]

lemma testBit_primeMask {p : ℕ} (hp : p ≤ boundM) :
    primeMask.testBit p = true ↔ p.Prime := by
  unfold primeMask
  dsimp only
  rw [fastPow2_eq (by unfold boundM; omega)]
  simp only [Nat.testBit_xor, Nat.testBit_and, testBit_two_pow_sub_one]
  have hlt : p < boundM + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true, Bool.true_xor, Bool.not_eq_true']
  exact testBit_compMask_false_iff hp

def twinMask : ℕ :=
  primeMask &&& ((primeMask * 4) ||| (primeMask / 4))

lemma testBit_twinMask {p : ℕ} (hp : p ≤ 71398) :
    twinMask.testBit p = true ↔ IsTwin p := by
  unfold twinMask IsTwin
  have hmul : primeMask * 4 = primeMask <<< 2 := by rw [Nat.shiftLeft_eq]
  have hdiv : primeMask / 4 = primeMask >>> 2 := by rw [Nat.shiftRight_eq_div_pow]
  rw [hmul, hdiv]
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  have hp0 : p ≤ boundM := by unfold boundM; omega
  have hp2 : p + 2 ≤ boundM := by unfold boundM; omega
  have hpm : p - 2 ≤ boundM := by unfold boundM; omega
  rw [Nat.add_comm 2 p, testBit_primeMask hp0, testBit_primeMask hpm, testBit_primeMask hp2]
  constructor
  · rintro ⟨h1, ⟨_, h2⟩ | h3⟩
    · exact ⟨h1, Or.inl h2⟩
    · exact ⟨h1, Or.inr h3⟩
  · rintro ⟨h1, h2 | h3⟩
    · refine ⟨h1, Or.inl ⟨?_, h2⟩⟩
      have := h2.two_le
      omega
    · exact ⟨h1, Or.inr h3⟩

def extractTwins (tm : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | n + 1, acc => extractTwins tm n (if tm.testBit n then n :: acc else acc)

lemma mem_extractTwins (tm : ℕ) :
    ∀ n acc x, x ∈ extractTwins tm n acc ↔ (x < n ∧ tm.testBit x = true) ∨ x ∈ acc := by
  intro n
  induction n with
  | zero =>
    intro acc x
    simp [extractTwins]
  | succ n ih =>
    intro acc x
    simp only [extractTwins, ih]
    cases htb : tm.testBit n
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (⟨hlt, hx⟩ | hacc)
        · exact Or.inl ⟨by omega, hx⟩
        · exact Or.inr hacc
      · rintro (⟨hlt, hx⟩ | hacc)
        · have hxn : x ≠ n := by rintro rfl; rw [htb] at hx; exact Bool.false_ne_true hx
          exact Or.inl ⟨by omega, hx⟩
        · exact Or.inr hacc
    · simp only [↓reduceIte, List.mem_cons]
      constructor
      · rintro (⟨hlt, hx⟩ | rfl | hacc)
        · exact Or.inl ⟨by omega, hx⟩
        · exact Or.inl ⟨by omega, htb⟩
        · exact Or.inr hacc
      · rintro (⟨hlt, hx⟩ | hacc)
        · by_cases hxn : x = n
          · exact Or.inr (Or.inl hxn)
          · exact Or.inl ⟨by omega, hx⟩
        · exact Or.inr (Or.inr hacc)

lemma pairwise_lt_extractTwins (tm : ℕ) :
    ∀ m acc, (∀ y ∈ acc, m ≤ y) → acc.Pairwise (· < ·) →
      (extractTwins tm m acc).Pairwise (· < ·) := by
  intro m
  induction m with
  | zero =>
    intro acc _ hpw
    exact hpw
  | succ m ih =>
    intro acc hbound hpw
    simp only [extractTwins]
    cases htb : tm.testBit m
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      · intro y hy
        have := hbound y hy; omega
      · exact hpw
    · simp only [↓reduceIte]
      apply ih
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with hEq | hy
        · omega
        · have := hbound y hy; omega
      · rw [List.pairwise_cons]
        exact ⟨fun y hy => by have := hbound y hy; omega, hpw⟩

def countPairs (tm k : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc =>
    if Nat.ble p k then
      countPairs tm k ps (if tm.testBit (2 * k - p) then acc + 1 else acc)
    else acc

lemma countPairs_eq (tm k : ℕ) :
    ∀ l acc, l.Pairwise (· < ·) →
      countPairs tm k l acc =
        acc + (l.filter (fun p => Nat.ble p k && tm.testBit (2 * k - p))).length := by
  intro l
  induction l with
  | nil =>
    intro acc _
    simp [countPairs]
  | cons p ps ih =>
    intro acc hpw
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hhead, htail⟩
    simp only [countPairs]
    cases hble : Nat.ble p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpk : ¬ (p ≤ k) := by
        intro h
        have := Nat.ble_eq.mpr h
        rw [hble] at this
        exact Bool.false_ne_true this
      have hnil : (List.filter (fun q => Nat.ble q k && tm.testBit (2 * k - q)) (p :: ps)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp only [List.mem_cons] at hq
        simp only [Bool.and_eq_true, Nat.ble_eq, not_and]
        intro hqk
        exfalso
        rcases hq with rfl | hq
        · exact hpk hqk
        · have := hhead q hq; omega
      rw [hnil]
      simp
    · simp only [↓reduceIte, ih _ htail, List.filter_cons, hble, Bool.true_and]
      cases htb : tm.testBit (2 * k - p)
      · simp
      · simp; omega

lemma countPairs_extractTwins_eq_c_aux (N : ℕ) (hN : N = maxK + 1) {k : ℕ} (hk : k ≤ maxK) :
    countPairs twinMask k (extractTwins twinMask N []) 0 = c k := by
  classical
  have hpw : (extractTwins twinMask N []).Pairwise (· < ·) :=
    pairwise_lt_extractTwins twinMask N [] (by simp) List.Pairwise.nil
  rw [countPairs_eq twinMask k _ 0 hpw, Nat.zero_add]
  have hnd : (extractTwins twinMask N []).Nodup :=
    hpw.imp (fun h => ne_of_lt h)
  have hndf : ((extractTwins twinMask N []).filter
      (fun p => Nat.ble p k && twinMask.testBit (2 * k - p))).Nodup :=
    hnd.filter _
  rw [← List.toFinset_card_of_nodup hndf]
  unfold c
  congr 1
  ext p
  rw [List.mem_toFinset, List.mem_filter, mem_extractTwins, Finset.mem_filter, Finset.mem_range]
  simp only [List.not_mem_nil, or_false, Bool.and_eq_true, Nat.ble_eq]
  constructor
  · rintro ⟨⟨_, htp⟩, hpk, htkp⟩
    refine ⟨by omega, ?_, ?_⟩
    · exact (testBit_twinMask (by unfold maxK at hk; omega)).mp htp
    · exact (testBit_twinMask (by unfold maxK at hk; omega)).mp htkp
  · rintro ⟨hp, ht1, ht2⟩
    refine ⟨⟨by omega, (testBit_twinMask (by unfold maxK at hk; omega)).mpr ht1⟩, by omega, ?_⟩
    exact (testBit_twinMask (by unfold maxK at hk; omega)).mpr ht2

lemma countPairs_extractTwins_eq_c {k : ℕ} (hk : k ≤ maxK) :
    countPairs twinMask k (extractTwins twinMask (maxK + 1) []) 0 = c k :=
  countPairs_extractTwins_eq_c_aux (maxK + 1) rfl hk

def witnesses : List ℕ :=
  [1, 3, 5, 11, 24, 60, 57, 149, 120, 270, 144, 810, 105, 150, 351, 420, 330, 1156, 645, 2142,
   666, 1290, 1035, 1050, 945, 2550, 1170, 2790, 1860, 3330, 1806, 3120, 1155, 5144, 1770, 2340,
   2394, 2730, 2205, 2970, 3060, 5100, 2100, 2310, 1785, 5280, 2850, 8294, 2625, 11234, 3990,
   3360, 2925, 14279, 3255, 8970, 4200, 11940, 5445, 11339, 4095, 16904, 3465, 5880, 5475, 13680,
   5145, 10890, 5985, 8820, 5460, 17490, 7140, 19140, 5775, 17190, 8190, 11700, 8625, 19634,
   8610, 16830, 9030, 29760, 8085, 21944, 11571, 9240, 6930, 35699, 10065, 10710, 8925, 19890,
   8295, 27929, 12285, 11550, 11235, 26730, 14190]

def checkWitnesses (tm : ℕ) (twins : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: rest, idx =>
    Nat.ble 1 k && Nat.ble k maxK &&
    (countPairs tm k twins 0 == idx) &&
    checkWitnesses tm twins rest (idx + 1)

lemma checkWitnesses_sound (tm : ℕ) (twins : List ℕ) :
    ∀ ws idx, checkWitnesses tm twins ws idx = true →
      ∀ j, j < ws.length →
        ∃ k, 1 ≤ k ∧ k ≤ maxK ∧ countPairs tm k twins 0 = idx + j := by
  intro ws
  induction ws with
  | nil =>
    intro idx _ j hj
    simp at hj
  | cons k rest ih =>
    intro idx h j hj
    simp only [checkWitnesses, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hk1, hkm⟩, hcnt⟩, hrest⟩
    cases j with
    | zero =>
      exact ⟨k, hk1, hkm, by omega⟩
    | succ j =>
      simp only [List.length_cons] at hj
      rcases ih (idx + 1) hrest j (by omega) with ⟨k', hk'1, hk'm, hcnt'⟩
      exact ⟨k', hk'1, hk'm, by omega⟩

def checkAll : Bool :=
  let tm := twinMask
  let twins := extractTwins tm (maxK + 1) []
  checkWitnesses tm twins witnesses 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma checkAll_true : checkAll = true := rfl

lemma main_proof : OMA.R_oeis_a376287_R1.H1 := by
  intro n hn
  have hlen : n < witnesses.length := by
    have : witnesses.length = 101 := by decide
    omega
  have h := checkWitnesses_sound twinMask (extractTwins twinMask (maxK + 1) [])
    witnesses 0 checkAll_true n hlen
  rcases h with ⟨k, hk1, hkm, hcnt⟩
  refine ⟨k, hk1, ?_⟩
  rw [← countPairs_extractTwins_eq_c hkm]
  simpa using hcnt

end OMA.P_oeis_a376287_R1_H1

theorem OMA.solution : OMA.R_oeis_a376287_R1.H1 :=
  OMA.P_oeis_a376287_R1_H1.main_proof
