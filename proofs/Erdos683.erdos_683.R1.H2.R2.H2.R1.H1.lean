import OMAReductions.R_Erdos683_erdos_683_R1_H2_R2_H2_R1
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-
Elementary proof of the Sylvester-Schur theorem (Erdos 1934):
for k >= 2 and n >= 2k, the descending factorial n.descFactorial k has a prime
divisor p > k.
-/

namespace OMA.SylvesterSchur683

open Finset

/- Section 1: Fast sound primality checker and finite cases (n <= 126 and ladder up to 57600) -/

private def trialOdd (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else trialOdd n (d + 2) fuel

private lemma trialOdd_sound (n : ℕ) :
    ∀ fuel d : ℕ, Odd d → trialOdd n d fuel = true →
      ∀ m : ℕ, d ≤ m → m * m ≤ n → Odd m → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d _ h; simp [trialOdd] at h
  | succ fuel ih =>
    intro d hd h m hdm hmn hm hdiv
    unfold trialOdd at h
    by_cases hgt : d * d > n
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [hgt, ↓reduceIte] at h
      by_cases hmod : (n % d == 0) = true
      · simp [hmod] at h
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
        have hnd : n % d ≠ 0 := by
          intro h0
          apply hmod
          simp [h0]
        by_cases hmeq : m = d
        · subst hmeq
          exact hnd (Nat.mod_eq_zero_of_dvd hdiv)
        · have hd2 : d + 2 ≤ m := by
            rcases hd with ⟨a, rfl⟩
            rcases hm with ⟨b, rfl⟩
            omega
          exact ih (d + 2) (by rcases hd with ⟨a, rfl⟩; exact ⟨a + 1, by ring⟩) h m hd2 hmn hm hdiv

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else trialOdd n 3 125

private lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  by_cases hlt : n < 2
  · simp [hlt] at h
  · simp only [hlt, ↓reduceIte] at h
    by_cases h2 : n = 2
    · subst h2; decide
    · have h2b : (n == 2) = false := by simp [h2]
      simp only [h2b, Bool.false_eq_true, ↓reduceIte] at h
      by_cases heven : (n % 2 == 0) = true
      · simp [heven] at h
      · simp only [heven, Bool.false_eq_true, ↓reduceIte] at h
        have hnodd : n % 2 = 1 := by
          have : n % 2 ≠ 0 := fun h0 => heven (by simp [h0])
          omega
        by_contra hnp
        have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hmf_sq : n.minFac * n.minFac ≤ n := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hmf_ge2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
        have hmf_odd : Odd n.minFac := by
          rw [Nat.odd_iff]
          by_contra hme
          have h2dvd : 2 ∣ n.minFac := Nat.dvd_of_mod_eq_zero (by omega)
          have h2n : 2 ∣ n := h2dvd.trans hmf_dvd
          omega
        have hmf_ge3 : 3 ≤ n.minFac := by
          rcases hmf_odd with ⟨a, ha⟩
          omega
        exact trialOdd_sound n 125 3 ⟨1, rfl⟩ h n.minFac hmf_ge3 hmf_sq hmf_odd hmf_dvd

private lemma dvd_descFactorial_of_mem {n k m : ℕ} (hlo : n - k < m) (hhi : m ≤ n) :
    m ∣ n.descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range]
  have hmem : n - m ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hsub : n - (n - m) = m := by omega
  simpa [hsub] using Finset.dvd_prod_of_mem (fun i => n - i) hmem

private lemma exists_prime_of_mul_in_block {n k p : ℕ} (hp : p.Prime) (hkp : k < p)
    (hlo : n - k < (n / p) * p) :
    ∃ q : ℕ, q.Prime ∧ k < q ∧ q ∣ n.descFactorial k := by
  refine ⟨p, hp, hkp, ?_⟩
  have h1 : p ∣ (n / p) * p := dvd_mul_left p (n / p)
  have h2 : (n / p) * p ∣ n.descFactorial k :=
    dvd_descFactorial_of_mem hlo (Nat.div_mul_le_self n p)
  exact h1.trans h2

private def findPrimeUp (k n p : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if isPrimeFast p && decide (n - k < (n / p) * p) then true
    else findPrimeUp k n (p + 1) fuel

private lemma findPrimeUp_sound (k n : ℕ) :
    ∀ fuel p : ℕ, k < p → findPrimeUp k n p fuel = true →
      ∃ q : ℕ, q.Prime ∧ k < q ∧ q ∣ n.descFactorial k := by
  intro fuel
  induction fuel with
  | zero => intro p _ h; simp [findPrimeUp] at h
  | succ fuel ih =>
    intro p hkp h
    unfold findPrimeUp at h
    by_cases hcond : (isPrimeFast p && decide (n - k < (n / p) * p)) = true
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact exists_prime_of_mul_in_block (isPrimeFast_sound hcond.1) hkp hcond.2
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
      exact ih (p + 1) (by omega) h

private def checkRangeN (k n : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    findPrimeUp k n (k + 1) (n - k) && checkRangeN k (n + 1) count

private lemma checkRangeN_sound (k : ℕ) :
    ∀ count start : ℕ, checkRangeN k start count = true →
      ∀ n : ℕ, start ≤ n → n < start + count →
        ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.descFactorial k := by
  intro count
  induction count with
  | zero => intro start _ n h1 h2; omega
  | succ count ih =>
    intro start h n h1 h2
    unfold checkRangeN at h
    rw [Bool.and_eq_true] at h
    by_cases hne : n = start
    · rw [hne]
      exact findPrimeUp_sound k start (start - k) (k + 1) (by omega) h.1
    · exact ih (start + 1) h.2 n (by omega) (by omega)

private def checkKBlock (k : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    checkRangeN k (2 * k) (127 - 2 * k) && checkKBlock (k + 1) count

private lemma checkKBlock_sound :
    ∀ count k0 : ℕ, checkKBlock k0 count = true →
      ∀ k n : ℕ, k0 ≤ k → k < k0 + count → 2 * k ≤ n → n ≤ 126 →
        ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.descFactorial k := by
  intro count
  induction count with
  | zero => intro k0 _ k _ h1 h2; omega
  | succ count ih =>
    intro k0 h k n h1 h2 h3 h4
    unfold checkKBlock at h
    rw [Bool.and_eq_true] at h
    by_cases hke : k = k0
    · rw [hke]
      exact checkRangeN_sound k0 (127 - 2 * k0) (2 * k0) h.1 n (by omega) (by omega)
    · exact ih (k0 + 1) h.2 k n (by omega) (by omega) h3 h4

private lemma small_block_1 : checkKBlock 3 15 = true := by decide
private lemma small_block_2 : checkKBlock 18 15 = true := by decide
private lemma small_block_3 : checkKBlock 33 15 = true := by decide
private lemma small_block_4 : checkKBlock 48 16 = true := by decide

private lemma small_n_case {n k : ℕ} (hk : 3 ≤ k) (hn2 : 2 * k ≤ n) (hn : n ≤ 126) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.descFactorial k := by
  by_cases h1 : k < 18
  · exact checkKBlock_sound 15 3 small_block_1 k n hk h1 hn2 hn
  · by_cases h2 : k < 33
    · exact checkKBlock_sound 15 18 small_block_2 k n (by omega) h2 hn2 hn
    · by_cases h3 : k < 48
      · exact checkKBlock_sound 15 33 small_block_3 k n (by omega) h3 hn2 hn
      · exact checkKBlock_sound 16 48 small_block_4 k n (by omega) (by omega) hn2 hn

private def checkChunk (hi : ℕ) : List ℕ → Bool
  | [] => false
  | [a] => isPrimeFast a && decide (hi ≤ a)
  | a :: b :: rest =>
    isPrimeFast a && decide (a < b && (b - a) * (b - a) ≤ a) && checkChunk hi (b :: rest)

private lemma chunk_find (hi : ℕ) :
    ∀ L : List ℕ, checkChunk hi L = true →
      ∀ a : ℕ, L.head? = some a → ∀ n : ℕ, a ≤ n → n < hi →
        ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n + 1 - p) * (n + 1 - p) ≤ p := by
  intro L
  induction L with
  | nil => intro h; simp [checkChunk] at h
  | cons x rest ih =>
    intro h a ha n hlo hhi
    simp only [List.head?, Option.some.injEq] at ha
    subst ha
    cases rest with
    | nil =>
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    | cons y ys =>
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hpx, hxy, hgap⟩, hrest⟩
      by_cases hny : n < y
      · refine ⟨x, isPrimeFast_sound hpx, hlo, ?_⟩
        have hle : n + 1 - x ≤ y - x := by omega
        exact (Nat.mul_le_mul hle hle).trans hgap
      · exact ih hrest y rfl n (by omega) hhi

private def ladder1 : List ℕ := [
  127, 137, 139, 149, 157, 167, 179, 191, 199, 211, 223, 233, 241, 251,
  263, 277, 293, 307, 317, 331, 349, 367, 383, 401, 421, 439, 457, 467,
  487, 509, 523, 541, 563, 577, 601, 619, 643, 661, 683, 709, 733, 757,
  773, 797, 823, 839, 863, 887, 911, 941, 971, 997, 1021, 1051, 1069, 1097,
  1129, 1153, 1181, 1213, 1237, 1259, 1291, 1321, 1327, 1361, 1381, 1409, 1439, 1471,
  1499, 1531, 1567, 1601, 1637, 1669, 1709, 1747, 1787, 1823, 1861, 1901, 1933, 1973,
  2017, 2053, 2089, 2131, 2161, 2207, 2251, 2297, 2341, 2389, 2437, 2477, 2521, 2557,
  2593, 2633, 2683
]

private def ladder2 : List ℕ := [
  2683, 2731, 2777, 2819, 2861, 2909, 2957, 3011, 3061, 3109, 3163, 3217, 3271, 3323,
  3373, 3413, 3469, 3527, 3583, 3637, 3697, 3739, 3797, 3853, 3911, 3967, 4027, 4079,
  4139, 4201, 4261, 4297, 4357, 4423, 4483, 4549, 4603, 4663, 4729, 4793, 4861, 4919,
  4987, 5051, 5119, 5189, 5261, 5333, 5399, 5471, 5531, 5591, 5659, 5717, 5791, 5867,
  5939, 6011, 6079, 6151, 6229, 6301, 6379, 6451, 6529, 6607, 6679, 6737, 6803, 6883,
  6961, 7043, 7121, 7193, 7253, 7333, 7417, 7499, 7583, 7669, 7753, 7841, 7927, 8011,
  8093, 8179, 8269, 8353, 8443, 8527, 8609, 8699, 8783, 8867, 8951, 9043, 9137, 9227,
  9323, 9419, 9511
]

private def ladder3 : List ℕ := [
  9511, 9601, 9697, 9791, 9887, 9973, 10069, 10169, 10267, 10357, 10457, 10559, 10657, 10753,
  10853, 10957, 11059, 11161, 11261, 11353, 11447, 11551, 11657, 11743, 11839, 11941, 12049, 12157,
  12263, 12373, 12479, 12589, 12697, 12809, 12919, 13009, 13121, 13229, 13339, 13451, 13553, 13669,
  13781, 13883, 13999, 14107, 14221, 14327, 14437, 14557, 14669, 14783, 14897, 15017, 15139, 15259,
  15377, 15497, 15619, 15739, 15859, 15973, 16097, 16223, 16349, 16453, 16573, 16699, 16823, 16943,
  17053, 17183, 17299, 17419, 17539, 17669, 17791, 17923, 18049, 18181, 18313, 18443, 18553, 18679,
  18803, 18919, 19051, 19183, 19319, 19457, 19583, 19717, 19853, 19993, 20129, 20269, 20411, 20551,
  20693, 20809, 20947
]

private def ladder4a : List ℕ := [
  20947, 21089, 21227, 21347, 21493, 21617, 21757, 21893, 22039, 22171, 22307, 22453, 22573, 22721,
  22871, 23021, 23167, 23311, 23459, 23609, 23761, 23911, 24061, 24203, 24337, 24481, 24631, 24781,
  24923, 25073, 25229, 25373, 25523, 25679, 25819, 25969, 26119, 26267, 26423, 26573, 26731, 26893,
  27043, 27197, 27361, 27509, 27673, 27827, 27983, 28123, 28289
]

private def ladder4b : List ℕ := [
  28289, 28447, 28607, 28771, 28933, 29101, 29269, 29437, 29599, 29761, 29927, 30097, 30269, 30431,
  30593, 30763, 30937, 31091, 31267, 31397, 31573, 31741, 31907, 32083, 32261, 32429, 32609, 32789,
  32969, 33149, 33331, 33503, 33679, 33857, 34039, 34217, 34381, 34549, 34729, 34913, 35099, 35281,
  35461, 35617, 35803, 35983, 36161, 36343, 36529, 36713, 36901
]

private def ladder5a : List ℕ := [
  36901, 37087, 37277, 37463, 37649, 37831, 38011, 38201, 38393, 38569, 38749, 38933, 39119, 39313,
  39511, 39709, 39901, 40099, 40289, 40487, 40639, 40829, 41023, 41221, 41413, 41611, 41813, 42017,
  42221, 42409, 42611, 42797, 43003, 43207, 43411, 43613, 43801, 43997, 44203, 44389, 44587, 44797,
  45007, 45197, 45403, 45613, 45823, 46027, 46237, 46451, 46663
]

private def ladder5b : List ℕ := [
  46663, 46877, 47093, 47309, 47521, 47737, 47951, 48163, 48371, 48589, 48809, 49019, 49223, 49433,
  49639, 49853, 50069, 50291, 50513, 50723, 50929, 51151, 51361, 51581, 51803, 52027, 52253, 52457,
  52673, 52901, 53129, 53359, 53569, 53791, 54013, 54217, 54449, 54679, 54907, 55127, 55351, 55579,
  55813, 56041, 56269, 56503, 56737, 56963, 57193, 57427, 57653
]

private lemma ladder1_ok : checkChunk 2683 ladder1 = true := by decide
private lemma ladder2_ok : checkChunk 9511 ladder2 = true := by decide
private lemma ladder3_ok : checkChunk 20947 ladder3 = true := by decide
private lemma ladder4a_ok : checkChunk 28289 ladder4a = true := by decide
private lemma ladder4b_ok : checkChunk 36901 ladder4b = true := by decide
private lemma ladder5a_ok : checkChunk 46663 ladder5a = true := by decide
private lemma ladder5b_ok : checkChunk 57600 ladder5b = true := by decide

private lemma ladder_all {n : ℕ} (hlo : 127 ≤ n) (hhi : n < 57600) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n + 1 - p) * (n + 1 - p) ≤ p := by
  by_cases h1 : n < 2683
  · exact chunk_find 2683 ladder1 ladder1_ok 127 rfl n hlo h1
  · by_cases h2 : n < 9511
    · exact chunk_find 9511 ladder2 ladder2_ok 2683 rfl n (by omega) h2
    · by_cases h3 : n < 20947
      · exact chunk_find 20947 ladder3 ladder3_ok 9511 rfl n (by omega) h3
      · by_cases h4a : n < 28289
        · exact chunk_find 28289 ladder4a ladder4a_ok 20947 rfl n (by omega) h4a
        · by_cases h4b : n < 36901
          · exact chunk_find 36901 ladder4b ladder4b_ok 28289 rfl n (by omega) h4b
          · by_cases h5a : n < 46663
            · exact chunk_find 46663 ladder5a ladder5a_ok 36901 rfl n (by omega) h5a
            · exact chunk_find 57600 ladder5b ladder5b_ok 46663 rfl n (by omega) hhi

private lemma medium_n_case {n k : ℕ} (hn127 : 127 ≤ n) (hn2 : 2 * k ≤ n) (hnk2 : n < k * k)
    (hk240 : k < 240) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.descFactorial k := by
  have hn57600 : n < 57600 := by nlinarith
  obtain ⟨p, hp, hpn, hgap⟩ := ladder_all hn127 hn57600
  have hpk2 : p < k * k := lt_of_le_of_lt hpn hnk2
  have hlt : n + 1 - p < k := by
    by_contra hge
    have hge' : k ≤ n + 1 - p := Nat.le_of_not_lt hge
    have : k * k ≤ (n + 1 - p) * (n + 1 - p) := Nat.mul_le_mul hge' hge'
    omega
  have hkp : k < p := by omega
  have hlo : n - k < p := by omega
  exact ⟨p, hp, hkp, dvd_descFactorial_of_mem hlo hpn⟩

/- Section 2: Elementary prime counting bounds via mod 6 -/

private def piFinset (m : ℕ) : Finset ℕ := (Finset.range (m + 1)).filter Nat.Prime

private lemma card_mod6_exact (t : ℕ) :
    ((Finset.range (t + 1)).filter (fun q => q % 6 = 1 ∨ q % 6 = 5)).card =
      (t / 6) * 2 + (if 5 ≤ t % 6 then 2 else if 1 ≤ t % 6 then 1 else 0) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hc : (t + 1) % 6 = 1 ∨ (t + 1) % 6 = 5
    · rw [if_pos hc, Finset.card_insert_of_notMem (by simp), ih]
      split_ifs <;> omega
    · rw [if_neg hc, ih]
      split_ifs <;> omega

private lemma piFinset_card_le (m : ℕ) : (piFinset m).card ≤ m / 3 + 2 := by
  by_cases hm0 : m = 0
  · subst hm0; decide
  · let S := (Finset.range (m + 1)).filter (fun q => q % 6 = 1 ∨ q % 6 = 5)
    have h1mem : 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by decide⟩
    have hsub : piFinset m ⊆ insert 2 (insert 3 (S.erase 1)) := by
      intro p hp
      simp only [piFinset, Finset.mem_filter, Finset.mem_range] at hp
      rcases hp with ⟨hpm, hprime⟩
      have hge2 : 2 ≤ p := hprime.two_le
      rw [Finset.mem_insert, Finset.mem_insert]
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · by_cases hp3 : p = 3
        · exact Or.inr (Or.inl hp3)
        · right; right
          rw [Finset.mem_erase]
          refine ⟨by omega, ?_⟩
          simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨hpm, ?_⟩
          have hnd2 : ¬ 2 ∣ p := by
            intro h2
            rcases (Nat.dvd_prime hprime).mp h2 with h | h <;> omega
          have hnd3 : ¬ 3 ∣ p := by
            intro h3
            rcases (Nat.dvd_prime hprime).mp h3 with h | h <;> omega
          omega
    have hcard_le := Finset.card_le_card hsub
    have hcard_ins : (insert 2 (insert 3 (S.erase 1))).card ≤ (S.erase 1).card + 2 := by
      calc
        (insert 2 (insert 3 (S.erase 1))).card ≤ (insert 3 (S.erase 1)).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ (S.erase 1).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = (S.erase 1).card + 2 := by omega
    have herase : (S.erase 1).card = S.card - 1 := Finset.card_erase_of_mem h1mem
    have hS : S.card = (m / 6) * 2 + (if 5 ≤ m % 6 then 2 else if 1 ≤ m % 6 then 1 else 0) :=
      card_mod6_exact m
    split_ifs at hS <;> omega

private lemma two_mul_pi_lt {k : ℕ} (hk : 9 ≤ k) : 2 * (piFinset k).card < k := by
  by_cases hk13 : 13 ≤ k
  · have h := piFinset_card_le k
    omega
  · interval_cases k <;> decide

/- Section 3: Kummer's valuation bound and binomial coefficient inequalities -/

private lemma padicValNat_choose_le_log {n k p : ℕ} (hp : p.Prime) (hkn : k ≤ n) :
    padicValNat p (n.choose k) ≤ Nat.log p n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat_choose hkn (Nat.lt_succ_self _)]
  calc
    (Finset.filter (fun i => p ^ i ≤ k % p ^ i + (n - k) % p ^ i)
        (Finset.Ico 1 (Nat.log p n + 1))).card
      ≤ (Finset.Ico 1 (Nat.log p n + 1)).card := Finset.card_filter_le _ _
    _ = Nat.log p n := by rw [Nat.card_Ico]; omega

private lemma pow_padicValNat_choose_le {n k p : ℕ} (hp : p.Prime) (hkn : k ≤ n) (hn : n ≠ 0) :
    p ^ padicValNat p (n.choose k) ≤ n := by
  calc
    p ^ padicValNat p (n.choose k) ≤ p ^ Nat.log p n :=
      Nat.pow_le_pow_right hp.pos (padicValNat_choose_le_log hp hkn)
    _ ≤ n := Nat.pow_log_le_self p hn

private lemma no_prime_above_third {n k p : ℕ} (hp : p.Prime) (h2k : 2 * k ≤ n) (hn9 : 9 ≤ n)
    (hpk : p ≤ k) (hp3 : n / 3 < p) :
    ¬ p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have hkn : k ≤ n := by omega
  have hlt3 : n < 3 * p := by omega
  have hsq : n < p * p := by
    have h1 : n * n < (3 * p) * (3 * p) := Nat.mul_lt_mul'' hlt3 hlt3
    have h2 : 9 * n ≤ n * n := Nat.mul_le_mul_right n hn9
    nlinarith
  have hlog : Nat.log p n ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ Nat.log p n := by omega
    have hpow : p ^ 2 ≤ n := (Nat.pow_le_pow_right hp.pos h2).trans (Nat.pow_log_le_self p (by omega))
    rw [sq] at hpow
    omega
  have hval : padicValNat p (n.choose k) = 0 := by
    rw [padicValNat_choose hkn (by omega : Nat.log p n < 2)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi1 : i = 1 := by omega
    subst hi1
    simp only [pow_one, not_le]
    have hq1 : 1 ≤ k / p := Nat.div_pos hpk hp.pos
    have hq2 : 1 ≤ (n - k) / p := Nat.div_pos (by omega) hp.pos
    have hd1 := Nat.div_add_mod k p
    have hd2 := Nat.div_add_mod (n - k) p
    have hadd : k + (n - k) = n := Nat.add_sub_of_le hkn
    nlinarith
  intro hdvd
  have hpos : 0 < padicValNat p (n.choose k) :=
    one_le_padicValNat_of_dvd (Nat.choose_pos hkn).ne' hdvd
  omega

private lemma choose_le_pow_pi_mul_primorial {n k B : ℕ} (hkn : k ≤ n) (hn : n ≠ 0)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ B) :
    n.choose k ≤ n ^ (piFinset (min B (Nat.sqrt n))).card * primorial B := by
  have hpos : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hpos]
  let S := (n.choose k).primeFactors
  let S1 := S.filter (fun p => p ≤ Nat.sqrt n)
  let S2 := S.filter (fun p => ¬ p ≤ Nat.sqrt n)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ Nat.sqrt n)]
  apply Nat.mul_le_mul
  · have h1 : ∏ p ∈ S1, p ^ (n.choose k).factorization p ≤ ∏ _p ∈ S1, n := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      rw [Nat.factorization_def _ hprime]
      exact pow_padicValNat_choose_le hprime hkn hn
    rw [Finset.prod_const] at h1
    have hsub1 : S1 ⊆ piFinset (min B (Nat.sqrt n)) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpsqrt⟩
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      have hdvd : p ∣ n.choose k := Nat.dvd_of_mem_primeFactors hpS
      have hpB : p ≤ B := hsmooth p hprime hdvd
      simp only [piFinset, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hprime⟩
    exact h1.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (Finset.card_le_card hsub1))
  · have h2 : ∏ p ∈ S2, p ^ (n.choose k).factorization p ≤ ∏ p ∈ S2, p := by
      apply Finset.prod_le_prod'
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hpgt⟩
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      rw [Nat.factorization_def _ hprime]
      have hsq : n < p * p := by
        have : Nat.sqrt n < p := Nat.lt_of_not_ge hpgt
        exact (Nat.lt_succ_sqrt n).trans_le (Nat.mul_le_mul this this)
      have hlog : Nat.log p n ≤ 1 := by
        by_contra hgt
        have h2' : 2 ≤ Nat.log p n := by omega
        have hpow : p ^ 2 ≤ n :=
          (Nat.pow_le_pow_right hprime.pos h2').trans (Nat.pow_log_le_self p hn)
        rw [sq] at hpow
        omega
      have hv : padicValNat p (n.choose k) ≤ 1 :=
        (padicValNat_choose_le_log hprime hkn).trans hlog
      calc
        p ^ padicValNat p (n.choose k) ≤ p ^ 1 := Nat.pow_le_pow_right hprime.pos hv
        _ = p := pow_one p
    have hsub2 : S2 ⊆ (Finset.range (B + 1)).filter Nat.Prime := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      have hdvd : p ∣ n.choose k := Nat.dvd_of_mem_primeFactors hpS
      have hpB : p ≤ B := hsmooth p hprime hdvd
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hprime⟩
    have hprod_le : ∏ p ∈ S2, p ≤ primorial B := by
      unfold primorial
      exact Finset.prod_le_prod_of_subset_of_one_le' hsub2
        (fun p hp _ => (Finset.mem_filter.mp hp).2.one_le)
    exact h2.trans hprod_le

private lemma choose_le_pow_pi {n k : ℕ} (hkn : k ≤ n) (hn : n ≠ 0)
    (hsmooth : ∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ k) :
    n.choose k ≤ n ^ (piFinset k).card := by
  have hpos : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hpos]
  have h1 : ∏ p ∈ (n.choose k).primeFactors, p ^ (n.choose k).factorization p ≤
      ∏ _p ∈ (n.choose k).primeFactors, n := by
    apply Finset.prod_le_prod'
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_def _ hprime]
    exact pow_padicValNat_choose_le hprime hkn hn
  rw [Finset.prod_const] at h1
  have hsub : (n.choose k).primeFactors ⊆ piFinset k := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n.choose k := Nat.dvd_of_mem_primeFactors hp
    have hpk : p ≤ k := hsmooth p hprime hdvd
    simp only [piFinset, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hprime⟩
  exact h1.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (Finset.card_le_card hsub))

private lemma pow_le_pow_mul_choose {n k : ℕ} (hkn : k ≤ n) :
    n ^ k ≤ k ^ k * n.choose k := by
  have hprod : ∏ i ∈ Finset.range k, (n * (k - i)) ≤ ∏ i ∈ Finset.range k, (k * (n - i)) := by
    apply Finset.prod_le_prod'
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hni : i ≤ n := hik.le.trans hkn
    zify [hik.le, hni]
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at hprod
  have hkfac : ∏ i ∈ Finset.range k, (k - i) = k.factorial := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hndesc : ∏ i ∈ Finset.range k, (n - i) = k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
  rw [hkfac, hndesc] at hprod
  have hpos : 0 < k.factorial := Nat.factorial_pos k
  have hmul : k.factorial * n ^ k ≤ k.factorial * (k ^ k * n.choose k) := by
    calc
      k.factorial * n ^ k = n ^ k * k.factorial := Nat.mul_comm _ _
      _ ≤ k ^ k * (k.factorial * n.choose k) := hprod
      _ = k.factorial * (k ^ k * n.choose k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hpos

private lemma choose_step_ratio {m k : ℕ} (hk : k ≤ m) :
    (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
  have hadd1 : m + 1 - k = m - k + 1 := by omega
  have hmul : (m + 1).choose k * k.factorial * (m + 1 - k).factorial = (m + 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m + 1)
    simpa [Nat.mul_assoc] using this
  have hmul0 : m.choose k * k.factorial * (m - k).factorial = m.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hk
    simpa [Nat.mul_assoc] using this
  have hpos : 0 < k.factorial * (m - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (m + 1 - k) * (m + 1).choose k * (k.factorial * (m - k).factorial)
      = (m + 1).choose k * k.factorial * ((m - k + 1) * (m - k).factorial) := by
        rw [hadd1]; ring
    _ = (m + 1).choose k * k.factorial * (m + 1 - k).factorial := by
        rw [← Nat.factorial_succ, ← hadd1]
    _ = (m + 1).factorial := hmul
    _ = (m + 1) * m.factorial := Nat.factorial_succ m
    _ = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by rw [hmul0]
    _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring

private lemma choose_2k_add_r_ge {k r : ℕ} (hr : r ≤ k) :
    3 ^ r * (2 * k).choose k ≤ 2 ^ r * (2 * k + r).choose k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ k := by omega
    have hstep := choose_step_ratio (m := 2 * k + r) (k := k) (by omega)
    have h32 : 3 * (2 * k + r).choose k ≤ 2 * (2 * k + r + 1).choose k := by
      have hle : 3 * (2 * k + r + 1 - k) ≤ 2 * (2 * k + r + 1) := by omega
      have hpos : 0 < 2 * k + r + 1 := by omega
      nlinarith
    calc
      3 ^ (r + 1) * (2 * k).choose k
        = 3 * (3 ^ r * (2 * k).choose k) := by rw [pow_succ']; ring
      _ ≤ 3 * (2 ^ r * (2 * k + r).choose k) := Nat.mul_le_mul_left 3 (ih hr')
      _ = 2 ^ r * (3 * (2 * k + r).choose k) := by ring
      _ ≤ 2 ^ r * (2 * (2 * k + r + 1).choose k) := Nat.mul_le_mul_left (2 ^ r) h32
      _ = 2 ^ (r + 1) * (2 * k + (r + 1)).choose k := by rw [pow_succ', Nat.add_assoc]; ring

private lemma choose_3k_add_r_ge {k r : ℕ} (hr : r ≤ k) :
    4 ^ r * (3 * k).choose k ≤ 3 ^ r * (3 * k + r).choose k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r ≤ k := by omega
    have hstep := choose_step_ratio (m := 3 * k + r) (k := k) (by omega)
    have h43 : 4 * (3 * k + r).choose k ≤ 3 * (3 * k + r + 1).choose k := by
      have hle : 4 * (3 * k + r + 1 - k) ≤ 3 * (3 * k + r + 1) := by omega
      nlinarith
    calc
      4 ^ (r + 1) * (3 * k).choose k
        = 4 * (4 ^ r * (3 * k).choose k) := by rw [pow_succ']; ring
      _ ≤ 4 * (3 ^ r * (3 * k + r).choose k) := Nat.mul_le_mul_left 4 (ih hr')
      _ = 3 ^ r * (4 * (3 * k + r).choose k) := by ring
      _ ≤ 3 ^ r * (3 * (3 * k + r + 1).choose k) := Nat.mul_le_mul_left (3 ^ r) h43
      _ = 3 ^ (r + 1) * (3 * k + (r + 1)).choose k := by rw [pow_succ', Nat.add_assoc]; ring

private lemma choose_3k_gt {k : ℕ} (hk : 4 ≤ k) : 6 ^ k < k * (3 * k).choose k := by
  have hcb : 4 ^ k < k * (2 * k).choose k := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.four_pow_lt_mul_centralBinom k hk
  have h3 := choose_2k_add_r_ge (k := k) (r := k) le_rfl
  rw [show 2 * k + k = 3 * k by omega] at h3
  have hmul : 2 ^ k * 6 ^ k < 2 ^ k * (k * (3 * k).choose k) := by
    calc
      2 ^ k * 6 ^ k = 3 ^ k * 4 ^ k := by rw [show (6 : ℕ) = 3 * 2 by decide, mul_pow, show (4 : ℕ) = 2 * 2 by decide, mul_pow]; ring
      _ < 3 ^ k * (k * (2 * k).choose k) := Nat.mul_lt_mul_of_pos_left hcb (by positivity)
      _ = k * (3 ^ k * (2 * k).choose k) := by ring
      _ ≤ k * (2 ^ k * (3 * k).choose k) := Nat.mul_le_mul_left k h3
      _ = 2 ^ k * (k * (3 * k).choose k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma choose_4k_gt {k : ℕ} (hk : 4 ≤ k) : 8 ^ k < k * (4 * k).choose k := by
  have h3 := choose_3k_gt hk
  have h4 := choose_3k_add_r_ge (k := k) (r := k) le_rfl
  rw [show 3 * k + k = 4 * k by omega] at h4
  have hmul : 3 ^ k * 8 ^ k < 3 ^ k * (k * (4 * k).choose k) := by
    calc
      3 ^ k * 8 ^ k = 4 ^ k * 6 ^ k := by
        rw [show (8 : ℕ) = 4 * 2 by decide, show (6 : ℕ) = 3 * 2 by decide, mul_pow, mul_pow]; ring
      _ < 4 ^ k * (k * (3 * k).choose k) := Nat.mul_lt_mul_of_pos_left h3 (by positivity)
      _ = k * (4 ^ k * (3 * k).choose k) := by ring
      _ ≤ k * (3 ^ k * (4 * k).choose k) := Nat.mul_le_mul_left k h4
      _ = 3 ^ k * (k * (4 * k).choose k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/- Section 4: Pure-Nat cases (k = 2, 3 <= k <= 8, and n >= k^2 for k >= 9) -/

private lemma case_k_eq_2 {n : ℕ} (hn : 4 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ n.descFactorial 2 := by
  by_cases hodd : n % 2 = 1
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hp2 : 2 < p := by
      have hge2 := hp.two_le
      by_contra hle
      have hp_eq : p = 2 := by omega
      subst hp_eq
      omega
    exact ⟨p, hp, hp2, hpn.trans (dvd_descFactorial_of_mem (by omega) le_rfl)⟩
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n - 1 ≠ 1)
    have hp2 : 2 < p := by
      have hge2 := hp.two_le
      by_contra hle
      have hp_eq : p = 2 := by omega
      subst hp_eq
      omega
    exact ⟨p, hp, hp2, hpn.trans (dvd_descFactorial_of_mem (by omega) (by omega))⟩

private lemma case_n_ge_sq {n k : ℕ} (hk : 9 ≤ k) (hsq : k * k ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.descFactorial k := by
  by_contra hno
  push Not at hno
  have hsmooth : ∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ k := by
    intro p hp hdvd
    by_contra hgt
    have hkp : k < p := Nat.lt_of_not_ge hgt
    have hdesc : p ∣ n.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_of_dvd_right hdvd _
    exact hno p hp hkp hdesc
  have hkn : k ≤ n := by nlinarith
  have hn0 : n ≠ 0 := by omega
  have hup := choose_le_pow_pi hkn hn0 hsmooth
  have hlo := pow_le_pow_mul_choose hkn
  have h2pi := two_mul_pi_lt hk
  have hnsq : k ^ (2 * k) ≤ n ^ k := by
    rw [pow_mul, sq]
    exact Nat.pow_le_pow_left hsq k
  have hchain : n ^ (2 * k) ≤ n ^ (k + 2 * (piFinset k).card) := by
    calc
      n ^ (2 * k) = (n ^ k) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (k ^ k * n.choose k) ^ 2 := Nat.pow_le_pow_left hlo 2
      _ = k ^ (2 * k) * (n.choose k) ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
      _ ≤ n ^ k * (n ^ (piFinset k).card) ^ 2 :=
        Nat.mul_le_mul hnsq (Nat.pow_le_pow_left hup 2)
      _ = n ^ k * n ^ (2 * (piFinset k).card) := by rw [← pow_mul, Nat.mul_comm _ 2]
      _ = n ^ (k + 2 * (piFinset k).card) := by rw [← pow_add]
  have hstrict : n ^ (k + 2 * (piFinset k).card) < n ^ (2 * k) :=
    Nat.pow_lt_pow_right (by omega : 1 < n) (by omega)
  omega

/- Section 5: Real logarithm bounds and concavity for k >= 240, 2k <= n < k^2 -/

private lemma log_three_div_two_gt : (2 : ℝ) / 5 < Real.log (3 / 2 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h5 : (Real.exp (2 / 5 : ℝ)) ^ 5 < (3 / 2 : ℝ) ^ 5 := by
    rw [← Real.exp_nat_mul]
    have hmul : (5 : ℕ) * ((2 : ℝ) / 5) = (2 : ℕ) * (1 : ℝ) := by norm_num
    rw [hmul, Real.exp_nat_mul]
    have hsq : Real.exp 1 ^ 2 < 2.7183 ^ 2 := by nlinarith [Real.exp_pos 1]
    linarith [show (2.7183 : ℝ) ^ 2 < (3 / 2 : ℝ) ^ 5 by norm_num]
  by_contra hle
  push Not at hle
  have : (3 / 2 : ℝ) ^ 5 ≤ (Real.exp (2 / 5 : ℝ)) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hle 5
  linarith

private lemma log_two_gt : (2 : ℝ) / 3 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : (Real.exp (2 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have hmul : (3 : ℕ) * ((2 : ℝ) / 3) = (2 : ℕ) * (1 : ℝ) := by norm_num
    rw [hmul, Real.exp_nat_mul]
    nlinarith [Real.exp_pos 1]
  by_contra hle
  push Not at hle
  have : (2 : ℝ) ^ 3 ≤ (Real.exp (2 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) hle 3
  linarith

private lemma log_four_lt : Real.log 4 < (7 : ℝ) / 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h5 : (4 : ℝ) ^ 5 < (Real.exp (7 / 5 : ℝ)) ^ 5 := by
    rw [← Real.exp_nat_mul]
    have hmul : (5 : ℕ) * ((7 : ℝ) / 5) = (7 : ℕ) * (1 : ℝ) := by norm_num
    rw [hmul, Real.exp_nat_mul]
    have h7 : (2.718 : ℝ) ^ 7 < Real.exp 1 ^ 7 := pow_lt_pow_left₀ he (by norm_num) (by decide)
    linarith [show (4 : ℝ) ^ 5 < (2.718 : ℝ) ^ 7 by norm_num]
  by_contra hle
  push Not at hle
  have : (Real.exp (7 / 5 : ℝ)) ^ 5 ≤ (4 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hle 5
  linarith

private lemma log_240_gt : (5 : ℝ) < Real.log 240 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h5 : Real.exp (5 : ℝ) = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h5]
  have : Real.exp 1 ^ 5 < (2.7183 : ℝ) ^ 5 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
  linarith [show (2.7183 : ℝ) ^ 5 < 240 by norm_num]

private lemma log_960_lt : Real.log 960 < 7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h7 : Real.exp (7 : ℝ) = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h7]
  have : (2.718 : ℝ) ^ 7 < Real.exp 1 ^ 7 := pow_lt_pow_left₀ he (by norm_num) (by decide)
  linarith [show (960 : ℝ) < (2.718 : ℝ) ^ 7 by norm_num]

private lemma log_1920_lt : Real.log 1920 < 8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h8 : Real.exp (8 : ℝ) = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h8]
  have : (2.718 : ℝ) ^ 8 < Real.exp 1 ^ 8 := pow_lt_pow_left₀ he (by norm_num) (by decide)
  linarith [show (1920 : ℝ) < (2.718 : ℝ) ^ 8 by norm_num]

private lemma log_scaled_bound {k c C : ℝ} (hk : 240 ≤ k) (hc : 0 < c)
    (hlog : Real.log (c * 240) ≤ C) :
    Real.log (c * k) ≤ (C - 4) + 4 * Real.sqrt (Real.sqrt (k / 240)) := by
  have ht1 : 1 ≤ k / 240 := by linarith
  have hs1 : 1 ≤ Real.sqrt (k / 240) := Real.one_le_sqrt.mpr ht1
  have hq1 : 1 ≤ Real.sqrt (Real.sqrt (k / 240)) := Real.one_le_sqrt.mpr hs1
  set q := Real.sqrt (Real.sqrt (k / 240))
  have hqpos : 0 < q := by linarith
  have hq4 : q ^ 4 = k / 240 := by
    have hq2 : q ^ 2 = Real.sqrt (k / 240) := Real.sq_sqrt (by positivity)
    calc
      q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (k / 240)) ^ 2 := by rw [hq2]
      _ = k / 240 := Real.sq_sqrt (by positivity)
  have hck : c * k = (c * 240) * (k / 240) := by ring
  rw [hck, Real.log_mul (by positivity) (by positivity), ← hq4, Real.log_pow]
  have hle : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hqpos
  push_cast
  linarith

private lemma weighted_log_le {k c C A : ℝ} (hk : 240 ≤ k) (hc : 0 < c) (hC4 : 4 ≤ C)
    (hA : 0 ≤ A) (hlog : Real.log (c * 240) ≤ C) :
    (A * Real.sqrt k + 2) * Real.log (c * k) ≤
      (A / Real.sqrt 240 + 2 / 240) * C * k := by
  have hkpos : 0 < k := by linarith
  have ht1 : 1 ≤ k / 240 := by linarith
  have hs1 : 1 ≤ Real.sqrt (k / 240) := Real.one_le_sqrt.mpr ht1
  have hq1 : 1 ≤ Real.sqrt (Real.sqrt (k / 240)) := Real.one_le_sqrt.mpr hs1
  set q := Real.sqrt (Real.sqrt (k / 240))
  have hqpos : 0 < q := by linarith
  have hq2 : q ^ 2 = Real.sqrt (k / 240) := Real.sq_sqrt (by positivity)
  have hq4 : q ^ 4 = k / 240 := by
    calc
      q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (k / 240)) ^ 2 := by rw [hq2]
      _ = k / 240 := Real.sq_sqrt (by positivity)
  have hsqrtk : Real.sqrt k = Real.sqrt 240 * q ^ 2 := by
    rw [hq2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 240)]
    congr 1; ring
  have hk_eq : k = 240 * q ^ 4 := by linarith
  have hlb := log_scaled_bound hk hc hlog
  have hstep1 : (A * Real.sqrt k + 2) * Real.log (c * k) ≤
      (A * Real.sqrt k + 2) * ((C - 4) + 4 * q) :=
    mul_le_mul_of_nonneg_left hlb (by positivity)
  have hq2_ge : 1 ≤ q ^ 2 := by nlinarith
  have hq3_ge : 1 ≤ q ^ 3 := by nlinarith
  have hq4_ge : 1 ≤ q ^ 4 := by nlinarith
  have hterm1 : Real.sqrt k * ((C - 4) + 4 * q) ≤ (1 / Real.sqrt 240) * C * k := by
    have hsq240 : Real.sqrt 240 * Real.sqrt 240 = 240 := Real.mul_self_sqrt (by norm_num)
    have hs240pos : 0 < Real.sqrt 240 := Real.sqrt_pos.mpr (by norm_num)
    rw [hsqrtk, hk_eq]
    have hcore : q ^ 2 * ((C - 4) + 4 * q) ≤ C * q ^ 4 := by
      have : (C - 4) * q ^ 2 ≤ (C - 4) * q ^ 4 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have : 4 * q ^ 3 ≤ 4 * q ^ 4 := by nlinarith
      nlinarith
    have hmul : Real.sqrt 240 * (q ^ 2 * ((C - 4) + 4 * q)) ≤ Real.sqrt 240 * (C * q ^ 4) :=
      mul_le_mul_of_nonneg_left hcore hs240pos.le
    have heq : (1 / Real.sqrt 240) * C * (240 * q ^ 4) = Real.sqrt 240 * (C * q ^ 4) := by
      field_simp [hs240pos.ne']
      linarith [hsq240]
    rw [heq]
    linarith
  have hterm2 : (2 : ℝ) * ((C - 4) + 4 * q) ≤ (2 / 240) * C * k := by
    rw [hk_eq]
    have : (C - 4) ≤ (C - 4) * q ^ 4 := by nlinarith
    have : 4 * q ≤ 4 * q ^ 4 := by nlinarith
    nlinarith
  have hcomb : (A * Real.sqrt k + 2) * ((C - 4) + 4 * q) ≤
      (A / Real.sqrt 240 + 2 / 240) * C * k := by
    have hA1 : A * (Real.sqrt k * ((C - 4) + 4 * q)) ≤ A * ((1 / Real.sqrt 240) * C * k) :=
      mul_le_mul_of_nonneg_left hterm1 hA
    have hlhs : (A * Real.sqrt k + 2) * ((C - 4) + 4 * q) =
        A * (Real.sqrt k * ((C - 4) + 4 * q)) + 2 * ((C - 4) + 4 * q) := by ring
    have hrhs : (A / Real.sqrt 240 + 2 / 240) * C * k =
        A * ((1 / Real.sqrt 240) * C * k) + (2 / 240) * C * k := by ring
    linarith
  exact hstep1.trans hcomb

private lemma log_k_le_7_div_240_mul_k {k : ℝ} (hk : 240 ≤ k) :
    Real.log k ≤ (7 / 240 : ℝ) * k := by
  have hlog240 : Real.log (1 * 240) ≤ 7 := by
    rw [one_mul]
    exact (Real.log_le_log (by norm_num) (by norm_num : (240 : ℝ) ≤ 960)).trans log_960_lt.le
  have h := log_scaled_bound (c := 1) (C := 7) hk (by norm_num) hlog240
  rw [one_mul] at h
  have ht1 : 1 ≤ k / 240 := by linarith
  have hs1 : 1 ≤ Real.sqrt (k / 240) := Real.one_le_sqrt.mpr ht1
  set q := Real.sqrt (Real.sqrt (k / 240))
  have hq1 : 1 ≤ q := Real.one_le_sqrt.mpr hs1
  have hq2 : q ^ 2 = Real.sqrt (k / 240) := Real.sq_sqrt (by positivity)
  have hq4 : q ^ 4 = k / 240 := by
    calc
      q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (k / 240)) ^ 2 := by rw [hq2]
      _ = k / 240 := Real.sq_sqrt (by positivity)
  have : 3 + 4 * q ≤ 7 * q ^ 4 := by nlinarith
  linarith

private lemma analytic_2k_to_4k {k : ℝ} (hk : 240 ≤ k) :
    ((2 / 3 : ℝ) * Real.sqrt k + 2) * Real.log (4 * k) + Real.log k < k * Real.log (3 / 2) := by
  have h1 := weighted_log_le (k := k) (c := 4) (C := 7) (A := 2 / 3) hk (by norm_num)
    (by norm_num) (by norm_num) (by simpa [show (4 : ℝ) * 240 = 960 by norm_num] using log_960_lt.le)
  have h2 := log_k_le_7_div_240_mul_k hk
  have hs240 : (15.49 : ℝ) ≤ Real.sqrt 240 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hinv : (2 / 3 : ℝ) / Real.sqrt 240 ≤ (2 / 3 : ℝ) / 15.49 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs240
  have hcoeff : ((2 / 3 : ℝ) / Real.sqrt 240 + 2 / 240) * 7 + 7 / 240 < 2 / 5 := by linarith
  have hkpos : 0 < k := by linarith
  have h3 : (((2 / 3 : ℝ) / Real.sqrt 240 + 2 / 240) * 7 + 7 / 240) * k < (2 / 5) * k :=
    mul_lt_mul_of_pos_right hcoeff hkpos
  have h4 : (2 / 5 : ℝ) * k < k * Real.log (3 / 2) := by
    nlinarith [log_three_div_two_gt]
  linarith

private lemma analytic_4k_to_8k {k : ℝ} (hk : 240 ≤ k) :
    ((Real.sqrt 8 / 3 : ℝ) * Real.sqrt k + 2) * Real.log (8 * k) + Real.log k < k * Real.log 2 := by
  have h1 := weighted_log_le (k := k) (c := 8) (C := 8) (A := Real.sqrt 8 / 3) hk (by norm_num)
    (by norm_num) (by positivity)
    (by simpa [show (8 : ℝ) * 240 = 1920 by norm_num] using log_1920_lt.le)
  have h2 := log_k_le_7_div_240_mul_k hk
  have hs8 : Real.sqrt 8 ≤ 2.83 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs240 : (15.49 : ℝ) ≤ Real.sqrt 240 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hinv : (Real.sqrt 8 / 3) / Real.sqrt 240 ≤ (2.83 / 3) / 15.49 := by
    calc
      (Real.sqrt 8 / 3) / Real.sqrt 240 ≤ (2.83 / 3) / Real.sqrt 240 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (2.83 / 3) / 15.49 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs240
  have hcoeff : ((Real.sqrt 8 / 3) / Real.sqrt 240 + 2 / 240) * 8 + 7 / 240 < 2 / 3 := by linarith
  have hkpos : 0 < k := by linarith
  have h3 : (((Real.sqrt 8 / 3) / Real.sqrt 240 + 2 / 240) * 8 + 7 / 240) * k < (2 / 3) * k :=
    mul_lt_mul_of_pos_right hcoeff hkpos
  have h4 : (2 / 3 : ℝ) * k < k * Real.log 2 := by
    nlinarith [log_two_gt]
  linarith

private lemma concave_min_on_interval {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConcaveOn ℝ (Set.Ioi 0) f) (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    min (f a) (f b) ≤ f x := by
  by_cases hab : a = b
  · have : x = a := by linarith
    subst this; exact min_le_left _ _
  · have hlt : a < b := lt_of_le_of_ne (hax.trans hxb) hab
    have hba : 0 < b - a := sub_pos.mpr hlt
    let t := (b - x) / (b - a)
    let s := (x - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxb) hba.le
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hax) hba.le
    have hts : t + s = 1 := by
      dsimp [t, s]
      field_simp [hba.ne']
      ring
    have hx_eq : t • a + s • b = x := by
      dsimp [t, s]
      field_simp [hba.ne']
      ring
    have hconc := hf.2 ha (ha.trans hlt) ht0 hs0 hts
    rw [hx_eq] at hconc
    simp only [smul_eq_mul] at hconc
    have hmin : min (f a) (f b) ≤ t * f a + s * f b := by
      calc
        min (f a) (f b) = t * min (f a) (f b) + s * min (f a) (f b) := by
          rw [← add_mul, hts, one_mul]
        _ ≤ t * f a + s * f b :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht0)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hs0)
    exact hmin.trans hconc

private lemma analytic_8k_to_sq {k x : ℝ} (hk : 240 ≤ k)
    (hlo : Real.sqrt (8 * k) ≤ x) (hhi : x ≤ k) :
    k * Real.log (4 * k) < (2 * k - (2 / 3) * x - 4) * Real.log x := by
  let f : ℝ → ℝ := fun t => (2 * k - 4) * Real.log t + (2 / 3) * (-(t * Real.log t))
  have hf_eq : ∀ t : ℝ, f t = (2 * k - (2 / 3) * t - 4) * Real.log t := by
    intro t; dsimp [f]; ring
  have hconc1 : ConcaveOn ℝ (Set.Ioi 0) (fun t => (2 * k - 4) * Real.log t) := by
    have h := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).smul (c := 2 * k - 4) (by linarith)
    simpa [smul_eq_mul] using h
  have hconc2 : ConcaveOn ℝ (Set.Ioi 0) (fun t => (2 / 3 : ℝ) * (-(t * Real.log t))) := by
    have hneg : ConcaveOn ℝ (Set.Ici 0) (fun t => -(t * Real.log t)) :=
      Real.convexOn_mul_log.neg
    have hsub : ConcaveOn ℝ (Set.Ioi 0) (fun t => -(t * Real.log t)) :=
      hneg.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
    have h := hsub.smul (c := (2 / 3 : ℝ)) (by norm_num)
    simpa [smul_eq_mul] using h
  have hconc : ConcaveOn ℝ (Set.Ioi 0) f := hconc1.add hconc2
  have ha_pos : 0 < Real.sqrt (8 * k) := Real.sqrt_pos.mpr (by linarith)
  have hmin := concave_min_on_interval hconc ha_pos hlo hhi
  simp only [hf_eq] at hmin
  refine lt_of_lt_of_le ?_ hmin
  rw [lt_min_iff]
  constructor
  · have hlog_sq : Real.log (Real.sqrt (8 * k)) = Real.log (8 * k) / 2 := Real.log_sqrt (by linarith)
    rw [hlog_sq]
    have h48 : Real.log (8 * k) = Real.log 2 + Real.log (4 * k) := by
      rw [show (8 : ℝ) * k = 2 * (4 * k) by ring, Real.log_mul (by norm_num) (by linarith)]
    have hsqrt8 : Real.sqrt (8 * k) = Real.sqrt 8 * Real.sqrt k := Real.sqrt_mul (by norm_num) k
    have h48_strict := analytic_4k_to_8k hk
    have hlogk_pos : 0 < Real.log k := Real.log_pos (by linarith)
    rw [hsqrt8]
    have hrewrite :
        (2 * k - 2 / 3 * (Real.sqrt 8 * Real.sqrt k) - 4) * (Real.log (8 * k) / 2) =
          k * Real.log (8 * k) - ((Real.sqrt 8 / 3) * Real.sqrt k + 2) * Real.log (8 * k) := by
      ring
    rw [hrewrite, h48]
    rw [h48] at h48_strict
    linarith
  · have h4k : Real.log (4 * k) = Real.log 4 + Real.log k :=
      Real.log_mul (by norm_num) (by linarith)
    rw [h4k]
    have hlogk : 5 < Real.log k :=
      lt_of_lt_of_le log_240_gt (Real.log_le_log (by norm_num) hk)
    have hlog4 : Real.log 4 < 7 / 5 := log_four_lt
    have hkpos : 0 < k := by linarith
    have hcoeff : k * (7 / 5) < (k / 3 - 4) * 5 := by linarith
    have hmul : (k / 3 - 4) * 5 < (k / 3 - 4) * Real.log k :=
      mul_lt_mul_of_pos_left hlogk (by linarith)
    have hmul4 : k * Real.log 4 < k * (7 / 5) := mul_lt_mul_of_pos_left hlog4 hkpos
    linarith

/- Section 6: Analytic case for k >= 240 and 2k <= n < k^2 -/

private lemma case_large_k {n k : ℕ} (hk : 240 ≤ k) (hn2 : 2 * k ≤ n) (hnk2 : n < k * k) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.descFactorial k := by
  by_contra hno
  push Not at hno
  have hsmooth_k : ∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ k := by
    intro p hp hdvd
    by_contra hgt
    have hkp : k < p := Nat.lt_of_not_ge hgt
    have hdesc : p ∣ n.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_of_dvd_right hdvd _
    exact hno p hp hkp hdesc
  have hkn : k ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hkR : (240 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpi_le : ∀ m : ℕ, ((piFinset (min m (Nat.sqrt n))).card : ℝ) ≤ (Real.sqrt (n : ℝ)) / 3 + 2 := by
    intro m
    have h1 : (piFinset (min m (Nat.sqrt n))).card ≤ Nat.sqrt n / 3 + 2 := by
      have := piFinset_card_le (min m (Nat.sqrt n))
      omega
    have h2 : ((piFinset (min m (Nat.sqrt n))).card : ℝ) ≤ ((Nat.sqrt n / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast h1
    have h3 : ((Nat.sqrt n / 3 : ℕ) : ℝ) ≤ (Nat.sqrt n : ℝ) / 3 := by
      have : (Nat.sqrt n / 3) * 3 ≤ Nat.sqrt n := Nat.div_mul_le_self _ _
      have : ((Nat.sqrt n / 3 : ℕ) : ℝ) * 3 ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast this
      linarith
    have h4 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (show Nat.sqrt n ^ 2 ≤ n by rw [sq]; exact Nat.sqrt_le n)
    linarith
  by_cases h3k : n ≤ 3 * k
  · -- Subcase 2k <= n <= 3k
    have hsmooth3 : ∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ n / 3 := by
      intro p hp hdvd
      by_contra hgt
      exact no_prime_above_third hp hn2 (by omega) (hsmooth_k p hp hdvd) (Nat.lt_of_not_ge hgt) hdvd
    have hup := choose_le_pow_pi_mul_primorial hkn hn0 hsmooth3
    have hprim : primorial (n / 3) ≤ 4 ^ (n / 3) := primorial_le_four_pow (n / 3)
    have hup' : n.choose k ≤ n ^ (piFinset (min (n / 3) (Nat.sqrt n))).card * 4 ^ (n / 3) :=
      hup.trans (Nat.mul_le_mul_left _ hprim)
    let r := n - 2 * k
    have hrk : r ≤ k := by omega
    have hnr : n = 2 * k + r := by omega
    have hcb : 4 ^ k < k * (2 * k).choose k := by
      simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.four_pow_lt_mul_centralBinom k (by omega)
    have hlo_r : 3 ^ r * (2 * k).choose k ≤ 2 ^ r * n.choose k := by
      rw [hnr]; exact choose_2k_add_r_ge hrk
    have hlo_nat : 3 ^ r * 4 ^ k < k * 2 ^ r * n.choose k := by
      calc
        3 ^ r * 4 ^ k < 3 ^ r * (k * (2 * k).choose k) :=
          Nat.mul_lt_mul_of_pos_left hcb (by positivity)
        _ = k * (3 ^ r * (2 * k).choose k) := by ring
        _ ≤ k * (2 ^ r * n.choose k) := Nat.mul_le_mul_left k hlo_r
        _ = k * 2 ^ r * n.choose k := by ring
    have hcomb_nat : 3 ^ r * 4 ^ k <
        k * 2 ^ r * (n ^ (piFinset (min (n / 3) (Nat.sqrt n))).card * 4 ^ (n / 3)) :=
      lt_of_lt_of_le hlo_nat (Nat.mul_le_mul_left _ hup')
    -- Cube to eliminate / 3 in exponent of 4: 3 * (n / 3) <= n = 2k + r
    have h3div : 3 * (n / 3) ≤ 2 * k + r := by omega
    have h4pow : (4 ^ (n / 3)) ^ 3 ≤ 4 ^ (2 * k + r) := by
      rw [← pow_mul, Nat.mul_comm _ 3]
      exact Nat.pow_le_pow_right (by decide) h3div
    have hcube : (3 ^ r * 4 ^ k) ^ 3 <
        (k * n ^ (piFinset (min (n / 3) (Nat.sqrt n))).card) ^ 3 * (2 ^ r) ^ 3 * 4 ^ (2 * k + r) := by
      calc
        (3 ^ r * 4 ^ k) ^ 3 <
            (k * 2 ^ r * (n ^ (piFinset (min (n / 3) (Nat.sqrt n))).card * 4 ^ (n / 3))) ^ 3 :=
          Nat.pow_lt_pow_left hcomb_nat (by decide)
        _ = (k * n ^ (piFinset (min (n / 3) (Nat.sqrt n))).card) ^ 3 * (2 ^ r) ^ 3 *
              (4 ^ (n / 3)) ^ 3 := by ring
        _ ≤ (k * n ^ (piFinset (min (n / 3) (Nat.sqrt n))).card) ^ 3 * (2 ^ r) ^ 3 *
              4 ^ (2 * k + r) := Nat.mul_le_mul_left _ h4pow
    -- Simplify (3^r * 4^k)^3 vs (2^r)^3 * 4^(2k+r):
    -- LHS = 27^r * 64^k = 27^r * 4^k * 16^k; RHS has 8^r * 4^r * 16^k = 32^r * 16^k
    -- Since r <= k: 27^k * 4^k = 108^k and 32^k * (27/32)^(k-r)... simpler: multiply both sides by 27^(k-r) and 32^(k-r)!
    -- Actually in Nat: 3^(3*k) * 32^r * 16^k <= 27^r * 64^k * 8^k? Check:
    -- 27^k * 32^r <= 27^r * 32^k (since 27 <= 32 and r <= k) ->
    -- (3^k)^3 * (32^r * 16^k) = 27^k * 32^r * 16^k <= 27^r * 32^k * 16^k = 27^r * 8^k * 64^k!
    -- Therefore: 27^k * (32^r * 16^k) <= 8^k * (27^r * 64^k) < 8^k * (k * n^pi)^3 * (32^r * 16^k)!
    -- Cancel (32^r * 16^k): 27^k < 8^k * (k * n^pi)^3, i.e., (3^k)^3 < (2^k * k * n^pi)^3 -> 3^k < 2^k * k * n^pi!!
    have h2732 : 27 ^ k * 32 ^ r ≤ 27 ^ r * 32 ^ k := by
      have hsub : k = r + (k - r) := by omega
      nth_rw 1 [hsub]; nth_rw 2 [hsub]
      rw [pow_add, pow_add]
      have hpow : 27 ^ (k - r) ≤ 32 ^ (k - r) := Nat.pow_le_pow_left (by decide) _
      calc
        27 ^ r * 27 ^ (k - r) * 32 ^ r = (27 ^ r * 32 ^ r) * 27 ^ (k - r) := by ring
        _ ≤ (27 ^ r * 32 ^ r) * 32 ^ (k - r) := Nat.mul_le_mul_left _ hpow
        _ = 27 ^ r * (32 ^ r * 32 ^ (k - r)) := by ring
    have hsimp_lhs : (3 ^ r * 4 ^ k) ^ 3 = 27 ^ r * 64 ^ k := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r 3, Nat.mul_comm k 3, pow_mul, pow_mul]
      norm_num
    have hsimp_rhs : (2 ^ r) ^ 3 * 4 ^ (2 * k + r) = 32 ^ r * 16 ^ k := by
      rw [pow_add, ← pow_mul, Nat.mul_comm r 3, pow_mul, pow_mul]
      have h1 : (2 ^ 3) ^ r * 4 ^ r = 32 ^ r := by rw [← mul_pow]; norm_num
      have h2 : (4 ^ 2) ^ k = 16 ^ k := by norm_num
      calc
        (2 ^ 3) ^ r * ((4 ^ 2) ^ k * 4 ^ r) = ((2 ^ 3) ^ r * 4 ^ r) * (4 ^ 2) ^ k := by ring
        _ = 32 ^ r * 16 ^ k := by rw [h1, h2]
    rw [hsimp_lhs, mul_assoc, hsimp_rhs] at hcube
    have hkey_mul : (32 ^ r * 16 ^ k) * (3 ^ k) ^ 3 <
        (32 ^ r * 16 ^ k) * (2 ^ k * (k * n ^ (piFinset (min (n / 3) (Nat.sqrt n))).card)) ^ 3 := by
      have h3k : (3 ^ k) ^ 3 = 27 ^ k := by rw [← pow_mul, Nat.mul_comm k 3, pow_mul]; norm_num
      have h2k : (2 ^ k) ^ 3 = 8 ^ k := by rw [← pow_mul, Nat.mul_comm k 3, pow_mul]; norm_num
      have h864 : 8 ^ k * 64 ^ k = 32 ^ k * 16 ^ k := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc
        (32 ^ r * 16 ^ k) * (3 ^ k) ^ 3 = (27 ^ k * 32 ^ r) * 16 ^ k := by rw [h3k]; ring
        _ ≤ (27 ^ r * 32 ^ k) * 16 ^ k := Nat.mul_le_mul_right _ h2732
        _ = 27 ^ r * (32 ^ k * 16 ^ k) := by ring
        _ = 8 ^ k * (27 ^ r * 64 ^ k) := by rw [← h864]; ring
        _ < 8 ^ k * ((k * n ^ (piFinset (min (n / 3) (Nat.sqrt n))).card) ^ 3 * (32 ^ r * 16 ^ k)) :=
          Nat.mul_lt_mul_of_pos_left hcube (by positivity)
        _ = (32 ^ r * 16 ^ k) * (2 ^ k * (k * n ^ (piFinset (min (n / 3) (Nat.sqrt n))).card)) ^ 3 := by
          rw [← h2k]; ring
    have hkey_cube := Nat.lt_of_mul_lt_mul_left hkey_mul
    have hkey : 3 ^ k < 2 ^ k * (k * n ^ (piFinset (min (n / 3) (Nat.sqrt n))).card) := by
      by_contra hle
      have hle' := Nat.le_of_not_lt hle
      have := Nat.pow_le_pow_left hle' 3
      omega
    -- Cast to Real and take log
    have hkeyR : (3 : ℝ) ^ k < (2 : ℝ) ^ k * ((k : ℝ) * (n : ℝ) ^ (piFinset (min (n / 3) (Nat.sqrt n))).card) := by
      exact_mod_cast hkey
    have hdiv : (3 / 2 : ℝ) ^ k < (k : ℝ) * (n : ℝ) ^ (piFinset (min (n / 3) (Nat.sqrt n))).card := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      linarith
    have hlog := Real.log_lt_log (by positivity) hdiv
    rw [Real.log_pow, Real.log_mul hkR_pos.ne' (by positivity), Real.log_pow] at hlog
    have hn4k : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * k)
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      rw [show (2 : ℝ) * Real.sqrt (k : ℝ) = Real.sqrt (4 * (k : ℝ)) by
        rw [Real.sqrt_mul (by norm_num)]; norm_num]
      exact Real.sqrt_le_sqrt hn4k
    have hlog_n_le : Real.log (n : ℝ) ≤ Real.log (4 * (k : ℝ)) :=
      Real.log_le_log hnR_pos hn4k
    have hpi := hpi_le (n / 3)
    have hpi' : ((piFinset (min (n / 3) (Nat.sqrt n))).card : ℝ) ≤ (2 / 3 : ℝ) * Real.sqrt (k : ℝ) + 2 := by
      linarith
    have hprod_le : ((piFinset (min (n / 3) (Nat.sqrt n))).card : ℝ) * Real.log (n : ℝ) ≤
        ((2 / 3 : ℝ) * Real.sqrt (k : ℝ) + 2) * Real.log (4 * (k : ℝ)) :=
      mul_le_mul hpi' hlog_n_le hlog_n_pos.le (by positivity)
    linarith [analytic_2k_to_4k hkR]
  · by_cases h4k : n < 4 * k
    · -- Subcase 3k < n < 4k
      have hup := choose_le_pow_pi_mul_primorial hkn hn0 hsmooth_k
      have hprim : primorial k ≤ 4 ^ k := primorial_le_four_pow k
      have hmono : (3 * k).choose k ≤ n.choose k := Nat.choose_le_choose k (by omega)
      have hlo : 6 ^ k < k * n.choose k :=
        lt_of_lt_of_le (choose_3k_gt (by omega)) (Nat.mul_le_mul_left k hmono)
      have hcomb : 6 ^ k < k * (n ^ (piFinset (min k (Nat.sqrt n))).card * 4 ^ k) :=
        lt_of_lt_of_le hlo (Nat.mul_le_mul_left k (hup.trans (Nat.mul_le_mul_left _ hprim)))
      have hcombR : (6 : ℝ) ^ k < (k : ℝ) * ((n : ℝ) ^ (piFinset (min k (Nat.sqrt n))).card * (4 : ℝ) ^ k) := by
        exact_mod_cast hcomb
      have hdiv : (3 / 2 : ℝ) ^ k < (k : ℝ) * (n : ℝ) ^ (piFinset (min k (Nat.sqrt n))).card := by
        rw [div_pow, div_lt_iff₀ (by positivity)]
        have h6 : (6 : ℝ) ^ k = (3 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        rw [h6, h4] at hcombR
        have hmul : (2 : ℝ) ^ k * (3 : ℝ) ^ k <
            (2 : ℝ) ^ k * ((k : ℝ) * (n : ℝ) ^ (piFinset (min k (Nat.sqrt n))).card * (2 : ℝ) ^ k) := by
          linarith
        exact lt_of_mul_lt_mul_left hmul h2pos.le
      have hlog := Real.log_lt_log (by positivity) hdiv
      rw [Real.log_pow, Real.log_mul hkR_pos.ne' (by positivity), Real.log_pow] at hlog
      have hn4k : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * k)
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        rw [show (2 : ℝ) * Real.sqrt (k : ℝ) = Real.sqrt (4 * (k : ℝ)) by
          rw [Real.sqrt_mul (by norm_num)]; norm_num]
        exact Real.sqrt_le_sqrt hn4k
      have hlog_n_le : Real.log (n : ℝ) ≤ Real.log (4 * (k : ℝ)) :=
        Real.log_le_log hnR_pos hn4k
      have hpi := hpi_le k
      have hpi' : ((piFinset (min k (Nat.sqrt n))).card : ℝ) ≤ (2 / 3 : ℝ) * Real.sqrt (k : ℝ) + 2 := by
        linarith
      have hprod_le : ((piFinset (min k (Nat.sqrt n))).card : ℝ) * Real.log (n : ℝ) ≤
          ((2 / 3 : ℝ) * Real.sqrt (k : ℝ) + 2) * Real.log (4 * (k : ℝ)) :=
        mul_le_mul hpi' hlog_n_le hlog_n_pos.le (by positivity)
      linarith [analytic_2k_to_4k hkR]
    · by_cases h8k : n < 8 * k
      · -- Subcase 4k <= n < 8k
        have hup := choose_le_pow_pi_mul_primorial hkn hn0 hsmooth_k
        have hprim : primorial k ≤ 4 ^ k := primorial_le_four_pow k
        have hmono : (4 * k).choose k ≤ n.choose k := Nat.choose_le_choose k (by omega)
        have hlo : 8 ^ k < k * n.choose k :=
          lt_of_lt_of_le (choose_4k_gt (by omega)) (Nat.mul_le_mul_left k hmono)
        have hcomb : 8 ^ k < k * (n ^ (piFinset (min k (Nat.sqrt n))).card * 4 ^ k) :=
          lt_of_lt_of_le hlo (Nat.mul_le_mul_left k (hup.trans (Nat.mul_le_mul_left _ hprim)))
        have hcombR : (8 : ℝ) ^ k < (k : ℝ) * ((n : ℝ) ^ (piFinset (min k (Nat.sqrt n))).card * (4 : ℝ) ^ k) := by
          exact_mod_cast hcomb
        have hdiv : (2 : ℝ) ^ k < (k : ℝ) * (n : ℝ) ^ (piFinset (min k (Nat.sqrt n))).card := by
          have h8 : (8 : ℝ) ^ k = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
          nlinarith
        have hlog := Real.log_lt_log (by positivity) hdiv
        rw [Real.log_pow, Real.log_mul hkR_pos.ne' (by positivity), Real.log_pow] at hlog
        have hn8k : (n : ℝ) ≤ 8 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 8 * k)
        have hsqrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt 8 * Real.sqrt (k : ℝ) := by
          rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
          exact Real.sqrt_le_sqrt hn8k
        have hlog_n_le : Real.log (n : ℝ) ≤ Real.log (8 * (k : ℝ)) :=
          Real.log_le_log hnR_pos hn8k
        have hpi := hpi_le k
        have hpi' : ((piFinset (min k (Nat.sqrt n))).card : ℝ) ≤ (Real.sqrt 8 / 3) * Real.sqrt (k : ℝ) + 2 := by
          linarith
        have hprod_le : ((piFinset (min k (Nat.sqrt n))).card : ℝ) * Real.log (n : ℝ) ≤
            ((Real.sqrt 8 / 3) * Real.sqrt (k : ℝ) + 2) * Real.log (8 * (k : ℝ)) :=
          mul_le_mul hpi' hlog_n_le hlog_n_pos.le (by positivity)
        linarith [analytic_4k_to_8k hkR]
      · -- Subcase 8k <= n < k^2
        have hup := choose_le_pow_pi_mul_primorial hkn hn0 hsmooth_k
        have hprim : primorial k ≤ 4 ^ k := primorial_le_four_pow k
        have hlo := pow_le_pow_mul_choose hkn
        have hcomb : n ^ k ≤ (4 * k) ^ k * n ^ (piFinset (min k (Nat.sqrt n))).card := by
          calc
            n ^ k ≤ k ^ k * n.choose k := hlo
            _ ≤ k ^ k * (n ^ (piFinset (min k (Nat.sqrt n))).card * 4 ^ k) :=
              Nat.mul_le_mul_left _ (hup.trans (Nat.mul_le_mul_left _ hprim))
            _ = (4 * k) ^ k * n ^ (piFinset (min k (Nat.sqrt n))).card := by
              rw [mul_pow]; ring
        have hcombR : (n : ℝ) ^ k ≤ (4 * (k : ℝ)) ^ k * (n : ℝ) ^ (piFinset (min k (Nat.sqrt n))).card := by
          exact_mod_cast hcomb
        have hlog := Real.log_le_log (by positivity) hcombR
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
        set x := Real.sqrt (n : ℝ)
        have hxpos : 0 < x := Real.sqrt_pos.mpr hnR_pos
        have hlog_n : Real.log (n : ℝ) = 2 * Real.log x := by
          have hsq : x ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
          rw [← hsq, Real.log_pow]; norm_num
        have hlo_x : Real.sqrt (8 * (k : ℝ)) ≤ x :=
          Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 8 * k ≤ n))
        have hhi_x : x ≤ (k : ℝ) := by
          rw [Real.sqrt_le_left hkR_pos.le]
          exact_mod_cast (show n ≤ k ^ 2 by rw [sq]; exact hnk2.le)
        have hpi := hpi_le k
        have hpi_mul : ((piFinset (min k (Nat.sqrt n))).card : ℝ) * Real.log (n : ℝ) ≤
            (x / 3 + 2) * (2 * Real.log x) := by
          rw [← hlog_n]
          exact mul_le_mul_of_nonneg_right hpi hlog_n_pos.le
        have hconc := analytic_8k_to_sq hkR hlo_x hhi_x
        rw [hlog_n] at hlog hpi_mul
        linarith

private lemma case_k_3_to_8_clean {n k : ℕ} (hk3 : 3 ≤ k) (hk8 : k ≤ 8) (hn2 : 2 * k ≤ n) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.descFactorial k := by
  by_cases hn126 : n ≤ 126
  · exact small_n_case hk3 hn2 hn126
  · by_contra hno
    push Not at hno
    have hsmooth : ∀ p : ℕ, p.Prime → p ∣ n.choose k → p ≤ k := by
      intro p hp hdvd
      by_contra hgt
      have hkp : k < p := Nat.lt_of_not_ge hgt
      have hdesc : p ∣ n.descFactorial k := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact dvd_mul_of_dvd_right hdvd _
      exact hno p hp hkp hdesc
    have hkn : k ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    have hup := choose_le_pow_pi hkn hn0 hsmooth
    have hlo := pow_le_pow_mul_choose hkn
    have hcomb : n ^ k ≤ k ^ k * n ^ (piFinset k).card :=
      hlo.trans (Nat.mul_le_mul_left _ hup)
    have hgt : 126 < n := Nat.lt_of_not_ge hn126
    interval_cases k
    · have hpi : (piFinset 3).card = 2 := by decide
      rw [hpi] at hcomb
      have : n ^ 2 * n ≤ n ^ 2 * 27 := by linarith [show n ^ 3 = n ^ 2 * n by ring, show 3 ^ 3 = 27 by decide]
      have := Nat.le_of_mul_le_mul_left this (by positivity : 0 < n ^ 2)
      omega
    · have hpi : (piFinset 4).card = 2 := by decide
      rw [hpi] at hcomb
      have : n ^ 2 * n ^ 2 ≤ n ^ 2 * 256 := by linarith [show n ^ 4 = n ^ 2 * n ^ 2 by ring, show 4 ^ 4 = 256 by decide]
      have hsq := Nat.le_of_mul_le_mul_left this (by positivity : 0 < n ^ 2)
      nlinarith
    · have hpi : (piFinset 5).card = 3 := by decide
      rw [hpi] at hcomb
      have : n ^ 3 * n ^ 2 ≤ n ^ 3 * 3125 := by linarith [show n ^ 5 = n ^ 3 * n ^ 2 by ring, show 5 ^ 5 = 3125 by decide]
      have hsq := Nat.le_of_mul_le_mul_left this (by positivity : 0 < n ^ 3)
      nlinarith
    · have hpi : (piFinset 6).card = 3 := by decide
      rw [hpi] at hcomb
      have : n ^ 3 * n ^ 3 ≤ n ^ 3 * 46656 := by linarith [show n ^ 6 = n ^ 3 * n ^ 3 by ring, show 6 ^ 6 = 46656 by decide]
      have hcu := Nat.le_of_mul_le_mul_left this (by positivity : 0 < n ^ 3)
      have : 127 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    · have hpi : (piFinset 7).card = 4 := by decide
      rw [hpi] at hcomb
      have : n ^ 4 * n ^ 3 ≤ n ^ 4 * 823543 := by linarith [show n ^ 7 = n ^ 4 * n ^ 3 by ring, show 7 ^ 7 = 823543 by decide]
      have hcu := Nat.le_of_mul_le_mul_left this (by positivity : 0 < n ^ 4)
      have : 127 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    · have hpi : (piFinset 8).card = 4 := by decide
      rw [hpi] at hcomb
      have : n ^ 4 * n ^ 4 ≤ n ^ 4 * 16777216 := by linarith [show n ^ 8 = n ^ 4 * n ^ 4 by ring, show 8 ^ 8 = 16777216 by decide]
      have hq := Nat.le_of_mul_le_mul_left this (by positivity : 0 < n ^ 4)
      have : 127 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega

theorem sylvester_schur : ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n →
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n.descFactorial k := by
  intro n k hk hn2
  by_cases hk2 : k = 2
  · subst hk2; exact case_k_eq_2 (by omega)
  · by_cases hk8 : k ≤ 8
    · exact case_k_3_to_8_clean (by omega) hk8 hn2
    · by_cases hsq : k * k ≤ n
      · exact case_n_ge_sq (by omega) hsq
      · have hnk2 : n < k * k := Nat.lt_of_not_ge hsq
        by_cases hk240 : k < 240
        · by_cases hn126 : n ≤ 126
          · exact small_n_case (by omega) hn2 hn126
          · exact medium_n_case (by omega) hn2 hnk2 hk240
        · exact case_large_k (by omega) hn2 hnk2

end OMA.SylvesterSchur683

theorem OMA.solution : OMA.R_Erdos683_erdos_683_R1_H2_R2_H2_R1.H1 := by
  intro y hy m hm
  let n := m + y - 1
  obtain ⟨p, hp, hyp, hpdvd⟩ := OMA.SylvesterSchur683.sylvester_schur n y (by omega) (by omega)
  rw [Nat.descFactorial_eq_prod_range] at hpdvd
  obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpdvd
  have hjlt : j < y := Finset.mem_range.mp hj
  refine ⟨n - j, ⟨by omega, by omega⟩, ?_⟩
  rw [Nat.mem_smoothNumbers]
  push Not
  intro hne
  exact ⟨p, (Nat.mem_primeFactorsList hne).mpr ⟨hp, hpj⟩, by omega⟩
